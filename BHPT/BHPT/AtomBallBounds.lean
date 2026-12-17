module
public import BHPT.AtomOuterForecast

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble Binary
variable {α β : Type}

def walkBall (edges : α→List α) : Nat→α→List α
  | 0,x => [x]
  | r+1,x => (x::edges x).flatMap (walkBall edges r)

theorem walk_ball_length (edges : α→List α) (Δ : Nat) (cap : ∀ x,(edges x).length≤Δ)
    (r : Nat) (x : α) :
    (walkBall edges r x).length≤(Δ+1)^r := by
  induction r generalizing x with
  | zero => change 1≤1; exact Nat.le_refl _
  | succ r ih =>
    have h := flatMap_length_bound (x::edges x) (walkBall edges r) ((Δ+1)^r) (fun y _ => ih y)
    have div : (x::edges x).length≤Δ+1 := Nat.succ_le_succ (cap x)
    change ((x::edges x).flatMap (walkBall edges r)).length≤(Δ+1)^(r+1)
    rw [Nat.pow_succ,Nat.mul_comm ((Δ+1)^r)]
    exact Nat.le_trans h (Nat.mul_le_mul_right _ div)

theorem within_walk_ball {Q : α→α→Prop} (edges : α→List α)
    (all : ∀ {x y},Q x y→y∈edges x) (r : Nat) (x y : α)
    (h : Within Q r x y) : y∈walkBall edges r x := by
  induction r generalizing x y with
  | zero =>
    obtain ⟨L,a,b⟩ := h
    have size : L.length=0 := by omega
    have e : L=[] := List.eq_nil_of_length_eq_zero size
    rw [e] at a
    change x=y at a
    subst y
    exact List.mem_cons_self ..
  | succ r ih =>
    obtain ⟨L,a,b⟩ := h
    cases L with
    | nil =>
      change x=y at a
      subst y
      exact List.mem_flatMap.mpr ⟨x,List.mem_cons_self ..,ih x x (radius_self Q r x)⟩
    | cons u L =>
      have l : L.length≤r := by simpa only [List.length_cons,Nat.succ_le_succ_iff] using b
      exact List.mem_flatMap.mpr ⟨u,List.mem_cons_of_mem _ (all a.1),ih u y ⟨L,a.2,l⟩⟩

def pairWalkBall (edges : α→List α) (r : Nat) (z : α×α) : List (α×α) :=
  let X := walkBall edges r z.1
  let Y := walkBall edges r z.2
  (X.flatMap (fun x => Y.map (fun y => (x,y))))++
    (Y.flatMap (fun y => X.map (fun x => (y,x))))

theorem pair_within_pair_walk_ball {Q : α→α→Prop} (edges : α→List α)
    (all : ∀ {x y},Q x y→y∈edges x) {r : Nat} {z w : α×α}
    (h : PairWithin Q r z w) : w∈pairWalkBall edges r z := by
  rcases h with h|h
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨w.1,within_walk_ball edges all _ _ _ h.1,
      List.mem_map.mpr ⟨w.2,within_walk_ball edges all _ _ _ h.2,Prod.eta _⟩⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨w.1,within_walk_ball edges all _ _ _ h.2,
      List.mem_map.mpr ⟨w.2,within_walk_ball edges all _ _ _ h.1,Prod.eta _⟩⟩)

theorem pair_walk_ball_length (edges : α→List α) (Δ : Nat) (cap : ∀ x,(edges x).length≤Δ)
    (r : Nat) (z : α×α) :
    (pairWalkBall edges r z).length≤2*((Δ+1)^r)^2 := by
  let X := walkBall edges r z.1
  let Y := walkBall edges r z.2
  let M := (Δ+1)^r
  have a := flatMap_length_bound X (fun x => Y.map (fun y => (x,y))) M (fun _ _ => by
    rw [List.length_map]; exact walk_ball_length edges Δ cap r z.2)
  have b := flatMap_length_bound Y (fun y => X.map (fun x => (y,x))) M (fun _ _ => by
    rw [List.length_map]; exact walk_ball_length edges Δ cap r z.1)
  have A := Nat.le_trans a (Nat.mul_le_mul_right M (walk_ball_length edges Δ cap r z.1))
  have B := Nat.le_trans b (Nat.mul_le_mul_right M (walk_ball_length edges Δ cap r z.2))
  unfold pairWalkBall
  rw [List.length_append,Nat.pow_two]
  change (X.flatMap (fun x => Y.map (fun y => (x,y)))).length+
    (Y.flatMap (fun y => X.map (fun x => (y,x)))).length≤2*(M*M)
  change (X.flatMap (fun x => Y.map (fun y => (x,y)))).length≤M*M at A
  change (Y.flatMap (fun y => X.map (fun x => (y,x)))).length≤M*M at B
  omega

theorem literal_port_inj {v g : Nat} {u w : NativePort v g} (h : literalPort u=literalPort w) :
    u=w := by
  cases u with
  | inl u =>
    cases w with
    | inl w =>
      have eq : (Edge.complete v)[u.val]=(Edge.complete v)[w.val] := Sum.inl.inj h
      exact congrArg Sum.inl (Fin.ext ((Edge.complete_nodup _).getElem_inj.mp eq))
    | inr w =>
      change Sum.inl _=Sum.inr _ at h
      cases h
  | inr u =>
    cases w with
    | inl w =>
      change Sum.inr _=Sum.inl _ at h
      cases h
    | inr w =>
      have nd : (slotTable g v).Nodup := TerminalMoments.allSlots_nd v g
      have eq : (slotTable g v)[u.val]=(slotTable g v)[w.val] := Sum.inr.inj h
      exact congrArg Sum.inr (Fin.ext (nd.getElem_inj.mp eq))

/-- In the protection fiber an individual primitive coin can
influence at most the square of the appropriate name-ball size
worth of native port forecasts. The factor two is only for the
unordered pairing, not for a second physical copy. -/
theorem native_forecast_read_count {v g : Nat} (B : NativeBank v g)
    (home : Fin g→Fin v→Prop) (names : B.named home) (edges : Name v g→List (Name v g))
    (all : ∀ {x y},hubIncidence home x y→y∈edges x)
    (Δ : Nat) (cap : ∀ x,(edges x).length≤Δ)
    (U : List (NativePort v g)) (nd : U.Nodup) (p : NativePort v g)
    (reads : ∀ u∈U,p∈nativeForecastNeighborhood B u) :
    U.length≤2*((Δ+1)^2)^2 := by
  let f (u : NativePort v g) := atomPair (literalPort u)
  let L := pairWalkBall edges 2 (f p)
  have z : U.length≤L.length := by
    apply injective_image_le U L f nd
    · intro a b _ _ Q
      exact literal_port_inj (atom_pair_reflect (.inl Q))
    · intro a ha
      have h := pair_reverse (hub_incidence_symm home) (native_forecast_proxy B home names a p (reads a ha))
      exact pair_within_pair_walk_ball edges all h
  exact Nat.le_trans z (pair_walk_ball_length edges Δ cap 2 (f p))

end BHPT.AtomPrep.PinMerge
