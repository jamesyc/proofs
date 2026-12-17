module
public import BHPT.AtomBulkFinishTicket

@[expose] public section

/-! # The one-site factor including the primary attachment

Take a literal free position, not an arbitrary independent label.
The only surviving edge multipliers come from attachment edges at
that position. In particular a primary tag is present exactly at
the primary child; a second attachment, if any, is kept too.
-/
namespace BHPT.AtomPrep
open Binary Coins Nibble
variable {v g c : Nat} {S : AtomTemplate v g}

theorem bulk_product_at {ι : Type} {L : List ι} (nd : L.Nodup) {x : ι} (m : x∈L)
    (f : ι→Rat) (one : ∀ y∈L,y≠x→f y=1) : (L.map f).prod=f x := by
  induction L with
  | nil => cases m
  | cons t L ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.prod_cons]
    rcases List.mem_cons.mp m with e|q
    · subst t
      have u : (L.map f).prod=1 := prod_map_one _ (fun y h =>
        one y (List.mem_cons_of_mem _ h) (fun e => no (e ▸ h)))
      rw [u,Rat.mul_one]
    · have ne : t≠x := fun e => no (e.symm ▸ q)
      rw [one t (List.mem_cons_self ..) ne,Rat.one_mul]
      exact ih tail q fun y h => one y (List.mem_cons_of_mem _ h)

namespace BulkPattern

def mark : Fin v ⊕ Nat → Option (Fin v)
  | .inl y => some y
  | .inr _ => none

def fixedAt (H : BulkPattern v) (k : Nat) : Option (Fin v) :=
  mark (locate H k)

theorem fixed_skip (H : BulkPattern v) (k : Nat) :
    fixedAt (none::H) (k+1)=fixedAt H k := by
  rw [fixedAt,locate,fixedAt]
  cases locate H k <;> rfl

theorem fixed_empty (n k : Nat) :
    fixedAt (List.replicate n (none : Option (Fin v))) k=none := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    cases k with
    | zero => rfl
    | succ k => rw [fixed_skip,ih]

theorem fixed_single (n x : Nat) (y : Fin v) (l : x<n) (k : Nat) :
    fixedAt (single n x y) k=if k=x then some y else none := by
  induction n generalizing k x with
  | zero => cases l
  | succ n ih =>
    cases x with
    | zero =>
      cases k with
      | zero => rfl
      | succ k => exact fixed_empty _ _
    | succ x =>
      cases k with
      | zero => rfl
      | succ k =>
        rw [single,fixed_skip,ih _ (by omega)]
        simp

theorem fixed_double (n x z : Nat) (y w : Fin v) (i : x<z) (l : z<n) (k : Nat) :
    fixedAt (double n x z y w) k=
      if k=x then some y else if k=z then some w else none := by
  induction n generalizing k x z with
  | zero => cases l
  | succ n ih =>
    cases z with
    | zero => cases i
    | succ z =>
      cases x with
      | zero =>
        cases k with
        | zero => rfl
        | succ k =>
          change fixedAt (single n z w) k=_
          rw [fixed_single n z w (by omega)]
          simp
      | succ x =>
        cases k with
        | zero => rfl
        | succ k =>
          rw [double,fixed_skip,ih _ _ (by omega) (by omega)]
          simp

end BulkPattern

namespace PinMerge
open BulkPattern
variable {P : BulkPaint v g c} (st : BulkStatus v g) (σ : BulkTape v g c)

namespace BulkMenu
variable (J : BulkMenu S P)

noncomputable def attachAt (x : Nat) (y : Fin v) (e : LocalEdge S) : Rat :=
  if h : e.high.val<S.free then 1 else
    if e.low.val=x then edgeFactor P st σ (J.edge e) y (S.anchor (fixedEnd S e h)) else 1

noncomputable def incidentCost (x : Nat) (y : Fin v) : Rat :=
  (S.graph.edges.map (J.attachAt st σ x y)).prod

theorem slot_at (H : BulkPattern v) (x : Fin S.free) :
    J.slotVector st σ H x=
      (fixedAt H x.val).elim 1 (slotFactor P st σ (J.slot x) S.guest) := by
  unfold slotVector fixedAt
  cases locate H x.val <;> rfl

theorem edge_at (H : BulkPattern v) (e : LocalEdge S) (m : e∈S.graph.edges) :
    J.edgeVector st σ H e=
      (fixedAt H e.low.val).elim 1 (fun y =>
        (if a : e.high.val<S.free then fixedAt H e.high.val else
          some (S.anchor (fixedEnd S e a))).elim 1 (edgeFactor P st σ (J.edge e) y)) := by
  have node (x : Fin (S.free+S.fixed)) (h : x.val<S.free) :
      nodeTip S H x=localTip (locate H x.val) := by
    let z : Fin S.free := ⟨x.val,h⟩
    have f : Fin.castAdd S.fixed z=x := Fin.ext rfl
    rw [←f,nodeTip,Fin.addCases_left]
    rfl
  rw [edgeVector,node e.low (edge_free J.incident e m)]
  split
  · rename_i h
    rw [node e.high h]
    unfold fixedAt
    cases locate H e.low.val <;> cases locate H e.high.val <;> rfl
  · rename_i h
    have f : e.high=Fin.natAdd S.free (fixedEnd S e h) := by
      apply Fin.ext
      change e.high.val=S.free+(e.high.val-S.free)
      omega
    have w : nodeTip S H e.high=Sum.inl (.inl (S.anchor (fixedEnd S e h))) := by
      rw [f,nodeTip,Fin.addCases_right]
    rw [w]
    unfold fixedAt
    cases locate H e.low.val <;> rfl

theorem single_edges (x : Fin S.free) (y : Fin v) (e : LocalEdge S) (m : e∈S.graph.edges) :
    J.edgeVector st σ (single S.free x.val y) e = J.attachAt st σ x.val y e := by
  rw [J.edge_at st σ _ e m,fixed_single S.free x.val y x.isLt,attachAt]
  by_cases h : e.high.val<S.free
  · rw [dite_eq_left h,dite_eq_left h,fixed_single S.free x.val y x.isLt]
    by_cases a : e.low.val=x.val
    · have ord : e.low.val<e.high.val := e.property
      rw [ite_eq_left a,ite_eq_right (show e.high.val≠x.val by omega)]
      rfl
    · rw [ite_eq_right a];rfl
  · rw [dite_eq_right h,dite_eq_right h]
    by_cases a : e.low.val=x.val
    · rw [ite_eq_left a,ite_eq_left a];rfl
    · rw [ite_eq_right a,ite_eq_right a];rfl

theorem single_toll (x : Fin S.free) (y : Fin v) :
    J.toll st σ (single S.free x.val y) =
      slotFactor P st σ (J.slot x) S.guest y * J.incidentCost st σ x.val y := by
  unfold toll incidentCost
  congr 1
  · rw [bulk_product_at (List.nodup_finRange _) (List.mem_finRange x)]
    · rw [J.slot_at,fixed_single _ _ _ x.isLt,ite_eq_left rfl]
      rfl
    intro t _ ne
    rw [J.slot_at,fixed_single _ _ _ x.isLt,ite_eq_right (fun e => ne (Fin.ext e))]
    rfl
  · exact congrArg List.prod (List.map_congr_left (J.single_edges st σ x y))

end BulkMenu
end PinMerge
end BHPT.AtomPrep
