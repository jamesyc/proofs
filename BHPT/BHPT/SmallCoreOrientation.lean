module
public import BHPT.SmallCoreHall
public import BHPT.SmallCoreSlots
public import BHPT.SmallCoreCapacity

@[expose] public section

/-! Realize the clique orientation of Capacity-cuts §2. The right-hand
matching resources are distinct, numbered physical head slots;
nothing can pay the same slot twice. -/
namespace BHPT.SmallCore

variable {v : Nat}

def other (x : Fin v) (e : Edge v) : Fin v :=
  if x = e.low then e.high else e.low

theorem other_ne (x : Fin v) (e : Edge v) (h : endpoint e x) :
    x ≠ other x e := by
  rcases h with h | h
  · simp [other,h,e.low_ne_high]
  · simp [other,h,e.low_ne_high.symm]

theorem other_recovers (x : Fin v) (e : Edge v) (h : endpoint e x) :
    Edge.ofDistinct x (other x e) (other_ne x e h) = e := by
  rcases h with h | h
  · cases h
    simpa [other] using Edge.canonical_low_high e
  · cases h
    simpa [other,e.low_ne_high.symm] using Edge.canonical_high_low e

/-- A simple edge roster on `X` consumes at most the complete graph's
capacity on `|X|` labels. This is used for arbitrary subsets of edges,
not only for induced cliques. -/
theorem edges_of_labels_le (X : List (Fin v)) (L : List (Edge v))
    (ndX : X.Nodup) (ndL : L.Nodup)
    (inside : ∀ e ∈ L, e.low ∈ X ∧ e.high ∈ X) :
    L.length ≤ Edge.capacity X.length := by
  induction X generalizing L with
  | nil =>
    have empty : L = [] := List.eq_nil_iff_forall_not_mem.mpr (fun e he =>
      List.not_mem_nil (inside e he).1)
    simp [empty,Edge.capacity]
  | cons x X ih =>
    let A := L.filter (Graph.incident x)
    let B := L.filter fun e => !Graph.incident x e
    have parts : A.length + B.length = L.length := Graph.length_filter_split _ _
    have incidentBound : A.length ≤ X.length := by
      have hit {e : Edge v} (he : e ∈ A) : endpoint e x :=
        by simpa [Graph.incident,endpoint] using (List.mem_filter.mp he).2
      have ndA : A.Nodup := ndL.filter _
      have right (e : Edge v) (he : e ∈ A) : other x e ∈ X := by
        have origins := inside e (List.mem_filter.mp he).1
        have mem : other x e ∈ x::X := by
          unfold other
          split
          · exact origins.2
          · exact origins.1
        exact (List.mem_cons.mp mem).resolve_left (other_ne x e (hit he)).symm
      have hmap : (A.map (other x)).Nodup := List.pairwise_map.mpr
        (ndA.imp_of_mem fun {e f} he hf ne eq => by
          apply ne
          calc
            e = Edge.ofDistinct x (other x e) (other_ne x e (hit he)) :=
              (other_recovers x e (hit he)).symm
            _ = Edge.ofDistinct x (other x f) (other_ne x f (hit hf)) := by
              congr 1
            _ = f := other_recovers x f (hit hf))
      have b := hmap.length_le_of_subset (l₂ := X) (by
        intro y hy
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hy
        exact right e he)
      simpa only [List.length_map] using b
    have beyond : ∀ e ∈ B, e.low ∈ X ∧ e.high ∈ X := by
      intro e he
      have hx := List.mem_filter.mp he
      have ne : ¬endpoint e x := by simpa [Graph.incident,endpoint] using hx.2
      have inc := inside e hx.1
      exact ⟨(List.mem_cons.mp inc.1).resolve_left (fun eq => ne (.inl eq.symm)),
        (List.mem_cons.mp inc.2).resolve_left (fun eq => ne (.inr eq.symm))⟩
    have inner := ih B (List.nodup_cons.mp ndX).2 (ndL.filter _) beyond
    change L.length ≤ Edge.capacity X.length + X.length
    omega

def slotsFor (U : List (Fin v)) (cap : Fin v → Nat) : List (Fin v × Nat) :=
  U.flatMap (fun x => (List.range (cap x)).map (fun i => (x,i)))

theorem mem_slotsFor (U : List (Fin v)) (cap : Fin v → Nat) (s : Fin v × Nat) :
    s ∈ slotsFor U cap ↔ s.1 ∈ U ∧ s.2 < cap s.1 := by
  constructor
  · intro h
    obtain ⟨x,hx,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨i,hi,pair⟩ := List.mem_map.mp hi
    rw [← pair]
    exact ⟨hx,List.mem_range.mp hi⟩
  · rintro ⟨hs,lt⟩
    exact List.mem_flatMap.mpr ⟨s.1,hs,List.mem_map.mpr ⟨s.2,List.mem_range.mpr lt,Prod.eta s⟩⟩

theorem slots_length (U : List (Fin v)) (cap : Fin v → Nat) :
    (slotsFor U cap).length = mass U cap := by
  simp [slotsFor,mass,List.length_flatMap]

theorem slots_nodup (U : List (Fin v)) (cap : Fin v → Nat) (nd : U.Nodup) :
    (slotsFor U cap).Nodup := by
  induction U with
  | nil => simp [slotsFor]
  | cons x U ih =>
    have h := List.nodup_cons.mp nd
    change (((List.range (cap x)).map (fun i => (x,i))) ++ slotsFor U cap).Nodup
    refine List.nodup_append.mpr ⟨?_,ih h.2,?_⟩
    · exact List.pairwise_map.mpr
        (List.nodup_range.imp (fun ne eq => ne (congrArg Prod.snd eq)))
    · intro p hp q hq eq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      exact h.1 (by simpa [← eq] using (mem_slotsFor U cap q).mp hq |>.1)

structure HeadQuota (E : List (Edge v)) (cap : Fin v → Nat) where
  slot : {e // e ∈ E} → Fin v × Nat
  endpoint : ∀ e, SmallCore.endpoint e.val (slot e).1
  legal : ∀ e, (slot e).2 < cap (slot e).1
  injective : ∀ {e f}, slot e = slot f → e = f

def HeadQuota.indegree {E : List (Edge v)} {cap : Fin v → Nat}
    (Q : HeadQuota E cap) (x : Fin v) : Nat :=
  (E.attach.filter fun e => decide ((Q.slot e).1 = x)).length

theorem HeadQuota.enforces {E : List (Edge v)} {cap : Fin v → Nat}
    (Q : HeadQuota E cap) (nd : E.Nodup) (x : Fin v) :
    Q.indegree x ≤ cap x := by
  have hp : (E.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
  have att := List.Pairwise.of_map Subtype.val
    (fun _ _ ne h => ne (congrArg Subtype.val h)) hp
  let part := E.attach.filter fun e => decide ((Q.slot e).1 = x)
  have side {e : {e // e∈E}} (he : e ∈ part) : (Q.slot e).1 = x :=
    of_decide_eq_true (List.mem_filter.mp he).2
  let labels := part.map fun e => (Q.slot e).2
  have lab : labels.Nodup := List.pairwise_map.mpr
    ((att.filter _).imp_of_mem (fun {e f} he hf ne eq =>
      ne (Q.injective (Prod.ext ((side he).trans (side hf).symm) eq))))
  have ls : labels ⊆ List.range (cap x) := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    apply List.mem_range.mpr
    rw [← side he]
    exact Q.legal e
  have le := lab.length_le_of_subset ls
  simpa [labels,part,HeadQuota.indegree] using le

/-- After verifying every subset's capacity in its own label set, assign
a physical head slot to every edge simultaneously. -/
theorem realize_head_cuts (U : List (Fin v)) (E : List (Edge v)) (cap : Fin v → Nat)
    (u : U.Nodup) (e : E.Nodup) (inside : ∀ p ∈ E, p.low ∈ U ∧ p.high ∈ U)
    (cuts : ∀ X : List (Fin v), X.Nodup → X ⊆ U → Edge.capacity X.length ≤ mass X cap) :
    Nonempty (HeadQuota E cap) := by
  let R := slotsFor U cap
  let relation : Edge v → (Fin v × Nat) → Prop := fun p s => endpoint p s.1
  haveI : DecidableRel relation := fun p s => by
    change Decidable (s.1 = p.low ∨ s.1 = p.high)
    infer_instance
  have h : Hall.CutCondition relation E R := by
    intro S nd sub
    let X := U.filter fun x => S.any (Graph.incident x)
    have x_nd : X.Nodup := u.filter _
    have x_sub : X ⊆ U := fun _ h => (List.mem_filter.mp h).1
    have bound := cuts X x_nd x_sub
    have inX {x : Fin v} : x ∈ X ↔ x ∈ U ∧ ∃ f ∈ S, endpoint f x := by
      simp [X,Graph.incident,endpoint,List.any_eq_true]
    have xends : ∀ f ∈ S, f.low ∈ X ∧ f.high ∈ X := by
      intro f hf
      have z := inside f (sub hf)
      exact ⟨inX.mpr ⟨z.1,f,hf,.inl rfl⟩,inX.mpr ⟨z.2,f,hf,.inr rfl⟩⟩
    have SS := edges_of_labels_le X S x_nd nd xends
    have valid : slotsFor X cap ⊆ Hall.neighbors relation S R := by
      intro s hs
      obtain ⟨hx,hcap⟩ := (mem_slotsFor X cap s).mp hs
      obtain ⟨hu,f,hf,r⟩ := inX.mp hx
      exact (Hall.mem_neighbors relation).mpr
        ⟨(mem_slotsFor U cap s).mpr ⟨hu,hcap⟩,f,hf,r⟩
    have le := (slots_nodup X cap x_nd).length_le_of_subset valid
    rw [slots_length] at le
    exact Nat.le_trans SS (Nat.le_trans bound le)
  obtain ⟨M⟩ := Hall.solve relation e (slots_nodup U cap u) h
  exact ⟨⟨M.pick,fun p => (M.legal p).2,
    fun p => ((mem_slotsFor U cap (M.pick p)).mp (M.legal p).1).2,M.injective⟩⟩

/-- Orient the physical clique on any specified subset of the original
bins, using only the measured loads of all bins. -/
theorem orient_original_bins (n : Nat) (load : Fin v → Nat) (U : List (Fin v))
    (u : U.Nodup) (b : ∀ x, load x ≤ 2*n) (span : ∀ x y, load x ≤ load y+n)
    (total : (v=2*n+1 ∧ mass (List.finRange v) load ≤ n*v) ∨
       (0<v ∧ v≤2*n ∧ mass (List.finRange v) load ≤ n*v+n)) :
    Nonempty (HeadQuota ((Edge.graphComplete v).induce U).edges (fun x => 2*n-load x)) := by
  apply realize_head_cuts U _ _ u ((Edge.graphComplete v).induce U).nodup
    (fun p hp => ((Graph.mem_induce _ _ _).mp hp).2)
  intro X xd _
  let all := List.finRange v
  let Y := Hall.without all X
  have sub : X ⊆ all := fun x _ => List.mem_finRange x
  have p : (X++Y).Perm all := Hall.perm_without (List.nodup_finRange _) xd sub
  have sizes : X.length+Y.length = v := by
    simpa only [List.length_append,List.length_finRange,all] using p.length_eq
  have loads := (p.map load).sum_nat
  apply bin_head_cut X Y load n (fun x _ => b x)
    (fun x _ y _ => span x y)
  dsimp only
  rw [sizes]
  have eq : mass X load + mass Y load = mass all load := by
    simpa [mass] using loads
  rw [eq]
  exact total

end BHPT.SmallCore
