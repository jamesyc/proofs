module
public import BHPT.PathCaseParityInventory

@[expose] public section

namespace BHPT.PathCase.ParityOrientation
open Coins SmallCore
variable {v g : Nat}
variable (L : LeafRoster v g) (H : Graph v)

theorem observe_reads (N : Nat) (W : List (List (RealLeafEdge v))) (e : Edge v) :
    ((observation N W).filter (·.inspects e)).length =
      (W.filter fun A => decide (e∈A.map RealLeafEdge.image)).length := by
  unfold observation
  rw [List.filter_map,List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro A _
  unfold Function.comp TestTerm.inspects term
  simp [List.map_map,Function.comp_def,bit]

private theorem filter_lift (A : List α) (q : {a // a∈A} → Bool) (p : α→Bool)
    (inside : ∀ a, q a=true → p a.val=true) (nd : A.Nodup) :
    (A.attach.filter q).length ≤ (A.filter p).length := by
  let S := (A.attach.filter q).map Subtype.val
  have n : S.Nodup := by
    have h : S.Sublist (A.attach.map Subtype.val) := List.filter_sublist.map _
    rw [List.attach_map_subtype_val] at h
    exact h.nodup nd
  have sub : S⊆A.filter p := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact List.mem_filter.mpr ⟨y.property, inside y (List.mem_filter.mp hy).2⟩
  simpa only [S,List.length_map] using n.length_le_of_subset sub

private theorem filter_lift_mono (A B : List α) (q : {a // a∈A} → Bool) (p : α→Bool)
    (inside : ∀ a, q a=true → p a.val=true) (nd : A.Nodup) (sub : A⊆B) :
    (A.attach.filter q).length ≤ (B.filter p).length := by
  have n : (A.filter p).Nodup := nd.filter _
  refine Nat.le_trans (filter_lift A q p inside nd) (n.length_le_of_subset ?_)
  intro x hx
  exact List.mem_filter.mpr ⟨sub (List.mem_filter.mp hx).1,(List.mem_filter.mp hx).2⟩

theorem head_reads (N : Nat) (x : Fin v) (e : Edge v) (P : Nat)
    (cap : ∀ y, L.parentCount y≤P) :
    ((observation N (headInventory L H x)).filter (·.inspects e)).length≤P := by
  classical
  rw [observe_reads]
  unfold headInventory
  rw [List.filter_map,List.length_map]
  let A := heads L H x
  let q : {a // a∈A}→Bool := fun a =>
    decide (e=(arrow L H ((mem_heads L H).mp a.property)).image)
  change ((A.attach.filter (fun a => decide (e∈[arrow L H ((mem_heads L H).mp a.property)].map RealLeafEdge.image))).length)≤P
  simp only [List.map_cons,List.map_nil,List.mem_singleton]
  change (A.attach.filter q).length≤P
  by_cases X : ∃ a, q a=true
  · obtain ⟨a0,h0⟩ := X
    have nd : A.Nodup := (List.nodup_finRange _).filter _
    have h : ∀ a, q a=true → (L.parent a.val == L.parent a0.val)=true := by
      intro a ha
      have p := (decide_eq_true_eq.mp h0).symm.trans (decide_eq_true_eq.mp ha)
      rcases image_eq _ _ p with t|t
      · exact beq_iff_eq.mpr t.1.symm
      · exact False.elim ((arrow L H ((mem_heads L H).mp a0.property)).ne t.1)
    exact Nat.le_trans
      (filter_lift_mono A (List.finRange L.count) q _ h nd (fun _ _ => List.mem_finRange _))
      (by simpa only [LeafRoster.parentCount,List.countP_eq_length_filter] using cap (L.parent a0.val))
  · have empty : A.attach.filter q=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      exact X ⟨a,(List.mem_filter.mp ha).2⟩
    simp [empty]

private theorem one_read (A : List α) (q : {a // a∈A}→Bool) (nd : A.Nodup)
    (uniq : ∀ a b, q a=true → q b=true → a.val=b.val) :
    (A.attach.filter q).length≤1 := by
  by_cases X : ∃ a, q a=true
  · obtain ⟨a0,h0⟩ := X
    let W := (A.attach.filter q).map Subtype.val
    have n : W.Nodup := by
      have sub : W.Sublist (A.attach.map Subtype.val) := List.filter_sublist.map _
      rw [List.attach_map_subtype_val] at sub
      exact sub.nodup nd
    have sub : W⊆[a0.val] := by
      intro a ha
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      exact List.mem_singleton.mpr (uniq u a0 (List.mem_filter.mp hu).2 h0)
    simpa only [W,List.length_map,List.length_cons,List.length_nil,Nat.zero_add]
      using n.length_le_of_subset sub
  · have empty : A.attach.filter q=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      exact X ⟨a,(List.mem_filter.mp ha).2⟩
    simp [empty]

theorem tip_reads (N : Nat) (a : Fin L.count) (e : Edge v) :
    ((observation N (tipInventory L H a)).filter (·.inspects e)).length≤1 := by
  rw [observe_reads]
  unfold tipInventory
  rw [List.filter_map,List.length_map]
  simp only [Function.comp_def,List.map_cons,List.map_nil,List.mem_singleton]
  refine one_read _ _ ((List.nodup_finRange _).filter _) ?_
  intro x y hx hy
  have p := (decide_eq_true_eq.mp hx).symm.trans (decide_eq_true_eq.mp hy)
  rcases image_eq _ _ p with t|t
  · exact t.2
  · exact False.elim ((arrow L H ((mem_tips L H).mp y.property)).ne t.1)

theorem joint_reads (N : Nat) (a b : Fin L.count) (e : Edge v) :
    ((observation N (jointInventory L H a b)).filter (·.inspects e)).length≤1 := by
  rw [observe_reads]
  unfold jointInventory
  rw [List.filter_map,List.length_map]
  simp only [Function.comp_def,List.map_cons,List.map_nil]
  refine one_read _ _ ((List.nodup_finRange _).filter _) ?_
  intro x y hx hy
  apply Classical.byContradiction
  intro t
  exact joint_cross_distinct L H t
    ((mem_joints L H).mp x.property).1 ((mem_joints L H).mp x.property).2
    ((mem_joints L H).mp y.property).1 ((mem_joints L H).mp y.property).2 e
    (decide_eq_true_eq.mp hx) (decide_eq_true_eq.mp hy)

end BHPT.PathCase.ParityOrientation
