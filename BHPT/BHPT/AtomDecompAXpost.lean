module
public import BHPT.AtomDecompAXsheet

@[expose] public section

/-! Pull a signed test back from requests to their unique sources.
The non-owner coordinates get zero, including ordinary coordinates
whose visible image happens to equal another job's parent. -/
namespace BHPT.AtomPrep.AtomDecomposition.Routing
open Binary Coins Nibble PinMerge
variable {g v K : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {A : U.Scaffold v} (H : D.Routing A)
    (R : D.Expansion)

open scoped Classical in
noncomputable def sent (q : D.LeafID→Rat) (s : D.Payer A) : Rat :=
  if h : ∃ u,H.owner u=s then q (Classical.choose h) else 0

theorem own (d : D.Sound) (q) (u) : H.sent q (H.owner u)=q u := by
  have h : ∃ t,H.owner t=H.owner u := ⟨u,rfl⟩
  rw [sent,dite_eq_left h,H.injective d (Classical.choose_spec h)]

theorem unused (q) (s) (e : ∀ u,H.owner u≠s) : H.sent q s=0 :=
  dite_eq_right (fun m => Exists.elim m e)

include R in
theorem sent_sum (d : D.Sound) (q : D.LeafID→Rat) :
    ((List.finRange D.idList.length).map q).sum=
      ((upstream R A).map (H.sent q)).sum := by
  classical
  let active := fun s => decide (∃ u,H.owner u=s)
  have h : ((List.finRange D.idList.length).map H.owner).Perm
      ((upstream R A).filter active) := by
    apply (List.perm_ext_iff_of_nodup
      (List.Pairwise.map _ (fun _ _ ne e => ne (H.injective d e)) (List.nodup_finRange _))
      ((upstream_nd R A).filter _)).mpr
    intro s
    simp only [List.mem_map,List.mem_filter,upstream_mem,List.mem_finRange,active,
      true_and,decide_eq_true_eq]
  have e := rat_sum_perm h (H.sent q)
  rw [List.map_map,sum_filter_as_ite] at e
  simp only [Function.comp_def,H.own d] at e
  rw [e]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  by_cases k : ∃ u,H.owner u=s
  · rw [ite_eq_left (show active s=true from decide_eq_true k)]
  · rw [ite_eq_right (show ¬ active s=true from fun b => k (of_decide_eq_true b))]
    exact (H.unused q _ (fun u e => k ⟨u,e⟩)).symm

theorem push (q : D.LeafID→Rat) (b : D.Payer A→Rat) (s : D.Payer A) :
    H.sent (fun u => q u*b (H.owner u)) s=H.sent q s*b s := by
  unfold sent
  split
  next h => exact congrArg (fun a => q (Classical.choose h)*b a) (Classical.choose_spec h)
  exact (Rat.zero_mul _).symm

noncomputable def weight (q : D.LeafID→Fin v→Rat) (s : D.Payer A) (y : Fin v) :=
  H.sent (fun u => q u y) s

theorem weight_box (q : D.LeafID→Fin v→Rat) {L : Rat} (l0 : 0≤L)
    (bound : ∀ u y,Box (q u y) L) (s y) : Box (H.weight q s y) L := by
  unfold weight sent
  split
  · exact bound _ _
  · unfold Box; grind

theorem weight_guest (q : D.LeafID→Fin v→Rat) (i : Fin g)
    (bound : ∀ u y,D.treeOf u≠i→q u y=0) {s} (m : (D.payerSite A s).1≠i) (y) :
    H.weight q s y=0 := by
  unfold weight sent
  split
  next h =>
    apply bound
    have k := H.owner_guest (Classical.choose h)
    rw [Classical.choose_spec h] at k
    exact fun e => m (k.trans e)
  rfl

theorem weight_label (q : D.LeafID→Fin v→Rat) (y : Fin v)
    (bound : ∀ u z,z≠y→q u z=0) (s) {z} (m : z≠y) :
    H.weight q s z=0 := by
  unfold weight sent
  split
  · exact bound _ _ m
  rfl

end BHPT.AtomPrep.AtomDecomposition.Routing
