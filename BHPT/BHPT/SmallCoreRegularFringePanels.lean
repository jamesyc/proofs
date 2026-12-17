module
public import BHPT.SmallCoreRegularFringeDonors

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

variable {E : List (Edge (m+1+p))}
  (avail : ∀ e∈Z.fringeRemainder E,∃ i : Fin Z.chosen.donors.length,
      ∃ (a : Fin (width n R)) (h : Fin Z.fringeLabels.length),
        (∀ b,Z.fringeLabels.get h≠(Z.donorLoc i).toFun b) ∧
        e.val=Orientation.name ((Z.donorLoc i).toFun a,Z.fringeLabels.get h))

noncomputable def donorOwner (e : {e // e∈Z.fringeRemainder E}) :
    Fin Z.chosen.donors.length := Classical.choose (avail e.val e.property)

noncomputable def donorSlice (i : Fin Z.chosen.donors.length) : List (Edge (m+1+p)) :=
  ((Z.fringeRemainder E).attach.filter (fun e => decide (Z.donorOwner avail e=i))).map Subtype.val

theorem donor_slice_index {i : Fin Z.chosen.donors.length} {e : Edge (m+1+p)} :
    e∈Z.donorSlice avail i ↔ ∃ he : e∈Z.fringeRemainder E,Z.donorOwner avail ⟨e,he⟩=i := by
  unfold donorSlice
  constructor
  · intro h
    obtain ⟨e,ef,rfl⟩ := List.mem_map.mp h
    exact ⟨e.2,of_decide_eq_true (List.mem_filter.mp ef).2⟩
  · rintro ⟨he,h⟩
    exact List.mem_map.mpr ⟨⟨e,he⟩,List.mem_filter.mpr ⟨List.mem_attach _ _,decide_eq_true h⟩,rfl⟩

theorem donor_slice_nodup (i : Fin Z.chosen.donors.length) :
    (Z.donorSlice avail i).Nodup := by
  classical
  unfold donorSlice
  have val : ((Z.fringeRemainder E).attach.map Subtype.val).Nodup := by
    rw [List.attach_map_subtype_val]
    exact (Edge.graphComplete _).nodup.filter _
  exact (List.Sublist.map Subtype.val
    (List.filter_sublist (l:=(Z.fringeRemainder E).attach))).nodup val

theorem donor_slices_partition :
    ((List.finRange Z.chosen.donors.length).flatMap (Z.donorSlice avail)).Perm (Z.fringeRemainder E) := by
  have all : ((List.finRange Z.chosen.donors.length).flatMap (Z.donorSlice avail)).Nodup := by
    rw [List.flatMap_def]
    apply List.pairwise_flatten.mpr
    refine ⟨?_,List.pairwise_map.mpr ((List.nodup_finRange _).imp ?_)⟩
    · intro L Lm
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp Lm
      exact Z.donor_slice_nodup avail i
    · intro i j ne e ei f fj eq
      subst f
      obtain ⟨a,ha⟩ := (Z.donor_slice_index avail).mp ei
      obtain ⟨_,hb⟩ := (Z.donor_slice_index avail).mp fj
      exact ne (ha.symm.trans hb)
  classical
  apply (List.perm_ext_iff_of_nodup all ((Edge.graphComplete _).nodup.filter _)).mpr
  intro e
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    exact ((Z.donor_slice_index avail).mp hi).1
  · intro he
    exact List.mem_flatMap.mpr ⟨Z.donorOwner avail ⟨e,he⟩,List.mem_finRange _,
      (Z.donor_slice_index avail).mpr ⟨he,rfl⟩⟩

include avail in
/-- Actual reserve payments close the fringe exactly; per-head
perfect matchings also supply native distinct original leaf IDs for
each donor, through Panel.bill and Panel.payment_ids. -/
theorem donor_pay_fringe (q : Scale n R δ) (a : Accepted G n R (kept F m D))
    (thin : 40*BlockClass.theta R≤β) (cheap : 1000*β≤1) :
    ∃ A : ∀ i,Z.DonorPanel i,
      (∀ i,(A i).loc=Z.donorLoc i ∧ (A i).heads=Z.fringeLabels) ∧
      ((List.finRange Z.chosen.donors.length).flatMap (fun i => (A i).bill.spent)).Perm
        (Z.fringeRemainder E) := by
  have rows (i : Fin Z.chosen.donors.length) :
      ∃ A : Z.DonorPanel i,A.loc=Z.donorLoc i ∧ A.heads=Z.fringeLabels ∧
        A.bill.spent.Perm (Z.donorSlice avail i) := by
    have room := Nat.le_trans (Nat.le_add_right Z.fringeLabels.length (2*width n R))
      (Z.unspent q a thin cheap (Z.donor_mem i)).1
    apply Panel.of_physical (Z.donorLoc i) Z.fringeLabels Z.fringe_nodup room
      (Z.donorSlice avail i) (Z.donor_slice_nodup avail i)
    intro e em
    obtain ⟨er,iEq⟩ := (Z.donor_slice_index avail).mp em
    have api := Classical.choose_spec (avail e er)
    change Z.donorOwner avail ⟨e,er⟩=i at iEq
    exact iEq ▸ api
  classical
  let A (i) := Classical.choose (rows i)
  refine ⟨A,fun i => ⟨(Classical.choose_spec (rows i)).1,(Classical.choose_spec (rows i)).2.1⟩,?_⟩
  apply List.Perm.trans _ (Z.donor_slices_partition avail)
  have one (i : Fin Z.chosen.donors.length) :
      (A i).bill.spent.Perm (Z.donorSlice avail i) := (Classical.choose_spec (rows i)).2.2
  generalize List.finRange Z.chosen.donors.length = L
  induction L with
  | nil => exact .nil
  | cons i L ih =>
    simp only [List.flatMap_cons]
    exact (one i).append ih

end BHPT.SmallCore.Regular.Layout
