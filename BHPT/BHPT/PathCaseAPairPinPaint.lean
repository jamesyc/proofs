module
public import BHPT.PathCaseAPairNewPaint
public import BHPT.PhysicalPinMass
public import BHPT.PathCaseAWorkingMarginals

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge PinColor Coins Nibble Decomp PathCase.PTilt
variable {g K v n w E : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (X : U.Scaffold v) {limit : Fin g→Nat}
    (cost : D.Costed w v limit) (within : ∀ i,(F i).order≤v) (S : SeatPlan R v)

include cost within in
/-- Receipts count the exceptional guests once, not once per ranked
atom, parent, direction, or individual omitted color. -/
theorem path_pin_drift_cap (bad : List (Fin g)) (M : Rat) (M0 : 0≤M)
    (z y : Fin v) (α : Rat) (α0 : 0≤α) (rate : (v:Rat)*S.p≤α) :
    X.pinDriftBill (fun h _=>if h.val.guest∈bad then M else 0) S z y ≤
      (bad.length:Rat)*(v:Rat)*(M*α) := by
  classical
  have c0 := Rat.mul_nonneg M0 α0
  refine Rat.le_trans ?_ (bad_job_mass cost bad (M*α) c0 within)
  unfold pinDriftBill
  rw [rat_sum_map_swap]
  apply rat_sum_map_le
  intro a _
  by_cases e : ∃ h,R.Held X a h
  · obtain ⟨h,m⟩ := e
    have nd : X.hub.Nodup := List.Pairwise.of_map (S:=fun x y => x≠y) hubKey
      (fun _ _ ne eq=>ne (congrArg hubKey eq)) X.hub_key_nd
    have an : X.hub.attach.Nodup := List.Pairwise.of_map (S:=fun x y => x≠y) Subtype.val
      (fun _ _ ne eq=>ne (congrArg Subtype.val eq)) (by rwa [List.attach_map_subtype_val])
    let w (k : X.HostHub) := (if k.val.guest∈bad then M else 0)*((v:Rat)*(S.law a).forward z y)
    have one := Lens.one_site _ an (List.mem_attach _ h) w
    have eq : (X.hub.attach.map (fun k=>if R.Held X a k then w k else 0)).sum=w h := by
      apply Eq.trans _ one
      congr 1
      apply List.map_congr_left
      intro k _
      by_cases hk : k=h
      · subst k; simp [m]
      · have no : ¬R.Held X a k := fun t=>hk (R.held_unique X t m)
        simp [no,hk]
    change (X.hub.attach.map (fun k=>if R.Held X a k then w k else 0)).sum≤_
    rw [eq]
    obtain ⟨j,hj,_⟩ := m
    have guest : h.val.guest=(D.job a).1 := (X.hub_guest h).trans hj
    unfold w
    rw [guest]
    split
    · exact Rat.mul_le_mul_of_nonneg_left
        (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ((S.trials a).transition true z y) Rat.natCast_nonneg)
          rate) M0
    · rw [Rat.zero_mul]
      exact Rat.le_refl
  · have eq := List.map_congr_left (l:=X.hub.attach)
      (f:=fun h=>if R.Held X a h then (if h.val.guest∈bad then M else 0)*((v:Rat)*(S.law a).forward z y) else 0)
      (g:=fun _=>0) (fun h _=>ite_eq_right (fun t=>e ⟨h,t⟩))
    rw [eq,rat_sum_const,Rat.mul_zero]
    split
    · exact c0
    · exact Rat.le_refl

variable {δ M : Rat} {V : LoadProfile v} (J : RosterJointBook X.hub n E δ M V)
    {I₀ : Input v} (C₀ : PathJointBook J I₀)
    (δ0 : 0<δ/2) (δ1 : δ/2≤1) (M1 : 1≤M+δ/2)
    (regular : J.RegularSources)
    (law : ∀ a,S.law a=C₀.cutLaw I₀.positive δ0 δ1 M1 (R.pinType X a))

include law regular in
theorem path_pin_first (h : X.HostHub) (a : Fin D.jobs.length) (z : Fin v)
    (held : R.Held X a h) :
    J.pin.O h.val.site z≤(S.law a).first z+(if h.val.guest∈J.badGuests then M else 0) := by
  classical
  by_cases m : h.val.guest∈J.badGuests
  · rw [ite_eq_left m]
    have u := (J.pin.absolute h.val.site z).2
    have v := (S.law a).first_pos z
    grind
  · rw [ite_eq_right m,Rat.add_zero,law,R.has_type X held,
      C₀.first_preserved I₀.positive δ0 δ1 M1 _ (J.healthy regular h.property h.val.guest rfl m),J.coherent]
    exact Rat.le_refl

include law in
theorem path_new_working_base (old : ∀ i,(D i).old=(U i).old)
    (disj : ∀ i x,x∈(D i).newOrder→x∉(D i).old)
    (a : Fin D.jobs.length) (new : R.NewPrimary a) :
    (S.law a).first=(J.law none).first := by
  have no := R.new_primary_not_held_original X old disj new
  have typ := R.none_type X (fun h m=>no ⟨h,m⟩)
  rw [law,typ,C₀.first_preserved I₀.positive δ0 δ1 M1 _ J.normal_all]

end BHPT.AtomPrep.AtomDecomposition.Scaffold
