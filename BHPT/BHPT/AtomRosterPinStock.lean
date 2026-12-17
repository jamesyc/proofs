module
public import BHPT.AtomRosterPinGuards

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open PinColor Coins Nibble
variable {v g : Nat}

theorem guarded_physical_budget (H : List (HubPlacement v g)) (old : List (Edge v))
    (skeleton : Fin g→List (Fin v)) (Z : List (Fin v)) (r : Nat)
    (O : Fin v→Fin v→Rat) (room : Rat)
    (ordinary : ∀ x y,x≠y→¬(x∈Z ∧ y∈Z)→0≤O x y ∧ 0≤O y x ∧ physicalIdeal H O x y≤room) :
    PhysicalPinBudget H (actualPinMask H old skeleton Z r) O room := by
  intro x y ne
  by_cases q : x∈Z ∧ y∈Z
  · apply Or.inl
    exact ⟨fun h m hX => actual_pin_mask_exception H old skeleton Z r m (hX.symm ▸ q.1) q.2,
      fun h m hY => actual_pin_mask_exception H old skeleton Z r m (hY.symm ▸ q.2) q.1⟩
  · exact .inr (ordinary x y ne q)

theorem guard_credit_as_mask (H : List (HubPlacement v g)) (old : List (Edge v))
    (skeleton : Fin g→List (Fin v)) (Z : List (Fin v)) (r : Nat)
    (A : HubPlacement v g→Fin v→Rat) (h : HubPlacement v g) (y : Fin v) :
    targetCredit (actualPinMask H old skeleton Z r) A h y =
      anchorNum (A h) (actualPinMask H old skeleton Z r h) y := by
  by_cases pass : actualPinMask H old skeleton Z r h y=true
  · obtain ⟨ne,_⟩ := actual_pin_mask_properties H old skeleton Z r h y pass
    simp [targetCredit,anchorNum,pass,ne]
  · simp [targetCredit,anchorNum,pass]

theorem roster_base_total (v0 : 0<v) (O : Fin v→Fin v→Rat) (h : HubPlacement v g)
    (normalized : anchorSum (O h.site)=(v:Rat)) :
    anchorSum (rosterBase O h)=(h.pins:Rat) := by
  have e : rosterBase O h=(fun y => ((v:Rat)⁻¹*(h.pins:Rat))*O h.site y) := by
    funext y
    simp only [rosterBase]
    grind
  rw [e,anchorSum,rat_sum_map_scale]
  change ((v:Rat)⁻¹*(h.pins:Rat))*anchorSum (O h.site)=(h.pins:Rat)
  rw [normalized,Rat.mul_comm ((v:Rat)⁻¹) (h.pins:Rat),Rat.mul_assoc,
    Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0)),Rat.mul_one]

private theorem bound_inv_positive (v0 : 0<v) : 0≤(v:Rat)⁻¹ :=
  Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))

/-- Rejected pin mass is estimated on the exact list of excluded slots.
The continuous law may be signed on forbidden labels, so this is a
two-sided error, not a monotonicity claim about that raw law. -/
theorem guarded_hub_stock (v0 : 0<v) (H : List (HubPlacement v g)) (old : List (Edge v))
    (skeleton : Fin g→List (Fin v)) (Z : List (Fin v)) (r : Nat)
    (O : Fin v→Fin v→Rat) (h : HubPlacement v g) (C : Rat) (C0 : 0≤C)
    (normalized : anchorSum (O h.site)=(v:Rat)) (abs : ∀ y,Box (O h.site y) C) :
    let M := actualPinMask H old skeleton Z r
    Box (anchorSum (targetCredit M (rosterBase O) h)-(h.pins:Rat))
      ((guardTargets H old skeleton Z r h).length*(C*(v:Rat)⁻¹*(h.pins:Rat))) := by
  let M := actualPinMask H old skeleton Z r
  let F := rosterBase O h
  let L := (List.finRange v).filter (fun y => !(M h y))
  let B := C*(v:Rat)⁻¹*(h.pins:Rat)
  have bp : 0≤B := Rat.mul_nonneg (Rat.mul_nonneg C0 (bound_inv_positive v0)) Rat.natCast_nonneg
  have bw : ∀ y,Box (F y) B := by
    intro y
    have x := Box.mul (abs y) (show Box (v:Rat)⁻¹ (v:Rat)⁻¹ from ⟨by
      have q := bound_inv_positive v0
      grind,Rat.le_refl⟩)
    exact x.mul (show Box (h.pins:Rat) (h.pins:Rat) from
      ⟨by have q : 0≤(h.pins:Rat) := Rat.natCast_nonneg; grind,Rat.le_refl⟩)
  have sum := sum_box L F (fun _ => B) (fun y _ => bw y)
  rw [rat_sum_const] at sum
  have d := anchor_numerator_split F (M h)
  rw [roster_base_total v0 O h normalized] at d
  have lost : anchorSum (anchorNum F (fun y => !(M h y)))=(L.map F).sum := by
    unfold anchorSum anchorNum
    rw [←sum_filter_as_ite]
  rw [lost] at d
  have c : targetCredit M (rosterBase O) h=anchorNum F (M h) :=
    funext (guard_credit_as_mask H old skeleton Z r (rosterBase O) h)
  change Box (anchorSum (targetCredit M (rosterBase O) h)-(h.pins:Rat))
    ((guardTargets H old skeleton Z r h).length*B)
  rw [c]
  have count := pin_reject_credit H old skeleton Z r h
  change L.length≤_ at count
  have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr count) bp
  exact ⟨by have a := sum.2; grind,by have a := sum.1; grind⟩

end BHPT.AtomPrep.PinMerge
