module
public import BHPT.AtomRosterJointActual

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

theorem source_reciprocal {a b : Rat} (a0 : 0<a) (ab : a≤b) : b⁻¹≤a⁻¹ := by
  have b0 : 0<b := by grind
  apply Rat.le_of_mul_le_mul_right _ b0
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt b0)]
  have d := Rat.mul_le_mul_of_nonneg_left ab (Rat.le_of_lt (Rat.inv_pos.mpr a0))
  rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt a0)] at d

end BHPT.AtomPrep.PinMerge
