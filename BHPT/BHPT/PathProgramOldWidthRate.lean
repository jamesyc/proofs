module
public import BHPT.PathProgramArrivalBudget
public import BHPT.PhysicalLoadGeometry

@[expose] public section

namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PinMerge Coins Nibble
open FamilyAnchorState NativeAnchorRun

theorem path_old_width_inverse {L w : Nat} {τ factor : Rat}
    (τ0 : 0<τ) (fac0 : 0≤factor) (wide : thinFactor (τ/4) factor τ≤L) (wider : L≤w) :
    (w:Rat)⁻¹≤τ := by
  have q := thin_factor_spec (show 0<τ/4 by
    exact Rat.mul_pos τ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<4))) fac0 τ0 wide
  have p := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le q.1 wider)
  have a := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr wider) (Rat.le_of_lt τ0)
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt p)]
  have q1 := q.2.1
  simp only [Rat.div_def] at q1
  have h : 4*(τ*(4:Rat)⁻¹*(L:Rat))=τ*(L:Rat) := by
    calc
      _ = (4*(4:Rat)⁻¹)*(τ*(L:Rat)) := by grind only
      _ = _ := by rw [Rat.mul_inv_cancel 4 (by decide),Rat.one_mul]
  have c := Rat.mul_le_mul_of_nonneg_left q1 (by decide : (0:Rat)≤4)
  rw [h] at c
  exact Rat.le_trans (by decide +kernel) (Rat.le_trans c a)

end BHPT.AtomPrep.Parity
