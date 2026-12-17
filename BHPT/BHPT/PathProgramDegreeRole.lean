module
public import BHPT.PathProgramDegreeScreenFee

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble AtomDecomposition
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K} {R : D.Expansion}

theorem path_role_nonneg (B : BulkBoard R v c) : 0≤B.pathRoleError := by
  have raw := B.window.raw
  have eps := Rat.le_of_lt B.window.static
  have μ := Rat.le_of_lt (Rat.inv_pos.mpr B.window.min)
  have ρ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n:=36) B.bank.positive))
  have α : 0≤B.amp := Rat.le_trans (by decide) B.window.constant
  unfold pathRoleError roleError
  exact Rat.mul_nonneg (Rat.add_nonneg (Rat.add_nonneg raw (Rat.mul_nonneg ρ eps))
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.pow_nonneg α) ρ) (Rat.add_nonneg raw eps))) μ

end BHPT.AtomPrep.PinMerge.BulkBoard
