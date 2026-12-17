module
public import BHPT.PathChestOpeningAlignment

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {c d k b : Nat}

namespace Orders

variable (U : Orders c d k)


variable (large : U.threshold ≤ b)
include large

theorem positive_path :
    0 < U.pathEdges b ∧
    hostBudget b ≤ 4*(U.v*U.v)*U.pathEdges b := by
  have r := U.row_sizes large
  have a := U.edge_prices large
  have p : 0 < U.rows b := by omega
  have q := Nat.mul_pos p p
  have z := (U.stocks large).duties
  rw [r.2.2.2.2.2] at z
  refine ⟨by omega,?_⟩
  calc
    _ ≤ hostOrder b*hostOrder b := Nat.mul_le_mul_right _ (by unfold hostOrder;omega)
    _ ≤ 2*U.v*U.rows b*(2*U.v*U.rows b) := Nat.mul_le_mul z z
    _ = 4*(U.v*U.v)*(U.rows b*U.rows b) := by
      rw [show (4:Nat)=2*2 by decide];ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem plentiful : 1944*c*U.slack b < b := by
  have p := U.constants
  have q := (U.slots large).1
  have w := Nat.mul_lt_mul_of_pos_right (by omega : 3*(1944*c) < U.u) q
  rw [Nat.mul_assoc] at w
  have z := Nat.lt_of_lt_of_le w (Nat.mul_div_le (hostOrder b) U.u)
  have t := (U.slots large).2.2.2.2.2
  unfold hostOrder at z
  omega

end Orders

end BHPT.PathCase.StageG
