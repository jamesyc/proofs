module
public import BHPT.PathChestOpeningRows

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {c d k b : Nat}

namespace Orders

variable (U : Orders c d k)


/-- A common size covering every logical slot reserve: 10 interiors
per length-eleven path, 6 per length-seven path, at most two missing
parity leaves per supplied row. -/
def broad (b : Nat) := 2*U.slack b
def protectedEdges (b : Nat) := U.pathEdges b + U.parityEdges b

variable (large : U.threshold ≤ b)
include large

theorem slots :
    0 < U.slack b ∧
    U.slack b + 10*U.rows b < U.broad b ∧
    U.slack b + 10*U.long b < U.broad b ∧
    U.slack b + 6*U.rows b < U.broad b ∧
    U.slack b + 2 < U.broad b ∧ U.broad b < b := by
  have p := U.rounds b
  have q := U.row_sizes large
  have w := Nat.le_trans (Nat.mul_le_mul_right (U.slack b) U.constants.2.1)
    (Nat.mul_div_le (hostOrder b) U.u)
  unfold hostOrder at w
  unfold broad
  omega

theorem edge_prices :
    3*(U.rows b*U.rows b) ≤ U.pathEdges b ∧
    U.pathEdges b ≤ 11*(U.rows b*U.rows b) := by
  have m := U.rounds b
  have t := U.row_sizes large
  have j := Nat.mul_le_mul_right (U.rows b) t.2.2.2.1
  have z := Nat.mul_le_mul_left (U.long b) (show U.long b ≤ U.rows b by omega)
  have u := congrArg (· * U.rows b) t.2.2.2.2.1
  rw [Nat.add_mul,Nat.add_mul] at u
  rw [Nat.mul_assoc] at j
  unfold pathEdges
  omega

theorem edge_cap :
    U.protectedEdges b ≤ U.slack b * b := by
  have q := U.row_sizes large
  have t := U.slots large
  have p := U.rounds b
  unfold broad at t
  have r := Nat.mul_le_mul_left (U.rows b) (show U.rows b ≤ b by omega)
  have lower : U.parityEdges b ≤ 4*b := by unfold parityEdges hostOrder; omega
  unfold protectedEdges
  calc
    _ ≤ (11*U.rows b+4)*b := by
      have := (U.edge_prices large).2
      rw [Nat.add_mul,Nat.mul_assoc 11]
      omega
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end Orders

end BHPT.PathCase.StageG
