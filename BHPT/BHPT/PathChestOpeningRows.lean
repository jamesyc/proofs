module
public import BHPT.PathChestOpeningLaunch

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {c d k b : Nat}

namespace Orders

variable (U : Orders c d k)


theorem floorStep {x y r : Nat} (p : 0<x) (h : r*x ≤ y) (b : Nat) :
    r*(hostOrder b / y) ≤ hostOrder b / x := by
  apply (Nat.le_div_iff_mul_le p).mpr
  exact Nat.le_trans (Nat.le_of_eq (show r*(hostOrder b/y)*x = r*x*(hostOrder b/y)
      by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.mul_div_le ..))

theorem rounds (b : Nat) :
    400*U.rows b ≤ U.slack b ∧ 20000*U.middle b ≤ U.rows b ∧
      20*U.long b ≤ U.middle b :=
  ⟨floorStep U.positive.1 U.monotone.1 b,
    floorStep U.positive.2.1 U.monotone.2.1 b,
    floorStep U.positive.2.2.1 U.monotone.2.2 b⟩

variable (large : U.threshold ≤ b)
include large

theorem row_sizes :
    1 ≤ U.long b ∧ 10 ≤ U.middle b ∧ 3 ≤ U.rows b ∧
    U.rows b ≤ 2 * U.short b ∧
    U.middle b + U.long b + U.short b = U.rows b ∧
    U.pending b + 1 = U.rows b := by
  have p := (U.margins large).gpos
  have q := U.rounds b
  unfold short pending
  omega

theorem independent_pairs :
    2*(U.slack b + 10*U.rows b) + 2 ≤ hostOrder b ∧
      U.parityEdges b ≤ 2*(hostOrder b - 1 - 2*U.rows b) := by
  have p := U.rounds b
  have q := (U.row_sizes large).2.2.1
  have w := Nat.le_trans (Nat.mul_le_mul_right (U.slack b) U.constants.2.1)
    (Nat.mul_div_le (hostOrder b) U.u)
  unfold parityEdges
  omega

end Orders

end BHPT.PathCase.StageG
