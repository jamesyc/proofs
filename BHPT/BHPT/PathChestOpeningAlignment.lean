module
public import BHPT.PathChestOpeningReserve

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {c d k b : Nat}

namespace Orders

variable (U : Orders c d k)


variable (large : U.threshold ≤ b)
include large

theorem apply_allowance {a : Nat} (allow : 10000*a ≤ U.u) :
    16*a*U.broad b < hostOrder b ∧
    16*a*U.protectedEdges b < hostBudget b := by
  have p : 0 < b := by have := (U.slots large).2.2.2.2.2; omega
  have up := U.positive.1
  have h : 32*a*U.slack b < hostOrder b :=
    Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (by omega : 32*a < U.u) (U.slots large).1)
      (Nat.mul_div_le ..)
  constructor
  · rw [broad,show 16*a*(2*U.slack b)=32*a*U.slack b by
      rw [show (32:Nat)=16*2 by decide]; ac_rfl]
    exact h
  · calc
      _ ≤ 32*a*(U.slack b*b) :=
        Nat.mul_le_mul (by omega) (U.edge_cap large)
      _ = 32*a*U.slack b*b := by ac_rfl
      _ < hostOrder b*b := Nat.mul_lt_mul_of_pos_right h p
      _ = hostBudget b := Nat.mul_comm _ _

/-- Strict common resource reserve: eight copies cost less than
half of each positive ambient allowance. -/
theorem protection :
    16*d*U.broad b < hostOrder b ∧
    16*k*U.broad b < hostOrder b ∧
    16*d*U.protectedEdges b < hostBudget b ∧
    16*k*U.protectedEdges b < hostBudget b := by
  have t := U.apply_allowance large U.constants.2.2.1
  have q := U.apply_allowance large U.constants.2.2.2
  exact ⟨t.1,q.1,t.2,q.2⟩

end Orders

end BHPT.PathCase.StageG
