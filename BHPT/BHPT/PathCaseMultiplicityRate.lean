module
public import BHPT.PathCaseMultiplicityCompletion
public import BHPT.AtomBulkFinishScale

@[expose] public section

/-! A named finite extra scale for the actual order-two joint rate.
The constants are fixed before the host order is chosen. -/
namespace BHPT.PathCase
open Coins Nibble Binary

def stageBTailConstant (J : Nat) (A : Rat) : Rat := 2*(((J+1:Nat):Rat)*A)^2

def stageBTailCut (J : Nat) (A : Rat) : Nat :=
  2*J+matchingNat (16*(stageBTailConstant J A)^12)

theorem stageBTailCut_pay (J : Nat) (A : Rat) (A0 : 0≤A) (N : Nat) (cut : stageBTailCut J A≤N) :
    2*J≤N ∧ 0≤stageBTailConstant J A ∧
    16*(stageBTailConstant J A)^12≤(N:Rat) := by
  unfold stageBTailCut at cut
  have sq0 : 0≤(((J+1:Nat):Rat)*A)^2 := Rat.pow_nonneg (Rat.mul_nonneg Rat.natCast_nonneg A0)
  exact ⟨by omega,Rat.mul_nonneg (by decide) sq0,
    Rat.le_trans (matchingNat_spec _).2 (Rat.natCast_le_natCast.mpr (by omega))⟩

theorem stageBTail_price (J : Nat) (A : Rat) (N : Nat) :
    2*(((J+1:Nat):Rat)*(A/(N:Rat)))^2=stageBTailConstant J A/(N:Rat)^2 := by
  unfold stageBTailConstant
  simp only [Rat.div_def,Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.inv_mul_rev]
  grind

end BHPT.PathCase
