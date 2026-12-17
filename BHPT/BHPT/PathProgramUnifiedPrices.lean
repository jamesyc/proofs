module
public import BHPT.PathProgramUnifiedPost
public import BHPT.PathProgramTrueMarket

@[expose] public section
namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition Scaffold FamilyAnchorState NativeAnchorRun PathOpening

variable {c d h : Nat} (U : Orders c d h) {goal : Rat}

/-- A terminal error budget pays simultaneously for market and marked ends.
    The parity guard is fixed before choosing the early preparation slack. -/
structure PathUnifiedPrices (U : Orders c d h) (goal z a : Rat) : Prop where
  zpos : 0<z
  apos : 0<a
  endpoints : 128*z≤goal
  market : 64*z≤goal
  parity : 64*z≤parityFloor U*parityFloor U*parityFloor U*parityFloor U
  stock : 4*a≤pathLower U
  small : a≤pathLower U
  travel : 64*(U.u:Rat)*a≤z
  order : a≤z

def pathPaidTolerance (goal : Rat) :=
  min (goal/128) (parityFloor U*parityFloor U*parityFloor U*parityFloor U/64)

def pathEarlySlack (goal : Rat) :=
  min (pathLower U/4) (quote (pathPaidTolerance U goal) (64*(U.u:Rat)))

theorem path_unified_prices (pos : 0<goal) :
    PathUnifiedPrices U goal (pathPaidTolerance U goal) (pathEarlySlack U goal) := by
  have p := parity_floor U
  have p4 := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos p p) p) p
  obtain ⟨z0,e,f⟩ := narrow2 (show 0<goal/128 from Rat.mul_pos pos (Rat.inv_pos.mpr (by decide)))
    (show 0<_/64 from Rat.mul_pos p4 (Rat.inv_pos.mpr (by decide)))
  have q := quote_spec z0 (Rat.mul_nonneg (by decide : (0:Rat)≤64) (Rat.natCast_nonneg (a:=U.u)))
  obtain ⟨a0,l,r⟩ := narrow2 (show 0<pathLower U/4 from
    Rat.mul_pos (path_lower_positive U) (Rat.inv_pos.mpr (by decide))) q.1
  have t := q.2.2 _ r
  rw [Rat.mul_comm] at t
  refine ⟨z0,a0,?_,?_,?_,?_,?_,t,Rat.le_trans r q.2.1⟩
  all_goals simp only [pathEarlySlack,pathPaidTolerance] <;> grind only
def pathWidePrecision (τ : Rat) : Nat := max 5 (natCeil (2617/τ))

theorem path_wide_precision {τ : Rat} (τ0 : 0<τ) :
    5≤pathWidePrecision τ ∧ 2617 ≤ τ*(2:Rat)^pathWidePrecision τ := by
  have h := (natCeil_between _ (Rat.le_of_lt
    (Rat.mul_pos (by decide : (0:Rat)<2617) (Rat.inv_pos.mpr τ0)))).1
  change 2617/τ≤_ at h
  have n := Nat.le_trans (Nat.le_max_right 5 (natCeil (2617/τ))) (Nat.le_of_lt Nat.lt_two_pow_self)
  have q := Rat.natCast_le_natCast.mpr n
  rw [Rat.natCast_pow,Rat.natCast_ofNat] at q
  have p := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h q) (Rat.le_of_lt τ0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt τ0),Rat.mul_comm _ τ] at p
  exact ⟨Nat.le_max_left ..,p⟩
end BHPT.AtomPrep.Parity
