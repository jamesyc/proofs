module
public import BHPT.PhysicalMeasuredRetention
public import BHPT.EdgePinsNative
public import BHPT.TerminalMergeCalibration

@[expose] public section

/-! A host-independent threshold for both repaired scale obligations.
The hub inverse quota itself is allowed to grow as log^10 v. -/
namespace BHPT.AtomPrep.Decomp.Stage
open PinMerge Coins Nibble PinSample TerminalMoments

theorem measured_degree (w K v : Nat) :
    2*hubQuota w K v+1≤2^(terminalMergeMultiplier w K*mergeLogDepth v) := by
  let u := mergeLogDepth v
  have m : 1≤u := by unfold u mergeLogDepth;omega
  have pow : max 2 v.log2≤2^u := by
    apply Nat.max_le.mpr
    refine ⟨?_,?_⟩
    · simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<2 by decide) m
    · by_cases h : v.log2=0
      · rw [h]; exact Nat.zero_le _
      exact Nat.le_of_lt ((Nat.log2_lt h).mp (Nat.lt_succ_self _))
  let j := hubLevels w K
  have powers := Nat.pow_le_pow_left pow 10
  rw [←Nat.pow_mul,Nat.mul_comm u 10] at powers
  have h : 2*hubQuota w K v=2^(j+2)*(max 2 v.log2)^10 := by
    unfold j hubQuota hubDivisor logPower
    rw [Nat.pow_add,show (2:Nat)^2=2*2 by decide]
    ac_rfl
  have z := Nat.mul_le_mul_left (2^(j+2)) powers
  rw [←h,←Nat.pow_add] at z
  have e : j+2+10*u+1≤terminalMergeMultiplier w K*u := by
    change _≤(j+13)*u
    rw [Nat.add_mul]
    have q := Nat.le_mul_of_pos_right j m
    omega
  have t := Nat.pow_le_pow_right (show 0<2 by decide) e
  rw [Nat.pow_succ] at t
  have p : 0<2^(j+2+10*u) := Nat.pow_pos (by decide)
  exact Nat.le_trans (by omega) t

def pairedScaleCutoff (K c₀ H j exp : Nat) (M ζ u τ a : Rat) :=
   max (measuredIncomingCutoff H j exp M ζ u)
       (FrozenHubCopies.sparseCut 4 (5*K) (K*c₀) τ a)

theorem paired_scale_fits {K c₀ H j exp w : Nat} {M ζ u τ a : Rat}
    (largeH : terminalMergeMultiplier w K≤H) (j0 : 1≤j) (u0 : 0<u) :
    ∀ v≥pairedScaleCutoff K c₀ H j exp M ζ u τ a,
      IncomingPrices v H j (2*hubQuota w K v) exp M ζ u ∧
      FrozenHubCopies.sparseCut 4 (5*K) (K*c₀) τ a≤v := by
  intro v big
  have m : 0<mergeLogDepth v := by unfold mergeLogDepth;omega
  have fit := Nat.pow_le_pow_right m j0
  rw [Nat.pow_one] at fit
  have poly := Nat.le_trans (measured_degree w K v)
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul largeH fit))
  have h0 : 0<H := by unfold terminalMergeMultiplier at largeH;omega
  exact ⟨measured_incoming u0 poly (Nat.le_trans fit (Nat.le_mul_of_pos_left _ h0))
    (Nat.le_trans (Nat.le_max_left ..) big),Nat.le_trans (Nat.le_max_right ..) big⟩

end BHPT.AtomPrep.Decomp.Stage
