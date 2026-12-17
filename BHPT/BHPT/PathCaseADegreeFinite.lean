module
public import BHPT.AtomSkeletonBudget

@[expose] public section

/-! Concrete finite eventual bound for each subpower roster debit.
The bound is intentionally not optimized; it keeps the actual row
or column cost and never pretends that a small exceptional set
is uniformly sparse. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble TerminalMoments

def pathDegreeSparseCutoff (C j : Nat) (amp fee : Rat) : Nat :=
  max 1 (max (commonAmplificationCutoff C j) (sampleScaleCutoff (natCeil (amp/fee))))

theorem path_degree_sparse_fee (C j : Nat) {amp fee : Rat}
    (amp0 : 0≤amp) (fee0 : 0<fee)
    {v m : Nat} (large : pathDegreeSparseCutoff C j amp fee≤v)
    (small : m≤2^(C*(v.log2.log2+1)^j)) :
    (m:Rat)*amp≤fee*(v:Rat) := by
  let a := natCeil (amp/fee)
  let p := commonAmplificationCutoff C j
  let q := sampleScaleCutoff a
  change max 1 (max p q)≤v at large
  have v0 : 0<v := Nat.lt_of_lt_of_le (by decide) (Nat.le_trans (Nat.le_max_left ..) large)
  have hm := Nat.le_trans small (common_amplification_from_cutoff C j v
    (Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) large))
  have ha := sample_scale_from_cutoff a v
    (Nat.le_trans (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) large)
  have cap := (natCeil_between (amp/fee)
    (Rat.mul_nonneg amp0 (Rat.le_of_lt (Rat.inv_pos.mpr fee0)))).1
  have x : amp/fee≤(sampleScale v:Rat) := Rat.le_trans cap (Rat.natCast_le_natCast.mpr ha)
  have y := Rat.mul_le_mul_of_nonneg_right x (Rat.le_of_lt fee0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt fee0)] at y
  have h := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hm) amp0)
    (Rat.mul_le_mul_of_nonneg_left y (Rat.natCast_nonneg (a:=sampleScale v)))
  have k := Nat.le_trans (Nat.pow_le_pow_right (sample_scale_pos v) (show 2≤4 by decide))
    (sample_scale_fourth v v0)
  have k' : (sampleScale v:Rat)*(sampleScale v:Rat)≤(v:Rat) := by
    simpa only [Rat.natCast_pow,Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using Rat.natCast_le_natCast.mpr k
  exact Rat.le_trans h (show (sampleScale v:Rat)*((sampleScale v:Rat)*fee)≤fee*(v:Rat) from by
    rw [←Rat.mul_assoc,Rat.mul_comm fee]
    exact Rat.mul_le_mul_of_nonneg_right k' (Rat.le_of_lt fee0))

end BHPT.AtomPrep.PinMerge
