module
public import BHPT.PhysicalPairedScale

@[expose] public section

/-! One pocket depth pays the true product DQ. The same draw
in particular gives the older one-factor rounding inequalities. -/
namespace BHPT.AtomPrep.Decomp.Stage
open PinMerge Coins Nibble PinSample TerminalMoments

def pairedMultiplier (w K : Nat) := 2*terminalMergeMultiplier w K+1

def pairedMergeCutoff (w K : Nat) (π : Rat) :=
  let q := pairedMultiplier w K
  2^(2^(2*q+natCeil ((48+2*(q:Rat))/π)))

private theorem log_log_at {v n : Nat} (cut : 2^2^n≤v) : n≤mergeLogDepth v := by
  have p : 0<v := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) cut
  have m := (Nat.le_log2 (Nat.ne_of_gt p)).mpr cut
  have b := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) m
  exact Nat.le_succ_of_le ((Nat.le_log2 (Nat.ne_of_gt b)).mpr m)

private theorem pay_both {Q b q : Nat} {π : Rat} (p : 0<π)
    (z : (48:Rat)≤π*(b:Rat)) (poly : Q+1≤2^(q*b)) :
    ((48*(Q+1)*Q:Nat):Rat)≤π*((2^((2*q+1)*b):Nat):Rat) := by
  have zz := Rat.le_trans z (Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr (Nat.le_of_lt Nat.lt_two_pow_self)) (Rat.le_of_lt p))
  have h : (Q+1)*Q≤2^(q*b)*2^(q*b) :=
    Nat.mul_le_mul poly (Nat.le_trans (Nat.le_succ _) poly)
  have c := Rat.mul_le_mul_of_nonneg_right zz (Rat.natCast_nonneg (a:=(Q+1)*Q))
  have d := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr h)
    (Rat.mul_nonneg (Rat.le_of_lt p) (Rat.natCast_nonneg (a:=2^b)))
  rw [show (2*q+1)*b=b+(q*b+q*b) by grind only,Nat.pow_add,Nat.pow_add]
  rw [Nat.mul_assoc,Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_mul (a:=2^b),←Rat.mul_assoc]
  exact Rat.le_trans c d

theorem paired_pocket (w K v : Nat) {π : Rat} (p : 0<π)
    (big : pairedMergeCutoff w K π≤v) :
    ∃ Z : PocketMerge,
       let q := pairedMultiplier w K
       let Q := 2*hubQuota w K v
       let bound := q*(mergeLogDepth v)^5
       Z.steps≤bound ∧ Z.reach+1≤bound ∧ Q+1≤2^bound ∧ Z.loss≤π ∧
       ((48*(Q+1)*Q:Nat):Rat)≤π*((2^Z.steps:Nat):Rat) ∧
       (Q:Rat)≤π/4*((2^Z.steps:Nat):Rat) ∧
       (Q:Rat)/((2^Z.steps:Nat):Rat)≤π := by
  let q := pairedMultiplier w K
  let b := mergeLogDepth v
  have q0 : 3≤q := by unfold q pairedMultiplier terminalMergeMultiplier;omega
  have dep : 2*q+natCeil ((48+2*(q:Rat))/π)≤b := log_log_at big
  have b0 : 0<b := by omega
  obtain ⟨Z,steps,reach,loss⟩ := choose_pocket_merge q b (by omega) (by omega)
  have zn : 0≤(48+2*(q:Rat))/π :=
    Rat.mul_nonneg (Rat.add_nonneg (by decide) (Rat.mul_nonneg (by decide) Rat.natCast_nonneg))
      (Rat.le_of_lt (Rat.inv_pos.mpr p))
  have hb := Rat.le_trans (natCeil_between _ zn).1
    (Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_add_left ..) dep))
  have credit := Rat.mul_le_mul_of_nonneg_right hb (Rat.le_of_lt p)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.mul_comm (b:Rat) π] at credit
  have qn : 0≤(q:Rat) := Rat.natCast_nonneg
  have large : b≤b^5 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right b0 (by decide : 1≤5)
  have t := Nat.mul_le_mul_left q large
  have e := Nat.mul_le_mul_right (b^5) q0
  have v₁ := Nat.pow_le_pow_right b0 (by decide : 4≤5)
  have poly := measured_degree w K v
  have meter := Nat.mul_le_mul (show terminalMergeMultiplier w K≤q by unfold q pairedMultiplier;omega) large
  have a := pay_both p (by grind only : (48:Rat)≤π*(b:Rat)) poly
  have rate : ((48*(2*hubQuota w K v+1)*(2*hubQuota w K v):Nat):Rat)≤π*((2^Z.steps:Nat):Rat) := by
    rw [steps];exact a
  have s : 4*(2*hubQuota w K v)≤48*(2*hubQuota w K v+1)*(2*hubQuota w K v) :=
    Nat.mul_le_mul_right _ (by omega)
  have u := Rat.le_trans (Rat.natCast_le_natCast.mpr s) rate
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at u
  have y : (0:Rat)≤((2*hubQuota w K v:Nat):Rat) := Rat.natCast_nonneg
  refine ⟨Z,Nat.le_trans (Nat.le_of_eq steps) t,?_,
    Nat.le_trans poly (Nat.pow_le_pow_right (by decide) meter),?_,rate,?_,?_⟩
  · change Z.reach+1≤q*b^5
    omega
  · rw [loss]
    have bp := Rat.natCast_pos.mpr b0
    apply Rat.le_of_mul_le_mul_right _ bp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt bp)]
    grind only
  · simp only [Rat.div_def]
    grind only
  · have d : 0<((2^Z.steps:Nat):Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
    apply Rat.le_of_mul_le_mul_right _ d
    rw [Rat.div_mul_cancel (Rat.ne_of_gt d)]
    grind only

end BHPT.AtomPrep.Decomp.Stage
