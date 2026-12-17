module
public import BHPT.AtomPocketMerge
public import BHPT.AtomDecompFamily
public import BHPT.BinaryExplicitParameters

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open TerminalMoments

/-- The rounding schedule uses the logarithmic lower-pile factor
from the actual decomposition, not a bound in terms of host order. -/
def terminalMergeMultiplier (w K : Nat) : Nat := Decomp.hubLevels w K + 13

def terminalMergeCutoff (w K : Nat) (ζ : Rat) : Nat :=
  2^(2^(max (2*terminalMergeMultiplier w K)
    (natCeil (16*(terminalMergeMultiplier w K:Rat)/ζ))))

private theorem merge_depth_at_explicit_cutoff (b v : Nat) (h : 2^(2^b) ≤ v) :
    b ≤ mergeLogDepth v := by
  have p : 0 < (2:Nat)^(2^b) := Nat.pow_pos (by decide)
  have a := (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le p h))).mpr h
  have q : 0 < (2:Nat)^b := Nat.pow_pos (by decide)
  have d := (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le q a))).mpr a
  unfold mergeLogDepth
  omega

private theorem merge_log_cap (v : Nat) : max 2 v.log2 ≤ 2^mergeLogDepth v := by
  apply Nat.max_le.mpr
  constructor
  · have b1 : 1 ≤ mergeLogDepth v := by unfold mergeLogDepth; omega
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) b1
  · by_cases h : v.log2 = 0
    · rw [h]; exact Nat.zero_le _
    · apply Nat.le_of_lt
      apply Nat.lt_of_not_ge
      intro u
      have q := (Nat.le_log2 h).mpr u
      unfold mergeLogDepth at q
      omega

/-- For the verified crop decomposition one can fix the noise before
sampling and use the same actual dyadic merge for retention and for
rounding. The loss and the number of steps are now jointly calibrated. -/
theorem terminal_merge_schedule (w K : Nat) (ζ : Rat) (ζ0 : 0 < ζ) :
    ∀ v ≥ terminalMergeCutoff w K ζ, ∃ Z : PocketMerge,
      let b := mergeLogDepth v
      let a := terminalMergeMultiplier w K
      let P := 2*Decomp.hubQuota w K v
      let z := a*b^5
      0 < ζ/8 ∧ Z.loss ≤ ζ/8 ∧ Z.steps ≤ z ∧ Z.reach+1 ≤ z ∧ P+1 ≤ 2^z ∧
      (P:Rat) ≤ ζ/4*((2^Z.steps:Nat):Rat) := by
  let a := terminalMergeMultiplier w K
  have a13 : 13 ≤ a := by unfold a terminalMergeMultiplier; omega
  let A := (a:Rat)
  have A1 : 1 ≤ A := Rat.natCast_le_natCast.mpr (show 1 ≤ a by omega)
  have A0 : 0 ≤ A := by grind
  let cut := natCeil (16*A/ζ)
  intro v large
  let b := mergeLogDepth v
  have b1 : 1 ≤ b := by unfold b mergeLogDepth; omega
  have b0 : 0 < b := by omega
  have big : max (2*a) cut ≤ b := merge_depth_at_explicit_cutoff _ _ large
  have dep := Nat.le_trans (Nat.le_max_left (2*a) cut) big
  have cb := Nat.le_trans (Nat.le_max_right (2*a) cut) big
  obtain ⟨Z,steps,reach,loss⟩ := choose_pocket_merge a b (by omega) dep
  have zb0 : 0 ≤ 16*A/ζ := Rat.mul_nonneg (Rat.mul_nonneg (by decide) A0)
    (Rat.le_of_lt (Rat.inv_pos.mpr ζ0))
  have zb := Rat.le_trans (natCeil_between _ zb0).1 (Rat.natCast_le_natCast.mpr cb)
  have zB := Rat.mul_le_mul_of_nonneg_right zb (Rat.le_of_lt ζ0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt ζ0)] at zB
  have bR0 : 0 < (b:Rat) := Rat.natCast_pos.mpr b0
  have lossFit : Z.loss ≤ ζ/8 := by
    rw [loss]
    apply Rat.le_of_mul_le_mul_right _ bR0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt bR0)]
    have q := Rat.div_mul_cancel (a := ζ) (show (8:Rat) ≠ 0 by decide)
    simp only [Rat.div_def]
    grind
  have one : b ≤ b^5 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right b0 (by decide : 1 ≤ 5)
  have four : b^4 ≤ b^5 := Nat.pow_le_pow_right b0 (by decide)
  have oneB : 1 ≤ b^5 := Nat.one_le_pow _ _ b1
  have r : 2*b^4+1 ≤ a*b^5 := by
    have m := Nat.mul_le_mul_right (b^5) (show 3 ≤ a by omega)
    omega
  let P := 2*Decomp.hubQuota w K v
  let q := Decomp.hubLevels w K + 12
  have aq : a=q+1 := by unfold a q terminalMergeMultiplier; omega
  have hP : P ≤ 2^(q*b) := by
    have L := Nat.pow_le_pow_left (merge_log_cap v) 10
    change (max 2 v.log2)^10 ≤ (2^b)^10 at L
    rw [←Nat.pow_mul,Nat.mul_comm b 10] at L
    have e : 2*Decomp.hubQuota w K v =
        2^(Decomp.hubLevels w K+2)*(max 2 v.log2)^10 := by
      unfold Decomp.hubQuota Decomp.hubDivisor Decomp.logPower
      rw [Nat.pow_add,show (2:Nat)^2=2*2 by decide]
      ac_rfl
    change 2*Decomp.hubQuota w K v ≤ _
    rw [e]
    apply Nat.le_trans (Nat.mul_le_mul_left _ L)
    rw [←Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide : 0 < (2:Nat))
    have m := Nat.mul_le_mul_left (Decomp.hubLevels w K+2) b1
    simp only [Nat.mul_one] at m
    unfold q
    rw [show Decomp.hubLevels w K+12 = (Decomp.hubLevels w K+2)+10 by omega,Nat.add_mul]
    omega
  have Q : 2^(a*b) = 2^(q*b)*2^b := by rw [aq,Nat.add_mul,Nat.one_mul,Nat.pow_add]
  have pLt : P < 2^(a*b) := by
    have u := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) b1
    have t : 1 < (2:Nat)^b := by omega
    have l := Nat.mul_lt_mul_of_pos_left t (Nat.pow_pos (by decide : 0 < (2:Nat)) (n:=q*b))
    rw [Nat.mul_one,←Q] at l
    exact Nat.lt_of_le_of_lt hP l
  have z2 : 4 ≤ ζ/4*((2^b:Nat):Rat) := by
    have C : (b:Rat) ≤ ((2^b:Nat):Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.le_of_lt Nat.lt_two_pow_self)
    have t := Rat.mul_le_mul_of_nonneg_left C (Rat.le_of_lt ζ0)
    have C' := Rat.mul_le_mul_of_nonneg_left A1 (by decide : (0:Rat) ≤ 16)
    have cancel := Rat.div_mul_cancel (a := ζ) (show (4:Rat) ≠ 0 by decide)
    simp only [Rat.div_def]
    grind
  have round : (P:Rat) ≤ ζ/4*((2^Z.steps:Nat):Rat) := by
    rw [steps,Q,Rat.natCast_mul (2^(q*b)) (2^b)]
    have z1 : 1 ≤ ζ/4*((2^b:Nat):Rat) := Rat.le_trans (by decide) z2
    have u := Rat.mul_le_mul_of_nonneg_left z1 (Rat.natCast_nonneg (a := 2^(q*b)))
    rw [Rat.mul_one] at u
    have pR : (P:Rat) ≤ ((2^(q*b):Nat):Rat) := Rat.natCast_le_natCast.mpr hP
    rw [←Rat.mul_assoc,Rat.mul_comm (ζ/4) ((2^(q*b):Nat):Rat),Rat.mul_assoc]
    exact Rat.le_trans pR u
  have nFit := Nat.mul_le_mul_left a one
  have pFit := Nat.le_trans (Nat.succ_le_of_lt pLt) (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) nFit)
  refine ⟨Z, Rat.mul_pos ζ0 (Rat.inv_pos.mpr (by decide : (0:Rat) < 8)), lossFit, ?_, ?_, pFit, round⟩
  · rw [steps]; exact nFit
  · rw [reach]; exact r

end BHPT.AtomPrep.PinMerge
