module
public import BHPT.PathCaseAPairPaidBank
public import BHPT.PathCaseAPairOldSkeleton

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Decomp.Stage PinColor FamilyAnchorState NativeAnchorRun

/-- A cutoff-compatible coefficient for the complete predictable drift:
single-source, turn-group cross charge, and direct predecessor loss. -/
def arrivalDriftRate (K : Nat) (A C : Rat) : Rat :=
  12*(1+C^4)*(K:Rat)*A + 10*(A*C^4)/16 + 48*(A*C*C*(C+2*C^5+1))

theorem path_drift_rate_bound {v d w K : Nat} {A C β τ : Rat}
    (v0 : 0<v) (A0 : 0≤A) (C0 : 0≤C) 
    (row : (d:Rat)/(v:Rat)≤τ) (old : (w:Rat)⁻¹≤τ) (quote : β≤τ) :
    driftBill v d w K A C β≤(v:Rat)^2*(arrivalDriftRate K A C*τ) := by
  let x := (v:Rat)
  have x0 : 0<x := Rat.natCast_pos.mpr v0
  have xd : (d:Rat)≤x*τ := by
    have m := Rat.mul_le_mul_of_nonneg_right row (Rat.le_of_lt x0)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt x0),Rat.mul_comm τ] at m
    exact m
  have a := Rat.mul_le_mul_of_nonneg_right xd (Rat.pow_nonneg (n:=4) C0)
  have b := Rat.mul_le_mul_of_nonneg_right quote (Rat.le_of_lt x0)
  have c : rowLoss v d C β≤x*((1+C^4)*τ) := by
    unfold rowLoss
    have e := rat_add_le b a
    change β*x+(d:Rat)*C^4≤τ*x+x*τ*C^4 at e
    exact Rat.le_trans e (by grind)
  have d : directLoss v d C β≤(C+2*C^5+1)*τ := by
    have s := Rat.mul_le_mul_of_nonneg_right quote C0
    have m := Rat.mul_le_mul_of_nonneg_right row
      (Rat.mul_nonneg (by decide : (0:Rat)≤2) (Rat.pow_nonneg (n:=5) C0))
    have z := rat_add_le (rat_add_le s m) quote
    unfold directLoss
    simp only [Rat.div_def] at z ⊢
    exact Rat.le_trans (by grind) (Rat.le_trans z (by grind))
  have cs := Rat.mul_le_mul_of_nonneg_left c
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤12)
      (Rat.le_of_lt x0)) (Rat.natCast_nonneg (a:=K))) A0)
  have cd := Rat.mul_le_mul_of_nonneg_left d
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (Rat.pow_nonneg (n:=2) (Rat.le_of_lt x0)) (by decide : (0:Rat)≤48)) A0) C0) C0)
  have cb := Rat.mul_le_mul_of_nonneg_left old (Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.pow_nonneg (n:=2) (Rat.le_of_lt x0))
      (by decide : (0:Rat)≤10)) (Rat.mul_nonneg A0 (Rat.pow_nonneg (n:=4) C0)))
      (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<16))))
  have hh := rat_add_le (rat_add_le cs cb) cd
  unfold driftBill singleLoss crossBudget arrivalDriftRate
  simp only [Rat.div_def,Rat.inv_mul_rev] at hh ⊢
  grind

theorem path_skeleton_rate_bound {v w : Nat} {A τ : Rat}
    (v0 : 0<v) (A0 : 0≤A) (h : (v:Rat)⁻¹≤τ) (k : (w:Rat)⁻¹≤τ) :
    skeletonFee v w A≤80*A*τ := by
  let x := (v:Rat)
  have xi := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0 : 0<x))
  have r := Rat.mul_le_mul_of_nonneg_left k (by decide : (0:Rat)≤70)
  have r' := Rat.mul_le_mul_of_nonneg_left h (by decide : (0:Rat)≤10)
  have t := Rat.mul_le_mul_of_nonneg_left (rat_add_le r r') A0
  unfold skeletonFee
  simp only [Rat.div_def]
  grind

end BHPT.AtomPrep.PinMerge
