module
public import BHPT.PathEFReserveSchedule

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine

namespace Orders
variable {c d k b : Nat} (U : Orders c d k)

def shortNominal (b : Nat) := U.short b*U.rows b
def beforeFree (b : Nat) := ratio (U.slack b) (hostOrder b)

theorem beforeFree_pos (large : U.threshold≤b) : 0<U.beforeFree b := by
  have p := (U.slots large).1
  exact Rat.mul_pos (Rat.natCast_pos.mpr p)
    (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by unfold hostOrder; omega)))

theorem beforeFree_lower (large : U.threshold≤b) : U.freeFloor≤U.beforeFree b := by
  have p := (U.stocks large).slack
  have n0 : 0<hostOrder b := by unfold hostOrder; omega
  have t0 : 0<2*(U.u:Rat) := Rat.mul_pos (by decide +kernel) (Rat.natCast_pos.mpr U.positive.1)
  apply Rat.le_of_mul_le_mul_right _ t0
  rw [Rat.mul_comm U.freeFloor, U.freeFloor_normalized]
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr n0)
  rw [Rat.one_mul,show U.beforeFree b*(2*(U.u:Rat))*(hostOrder b:Rat)=
      (2*(U.u:Rat))*(U.beforeFree b*(hostOrder b:Rat)) by grind only]
  rw [show U.beforeFree b*(hostOrder b:Rat)=(U.slack b:Rat) from ratio_value n0]
  simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr p

theorem e_pin_source_upper (b1 : 0<b) :
    2*(U.shortNominal b:Rat)/(hostOrder b:Rat)*U.beforeFree b ≤
      U.beforeFree b*(U.shortNominal b:Rat)/(b:Rat) := by
  let s := U.beforeFree b
  let K := (U.shortNominal b:Rat)
  have bp := Rat.natCast_pos.mpr b1
  have n0 : 0<hostOrder b := by unfold hostOrder; omega
  have np := Rat.natCast_pos.mpr n0
  have s0 : 0≤s := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr np))
  apply Rat.le_of_mul_le_mul_right _ np
  apply Rat.le_of_mul_le_mul_right _ bp
  have den : (2:Rat)*(b:Rat)≤(hostOrder b:Rat) := by
    have w : 2*b≤hostOrder b := by unfold hostOrder; omega
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr w
  change (2*K/(hostOrder b:Rat)*s)*(hostOrder b:Rat)*(b:Rat)≤
    ((s*K)/(b:Rat))*(hostOrder b:Rat)*(b:Rat)
  have l : (2*K/(hostOrder b:Rat)*s)*(hostOrder b:Rat)*(b:Rat)=(2*(b:Rat))*(s*K) := by
    calc
      (2*K/(hostOrder b:Rat)*s)*(hostOrder b:Rat)*(b:Rat) =
          ((2*K/(hostOrder b:Rat))*(hostOrder b:Rat))*s*(b:Rat) := by grind only
      _ = _ := by rw [Rat.div_mul_cancel (Rat.ne_of_gt np)]; grind only
  rw [l]
  have r : ((s*K)/(b:Rat))*(hostOrder b:Rat)*(b:Rat)=(hostOrder b:Rat)*(s*K) := by
    rw [show ((s*K)/(b:Rat))*(hostOrder b:Rat)*(b:Rat) =
      (hostOrder b:Rat)*(((s*K)/(b:Rat))*(b:Rat)) by grind only,
      Rat.div_mul_cancel (Rat.ne_of_gt bp)]
  rw [r]
  exact Rat.mul_le_mul_of_nonneg_right den (Rat.mul_nonneg s0 Rat.natCast_nonneg)

theorem e_roster_source (b1 : 0<b) (Q : GuestScale)
    (jobs : Q.jobs=(U.rows b:Rat))
    (mask : Q.Y=(U.short b:Rat)*(U.beforeFree b)^2)
    (ends : Q.Z=2*(U.shortNominal b:Rat)/(hostOrder b:Rat)*U.beforeFree b) :
    Q.window.anchors/2≤U.beforeFree b*(U.shortNominal b:Rat)/(b:Rat) ∧
      Q.window.eligible≤(U.beforeFree b)^2*(U.shortNominal b:Rat) := by
  constructor
  · change (Q.Z+Q.Z)/2≤_
    rw [show (Q.Z+Q.Z)/2=Q.Z by simp only [Rat.div_def]; grind only, ends]
    exact U.e_pin_source_upper b1
  · change Q.jobs*Q.Y≤_
    rw [jobs,mask,shortNominal,Rat.natCast_mul]
    grind only

end Orders

theorem e_slot_price {w d e cost hit : Rat}
    (w0 : 0<w) (d0 : 0<d) (e0 : 0≤e) (e16 : e≤1/16)
    (cost0 : 0≤cost) (hit0 : 0≤hit)
    (budget : 6*cost/w+hit/(w*d)≤1/4) (t : e≤1/36) :
    slotCost w d (1-e) (1+e) cost (2*d*cost+hit)≤1/2 := by
  have a := (path_lock_band (k:=6) (n:=1) (r:=0) w0 d0 e0 e16 (by decide) (by decide)).2
  have c := (path_lock_band (k:=6) (n:=1) (r:=1) w0 d0 e0 e16 (by decide) (by decide)).2
  have a' : lockPrice w d (1+e) (1-e) 1 0≤(1+36*e)*w⁻¹ := by
    simpa only [lockPrice,Rat.pow_zero,Rat.pow_one,Rat.mul_one] using a
  have c' : lockPrice w d (1+e) (1-e) 1 1≤(1+36*e)*(w*d)⁻¹ := by
    simpa only [lockPrice,Rat.pow_one] using c
  have l := Rat.mul_le_mul_of_nonneg_right a' (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤4) cost0)
  have h2d := Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤2) (Rat.le_of_lt d0)) cost0
  have h := Rat.mul_le_mul_of_nonneg_right c' (Rat.add_nonneg h2d hit0)
  have p := rat_add_le l h
  have dl := Rat.mul_inv_cancel d (Rat.ne_of_gt d0)
  have eq : ((1+36*e)*w⁻¹)*(4*cost)+((1+36*e)*(w*d)⁻¹)*(2*d*cost+hit) =
      (1+36*e)*(6*cost/w+hit/(w*d)) := by
    simp only [Rat.div_def,Rat.inv_mul_rev] at *
    grind only
  rw [eq] at p
  unfold slotCost
  have q := Rat.mul_le_mul_of_nonneg_left budget (by grind only : 0≤(1+36*e))
  have z : (1+36*e)*(1/4)≤(1/2:Rat) := by simp only [Rat.div_def] at *; grind only
  exact Rat.le_trans (by grind only) (Rat.le_trans q z)

end BHPT.PathCase.StageG
