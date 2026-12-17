module
public import BHPT.PathEAccuracyClock

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPanel
variable {c d k b : Nat} (U : Orders c d k)

def densityFloor := (4*((U.v:Rat)*(U.v:Rat)))⁻¹
def fTick := min (U.freeFloor*U.densityFloor^2/560)
    (U.freeFloor*U.freeFloor/(280*(U.f:Rat)))
def fEdgeTick := U.freeFloor*U.densityFloor^2*(4/5)^2/16

theorem densityFloor_pos : 0<U.densityFloor := Rat.inv_pos.mpr
  (Rat.mul_pos (by decide +kernel) (Rat.mul_pos (Rat.natCast_pos.mpr U.positive.2.1)
    (Rat.natCast_pos.mpr U.positive.2.1)))

theorem freeFloor_pos : 0<U.freeFloor := Rat.mul_pos (by decide +kernel) (Rat.inv_pos.mpr
  (Rat.mul_pos (by decide +kernel) (Rat.natCast_pos.mpr U.positive.1)))

theorem densityFloor_lower (large : U.threshold≤b) : U.densityFloor≤U.physicalDensity b := by
  let T := 4*((U.v:Rat)*(U.v:Rat))
  have T0 : 0<T := Rat.mul_pos (by decide +kernel) (Rat.mul_pos
    (Rat.natCast_pos.mpr U.positive.2.1) (Rat.natCast_pos.mpr U.positive.2.1))
  apply Rat.le_of_mul_le_mul_left _ T0
  change T*T⁻¹≤T*U.physicalDensity b
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt T0)]
  exact U.physicalDensity_floor large

theorem fTick_pos : 0<U.fTick := by
  have A : 0<U.freeFloor*U.densityFloor^2/560 := Rat.mul_pos
    (Rat.mul_pos U.freeFloor_pos (Rat.pow_pos U.densityFloor_pos)) (by decide +kernel)
  have B : 0<U.freeFloor*U.freeFloor/(280*(U.f:Rat)) := Rat.mul_pos
    (Rat.mul_pos U.freeFloor_pos U.freeFloor_pos) (Rat.inv_pos.mpr
      (Rat.mul_pos (by decide +kernel) (Rat.natCast_pos.mpr U.positive.2.2.2)))
  unfold fTick
  rw [Rat.min_def]
  split <;> assumption

theorem fEdgeTick_pos : 0<U.fEdgeTick := Rat.mul_pos
  (Rat.mul_pos (Rat.mul_pos U.freeFloor_pos (Rat.pow_pos U.densityFloor_pos)) (by decide +kernel))
  (by decide +kernel)

theorem longSlack_by_clock (large : U.threshold≤b)
    {α Δ ΔD E : Rat} (a : 4/5≤α) (a1 : α≤1)
    (error : E≤U.fTick*(hostOrder b:Rat))
    (edge : ΔD≤U.fEdgeTick) (spread : Δ≤(U.h:Rat)⁻¹) :
    LongSlack b (U.long b) U.h U.l U.freeFloor (U.physicalDensity b) α (U.sharedEF b) Δ ΔD (70*E) := by
  let p := U.physicalDensity b
  let u := U.freeFloor
  let N := (hostOrder b:Rat)
  have u0 := Rat.le_of_lt U.freeFloor_pos
  have pL := U.densityFloor_lower large
  have h := scale_power_mono (Rat.le_of_lt U.densityFloor_pos) pL 2
  have pu := Rat.mul_le_mul_of_nonneg_left h u0
  have V0 := Rat.mul_nonneg u0 (Rat.pow_nonneg (n:=2) (Rat.le_of_lt U.densityFloor_pos))
  have al := scale_power_mono (by decide +kernel : (0:Rat)≤4/5) a 2
  have e := Rat.mul_le_mul_of_nonneg_right pu (Rat.pow_nonneg (Rat.le_trans (by decide +kernel) a) (n:=2))
  have e' := Rat.mul_le_mul_of_nonneg_left al V0
  have edge' : ΔD≤u*p^2*α^2/16 := by
    exact Rat.le_trans edge (Rat.mul_le_mul_of_nonneg_right (Rat.le_trans e' e)
      (by decide +kernel : (0:Rat)≤(16:Rat)⁻¹))
  have clock₁ : U.fTick≤u*U.densityFloor^2/560 := by
    unfold fTick
    rw [Rat.min_def]
    split <;> grind only
  have clock₂ : U.fTick≤u*u/(280*(U.f:Rat)) := by
    unfold fTick
    rw [Rat.min_def]
    split <;> grind only
  have N0 : 0≤N := Rat.natCast_nonneg
  have clock := Rat.le_trans error (Rat.mul_le_mul_of_nonneg_right clock₁ N0)
  have left := Rat.mul_le_mul_of_nonneg_right pu (by decide +kernel : (0:Rat)≤(560:Rat)⁻¹)
  have cz := Rat.le_trans clock (Rat.mul_le_mul_of_nonneg_right left N0)
  have w : 70*E≤u*p^2*N/8 := by simp only [Rat.div_def] at *; grind only
  have h0 := Rat.natCast_pos.mpr U.menu_value.1
  have f0 := Rat.natCast_pos.mpr U.positive.2.2.2
  have F := orders_rate_fit U (by rw [U.freeFloor_normalized];exact Rat.le_refl) (U.sharedEF_long large a)
  have eE : Δ≤reserveRate u p α (U.sharedEF b)/2 := by
    apply Rat.le_of_mul_le_mul_right _ h0
    have h := Rat.mul_le_mul_of_nonneg_right spread (Rat.le_of_lt h0)
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt h0)] at h
    have z := F.1
    change 8≤reserveRate u p α (U.sharedEF b)*(U.h:Rat) at z
    simp only [Rat.div_def] at *
    grind only
  have g := (U.margins large).lower
  have g' : N≤2*(U.f:Rat)*(U.long b:Rat) := by
    simpa only [N,Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr g
  have clockLong := Rat.le_trans error (Rat.mul_le_mul_of_nonneg_right clock₂ N0)
  have lc := Rat.mul_le_mul_of_nonneg_left g' (Rat.mul_nonneg (Rat.mul_nonneg u0 u0)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (by decide +kernel : (0:Rat)<280) f0))))
  have lcEq : u*u/(280*(U.f:Rat))*(2*(U.f:Rat)*(U.long b:Rat))=
      u*u*(U.long b:Rat)/140 := by
    have p := Rat.inv_mul_cancel (U.f:Rat) (Rat.ne_of_gt f0)
    simp only [Rat.div_def,Rat.inv_mul_rev]
    grind only
  have le : 70*E≤u*u*(U.long b:Rat)/2 := by
    change (u*u/(280*(U.f:Rat)))*N≤(u*u/(280*(U.f:Rat)))*(2*(U.f:Rat)*(U.long b:Rat)) at lc
    rw [lcEq] at lc
    have z := Rat.le_trans clockLong lc
    simp only [Rat.div_def] at *
    grind only
  exact U.longSlack_shared large a a1 w edge' eE le

end BHPT.PathCase.StageG.Orders
