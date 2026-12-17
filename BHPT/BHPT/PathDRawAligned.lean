module
public import BHPT.PathDRawRecenter
public import BHPT.PathDPinCenter

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPanel
variable {c d k b : Nat} (U : Orders c d k)
local notation "V" => Fin (hostOrder b)

theorem recenter_raw_arm (large : U.threshold≤b)
    {A : List V} {o : V} {H : Graph (hostOrder b)}
    {free : Fin (U.middle b)→V→Bool} {pins : Fin (U.middle b)→List V} {ξ : Rat}
    (size : A.length≤hostOrder b)
    (R : RawDTests A o H free pins (U.rows b) (U.originalArmFree b) (U.physicalDensity b) ξ
      (U.originalArmPins b)) :
    RawDTests A o H free pins (U.pending b) (U.armNominal large).prior (U.physicalDensity b)
      (ξ+100) (U.armNominal large).endCenter := by
  have n0 : 0<hostOrder b := by unfold hostOrder; omega
  have prior : 0≤(U.armNominal large).prior ∧ (U.armNominal large).prior≤1 :=
    ⟨Rat.le_of_lt (U.armNominal large).prior_pos,U.prior_unit large⟩
  have initial : 0≤U.originalArmFree b ∧ U.originalArmFree b≤1 := ratio_one n0 (by
    have := (U.independent_pairs large).1
    omega)
  have unit := U.path_density_unit large
  have E := U.originalArmPins_unit large
  rw [←(U.row_sizes large).2.2.2.2.2] at R
  exact R.recenter size (Nat.div_le_self ..) prior initial ⟨Rat.le_of_lt unit.1,unit.2⟩
    (U.originalArmFree_near large) (U.originalArmPins_near large) E.1 E.2

theorem generic_e_pin_source (b1 : 0<b) {u : Rat} (u0 : 0≤u) :
    2*(U.short b*U.rows b:Nat)/(hostOrder b:Rat)*u ≤
      u*(U.short b*U.rows b:Nat)/(b:Rat) := by
  let T := (U.short b*U.rows b:Nat)
  let N := (hostOrder b:Rat)
  let B := (b:Rat)
  have bp : 0<B := Rat.natCast_pos.mpr b1
  have np : 0<N := Rat.natCast_pos.mpr (by unfold hostOrder; omega)
  have le : (2:Rat)*B≤N := by
    have w : 2*b≤hostOrder b := by unfold hostOrder; omega
    simpa only [N,B,Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr w
  apply Rat.le_of_mul_le_mul_right _ np
  apply Rat.le_of_mul_le_mul_right _ bp
  change (2*(T:Rat)/N*u)*N*B≤(u*(T:Rat)/B)*N*B
  have l : (2*(T:Rat)/N*u)*N*B=(2*B)*(u*(T:Rat)) := by
    rw [show (2*(T:Rat)/N*u)*N*B=((2*(T:Rat)/N)*N)*u*B by grind only,
      Rat.div_mul_cancel (Rat.ne_of_gt np)]
    grind only
  have r : (u*(T:Rat)/B)*N*B=N*(u*(T:Rat)) := by
    rw [show (u*(T:Rat)/B)*N*B=N*((u*(T:Rat)/B)*B) by grind only,
      Rat.div_mul_cancel (Rat.ne_of_gt bp)]
  rw [l,r]
  exact Rat.mul_le_mul_of_nonneg_right le (Rat.mul_nonneg u0 Rat.natCast_nonneg)

end BHPT.PathCase.StageG.Orders
