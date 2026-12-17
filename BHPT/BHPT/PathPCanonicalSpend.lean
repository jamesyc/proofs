module
public import BHPT.PathPScalarTerminal

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPanel CPrecharge PinMerge TerminalMoments
variable {c d k b : Nat} (U : Orders c d k)

theorem Orders.p2_d_supply {C j : Nat} (G : U.P2Bounds b C j) {z : Rat}
    (zCap : z≤U.rawCTick*(hostOrder b:Rat)) :
    (U.pending b:Rat)+radius (2*(2*cOccurrence b)) (11+6*cOccurrence b)
      (40*U.rawCTick*(hostOrder b:Rat)) z≤(U.armNominal G.order).prior^2*(b:Rat) := by
  let V := (U.v:Rat)
  let θ := U.rawCTick
  let A := U.armNominal G.order
  have Vp : 0<V := Rat.natCast_pos.mpr U.positive.2.1
  have θ0 := Rat.le_of_lt U.rawCTick_pos
  have u0 := Rat.natCast_nonneg (a:=U.u)
  have c := U.cTick_members (x:=(100*V)⁻¹) (by simp [rawCRates,V])
  have v100 : 0<100*V := Rat.mul_pos (by decide +kernel) Vp
  have x := Rat.mul_le_mul_of_nonneg_right c (Rat.le_of_lt v100)
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt v100)] at x
  have r := Rat.natCast_le_natCast.mpr U.rare
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at r
  change 100*((2*(U.u:Rat))*(2*(U.u:Rat)))≤V at r
  have y := Rat.mul_le_mul_of_nonneg_left r θ0
  have cheap : 4800*θ*((U.u:Rat)*(U.u:Rat))≤1 := by
    have t := Rat.mul_nonneg θ0 (Rat.mul_nonneg u0 u0)
    grind only
  have H := G.raw
  have floor : 11≤θ*(hostOrder b:Rat) := by grind only
  have sup := U.c_arm_supply G.order G.root floor cheap
  have hh : radius (2*(2*cOccurrence b)) (11+6*cOccurrence b) (40*θ*(hostOrder b:Rat)) z≤
      radius (2*(2*cOccurrence b)) (11+6*cOccurrence b) (40*θ*(hostOrder b:Rat))
        (θ*(hostOrder b:Rat)) := by unfold radius;grind only
  have t := Rat.le_trans (Rat.add_le_add_left.mpr hh) sup
  simpa only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using t

end BHPT.PathCase.StageG
