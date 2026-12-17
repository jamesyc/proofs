module
public import BHPT.PathERosterPrices

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {c d k b : Nat} (U : Orders c d k)

theorem e_paid_stock_clock (large : U.threshold≤b)
    (wide : 4096*(U.v*U.w)≤hostOrder b) {E : Rat}
    (H : E≤(hostOrder b:Rat)^2/(1024*((U.v:Rat)*(U.w:Rat)))) :
    U.physicalDensity b*(b:Rat)/2+2*E+8*(hostOrder b:Rat)≤
      (b:Rat)^2/(4*((U.v:Rat)*(U.w:Rat))) := by
  let N := (hostOrder b:Rat)
  let V := (U.v:Rat)*(U.w:Rat)
  let B := (b:Rat)
  let p := U.physicalDensity b
  have V0 : 0<V := Rat.mul_pos (Rat.natCast_pos.mpr U.positive.2.1)
    (Rat.natCast_pos.mpr U.positive.2.2.1)
  have d0 : 0<4*V := Rat.mul_pos (by decide +kernel) V0
  have N0 : 0≤N := Rat.natCast_nonneg
  have B0 : 0≤B := Rat.natCast_nonneg
  have Bn : B≤N := Rat.natCast_le_natCast.mpr (by unfold hostOrder;omega)
  have nB : N≤3*B := by
    have bp : 0<b := (U.armNominal large).bn
    simpa only [N,B,Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr
      (show hostOrder b≤3*b from by unfold hostOrder;omega)
  have wide' : 4096*V≤N := by
    simpa only [N,V,Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr wide
  change p*B/2+2*E+8*N≤B^2/(4*V)
  apply Rat.le_of_mul_le_mul_right _ d0
  rw [Rat.div_mul_cancel (Rat.ne_of_gt d0)]
  have E1024 : 0<1024*V := Rat.mul_pos (by decide +kernel) V0
  have Ev := Rat.mul_le_mul_of_nonneg_right H (Rat.le_of_lt E1024)
  change E*(1024*V)≤(N^2/(1024*V))*(1024*V) at Ev
  rw [Rat.div_mul_cancel (Rat.ne_of_gt E1024)] at Ev
  have L := Rat.mul_le_mul_of_nonneg_right (U.path_density_unit large).2 B0
  rw [Rat.one_mul] at L
  change p*B≤B at L
  have x := Rat.mul_le_mul_of_nonneg_right L (by decide +kernel : (0:Rat)≤(2:Rat)⁻¹)
  have y := Rat.mul_le_mul_of_nonneg_right (show B/2+8*N≤9*N from by
    simp only [Rat.div_def]; grind only) (Rat.le_of_lt d0)
  have w := Rat.mul_le_mul_of_nonneg_right wide' N0
  have q := Rat.mul_le_mul_of_nonneg_right nB N0
  have r := Rat.mul_le_mul_of_nonneg_left nB (by grind only : 0≤3*B)
  have bounds : N*N≤9*(B*B) := by grind only
  have a : (p*B/2+2*E+8*N)*(4*V) ≤
      (9*N)*(4*V)+(2*E)*(4*V) := by
    have z : p*B/2+8*N≤B/2+8*N := by simp only [Rat.div_def] at *; grind only
    have z' := Rat.mul_le_mul_of_nonneg_right z (Rat.le_of_lt d0)
    grind only
  have d : (2*E)*(4*V)≤(1/128:Rat)*(N*N) := by
    have h := Rat.mul_le_mul_of_nonneg_left Ev (by decide +kernel : (0:Rat)≤1/128)
    simp only [Rat.div_def,Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at *
    grind only
  have c' : (9*N)*(4*V)≤(1/64:Rat)*(N*N) := by
    have z := Rat.mul_le_mul_of_nonneg_left w (by decide +kernel : (0:Rat)≤1/64)
    simp only [Rat.div_def] at *
    have nn := Rat.mul_nonneg N0 (Rat.le_of_lt V0)
    grind only
  have total := Rat.le_trans a (rat_add_le c' d)
  have better := Rat.mul_le_mul_of_nonneg_left bounds (by decide +kernel : (0:Rat)≤3/128)
  have nn := Rat.mul_nonneg B0 B0
  simp only [Rat.div_def,Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at *
  grind only

end BHPT.PathCase.StageG.Orders
