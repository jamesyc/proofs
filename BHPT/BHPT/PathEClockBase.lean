module
public import BHPT.PathFixedAmplification

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {c d k b : Nat} (U : Orders c d k)

def poolLin : Rat := 12*(U.u:Rat)
def densityInv : Rat := 8*((U.v:Rat)*(U.v:Rat))
def poolEdgeLin : Rat := U.poolLin*U.densityInv

theorem e_pool_lin (large : U.threshold≤b) {u : Rat} (ul : U.beforeFree b≤u) :
    (hostOrder b:Rat)≤U.poolLin*(u*(b:Rat)) := by
  have a := U.pool_lower_from_free (l:=1) large (by decide +kernel)
    (Rat.mul_le_mul_of_nonneg_right ul (Rat.natCast_nonneg (a:=b)))
  simpa only [poolLin,Rat.one_mul] using a

theorem e_pool_edge_lin (large : U.threshold≤b) {u : Rat} (ul : U.beforeFree b≤u) :
    (hostOrder b:Rat)≤U.poolEdgeLin*(u*(b:Rat)*U.paidDensity large) := by
  let W := u*(b:Rat)
  let R := U.poolLin
  let D := U.densityInv
  let p := U.paidDensity large
  have a : (hostOrder b:Rat)≤R*W := U.e_pool_lin large ul
  have b1 : 1≤D*p := U.amp_density_paid large
  have Rw0 := Rat.le_trans (Rat.natCast_nonneg (a:=hostOrder b)) a
  have t := Rat.mul_le_mul_of_nonneg_left b1 Rw0
  rw [Rat.mul_one] at t
  have y : R*W*(D*p)=U.poolEdgeLin*(W*p) := by unfold R D poolEdgeLin; grind only
  rw [y] at t
  exact Rat.le_trans a t

theorem sharedEF_half (large : U.threshold≤b) : U.sharedEF b≤1/2 := by
  let p := U.physicalDensity b
  let V := (U.v:Rat)
  let W := (U.w:Rat)
  have vp := Rat.natCast_pos.mpr U.positive.2.1
  have wp := Rat.natCast_pos.mpr U.positive.2.2.1
  have pp := (U.path_density_unit large).1
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos (Rat.mul_pos vp wp) pp)
  rw [U.sharedEF_normalized large]
  change 5/2≤(1/2)*(V*W*p)
  have vw : 20*V≤W := by
    have r := U.sparse
    exact (by simpa only [V,W,Rat.natCast_mul,Rat.natCast_ofNat] using
      Rat.natCast_le_natCast.mpr (show 20*U.v≤U.w by omega))
  have l := Rat.mul_le_mul_of_nonneg_right vw (Rat.mul_nonneg (Rat.le_of_lt vp) (Rat.le_of_lt pp))
  have d := U.physicalDensity_floor large
  change 1≤4*(V*V)*p at d
  have q := Rat.mul_le_mul_of_nonneg_left d (by decide +kernel : (0:Rat)≤5/2)
  have h := Rat.mul_le_mul_of_nonneg_left l (by decide +kernel : (0:Rat)≤1/2)
  simp only [Rat.div_def] at *
  grind only

theorem e_slot_fixed (large : U.threshold≤b) {u ε : Rat} {Q : GuestScale}
    (u0 : 0<u) (ul : U.beforeFree b≤u) (work : Q.jobs=(U.rows b:Rat))
    (cost : Q.jobErr≤ε*(hostOrder b:Rat)) (hits : Q.hitErr≤ε*(hostOrder b:Rat))
    (e0 : 0≤ε) (small : ε*(6*U.poolLin+U.poolEdgeLin)≤1/8) :
    6*Q.cost/(u*(b:Rat))+Q.hitErr/(u*(b:Rat)*U.paidDensity large)≤1/4 := by
  let N := (hostOrder b:Rat)
  let W := u*(b:Rat)
  let P := U.paidDensity large
  have bp := (U.armNominal large).b0
  have w0 : 0<W := Rat.mul_pos u0 bp
  have p0 : 0<P := (U.paidDensity_unit large).1
  have wp0 : 0<W*P := Rat.mul_pos w0 p0
  have a := U.e_pool_lin large ul
  have h := U.e_pool_edge_lin large ul
  have epos : (0:Rat)≤6*ε := Rat.mul_nonneg (by decide +kernel) e0
  have E := Rat.mul_le_mul_of_nonneg_left a epos
  have H := Rat.mul_le_mul_of_nonneg_left h e0
  have z := Rat.mul_le_mul_of_nonneg_left cost (by decide +kernel : (0:Rat)≤6)
  have lp : 0≤u := Rat.le_of_lt u0
  have q : 400*(U.rows b:Rat)≤(U.slack b:Rat) := by
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr (U.rounds b).1
  have Sh := show (hostOrder b:Rat)≤3*(b:Rat) from by
    have b0 : 0<b := (U.armNominal large).bn
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr
      (show hostOrder b≤3*b by unfold hostOrder; omega)
  have Sl : U.beforeFree b*N=(U.slack b:Rat) := ratio_value (by unfold hostOrder;omega)
  have S1 := Rat.mul_le_mul_of_nonneg_right ul (Rat.natCast_nonneg (a:=hostOrder b))
  change U.beforeFree b*N≤u*N at S1
  rw [Sl] at S1
  have S2 := Rat.mul_le_mul_of_nonneg_left Sh lp
  have j : 6*(U.rows b:Rat)≤(1/8)*W := by
    have h := Rat.le_trans (Rat.le_trans q S1) S2
    have up := Rat.mul_le_mul_of_nonneg_left h (by decide +kernel : (0:Rat)≤3/200)
    have w := Rat.mul_le_mul_of_nonneg_right (by decide +kernel : (3/200:Rat)*3≤1/8)
      (Rat.le_of_lt w0)
    unfold W at *
    simp only [Rat.div_def] at *
    grind only
  have k : 6*Q.cost/W≤1/8+6*ε*U.poolLin := by
    apply Rat.le_of_mul_le_mul_right _ w0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt w0)]
    unfold GuestScale.cost
    rw [work]
    grind only
  have r : Q.hitErr/(W*P)≤ε*U.poolEdgeLin := by
    apply Rat.le_of_mul_le_mul_right _ wp0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt wp0)]
    grind only
  change 6*Q.cost/W+Q.hitErr/(W*P)≤1/4
  simp only [Rat.div_def] at *
  grind only

end BHPT.PathCase.StageG.Orders
