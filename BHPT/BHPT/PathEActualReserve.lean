module
public import BHPT.PathEFReserveSchedule

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine StageG.RoleFrame
variable {c d k b : Nat} (U : Orders c d k)

def paidDensity (large : U.threshold≤b) :=
  (1-(U.armNominal large).edgeCharge)*U.physicalDensity b

theorem paidDensity_unit (large : U.threshold≤b) :
    0<U.paidDensity large ∧ U.paidDensity large≤U.physicalDensity b := by
  have t := U.arm_edge_charge_sharp large
  let M := U.armNominal large
  have r : 0≤M.edgeCharge := by
    unfold Arm.Nominal.edgeCharge
    exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) Rat.natCast_nonneg)
      Rat.natCast_nonneg) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (Rat.pow_pos M.b0) M.dn)))
  have rate : 1-M.edgeCharge≤1 := by grind only
  have p := (U.path_density_unit large).1
  have h := Rat.mul_le_mul_of_nonneg_right rate (Rat.le_of_lt p)
  exact ⟨Rat.mul_pos (by change M.edgeCharge≤1/1000 at t; grind only) p,
    by simpa only [paidDensity,M,Rat.one_mul] using h⟩

theorem e_ideal_on_paid_roster (large : U.threshold≤b)
    (wide : 16*U.w≤hostOrder b)
    {n t : Nat} {fm fp E : Rat}
    (nCap : n≤U.long b*U.long b) (tCap : t≤U.short b*U.rows b)
    (tNear : U.short b*U.rows b≤t+2*hostOrder b)
    (E0 : 0≤E)
    (error : U.physicalDensity b*(b:Rat)/2+2*E+8*(hostOrder b:Rat)≤
      (b:Rat)^2/(4*((U.v:Rat)*(U.w:Rat))))
    (dialM : 123/100≤fm ∧ fm≤127/100) (dialP : 123/100≤fp ∧ fp≤127/100)
    (low : Near (fm*t) (5*(t:Rat)/4-((U.middle b:Rat)*(U.pending b:Rat))/4) E)
    (high : Near (fp*t) (5*(t:Rat)/4-((U.middle b:Rat)*(U.pending b:Rat))/4) E)
    (k : Option Bool) :
    (coreRate fm fp k+1)*(U.short b*U.rows b:Nat)/
      ((b:Rat)*(b:Rat)*U.paidDensity large)≤1-(11/10)*U.sharedEF b := by
  let p := U.physicalDensity b
  let pD := U.paidDensity large
  let A := (U.middle b:Rat)*(U.pending b:Rat)
  let T := U.short b*U.rows b
  let L := p*(b:Rat)/2
  let D := 2*(hostOrder b:Rat)
  have nonneg : 0≤A := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
  have bp : 0<(b:Rat) := Rat.natCast_pos.mpr (U.armNominal large).bn
  have pp : 0<pD := (U.paidDensity_unit large).1
  have pop : Near (T:Rat) (t:Rat) D := by
    have a : (t:Rat)≤(T:Rat) := Rat.natCast_le_natCast.mpr tCap
    have z := Rat.natCast_le_natCast.mpr tNear
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at z
    have z' : (T:Rat)≤(t:Rat)+D := by simpa only [T,D,Rat.natCast_mul] using z
    have dn : 0≤D := Rat.mul_nonneg (by decide +kernel) Rat.natCast_nonneg
    exact ⟨z',by grind only⟩
  have total : 11*(U.middle b*U.pending b)+7*t+11*n≤U.pathEdges b := by
    unfold pathEdges
    have h := Nat.mul_le_mul_left 11 (Nat.mul_le_mul_left (U.middle b)
      (show U.pending b≤U.rows b from Nat.sub_le _ _))
    have u := Nat.mul_le_mul_left 7 tCap
    have v := Nat.mul_le_mul_left 11 nCap
    omega
  have hz : 0<hostBudget b := Nat.mul_pos (U.armNominal large).bn (by unfold hostOrder; omega)
  have eq : (U.pathEdges b:Rat)=p*(b:Rat)*(2*(b:Rat)+1) := by
    have e := ratio_value (a:=U.pathEdges b) hz
    change p*(hostBudget b:Rat)=_ at e
    unfold hostBudget hostOrder at e
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at e
    grind only
  have shifted : (b:Rat)*(b:Rat)*pD=(b:Rat)*(b:Rat)*p-4*(U.middle b*U.pending b:Nat) := by
    let M := U.armNominal large
    have pos : 0<(b:Rat)^2*p := Rat.mul_pos (Rat.pow_pos bp) (U.path_density_unit large).1
    have charge : M.edgeCharge*((b:Rat)^2*p)=4*(U.pending b:Rat)*(U.middle b:Rat) :=
      Rat.div_mul_cancel (Rat.ne_of_gt pos)
    change (b:Rat)*(b:Rat)*((1-M.edgeCharge)*p) = _
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.natCast_mul] at charge ⊢
    grind only
  have stock := density_before_D_stock total eq shifted
  simp only [Rat.natCast_mul] at stock
  change (7*(t:Rat)+3*A+11*(n:Rat))/2-L≤(b:Rat)*(b:Rat)*pD at stock
  have pay : L+2*E+4*D≤(b:Rat)^2/(4*((U.v:Rat)*(U.w:Rat))) := by
    change L+2*E+8*(hostOrder b:Rat)≤_ at error
    unfold D
    grind only
  have margin := U.e_reserve_margin large wide (U.paidDensity_unit large).2
    (Rat.natCast_nonneg (a:=n)) pay
  rw [Rat.mul_comm (U.pending b:Rat) (U.middle b:Rat)] at margin
  change L+2*E+4*D+(11/10*U.sharedEF b)*((b:Rat)*(b:Rat)*pD)≤A+11*(n:Rat)/2 at margin
  exact e_ideal_residual nonneg E0 bp pp dialM dialP low high pop stock margin k

end BHPT.PathCase.StageG.Orders
