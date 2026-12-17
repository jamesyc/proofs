module
public import BHPT.PathERosterBounds
public import BHPT.PathECountPricesFixed

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {c d k b : Nat} (U : Orders c d k)

def eNoiseMultiplier : Rat := 2*U.poolEdgeLin+17*(U.poolEdgeLin*U.poolEdgeLin)

/-- All word covers use the same original named-roster census.
The free mask is the J2 prepayment rate, not the final slack. -/
theorem actual_e_count_prices (large : U.threshold≤b)
    {t : Nat} {fm fp u ε clip price η : Rat} (Q : GuestScale)
    (dialM : 123/100≤fm ∧ fm≤127/100) (dialP : 123/100≤fp ∧ fp≤127/100)
    (ul : U.beforeFree b≤u) (u1 : u≤1)
    (job : Q.jobs=(U.rows b:Rat))
    (mask : Q.Y=(U.short b:Rat)*u^2)
    (ends : Q.Z=2*(U.short b*U.rows b:Nat)/(hostOrder b:Rat)*u)
    (ε0 : 0≤ε) (ε1 : ε≤1) (clip0 : 0≤clip) (clipε : clip≤ε)
    (m0 : 0≤Q.maskErr) (p0 : 0≤Q.endErr)
    (jErr : Q.jobErr≤ε*(hostOrder b:Rat)) (hErr : Q.hitErr≤ε*(hostOrder b:Rat))
    (mErr : Q.maskErr≤ε*(hostOrder b:Rat)) (pErr : Q.endErr≤ε*(hostOrder b:Rat))
    (tm : t≤hostOrder b*hostOrder b) (rounding : 8≤ε*(hostOrder b:Rat)^2)
    (pCap : 2*ε≤U.shortPinFloor) (cCap : 15*ε≤U.shortCoreFloor)
    (rate : U.eNoiseMultiplier*ε+36*price≤U.reserveMinimum/10)
    (width : 2*(U.eNoiseMultiplier*ε)+54*price≤η) (k : Option Bool) :
    let H := Q.window.price fm fp (clip*(hostOrder b:Rat)) (clip*(t:Rat)) (eRepairQuota t clip) k
    0≤H.pinErr ∧ 0≤H.coreErr ∧ 0≤H.driftErr ∧ H.pinErr≤H.pin ∧ H.coreErr≤H.core ∧
      H.noise (u*(b:Rat)) (U.paidDensity large)+36*price≤U.sharedEF b/10 ∧
      2*H.noise (u*(b:Rat)) (U.paidDensity large)+54*price≤η := by
  have rows := U.e_nominal_roster_floors large ul u1 job mask ends
  have a0 : 0≤U.poolEdgeLin := by
    unfold poolEdgeLin poolLin densityInv
    exact Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) Rat.natCast_nonneg)
      (Rat.mul_nonneg (by decide +kernel) (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg))
  have u0 := (show 0<u from by have q:=U.beforeFree_pos large; grind only)
  have w0 := Rat.mul_pos u0 (U.armNominal large).b0
  have d0 := (U.paidDensity_unit large).1
  have d1 := Rat.le_trans (U.paidDensity_unit large).2 (U.path_density_unit large).2
  have norm := U.e_pool_edge_lin large ul
  have slack := Rat.mul_le_mul_of_nonneg_right (U.reserveMinimum_le_shared large)
    (by decide +kernel : (0:Rat)≤(10:Rat)⁻¹)
  exact Q.window_checks dialM dialP ε0 ε1 clip0 clipε rows.1.1 rows.1.2 rows.2.1 m0 p0 jErr
    hErr mErr pErr tm rounding rows.2.2.1 rows.2.2.2 pCap cCap w0 d0 d1 a0 norm
    (Rat.le_trans rate slack) width k

end BHPT.PathCase.StageG.Orders
