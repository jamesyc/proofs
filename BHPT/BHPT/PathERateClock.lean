module
public import BHPT.PathEStockClock

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {c d k b : Nat} (U : Orders c d k)

def ePoolInv := U.poolLin*(U.densityInv*U.densityInv)

theorem ePoolInv_pos : 0<U.ePoolInv := by
  have u := Rat.natCast_pos.mpr U.positive.1
  have v := Rat.natCast_pos.mpr U.positive.2.1
  have i : 0<U.densityInv := Rat.mul_pos (by decide +kernel) (Rat.mul_pos v v)
  exact Rat.mul_pos (Rat.mul_pos (by decide +kernel) u) (Rat.mul_pos i i)

theorem e_pool_inverse (large : U.threshold≤b) {u : Rat} (uL : U.beforeFree b≤u) :
    (hostOrder b:Rat)≤U.ePoolInv*(u*(b:Rat)*(U.paidDensity large)^2) := by
  let W := u*(b:Rat)
  let R := U.poolLin
  let D := U.densityInv
  let p := U.paidDensity large
  have a : (hostOrder b:Rat)≤R*W := U.e_pool_lin large uL
  have b1 : 1≤D*p := U.amp_density_paid large
  have d0 := Rat.le_trans (by decide +kernel : (0:Rat)≤1) b1
  have b2 := Rat.mul_le_mul_of_nonneg_right b1 d0
  rw [Rat.one_mul] at b2
  have h := Rat.le_trans b1 b2
  have w := Rat.le_trans (Rat.natCast_nonneg (a:=hostOrder b)) a
  have t := Rat.mul_le_mul_of_nonneg_left h w
  rw [Rat.mul_one] at t
  have y : R*W*((D*p)*(D*p))=U.ePoolInv*(W*p^2) := by
    unfold R D ePoolInv
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
    grind only
  rw [y] at t
  exact Rat.le_trans a t

theorem e_rate_clock (large : U.threshold≤b) {u ε price eD δ oldRate old ΔD : Rat} (Q : GuestScale)
    (ul : U.beforeFree b≤u) (u1 : u≤1)
    (job : Q.jobs=(U.rows b:Rat)) (jobErr : Q.jobErr≤ε*(hostOrder b:Rat))
    (ε1 : ε≤1) (e0 : 0≤eD) (δ0 : 0≤δ) (old0 : 0≤oldRate) (Δ0 : 0≤ΔD)
    (H : 8≤δ*(hostOrder b:Rat)) (O : old≤oldRate*(hostOrder b:Rat))
    (rate : (2*eD+oldRate+δ+ΔD)*U.ePoolInv≤price)
    (hit : 4*eD+oldRate+ΔD≤ε) (toll : ε*(hostOrder b:Rat)≤Q.hitErr) :
    (2*(u*(b:Rat))*eD+old+8+ΔD*(hostOrder b:Rat)≤
      price*((u*(b:Rat))*(U.paidDensity large)^2)) ∧
    (2*eD*Q.cost+old+ΔD*(hostOrder b:Rat)≤Q.hitErr) := by
  let N := (hostOrder b:Rat)
  let W := u*(b:Rat)
  let G := U.ePoolInv
  let p := U.paidDensity large
  let A := 2*eD+oldRate+δ+ΔD
  let r := 4*eD+oldRate+ΔD
  have E := Rat.le_of_lt (U.beforeFree_pos large)
  have u0 := Rat.le_trans E ul
  have N0 : 0≤N := Rat.natCast_nonneg
  have m := Rat.mul_le_mul_of_nonneg_right u1 (Rat.natCast_nonneg (a:=b))
  rw [Rat.one_mul] at m
  have n : (b:Rat)≤N := Rat.natCast_le_natCast.mpr (by unfold hostOrder;omega)
  have w : W≤N := Rat.le_trans m n
  have line := Rat.mul_le_mul_of_nonneg_right w (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤2) e0)
  have pack := U.e_pool_inverse large ul
  have P0 := Rat.mul_nonneg (Rat.mul_nonneg u0 (Rat.natCast_nonneg (a:=b)))
    (Rat.pow_nonneg (n:=2) (Rat.le_of_lt (U.paidDensity_unit large).1))
  have A0 : 0≤A := by unfold A; grind only
  constructor
  · have b : 2*W*eD+old+8+ΔD*N≤A*N := by
      change W*(2*eD)≤N*(2*eD) at line
      change old≤oldRate*N at O
      change 8≤δ*N at H
      unfold A; grind only
    have z := Rat.mul_le_mul_of_nonneg_left pack A0
    have u := Rat.mul_le_mul_of_nonneg_right rate P0
    change A*N≤A*(G*(W*p^2)) at z
    change (A*G)*(W*p^2)≤price*(W*p^2) at u
    have eq : A*(G*(W*p^2))=(A*G)*(W*p^2) := by grind only
    rw [eq] at z
    exact Rat.le_trans b (Rat.le_trans z u)
  · have j : Q.jobs≤N := by rw [job];exact Rat.natCast_le_natCast.mpr (Nat.div_le_self ..)
    have k : Q.jobErr≤N := Rat.le_trans jobErr (by
      simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right ε1 N0)
    have cost : Q.cost≤2*N := by unfold GuestScale.cost;grind only
    have q := Rat.mul_le_mul_of_nonneg_left cost (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤2) e0)
    have h := Rat.mul_le_mul_of_nonneg_right hit N0
    change r*N≤ε*N at h
    have norm : 2*eD*Q.cost+old+ΔD*N≤r*N := by
      unfold r
      change old≤oldRate*N at O
      grind only
    exact Rat.le_trans norm (Rat.le_trans h toll)

end BHPT.PathCase.StageG.Orders
