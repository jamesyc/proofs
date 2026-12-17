module
public import BHPT.SmallCoreNativeLowPhases
public import BHPT.SmallCoreTerminalPaperScale

@[expose] public section

namespace BHPT.SmallCore.RawLedger
open Regular
variable {F : Family g} {n s T₀ T e : Nat} (U : RawLedger F n s T₀ T (gap e))

theorem unrestricted_budget_nat (e0 : 0<e) : e*totalEdges U.unrestricted≤n*n := by
  have a := U.unrestricted_light
  have ep := Rat.natCast_pos.mpr e0
  have p := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt ep)
  rw [←Rat.mul_assoc _ (gap e * (n:Rat)),←Rat.mul_assoc _ (gap e)] at p
  unfold gap at p
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt ep),Rat.one_mul] at p
  exact Rat.natCast_le_natCast.mp (by simpa only [Rat.natCast_mul] using p)

end BHPT.SmallCore.RawLedger

namespace BHPT.SmallCore.Regular.Paper

/-- Use the actual native block denominator, not the much larger donor
fraction, when budgeting total safe edge loss. -/
def lowDen (R : Nat) : Nat := 10^304*BlockClass.blockQ R
def lowTh (R n : Nat) : Nat := n/lowDen R
def lowBusy (n : Nat) : Nat := n/1000000

private theorem lower_floor (n K : Nat) (K0 : 0<K) (large : 2*K≤n) : n≤2*K*(n/K) := by
  have d := Nat.mod_add_div n K
  have r := Nat.mod_lt n K0
  have t : 1≤n/K := (Nat.le_div_iff_mul_le K0).mpr (by omega)
  have step : n≤K*(n/K+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have h := Nat.le_trans step (Nat.mul_le_mul_left K (show n/K+1≤2*(n/K) by omega))
  simpa only [Nat.mul_assoc,Nat.mul_comm 2 K] using h

private theorem upper_succ_floor (n K : Nat) (K0 : 0<K) : n≤K*(n/K+1) := by
  rw [Nat.mul_add,Nat.mul_one]
  have d := Nat.mod_add_div n K
  have h := Nat.mod_lt n K0
  omega

theorem global_busy_rate {n K e A : Nat} (K0 : 0<K) (large : 2*K≤n)
    (density : 4*(2*K*1000000)≤e) (mass : e*A≤n*n) :
    2*A<(n/K)*(lowBusy n+1) := by
  let M := 2*K*1000000
  let x := (n/K)*(lowBusy n+1)
  have lhs : M*(4*A)≤n*n := by
    have h := Nat.le_trans (Nat.mul_le_mul_right A density) mass
    change (4*M)*A≤_ at h
    calc
      M*(4*A) = (4*M)*A := by ac_rfl
      _ ≤ n*n := h
  have rhs : n*n≤M*x := by
    calc
      n*n ≤ (2*K*(n/K))*(1000000*(lowBusy n+1)) :=
        Nat.mul_le_mul (lower_floor n K K0 large) (upper_succ_floor n 1000000 (by decide))
      _ = M*x := by dsimp [M,x]; ac_rfl
  have h : 4*A≤x := Nat.le_of_mul_le_mul_left (Nat.le_trans lhs rhs) (by
    dsimp [M]
    exact Nat.mul_pos (Nat.mul_pos (by decide) K0) (by decide))
  have xp : 0<x := Nat.mul_pos (Nat.div_pos (by omega) K0) (by omega)
  omega

theorem global_high_rate {n K e A D : Nat} (K0 : 0<K)
    (density : 2*(10*K*K)≤e) (mass : e*A≤n*n) (donors : n≤(10*K)*D) :
    2*A≤(n/K+1)*D := by
  let M := 10*K*K
  have lhs : M*(2*A)≤n*n := by
    have h := Nat.le_trans (Nat.mul_le_mul_right A density) mass
    change (2*M)*A≤_ at h
    calc
      M*(2*A) = (2*M)*A := by ac_rfl
      _ ≤ n*n := h
  have rhs : n*n≤M*((n/K+1)*D) := by
    calc
      n*n ≤ (K*(n/K+1))*((10*K)*D) :=
        Nat.mul_le_mul (upper_succ_floor n K K0) donors
      _ = M*((n/K+1)*D) := by dsimp [M]; ac_rfl
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans lhs rhs)
    (by dsimp [M]; exact Nat.mul_pos (Nat.mul_pos (by decide) K0) K0)

set_option exponentiation.threshold 500 in
theorem native_low_cap {R n : Nat} (R0 : 0<R) (large : 2*lowDen R≤n) :
    (((lowTh R n+lowTh R n)+(lowTh R n+lowTh R n):Nat):Rat)≤
      (width n R:Rat)*gap (10^300) := by
  let q := BlockClass.blockQ R
  have q0 : 0<q := BlockClass.blockQ_pos R0
  have k0 : 0<lowDen R := Nat.mul_pos (by decide) q0
  have small : 2*q≤2*lowDen R := by
    unfold lowDen
    have h : q≤10^304*q := Nat.le_mul_of_pos_left _ (by decide)
    omega
  have twice : 2*(2*q)≤2*lowDen R := by
    change 2*(2*q)≤2*(10^304*q)
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right q (by decide : 2*2≤2*10^304)
  have nd := Nat.div_mul_le_self n (lowDen R)
  have wide : n≤2*q*width n R := by
    have hb := lower_floor n (2*q) (by omega) (Nat.le_trans twice large)
    change n≤2*q*(2*(n/(2*q)))
    calc
      n ≤ 2*(2*q)*(n/(2*q)) := hb
      _ = 2*q*(2*(n/(2*q))) := by ac_rfl
  have credit : (10^304)*q*(lowTh R n)≤2*q*width n R := by
    have h : lowTh R n*lowDen R≤n := nd
    exact Nat.le_trans (by simpa only [lowDen,Nat.mul_comm] using h) wide
  have cancel : (10^304)*(lowTh R n)≤2*width n R := by
    apply Nat.le_of_mul_le_mul_left _ q0
    simpa only [Nat.mul_assoc,Nat.mul_comm q (10^304),Nat.mul_comm q 2] using
      (show q*((10^304)*(lowTh R n))≤q*(2*width n R) from by
        calc
          q*((10^304)*(lowTh R n))=(10^304)*q*(lowTh R n) := by ac_rfl
          _ ≤ 2*q*width n R := credit
          _ = q*(2*width n R) := by ac_rfl)
  have integer : (10^300)*((lowTh R n+lowTh R n)+(lowTh R n+lowTh R n))≤width n R := by omega
  have rr := Rat.natCast_le_natCast.mpr integer
  rw [Rat.natCast_mul] at rr
  let X : Rat := ((lowTh R n+lowTh R n)+(lowTh R n+lowTh R n):Nat)
  let a : Rat := ((10^300:Nat):Rat)
  have p : 0<a := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  have ir := Rat.mul_le_mul_of_nonneg_right rr (Rat.le_of_lt (Rat.inv_pos.mpr p))
  have h : a*a⁻¹=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt p)
  change a*X*a⁻¹≤(width n R:Rat)*a⁻¹ at ir
  have eq : a*X*a⁻¹=X := by
    calc
      _ = X*(a*a⁻¹) := by rw [Rat.mul_comm a X,Rat.mul_assoc]
      _ = X := by rw [h,Rat.mul_one]
  rw [eq] at ir
  exact ir

end BHPT.SmallCore.Regular.Paper
