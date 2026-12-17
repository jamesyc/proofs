module
public import BHPT.PathCEFixedRooms

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {c d k b : Nat} (U : Orders c d k)

def poolAmpEdge (i j : Nat) : Rat :=
  (12*(U.u:Rat))^i*(8*((U.v:Rat)*(U.v:Rat)))^j

theorem poolAmpEdge_unit (i j : Nat) : 1≤U.poolAmpEdge i j := by
  have u := Rat.natCast_le_natCast.mpr (show 1≤U.u from U.positive.1)
  have v := Rat.natCast_le_natCast.mpr (show 1≤U.v from U.positive.2.1)
  change (1:Rat)≤(U.v:Rat) at v
  have ru : (1:Rat)≤12*(U.u:Rat) := by grind only
  have v0 := Rat.natCast_nonneg (a:=U.v)
  have vv := Rat.mul_le_mul_of_nonneg_right v v0
  rw [Rat.one_mul] at vv
  have v2 := Rat.le_trans v vv
  have sv := Rat.mul_le_mul_of_nonneg_left v2 (by decide +kernel : (0:Rat)≤8)
  rw [Rat.mul_one] at sv
  have un := scale_power_mono (by decide +kernel : (0:Rat)≤1) ru i
  have vn := scale_power_mono (by decide +kernel : (0:Rat)≤1) (Rat.le_trans (by decide +kernel : (1:Rat)≤8) sv) j
  have one (j : Nat) : (1:Rat)^j=1 := by
    induction j with
    | zero => rfl
    | succ j ih=>rw [Rat.pow_succ,ih,Rat.one_mul]
  rw [one] at un vn
  have y := Rat.mul_le_mul_of_nonneg_right un (Rat.le_trans (by decide +kernel) vn)
  rw [Rat.one_mul] at y
  exact Rat.le_trans vn y

theorem pool_lower_from_free (large : U.threshold≤b) {l w : Rat}
    (l0 : 1/2≤l) (w0 : U.beforeFree b*(b:Rat)≤w) :
    (hostOrder b:Rat)≤(12*(U.u:Rat))*(l*w) := by
  have S0 : 0≤U.beforeFree b := Rat.le_of_lt (U.beforeFree_pos large)
  have W0 : 0≤w := Rat.le_trans (Rat.mul_nonneg S0 Rat.natCast_nonneg) w0
  have lN := Rat.mul_le_mul_of_nonneg_right l0 W0
  have W := Rat.mul_le_mul_of_nonneg_left w0 (by decide +kernel : (0:Rat)≤1/2)
  have hw := Rat.le_trans W lN
  have out := Rat.mul_le_mul_of_nonneg_left hw (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤12) (Rat.natCast_nonneg (a:=U.u)))
  have lower := U.beforeFree_lower large
  have room := Rat.mul_le_mul_of_nonneg_left lower (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤2) (Rat.natCast_nonneg (a:=U.u)))
  rw [U.freeFloor_normalized] at room
  have n := show (hostOrder b:Rat)≤3*(b:Rat) from by
    have q : hostOrder b≤3*b := by
      have bp : 0<b := (U.armNominal large).bn
      unfold hostOrder
      omega
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr q
  have eq : (12*(U.u:Rat))*((1/2)*(U.beforeFree b*(b:Rat))) =
      (3*(b:Rat))*((2*(U.u:Rat))*U.beforeFree b) := by
    simp only [Rat.div_def]
    grind only
  rw [eq] at out
  have p := Rat.mul_le_mul_of_nonneg_left room
    (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤3) (Rat.natCast_nonneg (a:=b)))
  rw [Rat.mul_one] at p
  exact Rat.le_trans n (Rat.le_trans p out)

theorem amp_density_paid (large : U.threshold≤b) :
    1≤8*((U.v:Rat)*(U.v:Rat))*U.paidDensity large := by
  have l := Rat.mul_le_mul_of_nonneg_right (U.arm_survival_unit large).1.1
    (Rat.le_of_lt (U.path_density_unit large).1)
  have h := U.physicalDensity_floor large
  have p := Rat.mul_le_mul_of_nonneg_left l (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤8)
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=U.v)) (Rat.natCast_nonneg (a:=U.v))))
  change 8*((U.v:Rat)*(U.v:Rat))*((999/1000)*U.physicalDensity b)≤_ at p
  have z : (1:Rat)≤8*((U.v:Rat)*(U.v:Rat))*((999/1000)*U.physicalDensity b) := by
    simp only [Rat.div_def] at *; grind only
  exact Rat.le_trans z p

theorem arm_weight_lower (large : U.threshold≤b) :
    U.beforeFree b*(b:Rat)≤(U.armNominal large).weight := by
  let M := U.armNominal large
  have np : 0<hostOrder b := by unfold hostOrder; omega
  have a : M.openFinal*(hostOrder b:Rat)=((U.slack b+2*U.pending b:Nat):Rat) := ratio_value np
  have d : U.beforeFree b*(hostOrder b:Rat)=(U.slack b:Rat) := ratio_value np
  have z : U.beforeFree b≤M.openFinal := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr np)
    rw [a,d]
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
    have q := Rat.natCast_nonneg (a:=U.pending b)
    grind only
  have t := M.terminal_nonneg
  have s := M.fn
  have m := Rat.mul_le_mul_of_nonneg_right z (Rat.natCast_nonneg (a:=b))
  change _≤2*(b:Rat)*M.vacancy
  have f := Rat.natCast_nonneg (a:=b)
  have pq : 0≤M.terminal*(b:Rat) := Rat.mul_nonneg t f
  have s1 : 0≤M.openFinal*(b:Rat) := Rat.mul_nonneg (Rat.le_of_lt s) f
  exact Rat.le_trans m (by unfold Arm.Nominal.vacancy; grind only)

theorem arm_amplifier (large : U.threshold≤b) {l : Rat} (l0 : 1/2≤l) :
    (((hostOrder b)^3:Nat):Rat)≤U.poolAmpEdge 3 4*
      (l^3*((U.armNominal large).weight^3*(U.physicalDensity b)^4)) := by
  have h := U.amp_density_paid large
  have a := Rat.mul_le_mul_of_nonneg_left (U.paidDensity_unit large).2
    (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤8)
      (Rat.mul_nonneg (Rat.natCast_nonneg (a:=U.v)) (Rat.natCast_nonneg (a:=U.v))))
  exact fixed_pressure_amp (U.pool_lower_from_free large l0 (U.arm_weight_lower large))
    (Rat.le_trans h a) _ _

theorem e_amplifier (large : U.threshold≤b) {l w : Rat} (l0 : 1/2≤l)
    (w0 : U.beforeFree b*(b:Rat)≤w) :
    (((hostOrder b)^6:Nat):Rat)≤U.poolAmpEdge 6 7*
      (l^6*(w^6*(U.paidDensity large)^7)) :=
  fixed_pressure_amp (U.pool_lower_from_free large l0 w0) (U.amp_density_paid large) _ _

end BHPT.PathCase.StageG.Orders
