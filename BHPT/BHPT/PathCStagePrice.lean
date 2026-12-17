module
public import BHPT.PathCGuardScale

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge TerminalMoments

theorem crop_radius_priced {b : Nat} {e : Rat}
    (r : (oddRadius (hostOrder b):Rat)≤e*(hostOrder b:Rat))
    (floor : 11≤e*(hostOrder b:Rat)) :
    radius (2*(2*cOccurrence b)) (11+6*cOccurrence b) (40*e*(hostOrder b:Rat))
      (e*(hostOrder b:Rat))≤200*e*(hostOrder b:Rat) := by
  have r' : (cOccurrence b:Rat)≤2*e*(hostOrder b:Rat) := by
    unfold cOccurrence
    rw [Rat.natCast_mul,Rat.natCast_ofNat]
    have t := Rat.mul_le_mul_of_nonneg_left r (by decide +kernel : (0:Rat)≤2)
    grind only
  unfold radius
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
  grind only

end BHPT.PathCase.StageG.CPanel

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge CPanel TerminalMoments
variable {c d k b : Nat} (U : Orders c d k)

theorem c_arm_supply (large : U.threshold≤b) {e : Rat}
    (r : (oddRadius (hostOrder b):Rat)≤e*(hostOrder b:Rat))
    (floor : 11≤e*(hostOrder b:Rat)) 
    (cheap : (4800:Rat)*e*((U.u:Rat)*(U.u:Rat))≤1) :
    (U.pending b:Rat)+radius (2*(2*cOccurrence b)) (11+6*cOccurrence b)
      (40*e*(hostOrder b:Rat)) (e*(hostOrder b:Rat))≤
      (U.armNominal large).prior*(U.armNominal large).prior*(b:Rat) := by
  let M := U.armNominal large
  let F := M.prior
  let bR := (b:Rat)
  let u := (U.u:Rat)
  have b0 : 0<b := M.bn
  have N : (hostOrder b:Rat)≤3*bR := by
    have q : hostOrder b≤3*b := by unfold hostOrder; omega
    simpa only [bR,Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr q
  have t1 := M.terminals
  have hp : M.terminal≤F^2/2 := U.terminal_small large
  have p1 := Rat.mul_le_mul_of_nonneg_right hp (Rat.natCast_nonneg (a:=b))
  change M.terminal*(M.b:Rat)≤F^2/2*bR at p1
  rw [t1] at p1
  have f1 : 1≤F*(2*u) := U.prior_floor large
  have f0 : 0≤F*(2*u) := Rat.mul_nonneg (Rat.le_of_lt M.prior_pos)
    (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤2) (Rat.natCast_nonneg (a:=U.u)))
  have w := Rat.mul_le_mul_of_nonneg_right f1 f0
  rw [Rat.one_mul] at w
  have sq := Rat.le_trans f1 w
  have h : 600*e≤F^2/2 := by
    have up : 0<u := Rat.natCast_pos.mpr U.positive.1
    have U0 : 0<8*(u*u) := Rat.mul_pos (by decide +kernel) (Rat.mul_pos up up)
    apply Rat.le_of_mul_le_mul_right _ U0
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.div_def]
    change 4800*e*(u*u)≤1 at cheap
    grind only
  have fee := crop_radius_priced r floor
  have e0 : 0≤e := by
    have np := Rat.natCast_pos.mpr (show 0<hostOrder b from by unfold hostOrder;omega)
    apply Rat.le_of_mul_le_mul_right _ np
    rw [Rat.zero_mul]
    grind only
  have lc := Rat.mul_le_mul_of_nonneg_left N
    (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤200) e0)
  have rhs := Rat.mul_le_mul_of_nonneg_right h (Rat.natCast_nonneg (a:=b))
  have m := Rat.le_trans fee lc
  have m' : 200*e*(3*bR)≤F^2/2*bR := Rat.le_trans (show 200*e*(3*bR)≤600*e*bR from by grind only) rhs
  have budget := rat_add_le p1 (Rat.le_trans m m')
  have e : F^2/2*bR+F^2/2*bR=F*F*bR := by
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.div_def]
    grind only
  rw [e] at budget
  exact budget

end BHPT.PathCase.StageG.Orders
