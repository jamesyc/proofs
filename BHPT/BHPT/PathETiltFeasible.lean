module
public import BHPT.PathEFixedScale

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {c d k b : Nat} (U : Orders c d k)

/-- The signed tilt is feasible for the original opening orders.
Its base centre is adjusted by the actual pending D jobs before
taking any error bound. -/
theorem tilt_paid_roster (large : U.threshold≤b) {t : Nat}
    (Nlarge : 32*(U.v*U.v)≤hostOrder b)
    (tNear : U.short b*U.rows b≤t+2*hostOrder b)
    {E : Rat} (e : E≤(hostOrder b:Rat)^2/(1600*((U.v:Rat)*(U.v:Rat)))) :
    E+((U.middle b:Rat)*(U.pending b:Rat))/4≤(t:Rat)/50 := by
  let N := hostOrder b
  let v := U.v*U.v
  let H := U.rows b
  have rowLow := (U.stocks large).duties
  rw [(U.row_sizes large).2.2.2.2.2] at rowLow
  have sq := Nat.mul_le_mul rowLow rowLow
  rw [show (2*U.v*H)*(2*U.v*H)=4*v*(H*H) by
    unfold H v
    rw [show (4:Nat)=2*2 by decide];ac_rfl] at sq
  have two := Nat.mul_le_mul_right H (U.row_sizes large).2.2.2.1
  have h := Nat.mul_le_mul_left (4*v) two
  have k := Nat.mul_le_mul_left (8*v) tNear
  have f := Nat.mul_le_mul_right N Nlarge
  rw [show (4*v)*(2*U.short b*H)=(8*v)*(U.short b*H) by
    unfold H v; rw [show (8:Nat)=4*2 by decide];ac_rfl] at h
  rw [Nat.mul_add] at k
  have loss : (8*v)*(2*N)=(16*v)*N := by rw [show (16:Nat)=8*2 by decide];ac_rfl
  change 8*v*(U.short b*H)≤8*v*t+8*v*(2*N) at k
  rw [loss] at k
  change N*N≤4*v*(H*H) at sq
  change 4*v*(H*H)≤8*v*(U.short b*H) at h
  change (32*v)*N≤N*N at f
  have eq : (32*v)*N=2*((16*v)*N) := by rw [show (32:Nat)=2*16 by decide,Nat.mul_assoc 2 16 v,Nat.mul_assoc 2 (16*v) N]
  rw [eq] at f
  have goal : N*N≤16*v*t := by
    have x := Nat.le_trans sq (Nat.le_trans h k)
    have y := show 16*v*t=2*(8*v*t) from by rw [show (16:Nat)=2*8 by decide,Nat.mul_assoc 2 8 v,Nat.mul_assoc 2 (8*v) t]
    omega
  have vi : (0:Rat)<(v:Rat) := Rat.natCast_pos.mpr (Nat.mul_pos U.positive.2.1 U.positive.2.1)
  have Ecap : E≤(t:Rat)/100 := by
    have m := Rat.natCast_le_natCast.mpr goal
    simp only [Rat.natCast_mul,Rat.natCast_ofNat] at m
    have d : 0<1600*(v:Rat) := Rat.mul_pos (by decide +kernel) vi
    have e' : E≤(N:Rat)^2/(1600*(v:Rat)) := by simpa only [N,v,Rat.natCast_mul] using e
    have u := Rat.mul_le_mul_of_nonneg_right e' (Rat.le_of_lt d)
    change E*(1600*(v:Rat))≤((N:Rat)^2/(1600*(v:Rat)))*(1600*(v:Rat)) at u
    rw [Rat.div_mul_cancel (Rat.ne_of_gt d)] at u
    apply Rat.le_of_mul_le_mul_right _ d
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.div_def] at *
    grind only
  have t2 : H*H≤4*t := by
    have q := Nat.le_trans f goal
    rw [show 2*((16*v)*N)=(16*v)*(2*N) by ac_rfl] at q
    have v0 : 0<16*v := Nat.mul_pos (by decide) (Nat.mul_pos U.positive.2.1 U.positive.2.1)
    have tn := Nat.le_of_mul_le_mul_left q v0
    have rel := Nat.mul_le_mul_right H (U.row_sizes large).2.2.2.1
    rw [Nat.mul_assoc] at rel
    change U.rows b*H≤2*(U.short b*H) at rel
    change U.short b*H≤t+2*N at tNear
    change H*H≤2*(U.short b*H) at rel
    omega
  have j := (U.rounds b).2.1
  have q : U.pending b≤H := Nat.sub_le _ _
  have r := Nat.mul_le_mul j q
  have e' : 20000*(U.middle b*U.pending b)≤4*t := by
    rw [←Nat.mul_assoc]
    exact Nat.le_trans r t2
  have m := Rat.natCast_le_natCast.mpr e'
  simp only [Rat.natCast_mul,Rat.natCast_ofNat,Rat.div_def] at *
  have tn := Rat.natCast_nonneg (a:=t)
  grind only

end BHPT.PathCase.StageG.Orders
