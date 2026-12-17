module
public import BHPT.SmallCoreSelectedLightJump

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout

theorem light_raw_upper {K μ stock : Nat} {mean : Rat}
    (big : 1000000≤K) (small : μ≤10009*K)
    (high : 3*stock≤K*μ+27*K)
    (bound : mean*((333*K/1000:Nat):Rat)≤(stock:Rat)) :
    mean≤(μ:Rat)+12*(K:Rat) := by
  let d := 333*K/1000
  have positive : 0<d := by unfold d;omega
  have lo : 99899*K≤300000*d := by unfold d;omega
  have x := Nat.mul_le_mul_right μ lo
  have y := Nat.mul_le_mul_right K lo
  have z := Nat.mul_le_mul_left K small
  have n := Nat.mul_le_mul_right K big
  simp only [Nat.mul_assoc] at x y
  rw [←Nat.mul_assoc,Nat.mul_comm K 10009,Nat.mul_assoc] at z
  have key : stock≤(μ+12*K)*d := by
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm μ d,Nat.mul_comm K d]
    omega
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr positive)
  apply Rat.le_trans bound
  simpa only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr key

theorem light_raw_lower {K μ stock loss : Nat} {mean : Rat}
    (big : 1000000≤K) (small : μ≤10009*K)
    (low : K*μ≤3*stock+27*K)
    (tiny : 1000*loss≤K*K)
    (bound : (stock:Rat)≤mean*((K/3+1:Nat):Rat)+(loss:Rat)) :
    (μ:Rat)-2*(K:Rat)≤mean := by
  let d := K/3+1
  have pos : 0<d := Nat.succ_pos _
  have a := Nat.mul_le_mul_right μ (show 3*d≤K+3 by unfold d;omega)
  have b := Nat.mul_le_mul_right K (show K≤3*d by unfold d;omega)
  have n := Nat.mul_le_mul_right K big
  rw [Nat.mul_assoc,Nat.add_mul K 3] at a
  rw [Nat.mul_assoc] at b
  have key : μ*d+loss≤stock+2*K*d := by
    rw [Nat.mul_assoc,Nat.mul_comm μ d,Nat.mul_comm K d]
    omega
  have cast : (μ:Rat)*(d:Rat)+(loss:Rat)≤(stock:Rat)+2*(K:Rat)*(d:Rat) := by
    simpa only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr key
  have step := Rat.le_trans cast ((Rat.add_le_add_right).mpr bound)
  rw [Rat.add_assoc, Rat.add_comm (loss:Rat),←Rat.add_assoc] at step
  have ready := Rat.add_le_add_right.mp step
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr pos)
  rw [Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul]
  apply (Rat.add_le_add_right (c:=2*(K:Rat)*(d:Rat))).mp
  rw [Rat.add_assoc,Rat.neg_add_cancel,Rat.add_zero]
  exact ready
end BHPT.SmallCore.Regular.Layout
