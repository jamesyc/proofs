module
public import BHPT.SmallCoreActualDispatchNumerics

@[expose] public section

namespace BHPT.SmallCore.Regular.Paper
open Layout Assisted
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n p : Nat}
  {β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

/-- The genuine residual bank has enough room for two different invoices:
the inherited donor tips and the entire future spread wave. Neither
invoice replaces the other or is counted as a fresh donor pool. -/
theorem actual_spread_tip_budget (b : farRate≤β) (sc : Scale n R δ)
    (big : 100*κ≤n) {old any : Nat} (oldCap : old≤4*n*Z.roster.debris.length)
    (wave : any≤Z.roster.debris.length) :
    old+4*n*any≤actualOldSlack n*(Z.restLabels.length/100) := by
  have bank : (2*10^108)*(Z.roster.debris.length+width n R)≤Z.restLabels.length := by
    apply Z.actual_rest_rate
    have r : ((2*10^108:Nat):Rat)*BlockClass.theta R≤5*farRate/8 := by decide +kernel
    exact Rat.le_trans r (by grind)
  have w := sc.wpos
  have d : 100≤Z.restLabels.length := by omega
  have deb : 10^108*(2*Z.roster.debris.length)≤Z.restLabels.length := by
    rw [←Nat.mul_assoc,Nat.mul_comm (10^108) 2]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) bank
  have lim := Layout.actual_tip_room (d:=κ) (by decide +kernel) big (by decide +kernel) d deb
  have spend := Nat.add_le_add oldCap (Nat.mul_le_mul_left (4*n) wave)
  have eq : 4*n*Z.roster.debris.length+4*n*Z.roster.debris.length=4*n*(2*Z.roster.debris.length) := by
    rw [show (2:Nat)=1+1 by decide,Nat.add_mul,Nat.one_mul,Nat.mul_add]
  rw [eq] at spend
  exact Nat.le_trans spend lim

theorem actual_far_pay_range (n : Nat) : n≤actualFarK n ∧ actualFarK n≤4*n := by
  have h := Nat.div_le_self n κ
  have ub : actualFarK n≤2*n := Nat.sub_le _ _
  unfold actualFarK at *
  omega

end BHPT.SmallCore.Regular.Paper
