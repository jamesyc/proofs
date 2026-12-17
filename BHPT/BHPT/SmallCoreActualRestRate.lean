module
public import BHPT.SmallCoreSpecialRealize

@[expose] public section

/-! The exceptional weighted scheduler spends genuine residual donors,
not the entire dedicated/high bank. The estimates use the same debris
roster and the same width that enter the regular layout. -/
namespace BHPT.SmallCore.Regular
namespace Layout
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

theorem actual_rest_rate (a : Nat) (room : (a:Rat)*BlockClass.theta R≤5*β/8) :
    a*(Z.roster.debris.length+width n R)≤Z.restLabels.length := by
  have t := Rat.mul_le_mul_of_nonneg_left Z.roster.small (Rat.natCast_nonneg (a:=a))
  rw [←Rat.mul_assoc] at t
  have u := Rat.mul_le_mul_of_nonneg_right room (Rat.natCast_nonneg (a:=n))
  have v := Z.chosen.low
  have z := Z.bank.left
  rw [restLabels,List.length_map]
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul]
  exact Rat.le_trans t (Rat.le_trans u (by grind))

private theorem twice_floor {n d : Nat} (pos : 0<d) (big : d≤n) :
    n≤2*d*(n/d) := by
  have j := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (n/d))
  have b := Nat.div_pos big pos
  have u := Nat.mul_le_mul_right d (show n/d+1≤2*(n/d) by omega)
  exact Nat.le_trans (Nat.le_of_lt j) (Nat.le_trans u (Nat.le_of_eq (by ac_rfl)))

theorem actual_tip_room {n d T W : Nat} (dp : 0<d) (dn : 100*d≤n)
    (dlo : d≤3*10^100) (w : 100≤W) (rate : 10^108*T≤W) :
    4*n*T≤n/(100*d)*(W/100) := by
  have a := twice_floor (Nat.mul_pos (by decide : 0<100) dp) dn
  have b := twice_floor (by decide : 0<100) w
  have room : (4*(2*(100*d)))*T≤W/100 := by
    have coef : 2*100*(4*(2*(100*d)))≤10^108 := by omega
    have l := Nat.le_trans (Nat.mul_le_mul_right T coef) (Nat.le_trans rate b)
    rw [Nat.mul_assoc (2*100)] at l
    exact Nat.le_of_mul_le_mul_left l (by decide)
  calc
    _ ≤ 4*(2*(100*d)*(n/(100*d)))*T := Nat.mul_le_mul_right T (Nat.mul_le_mul_left 4 a)
    _ = n/(100*d)*((4*(2*(100*d)))*T) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ room

end Layout

namespace Paper
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n p : Nat}
  {β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

set_option maxRecDepth 4000 in
theorem actual_rest_margin (b : farRate≤β) :
    10^108*(Z.roster.debris.length+width n R)≤Z.restLabels.length := by
  apply Z.actual_rest_rate
  have r : ((10^108:Nat):Rat)*BlockClass.theta R≤5*farRate/8 := by decide +kernel
  exact Rat.le_trans r (by grind)

theorem actual_rest_tip_margin (b : farRate≤β) (sc : Scale n R δ)
    {d : Nat} (dp : 0<d) (dn : 100*d≤n) (dlo : d≤3*10^100) :
    4*n*Z.roster.debris.length≤n/(100*d)*(Z.restLabels.length/100) := by
  have rate := actual_rest_margin Z b
  have w := sc.wpos
  exact Layout.actual_tip_room dp dn dlo (by omega) (by omega)

end Paper
end BHPT.SmallCore.Regular
