module
public import BHPT.PathChestLayerFloor

@[expose] public section

namespace BHPT.PathCase.Engine.Cascade
open Linear Round Vacancy Clear
variable {b k : Nat} {v : Data b} {I O Z : List (Fin b)} {p e d g r n m L a u f : Rat} {s : Scale}

/-! Convert the relative error margins to the integer capacities
of the labelled packing. Keep all ceilings; no limiting arguments
are needed at the bottom layer. -/

theorem multiply {w x y z : Rat} (wx : w ≤ x) (yz : y ≤ z)
    (y0 : 0 ≤ y) (x0 : 0 ≤ x) : w*y ≤ x*z :=
  Rat.le_trans (rt wx y0) (lt_scale yz x0)

theorem lease_times {F G : Rat} (u0 : 0 ≤ u) (h : Tariff k a L p) (f : 0 ≤ F)
    (first : L*F ≤ 5*(r*n)) (second : G ≤ 5*a*(r*n))
    (j0 : 0 ≤ r*n) (c : r*n ≤ a*u) :
    F*G ≤ u*u := by
  have m := rt h.large (show 0 ≤ u*u from Rat.mul_nonneg u0 u0)
  have n1 := multiply c c j0 (Rat.le_trans j0 c)
  have n2 := lt_scale n1 h.a0
  have p1 := lt_scale second (Rat.mul_nonneg h.L0 f)
  have p2 := rt first (Rat.mul_nonneg (show 0 ≤ 5*a by have := h.a0;grind) j0)
  have p3 := Rat.mul_nonneg h.a0 (Rat.mul_nonneg j0 j0)
  apply Rat.le_of_mul_le_mul_left _ h.Lp
  grind only

theorem lease_count (f g u : Nat) (up : 1 ≤ (u:Rat))
    (prod : (f:Rat)*(g:Rat) ≤ (u:Rat)*(u:Rat)) :
    2000*u+f*g ≤ (2000*u)*(100*u) := by
  apply Rat.natCast_le_natCast.mp
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
  have x := rt up (Rat.natCast_nonneg (a:=u))
  grind only

namespace Amounts
variable (h : Amounts k a L p r n m e g d)
include h

theorem leases :
    let t := unit (r*(p*n)) k
    2000*t+whole (r*r*n+(e+n*(2*g)))*whole (r*m+(e+m*g)) ≤ (2000*t)*(100*t) := by
  apply lease_count _ _ _ h.advance
  apply lease_times Rat.natCast_nonneg h.toTariff Rat.natCast_nonneg _ _ h.j0 h.ceiling
  · have q := Rat.mul_nonneg (Rat.mul_nonneg h.r0 h.r0) h.n0
    have u := Rat.mul_nonneg h.n0 (Rat.mul_nonneg (show (0:Rat) ≤ 2 by decide) h.g0)
    exact Rat.le_trans (lt_scale (ceil_below (Rat.add_nonneg q
      (Rat.add_nonneg h.e0 u))) h.L0) h.dual
  exact Rat.le_trans (ceil_below (Rat.add_nonneg (Rat.mul_nonneg h.r0 h.m0)
    (Rat.add_nonneg h.e0 (Rat.mul_nonneg h.m0 h.g0)))) h.fan

theorem orders :
    let t := (unit (r*(p*n)) k:Rat)
    n ≤ t*t ∧ m ≤ 2*(t*t) := by
  have c := h.ceiling
  have z := multiply c c h.j0 (Rat.le_trans h.j0 c)
  have m1 := h.size
  have x := rt h.minimum h.n0
  have y := rt h.large h.n0
  have u := lt_scale h.square_a (Rat.mul_nonneg h.a0 h.n0)
  have z1 : n ≤ a*n := by simpa using rt h.base h.n0
  have y1 := Rat.mul_nonneg h.a0 h.n0
  have y2 := Rat.mul_nonneg h.a0 y1
  have y3 := Rat.mul_nonneg h.a0 y2
  have pa : 0 < a*a := Rat.mul_pos (by have := h.base;grind) (by have := h.base;grind)
  constructor <;> apply Rat.le_of_mul_le_mul_left _ pa
  · grind only
  have z2 := lt_scale m1 (Rat.le_of_lt pa)
  grind only

end Amounts

end BHPT.PathCase.Engine.Cascade
