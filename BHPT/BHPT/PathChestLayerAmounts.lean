module
public import BHPT.PathChestTariff

@[expose] public section

namespace BHPT.PathCase.Engine.Cascade
open Linear Round Vacancy Clear
variable {b k : Nat} {v : Data b} {I O Z : List (Fin b)} {p e d g r n m L a u f : Rat} {s : Scale}

/-! All estimates below are scaled by the *current* inner order n.
The unused-neighbour tolerances are first order, the two-hole
estimates second order, in r. -/

structure Amounts (k : Nat) (a L p r n m e g d : Rat) : Prop
    extends Tariff k a L p where
  rpos : 0 < r
  rare : L*r ≤ 1
  minimum : L ≤ r*(r*n)
  size : m ≤ 2*a*n
  n0 : 0 ≤ n
  m0 : 0 ≤ m
  e0 : 0 ≤ e
  g0 : 0 ≤ g
  d0 : 0 ≤ d
  count : L*e ≤ r*(r*n)
  fee : L*g ≤ r
  tol : L*d ≤ 1

namespace Amounts
variable (h : Amounts k a L p r n m e g d)
include h

theorem r0 : 0 ≤ r := Rat.le_of_lt h.rpos
theorem thin : 2*r ≤ 1 := by
  have j := rt h.big h.r0
  have s := h.rare
  have b := h.r0
  grind only
theorem r1 : r ≤ 1 := by have := h.thin;grind

theorem j0 : 0 ≤ r*n := Rat.mul_nonneg h.r0 h.n0

theorem joint : r*(r*n) ≤ r*n := by simpa using rt h.r1 h.j0
theorem large_n : L ≤ r*n := Rat.le_trans h.minimum h.joint
theorem visible : 1 ≤ r*n := Rat.le_trans (by have := h.big;grind) h.large_n
theorem entry : L*e ≤ r*n := Rat.le_trans h.count h.joint

theorem debit : L*(e+e+(e+n*g+r*(d*n))+1) ≤ 6*(r*n) := by
  have x := h.entry
  have y := rt h.fee h.n0
  have z := rt h.tol h.j0
  have b := h.large_n
  grind only

theorem dual : L*(r*r*n + (e+n*(2*g))+1) ≤ 5*(r*n) := by
  have x := h.entry
  have y := rt h.fee h.n0
  have z := rt h.rare h.j0
  have b := h.large_n
  grind only

theorem discount : g ≤ r := by
  have x := rt h.big h.g0
  have y := h.fee
  have z := h.g0
  grind only

theorem one_count : e+1 ≤ r*n := by
  have g := h.entry
  have z := h.large_n
  have e0 := h.e0
  have a := rt h.big e0
  have u := h.big
  grind only

theorem fan : r*m+(e+m*g)+1 ≤ 5*a*(r*n) := by
  have y := lt_scale h.discount h.m0
  have z := lt_scale h.size h.r0
  have c := h.one_count
  have q := rt h.base h.j0
  grind only

theorem outer_cost : 2*(r*m+(e+m*g)) ≤ 10*a*(r*n) := by
  have := h.fan
  grind only

theorem inner_room :
    e+e+(e+n*(3*r*g)+r*r*(d*n)) < r*r*(p^2*n) := by
  have w := h.count
  have g := rt h.fee h.j0
  have u := rt h.tol (Rat.mul_nonneg h.r0 h.j0)
  have z := rt h.ample_density (Rat.mul_nonneg h.r0 h.j0)
  have sz := h.minimum
  have cl := h.big
  apply Rat.lt_of_mul_lt_mul_left _ h.L0
  rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
  grind only

end Amounts

end BHPT.PathCase.Engine.Cascade
