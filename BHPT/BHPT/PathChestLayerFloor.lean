module
public import BHPT.PathChestLayerAmounts

@[expose] public section

namespace BHPT.PathCase.Engine.Cascade
open Linear Round Vacancy Clear
variable {b k : Nat} {v : Data b} {I O Z : List (Fin b)} {p e d g r n m L a u f : Rat} {s : Scale}

namespace Amounts
variable (h : Amounts k a L p r n m e g d)
include h

theorem lower : r*n ≤ a*stepWidth (r*(p*n)) k :=
  h.toTariff.width_lower h.n0 h.r0

theorem rise : a ≤ stepWidth (r*(p*n)) k := by
  apply Rat.le_of_mul_le_mul_left _ (show 0 < a by have := h.base;grind)
  have c := h.large_n
  have a2 := h.L_aa
  have b := h.lower
  have lo := h.big
  grind only

theorem floor : Floor p (r*(p*n)) (e+e+(e+n*g+r*(d*n))) k := by
  have pn := Rat.mul_nonneg h.n0 h.g0
  have qn := Rat.mul_nonneg h.r0 (Rat.mul_nonneg h.d0 h.n0)
  have ep := h.e0
  have d0 : 0 ≤ e+e+(e+n*g+r*(d*n)) := by grind only
  refine ⟨h.density,h.thick,h.positive,d0,?_,?_⟩
  · have low := h.lower
    have lowerL := h.L_aa
    have lo := h.big
    have x := rt (show 6*a*a ≤ L by grind only) (show 0 ≤ e+e+(e+n*g+r*(d*n))+1 by grind only)
    have aa := h.base
    have j := h.debit
    have z : 1000*(k:Rat)*k ≤ a := by
      have c := h.square
      have ss := Rat.mul_nonneg (Rat.natCast_nonneg (a:=k)) (Rat.natCast_nonneg (a:=k))
      grind only
    apply Rat.le_trans (rt z (by grind only : 0 ≤ e+e+(e+n*g+r*(d*n))+1))
    apply Rat.le_of_mul_le_mul_left _ (by grind only : 0 < 6*a)
    grind only
  · have x := h.growth
    have z := h.rise
    have low := h.base
    grind only

theorem ceiling : r*n ≤ a*(unit (r*(p*n)) k : Rat) :=
  Rat.le_trans h.lower (lt_scale (ceil_above _) h.a0)

theorem advance : 1 ≤ (unit (r*(p*n)) k : Rat) :=
  Rat.le_trans h.base (Rat.le_trans h.rise (ceil_above _))

theorem bank_n {z : Rat} (z0 : 0 ≤ z) (small : a*z ≤ 2*n) :
    whole (r*z+(e+z*g)) ≤ 300*unit (r*(p*n)) k := by
  have w := ceil_below (Rat.add_nonneg (Rat.mul_nonneg h.r0 z0)
    (Rat.add_nonneg h.e0 (Rat.mul_nonneg z0 h.g0)))
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul,Rat.natCast_ofNat]
  apply Rat.le_of_mul_le_mul_left _ (by have := h.base;grind : 0 < a)
  have c := h.ceiling
  have b := lt_scale w h.a0
  have y := rt h.discount (Rat.mul_nonneg h.a0 z0)
  have x := rt small h.r0
  have q := h.entry
  have j := h.large_n
  have t := h.L_a
  have ac := rt t h.e0
  have l := h.j0
  grind only

end Amounts

end BHPT.PathCase.Engine.Cascade
