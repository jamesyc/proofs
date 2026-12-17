module
public import BHPT.PathChestFirstList

@[expose] public section

namespace BHPT.PathCase.Engine.Cascade
open Linear Round Vacancy Clear
variable {b k : Nat} {v : Data b} {I O Z : List (Fin b)} {p e d g r n m L a u f : Rat} {s : Scale}

/-! Pure numerical ledger for the downward iteration. We use a
single large multiplier L throughout, with margin at least 1000
times the cube of the ratio between consecutive levels. -/

theorem rt {x y z : Rat} (h : x ≤ y) (k : 0 ≤ z) : x*z ≤ y*z :=
  Rat.mul_le_mul_of_nonneg_right h k

theorem lt_scale {x y z : Rat} (h : x ≤ y) (k : 0 ≤ z) : z*x ≤ z*y :=
  Rat.mul_le_mul_of_nonneg_left h k

structure Tariff (k : Nat) (a L p : Rat) : Prop where
  positive : 0 < k
  base : 1 ≤ a
  growth : 12000*(k:Rat)*k*k ≤ a
  large : 1000*a*a*a ≤ L
  density : 0 ≤ p ∧ p ≤ 1
  thick : 1 ≤ (k:Rat)*p

namespace Tariff
variable (h : Tariff k a L p)
include h

theorem k_one : 1 ≤ (k:Rat) := by
  have x := Rat.natCast_le_natCast.mpr (show 1 ≤ k from h.positive)
  rwa [Rat.natCast_ofNat] at x

theorem a0 : 0 ≤ a := Rat.le_trans (by decide) h.base

theorem square : 12000*(k:Rat)*k ≤ a := by
  have e := rt h.k_one (Rat.natCast_nonneg (a:=k))
  have f := rt e (Rat.natCast_nonneg (a:=k))
  have g := h.growth
  grind only

theorem square_a : a ≤ a*a := by simpa using rt h.base h.a0

theorem L_aa : 1000*a*a ≤ L := by
  have n := rt h.square_a h.a0
  have j := h.large
  grind only

theorem L_a : 1000*a ≤ L := by
  have e := h.square_a
  have z := h.L_aa
  grind only

theorem big : 1000 ≤ L := by have := h.L_a;have := h.base;grind
theorem Lp : 0 < L := by have := h.big;grind
theorem L0 : 0 ≤ L := Rat.le_of_lt h.Lp

theorem thick_square : 1 ≤ (k:Rat)*k*(p*p) := by
  have thin := h.thick
  have s := rt thin (show 0 ≤ (k:Rat)*p by grind)
  grind only

theorem ample_density : 10 ≤ L*(p*p) := by
  have h0 := h.density.1
  have p0 := Rat.mul_nonneg h0 h0
  have l := rt h.L_a p0
  have r := rt h.square p0
  have q := h.thick_square
  grind only

theorem width_lower (n0 : 0 ≤ n) (r0 : 0 ≤ r) :
    r*n ≤ a*stepWidth (r*(p*n)) k := by
  have k0 := Rat.natCast_pos.mpr h.positive
  have vp : 0 < 12000*(k:Rat) := by grind
  have w : stepWidth (r*(p*n)) k * (12000*(k:Rat)) = r*(p*n) :=
    Rat.div_mul_cancel (Rat.ne_of_gt vp)
  have z := rt h.thick (Rat.mul_nonneg r0 n0)
  have i := lt_scale z (show 0 ≤ 12000*(k:Rat) by grind)
  have j := rt h.square (Rat.mul_nonneg r0 (Rat.mul_nonneg h.density.1 n0))
  apply Rat.le_of_mul_le_mul_right _ vp
  rw [Rat.mul_assoc a,w]
  grind only

end Tariff

end BHPT.PathCase.Engine.Cascade
