module
public import BHPT.PathChestDepthPrices

@[expose] public section

namespace BHPT.PathCase.Engine.Cascade
open Linear Round Vacancy Clear
variable {b k : Nat} {v : Data b} {I O Z : List (Fin b)} {p e d g r n m L a u f : Rat} {s : Scale}

namespace Price
variable {a : Nat}

theorem inverse (k a : Nat) :
    0 < (working k a:Rat)⁻¹ ∧ (working k a:Rat)⁻¹ ≤ 1 := by
  have w := Rat.natCast_pos.mpr (wp k a)
  have l := Rat.natCast_le_natCast.mpr (show 1 ≤ working k a from wp k a)
  rw [Rat.natCast_ofNat] at l
  refine ⟨Rat.inv_pos.mpr w,Rat.le_of_mul_le_mul_left ?_ w⟩
  rwa [Rat.mul_inv_cancel _ (Rat.ne_of_gt w),Rat.mul_one]

theorem rare (k : Nat) (ap : 6 ≤ a) :
    (ledger a:Rat) * reserve k a ≤ 1 := by
  rw [cancel k ap];exact (inverse k a).2

theorem minimum (k : Nat) (ap : 6 ≤ a) :
    (ledger a:Rat) ≤ reserve k a*(reserve k a*(plan k a).m) := by
  have f : ledger a*(denominator k a*denominator k a) ≤ (plan k a).m :=
    Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
  have g := Rat.natCast_le_natCast.mpr f
  rw [Rat.natCast_mul,Rat.natCast_mul] at g
  have z := Rat.le_of_lt (rp k ap)
  apply Rat.le_trans _ (lt_scale (lt_scale g z) z)
  rw [show reserve k a*(reserve k a*((ledger a:Rat)*(denominator k a*(denominator k a:Rat)))) =
    (ledger a:Rat)*(((denominator k a:Rat)*reserve k a)*((denominator k a:Rat)*reserve k a)) by
      grind, reserve_mul k ap,Rat.mul_one,Rat.mul_one]
  exact Rat.le_refl

theorem cost_price (h : Tariff k a (ledger a) p) (ap : 6 ≤ a) :
    0 < cost k a ∧ (ledger a:Rat)*cost k a*(2*(a:Rat)) ≤ reserve k a*reserve k a := by
  have pos := Rat.mul_pos h.Lp (show 0 < 2*(a:Rat) by have := h.base;grind)
  have e : cost k a*((ledger a:Rat)*(2*(a:Rat))) = reserve k a*reserve k a :=
    Rat.div_mul_cancel (Rat.ne_of_gt pos)
  constructor
  · apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt pos)
    rw [Rat.mul_zero,Rat.mul_comm _ (cost k a),e]
    exact Rat.mul_pos (rp k ap) (rp k ap)
  rw [show (ledger a:Rat)*cost k a*(2*(a:Rat)) =
    cost k a*((ledger a:Rat)*(2*(a:Rat))) by grind,e]
  exact Rat.le_refl

theorem fee_control (k a : Nat) :
    (ledger a:Rat)*(3*(working k a:Rat)⁻¹) ≤ 1 := by
  have z := Rat.natCast_le_natCast.mpr (working_big k a)
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at z
  have h := rt z (Rat.le_of_lt (inverse k a).1)
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (wp k a)))] at h
  grind only

theorem gap0 (k a : Nat) :
    0 ≤ levelGap k (working k a) :=
  gap_zero (Rat.mul_nonneg (by decide) (Rat.le_of_lt (inverse k a).1))
    (by rw [reciprocal_eq];exact Rat.natCast_nonneg)

theorem prices (k : Nat) (ap : 6 ≤ a) :
    (ledger a:Rat)*(plan k a).price ≤ reserve k a := by
  have p := (penalties (starts k a)).1
  rw [Rat.natCast_add,Rat.natCast_ofNat] at p
  have c : (ledger a:Rat)*levelGap k (working k a) ≤ 1 := by
    have z := gap0 k a
    unfold levelGap at *
    grind only
  have h := rt c (Rat.le_of_lt (rp k ap))
  change (ledger a:Rat)*(reserve k a*levelGap k (working k a)) ≤ reserve k a
  grind only

end Price

end BHPT.PathCase.Engine.Cascade
