module
public import BHPT.PathChestDepthChecks

@[expose] public section

namespace BHPT.PathCase.Engine.Cascade
open Linear Round Vacancy Clear
variable {b k : Nat} {v : Data b} {I O Z : List (Fin b)} {p e d g r n m L a u f : Rat} {s : Scale}

namespace Price
variable {a : Nat}

theorem product_room (h : Tariff k a (ledger a) p) (ap : 6 ≤ a) :
    (initial k a:Rat)⁻¹ ≤ (working k a:Rat)⁻¹ ∧
    2*(initial k a:Rat)⁻¹ ≤ reserve k a*(3*(working k a:Rat)⁻¹) ∧
    (ledger a:Rat)*reserve k a+2*(initial k a:Rat)⁻¹ ≤ 3*(working k a:Rat)⁻¹ := by
  have h0 := Rat.le_of_lt (inverse k a).1
  have z := rp k ap
  have l := rt h.big (Rat.le_of_lt z)
  have e := rare k ap
  have small : reserve k a ≤ 1 := by grind only
  have i := rt small h0
  have j := Rat.mul_nonneg (Rat.le_of_lt z) h0
  rw [first_inverse k ap,cancel k ap]
  exact ⟨by grind only,by grind only,by grind only⟩

theorem plain (pos : 0 < k) (ap : 6 ≤ a) (ak : 12000*k*k*k ≤ a)
    (hp : 0 ≤ p ∧ p ≤ 1) (thick : 1 ≤ (k:Rat)*p) :
    Plain (plan k a) p := by
  have h := tariff pos ap ak hp thick
  have c := cost_price h ap
  have y := product_room h ap
  have wide : sweepCut k (cost k a) ≤ (plan k a).m :=
    Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)
  have m0 : 0 < (plan k a).m := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le
    (show 0 < 65536 by decide) (Nat.le_max_left ..)) wide
  exact ⟨h,ap,m0,starts k a,wide,rp k ap,c.1,
    lt_scale y.1 (show 0 ≤ (3:Rat) by decide),y.2.1,y.2.2,
    rare k ap,Rat.mul_nonneg (Rat.le_of_lt (rp k ap)) (gap0 k a),
    Rat.mul_nonneg (by decide) (Rat.le_of_lt (inverse k a).1),
    minimum k ap,c.2,prices k ap,fee_control k a⟩

theorem calibrated (pos : 0 < k) (ap : 6 ≤ a) (ak : 12000*k*k*k ≤ a)
    (hp : 0 ≤ p ∧ p ≤ 1) (thick : 1 ≤ (k:Rat)*p) :
    (plan k a).Calibrated p :=
  (plain pos ap ak hp thick).calibrate

theorem first_bound (k : Nat) (ap : 6 ≤ a) :
    2*k^8 ≤ initial k a := by
  have h := (precision_basic (starts k a)).2
  have z := Nat.mul_le_mul_left (working k a)
    (show 1 ≤ denominator k a from denom_pos k ap)
  rw [Nat.mul_one] at z
  unfold initial
  omega

end Price

end BHPT.PathCase.Engine.Cascade
