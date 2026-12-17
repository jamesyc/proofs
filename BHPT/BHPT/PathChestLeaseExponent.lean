module
public import BHPT.PathChestLeaseLedger

@[expose] public section

namespace BHPT.PathCase.Engine.Cascade
open Linear Round Vacancy Clear
variable {b k : Nat} {v : Data b} {I O Z : List (Fin b)} {p e d g r n m L a u f : Rat} {s : Scale}

theorem exponential (n m t : Nat) (tp : 1 ≤ t) (f : n ≤ t*t) (g : m ≤ 2*(t*t)) :
    6*m*n < 2^(100*t) := by
  have lt : t ≤ 2^t := Nat.le_of_lt Nat.lt_two_pow_self
  have h := Nat.mul_le_mul lt lt
  calc
    6*m*n ≤ 6*(2*(2^t*2^t))*(2^t*2^t) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_trans g (Nat.mul_le_mul_left _ h)))
        (Nat.le_trans f h)
    _ = 12*((2^t*2^t)*(2^t*2^t)) := by
      rw [← Nat.mul_assoc 6 2,show 6*2=12 by decide,Nat.mul_assoc]
    _ < 2^4*((2^t*2^t)*(2^t*2^t)) := Nat.mul_lt_mul_of_pos_right
      (by decide) (by
        have q : 0 < 2^t := Nat.pow_pos (by decide)
        exact Nat.mul_pos (Nat.mul_pos q q) (Nat.mul_pos q q))
    _ ≤ 2^(100*t) := by
      simp only [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Amounts.count_monitors {n m : Nat}
    (h : Amounts k a L p r n m e g d) :
    6*m*n < 2^(100*unit (r*(p*n)) k) := by
  apply exponential
  · apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_ofNat]
    exact h.advance
  · apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul]
    exact h.orders.1
  · apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat]
    exact h.orders.2

theorem Amounts.supply (h : Amounts k a L v.p v.ρ (mass v.I) (mass v.O) e g d)
    (s : Z ⊆ v.I) (z : a*mass Z ≤ 2*mass v.I) :
    Supply v Z e g d k :=
  ⟨h.floor,s,h.bank_n (mass0 _) z,h.leases,h.count_monitors⟩

theorem Amounts.carry (h : Amounts k a L p r n m e g d)
    (gap : L*r + f ≤ d) :
    16*(2*(r*m+(e+m*g)))*(2*a) + f*n ≤ d*n := by
  have t := rt h.outer_cost h.a0
  have z := rt h.L_aa h.j0
  have j := Rat.mul_nonneg h.a0 (Rat.mul_nonneg h.a0 h.j0)
  have y := rt gap h.n0
  grind only

end BHPT.PathCase.Engine.Cascade
