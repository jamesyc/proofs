module
public import BHPT.PathChestPotential

@[expose] public section

/-! Integer estimates for the exponential sequential potential.
The role of an exponential series is played by an eight-block
Bernoulli bound. No analysis library is needed. -/
namespace BHPT.PathCase.Monitor
open SmallCore

theorem unit_expand (d k : Nat) :
    (d+k)*d^k ≤ d*(d+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ,Nat.pow_succ,←Nat.add_assoc,Nat.add_mul,Nat.one_mul,
      ←Nat.mul_assoc,←Nat.mul_assoc d]
    rw [Nat.mul_add _ d 1,Nat.mul_one]
    apply Nat.add_le_add (Nat.mul_le_mul_right d ih)
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left d (Nat.pow_le_pow_left (by omega) k)

theorem unit_contract (d k : Nat) :
    d*(d+1)^k ≤ d*d^k + k*(d+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : d*(d+1)^(k+1) = d*(d+1)^k*d + (d+1)^k*d := by
      rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_add _ d 1,Nat.mul_one]
      ac_rfl
    rw [e,Nat.pow_succ,Nat.succ_mul,←Nat.mul_assoc,←Nat.add_assoc]
    have w : (d+1)^k*d ≤ (d+1)^(k+1) := by
      rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
    apply Nat.add_le_add _ w
    have h := Nat.mul_le_mul_right d ih
    rw [Nat.add_mul,Nat.mul_assoc k] at h
    exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left k w) _)

theorem blocks (d h : Nat) (hd : d = 8*h) (pos : 0 < h) :
    (d+1)^d ≤ 3*d^d := by
  have e := unit_contract d h
  have small : 7 * (d+1)^h ≤ 8*d^h := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [←Nat.mul_assoc,←Nat.mul_assoc h,Nat.mul_comm h 7,Nat.mul_comm h 8]
    rw [hd,Nat.mul_assoc,Nat.mul_assoc] at e
    rw [hd]
    simp only [Nat.mul_assoc]
    omega
  have k := Nat.pow_le_pow_left small 8
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,
      Nat.mul_comm h,←hd] at k
  have three : 8^8 ≤ (7:Nat)^8 * 3 := by decide
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (7:Nat)^8 by decide)
  rw [←Nat.mul_assoc]
  exact Nat.le_trans k (Nat.mul_le_mul_right _ three)

variable {α β τ : Type}

theorem expand_fees (d : Nat) (fee : τ → β → Nat) (t : τ) (todo : List β) :
    remaining d fee t todo * d^(mass todo (fee t)) ≤
    d^todo.length * (d+1)^(mass todo (fee t)) := by
  induction todo with
  | nil => simp [remaining,mass]
  | cons z zs ih =>
    change ((d+fee t z)*remaining d fee t zs)*d^(fee t z+mass zs (fee t)) ≤
      d^(zs.length+1)*(d+1)^(fee t z+mass zs (fee t))
    rw [Nat.pow_add,Nat.pow_add (d+1),Nat.pow_succ d]
    have h := Nat.mul_le_mul (unit_expand d (fee t z)) ih
    calc
      _ = ((d+fee t z)*d^(fee t z))*(remaining d fee t zs*d^(mass zs (fee t))) := by ac_rfl
      _ ≤ (d*(d+1)^(fee t z))*(d^zs.length*(d+1)^(mass zs (fee t))) := h
      _ = _ := by ac_rfl

theorem cost_bound {d h q : Nat} (hd : d = 8*h) (pos : 0 < h)
    (fee : τ → β → Nat) (t : τ) (todo : List β)
    (quota : mass todo (fee t) ≤ d*q) :
    remaining d fee t todo ≤ 3^q*d^todo.length := by
  have pd : 0 < d := by omega
  have h₁ := Nat.mul_le_mul (expand_fees d fee t todo)
    (Nat.pow_le_pow_left (show d ≤ d+1 by omega) (d*q - mass todo (fee t)))
  rw [Nat.mul_assoc,Nat.mul_assoc (d^todo.length),←Nat.pow_add,←Nat.pow_add,
      Nat.add_sub_of_le quota,Nat.pow_mul,Nat.pow_mul] at h₁
  have h₂ := Nat.pow_le_pow_left (blocks d h hd pos) q
  rw [Nat.mul_pow] at h₂
  have ok : 0 < (d^d)^q := Nat.pow_pos (Nat.pow_pos pd)
  apply Nat.le_of_mul_le_mul_right _ ok
  refine Nat.le_trans h₁ ?_
  rw [Nat.mul_comm (3^q),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h₂

theorem safe_start {d h q cap : Nat} (hd : d = 8*h) (pos : 0 < h)
    (alarm : τ → α → Bool) (fee : τ → β → Nat) (tests : List τ)
    (todo : List β) (quota : ∀ t ∈ tests, mass todo (fee t) ≤ d*q)
    (slots : 3^q * tests.length < 2^cap) :
    Safe alarm d fee tests cap todo [] := by
  have qbound (t : τ) (ht : t ∈ tests) :
      charge alarm d fee todo [] t ≤ 3^q*d^todo.length := by
    simpa [charge] using cost_bound hd pos fee t todo (quota t ht)
  have estimate : score alarm d fee tests todo [] ≤
      mass tests (fun _ => 3^q * d^todo.length) := DegreeLedger.sum_map_le _ _ _ qbound
  rw [mass_const,Nat.mul_right_comm] at estimate
  have pd : 0 < d := by omega
  exact Nat.lt_of_le_of_lt estimate (Nat.mul_lt_mul_of_pos_right slots (Nat.pow_pos pd))

end BHPT.PathCase.Monitor
