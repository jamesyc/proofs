module
public import BHPT.PathChestOpening

@[expose] public section

/-! Inverse-square dyadic accuracy. At successive restrictions
the normalized losses have summable size, rather than one fixed
absolute error repeated an unbounded number of times. The tail
proof uses only powers and integer dyadic logarithms. -/

namespace BHPT.PathCase.Engine
open Nibble

def shrinkCut (a : Nat) := 2^(1024*a)

theorem dyadic_index {n a : Nat} (ha : 1 ≤ a) (h : shrinkCut a ≤ n) :
    1024*a ≤ n.log2 ∧ 1024 ≤ n.log2 ∧ 1024 ≤ n := by
  have np : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) h
  have u := (Nat.le_log2 (Nat.ne_of_gt np)).mpr h
  have e := Nat.log2_le_self n
  omega

theorem log_nine (n : Nat) (h : 1024 ≤ n.log2) :
    n.log2^9 ≤ n := by
  let l := n.log2
  let k := l / 5
  have hl : 1024 ≤ l := h
  have high : 100 ≤ k := by unfold k; omega
  have low : l ≤ 10*k := by unfold k; omega
  have m := cube_below_binary (k-16)
  rw [Nat.sub_add_cancel (by omega : 16 ≤ k)] at m
  have step : l^2 ≤ k^3 := by
    have t := Nat.mul_le_mul_right (k*k) high
    calc
      l^2 ≤ (10*k)^2 := Nat.pow_le_pow_left low _
      _ = 100*(k*k) := by
        rw [Nat.mul_pow,Nat.pow_two k]
      _ ≤ k^3 := by rw [Nat.pow_succ,Nat.pow_two,Nat.mul_comm (k*k) k];exact t
  have np : n ≠ 0 := Nat.ne_of_gt
    (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide : 0 < 1024) h) (Nat.log2_le_self n))
  calc
    l^9 ≤ l^10 := Nat.pow_le_pow_right (by omega) (by decide)
    _ = (l^2)^5 := Nat.pow_mul l 2 5
    _ ≤ (2^k)^5 := Nat.pow_le_pow_left (Nat.le_trans step m) _
    _ = 2^(k*5) := (Nat.pow_mul ..).symm
    _ ≤ 2^l := Nat.pow_le_pow_right (by decide) (by unfold k; omega)
    _ ≤ n := Nat.log2_self_le np

def resolution (a n : Nat) := 8*a*(n.log2*n.log2)
def stepError (a n : Nat) : Rat := (resolution a n : Rat)⁻¹

variable {a n : Nat}

theorem positive_resolution (ha : 1 ≤ a) (h : shrinkCut a ≤ n) :
    0 < resolution a n := by
  have hp : 0 < n.log2 := Nat.lt_of_lt_of_le (by decide : 0 < 1024) (dyadic_index ha h).2.1
  exact Nat.mul_pos (Nat.mul_pos (by decide) ha) (Nat.mul_pos hp hp)

theorem err_pos (ha : 1 ≤ a) (h : shrinkCut a ≤ n) :
    0 < stepError a n :=
  Rat.inv_pos.mpr (Rat.natCast_pos.mpr (positive_resolution ha h))

theorem clock_size (ha : 1 ≤ a) (h : shrinkCut a ≤ n) :
    let m := dyadicOrder n 20 * resolution a n
    4*m ≤ n ∧ 8*m*m ≤ n := by
  let k := n.log2
  have w := dyadic_index ha h
  have ka : 1024*a ≤ k := w.1
  have hk : 1024 ≤ k := w.2.1
  let m := dyadicOrder n 20 * resolution a n
  have order : dyadicOrder n 20 ≤ 46*k := by
    change 23*(k+1) ≤ 46*k
    omega
  have bound : m ≤ k^4 := by
    calc
      m ≤ 46*k*(8*a*(k*k)) := Nat.mul_le_mul_right _ order
      _ = (368*a)*(k^3) := by
        rw [show (368:Nat) = 46*8 from rfl,Nat.pow_succ,Nat.pow_two];ac_rfl
      _ ≤ k*k^3 := Nat.mul_le_mul_right _ (by omega)
      _ = k^4 := (Nat.pow_add_one' ..).symm
  have limit : k^9 ≤ n := log_nine n hk
  constructor
  · calc
      4*m ≤ k*k^4 := Nat.mul_le_mul (by omega) bound
      _ = k^5 := (Nat.pow_add_one' ..).symm
      _ ≤ k^9 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ n := limit
  · calc
      8*m*m ≤ k*k^4*k^4 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) bound) bound
      _ = k^9 := by rw [← Nat.pow_add_one',← Nat.pow_add]
      _ ≤ n := limit

end BHPT.PathCase.Engine
