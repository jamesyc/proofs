module
public import ErdosPosa.Density

@[expose] public section
namespace ErdosPosa

private theorem exp_mono {x y : Nat} (h : x ≤ y) : 2^x ≤ 2^y :=
  Nat.pow_le_pow_right (by decide) h

private theorem small_factor_le_pow (x : Nat) (hx : 16 ≤ x) : 512*(x+1) ≤ 2^x := by
  induction x with
  | zero => omega
  | succ x ih =>
    by_cases h : 16 ≤ x
    · rw [Nat.pow_succ]
      have hp := ih h
      omega
    · have he : x = 15 := by omega
      subst x
      decide

/-- If j=64k+remainder and k≥128, the polynomial losses in the
radius and expansion are bounded by a small fractional power of 2^k. -/
theorem dyadic_index_upper {j k : Nat} (hk : k = j/64) (hlarge : 128 ≤ k) :
    j+1 ≤ 2^(k/8) := by
  exact Nat.le_trans (by omega) (small_factor_le_pow (k/8) (by omega))

/-- The seed set of size 2^(38k) survives deletion of the previous
clusters (at most 2^(37k) vertices). -/
theorem cluster_seed_budget {j k W : Nat} (hk : k = j/64) (hlarge : 128 ≤ k)
    (hW : W ≤ 2^(37*k)) : 2*(768*(j+1))*W ≤ 2^(38*k) := by
  have hu := dyadic_index_upper hk hlarge
  have hp : 1536 ≤ 2^11 := by decide
  have hh := Nat.mul_le_mul (Nat.mul_le_mul hp hu) hW
  have hE : 11+(k/8)+37*k ≤ 38*k := by omega
  have hb := exp_mono hE
  rw [Nat.pow_add 2 (11+(k/8)),Nat.pow_add 2 11 (k/8)] at hb
  exact Nat.le_trans (by simpa only [← Nat.mul_assoc] using hh) hb

/-- At most 2^(24k) pair routes are retained. Their vertex set leaves
enough seed mass in each cluster of size 2^(25k) to regrow the ball. -/
theorem cluster_route_budget {j k R W : Nat} (hk : k = j/64) (hlarge : 128 ≤ k)
    (hR : R ≤ 1536*(j+1)^2) (hW : W ≤ 2^(24*k)*(2*R+1)) :
    4*(768*(j+1))*W ≤ 2^(25*k) := by
  have hu := dyadic_index_upper hk hlarge
  have hJ : 1 ≤ (j+1)^2 := Nat.pow_pos (by omega)
  have hr : 2*R+1 ≤ 4096*(j+1)^2 := by omega
  have hC : 3072 ≤ 2^12 := by decide
  have hD : 4096 = 2^12 := by decide
  have hx := Nat.pow_le_pow_left hu 2
  rw [← Nat.pow_mul] at hx
  have hf : 2*R+1 ≤ 2^(12+(k/8)*2) := by
    rw [Nat.pow_add,← hD]
    exact Nat.le_trans hr (Nat.mul_le_mul_left _ hx)
  have hterm := Nat.mul_le_mul (Nat.mul_le_mul hC hu) (Nat.le_trans hW
    (Nat.mul_le_mul_left _ hf))
  have he : 12+(k/8)+(24*k+(12+(k/8)*2)) ≤ 25*k := by omega
  have hp := exp_mono he
  rw [Nat.pow_add 2 (12+(k/8)),Nat.pow_add 2 12 (k/8),Nat.pow_add 2 (24*k)] at hp
  exact Nat.le_trans (by simpa only [← Nat.mul_assoc] using hterm) hp

/-- Enough room for a seed of size 2^(38k) outside the old cluster set. -/
theorem room_for_seed {m k W : Nat} (hm : 2^(64*k) ≤ m) (hk : 0 < k)
    (hW : W ≤ 2^(37*k)) : 2^(38*k)+W ≤ m := by
  have h₁ := exp_mono (show 37*k ≤ 38*k by omega)
  have h₂ := exp_mono (show 38*k+1 ≤ 64*k by omega)
  rw [Nat.pow_succ] at h₂
  omega

/-- Count of common intersecting balls when the local threshold is
2^(63k) and the number of clusters is 2^(12k). -/
theorem abundance_of_common_balls {m k t : Nat} (hk : 64 ≤ 11*k)
    (hm : m < 2^(64*(k+1)))
    (mass : (2^(12*k))*(2^(63*k)) < m*t) : 2^(11*k-64) < t := by
  have hbase : 2^(64*(k+1))*2^(11*k-64) = 2^(12*k)*2^(63*k) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  by_cases hb : t ≤ 2^(11*k-64)
  · have hcontr := Nat.mul_le_mul (Nat.le_of_lt hm) hb
    rw [hbase] at hcontr
    omega
  · exact Nat.lt_of_not_ge hb

/-- A sufficiently large dyadic block index supplies the 4r+1 routed
centers of the separator proof, without asymptotic notation. -/
theorem enough_routed_centers {r k t : Nat} (hr : 0 < r)
    (hk : 67+r.log2 ≤ 11*k) (ht : 2^(11*k-64) < t) : 4*r+1 ≤ t := by
  have hlt : r < 2^(r.log2+1) := (Nat.log2_lt (by omega)).mp (by omega)
  have hpow := exp_mono (show 2+(r.log2+1) ≤ 11*k-64 by omega)
  rw [Nat.pow_add] at hpow
  have hmul := Nat.mul_le_mul_left 4 (Nat.le_of_lt hlt)
  exact Nat.lt_of_le_of_lt (Nat.le_trans hmul hpow) ht

end ErdosPosa
