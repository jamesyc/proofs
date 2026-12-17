module
public import BHPT.SmallCoreMaskWideJoint

@[expose] public section

/-! The tested intersection order is allowed to grow with original
order. The cutoff here does not depend on a fixed input order k. -/
namespace BHPT.SmallCore.MaskCoins.Wide

theorem logarithm_mono {a c : Nat} (h : a≤c) : a.log2≤c.log2 := by
  by_cases az : a=0
  · simp [az]
  · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le az) h)

theorem growing_linear_power (a : Nat) (large : 20≤a) : 640*(a+4)≤2^a := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases base : a+1=20
    · change 640*(a+1+4)≤2^(a+1)
      rw [base]
      decide
    · have prev := ih (by omega)
      rw [Nat.pow_succ]
      omega

def growingLocalCutoff (d : Nat) : Nat := max (2^(2^20)) (2^(8*(d.log2+1)))

theorem threshold_of_growingOrder (d q k : Nat)
    (qLarge : growingLocalCutoff d≤q) (rank : k≤8*(q.log2.log2+4)) : threshold d k≤q := by
  have wide : 2^(2^20)≤q := Nat.le_trans (Nat.le_max_left _ _) qLarge
  have q0 : q≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) wide)
  have x := (Nat.le_log2 q0).mpr wide
  have x0 : q.log2≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) x)
  have a : 20≤q.log2.log2 := (Nat.le_log2 x0).mpr x
  have lin := growing_linear_power _ a
  have top := Nat.log2_self_le x0
  have w : 8*(10*k)≤q.log2 := by omega
  have first : 8*50≤q.log2 := Nat.le_trans (by decide : 8*50≤2^20) x
  have dBound : 8*(d.log2+1)≤q.log2 :=
    (Nat.le_log2 q0).mpr (Nat.le_trans (Nat.le_max_right _ _) qLarge)
  apply (Nat.le_log2 q0).mp
  change 8*max 50 (max (d.log2+1) (10*k))≤q.log2
  have dOrK : 8*max (d.log2+1) (10*k)≤q.log2 := by
    by_cases h : d.log2+1≤10*k
    · simpa only [Nat.max_eq_right h] using w
    · simpa only [Nat.max_eq_left (by omega : 10*k≤d.log2+1)] using dBound
  by_cases h : 50≤max (d.log2+1) (10*k)
  · simpa only [Nat.max_eq_right h] using dOrK
  · simpa only [Nat.max_eq_left (by omega : max (d.log2+1) (10*k)≤50)] using first

theorem one_pool_floor (n Q q L : Nat) (Q0 : 0<Q)
    (order : 44*Q*(L+1)≤n) (cells : 2*(n/(2*Q))≤22*q) : L≤q := by
  let z := 2*Q
  have z0 : 0<z := by unfold z; omega
  have coarse : z*(22*(L+1))≤n := by
    calc
      _=(44*Q)*(L+1) := by
        unfold z
        calc
          _=(2*22)*Q*(L+1) := by ac_rfl
          _=_ := rfl
      _≤n := order
  have h : 22*(L+1)≤n/z := (Nat.le_div_iff_mul_le z0).mpr (Nat.mul_comm _ _ ▸ coarse)
  change 2*(n/z)≤22*q at cells
  omega

theorem original_order_le_square (n Q q : Nat) (Q0 : 0<Q) (qLarge : 44*Q≤q)
    (cells : 2*(n/(2*Q))≤22*q) : n≤q*q := by
  let z := 2*Q
  have z0 : 0<z := by unfold z; omega
  have q0 : 0<q := by omega
  have quotient : n/z≤11*q := by
    change 2*(n/z)≤22*q at cells
    omega
  have fee := Nat.mul_le_mul_left z quotient
  have rem := Nat.mod_lt n z0
  have e := Nat.mod_add_div n z
  have lower : n<z*(11*q+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  have room := Nat.mul_le_mul_left z (show 11*q+1≤12*q by omega)
  have half : z*12≤q := by
    have eq : z*12=24*Q := by unfold z; rw [Nat.mul_comm _ 12,←Nat.mul_assoc]
    rw [eq]
    omega
  have hi := Nat.mul_le_mul_right q half
  rw [Nat.mul_assoc] at hi
  exact Nat.le_trans (Nat.le_trans (Nat.le_of_lt lower) room) hi

theorem loglog_square {n q : Nat} (q0 : 0<q) (h : n≤q*q) :
    n.log2.log2≤q.log2.log2+2 := by
  let t := q.log2
  let a := t.log2
  have qt : q<2^(t+1) := Nat.lt_log2_self
  have c : q*q<2^(t+1)*2^(t+1) := by
    have one := Nat.mul_lt_mul_of_pos_right qt q0
    have two := Nat.mul_lt_mul_of_pos_left qt (Nat.pow_pos (by decide) : 0<(2:Nat)^(t+1))
    exact Nat.lt_trans one two
  rw [←Nat.pow_add] at c
  have nlt := Nat.lt_of_le_of_lt h c
  have bound : n.log2≤2*(t+1) := by
    by_cases nz : n=0
    · simp [nz]
    · apply Nat.le_of_not_gt
      intro bad
      have s : (t+1)+(t+1)≤n.log2 := by omega
      have hn := (Nat.le_log2 nz).mp s
      omega
  have up : t+1≤2^(a+1) := Nat.succ_le_of_lt Nat.lt_log2_self
  have eq : 2*(2^(a+1))=2^(a+2) := by rw [Nat.pow_succ _ (a+1),Nat.mul_comm]
  have h₂ := Nat.mul_le_mul_left 2 up
  rw [eq] at h₂
  have mono := logarithm_mono (Nat.le_trans bound h₂)
  rw [Nat.log2_two_pow] at mono
  exact mono

def originalGrowingOrder (d Q : Nat) : Nat :=
  44*Q*(max (44*Q) (growingLocalCutoff d)+1)

theorem actual_growing_pool_mask {b q : Nat} (W : WeightBook b) (small : b≤22*q)
    (d Q n k : Nat) (d0 : 0<d) (Q0 : 0<Q) (order : originalGrowingOrder d Q≤n)
    (cells : 2*(n/(2*Q))≤22*q) (rank : k≤8*(n.log2.log2+2)) :
    ∃ ω∈Coins.outcomes (tape b q), BasicMasks W sigma (slack q d) (project ω) ∧
      ∀ I : List (Fin b),I.length=k→I.Nodup→commonCount I (project ω)≤2*(q:Rat)*sigma^k := by
  have all : max (44*Q) (growingLocalCutoff d)≤q := one_pool_floor n Q q _ Q0 order cells
  have b1 := Nat.le_trans (Nat.le_max_left _ _) all
  have q0 : 0<q := by omega
  have lg := loglog_square q0 (original_order_le_square n Q q Q0 b1 cells)
  have kB : k≤8*(q.log2.log2+4) := by omega
  have b2 := Nat.le_trans (Nat.le_max_right _ _) all
  exact actual_mask_and_intersection W small (threshold_of_growingOrder d q k b2 kB) d0

end BHPT.SmallCore.MaskCoins.Wide
