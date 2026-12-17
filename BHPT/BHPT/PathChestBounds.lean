module
public import BHPT.PathChestScale

@[expose] public section

/-! Rounding and scale conversions with integral ratios. -/

namespace BHPT.PathCase

/-- Inclusive integer endpoints of a relative band. -/
def lowerNat (H A B : Nat) := ((H-1)*A)/(H*B)
def upperNat (H A B : Nat) := ((H+1)*A)/(H*B)

namespace Band
variable {H A B n : Nat}

theorem lower_bound (h : Band H A B n) (hp : 0 < H) (bp : 0 < B) :
    lowerNat H A B ≤ n := by
  have e := h.lower
  have f : (H-1)*A ≤ H*B*n := by
    rw [Nat.sub_mul,Nat.one_mul]
    omega
  exact Nat.le_trans (Nat.div_le_div_right f)
    (Nat.le_of_eq (Nat.mul_div_cancel_left n (Nat.mul_pos hp bp)))

theorem upper_bound (h : Band H A B n) (hp : 0 < H) (bp : 0 < B) :
    n ≤ upperNat H A B := by
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hp bp)).mpr
  rw [Nat.mul_comm n,Nat.add_mul,Nat.one_mul]
  exact h.upper

theorem weak (h : Band H A B n) (p : 16000 ≤ H) :
    300*A ≤ 301*(B*n) ∧ 300*(B*n) ≤ 301*A := by
  have lo := h.lower
  have hi := h.upper
  rw [Nat.mul_assoc] at lo hi
  have s := Nat.mul_le_mul_right (A-B*n) p
  have t := Nat.mul_le_mul_right (B*n-A) p
  rw [Nat.mul_sub H] at s t
  omega

end Band

/-- At a sufficiently accurate precision, the rounded integer
interval loses at most the chosen scale on either side. -/
theorem rounded_gap {H a U Q u : Nat} (hp : 0 < H) (qp : 0 < Q)
    (step : 4*Q ≤ a*u) (scale : 2*U ≤ H*u) :
    a*U ≤ Q*lowerNat H (a*U) Q + a*u ∧
    Q*upperNat H (a*U) Q ≤ a*U + a*u := by
  have d := Nat.mul_pos hp qp
  have lo : (H-1)*(a*U) < (lowerNat H (a*U) Q + 1)*(H*Q) :=
    (Nat.div_lt_iff_lt_mul d).mp (Nat.lt_succ_self _)
  rw [Nat.sub_mul,Nat.one_mul] at lo
  have ul : H*Q*upperNat H (a*U) Q ≤ (H+1)*(a*U) := Nat.mul_div_le ..
  have s := Nat.mul_le_mul_left a scale
  have t := Nat.mul_le_mul_left H step
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hp
    rw [Nat.add_mul,Nat.one_mul] at lo
    have h₁ : H*(a*U) ≤ (lowerNat H (a*U) Q)*(H*Q) + H*Q + a*U := by omega
    grind
  · apply Nat.le_of_mul_le_mul_left _ hp
    grind

namespace Bounds.Ledger
variable {t P Q b j r H u : Nat} (S : Bounds.Ledger t P Q b j r H u)

include S

theorem side_scaled {n : Nat} (est : Band H (j*r) b n) :
    3600*u*Q ≤ P*n ∧ P*n ≤ 4020*u*Q := by
  have ⟨x,y⟩ := est.weak S.accuracy
  have lo := Nat.mul_le_mul_left P x
  have hi := Nat.mul_le_mul_left P y
  have down := S.mean_low
  have up := S.mean_high
  constructor <;> apply Nat.le_of_mul_le_mul_left _ S.positive <;> grind

theorem triple_window {n : Nat}
    (lo : 300*(P*j*r) ≤ 301*(Q*b*n)) (hi : 300*(Q*b*n) ≤ 301*(P*j*r)) :
    3900*u ≤ n ∧ n ≤ 4020*u := by
  have down := S.mean_low
  have up := S.mean_high
  have h := Nat.mul_pos S.params.Qpos S.positive
  constructor <;> apply Nat.le_of_mul_le_mul_left _ h <;> grind

theorem pair_window {n : Nat}
    (hi : 300*(b*b*n) ≤ 301*(j*r*r)) : 48*n ≤ 4020*u := by
  have a := Nat.mul_le_mul_left P hi
  have k := Nat.mul_le_mul_right r S.mean_high
  have sparse := Nat.mul_le_mul_left (4004*u*b) S.params.sparse
  have bp := S.positive
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos S.params.Ppos (Nat.mul_pos bp bp))
  grind

theorem four_window {n : Nat} (est : Band H (P*j*r*r) (Q*b*b) n) :
    48*Q*n ≤ 4020*u*P := by
  have hi := (est.weak S.accuracy).2
  have k := Nat.mul_le_mul_right r S.mean_high
  have sparse := Nat.mul_le_mul_left (4004*u*b) S.params.sparse
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos S.positive S.positive)
  grind

theorem low_gap :
    200*(P*P)*j ≤ 200*P*Q*lowerNat H (P*j) Q + 250*(P*P)*u := by
  have hp := S.accuracy
  have e := Nat.mul_le_mul_left P
    (rounded_gap (by omega : 0 < H) S.params.Qpos S.indiv' S.scale).1
  grind

theorem joint_gap :
    100*(Q*Q)*upperNat H (P*P*j) (Q*Q) ≤ 100*(P*P)*j + 250*(P*P)*u := by
  have hp := S.accuracy
  have e := (rounded_gap (by omega : 0 < H)
    (Nat.mul_pos S.params.Qpos S.params.Qpos) S.indiv S.scale).2
  grind

end Bounds.Ledger

end BHPT.PathCase
