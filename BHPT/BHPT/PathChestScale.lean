module
public import BHPT.PathChestCalibration

@[expose] public section

/-! Closed integer scales for a fourth-role assignment.
The reciprocal parameter t is common to d6, j/b and the slot
product P/Q. It can be made larger without changing a selected graph. -/

namespace BHPT.PathCase

def maskCutoff (t : Nat) := (8000*t*t*t*t)^2
def maskPrecision (t : Nat) := 16000*t*t*t
def maskUnit (P Q b j r : Nat) := (P*j*r)/(4000*(Q*b))

/-- Gaps at relative precision 1/H, scaled by the denominator B.
Counts and bounds are natural numbers throughout. -/
structure Band (H A B n : Nat) : Prop where
  lower : H*A ≤ H*B*n + A
  upper : H*B*n ≤ H*A + A

/-- The coarse hierarchy used by the mask part of Stage G. -/
structure Bounds (t P Q b j r H : Nat) : Prop where
  tpos : 0 < t
  Ppos : 0 < P
  Qpos : 0 < Q
  guests : j ≤ b
  guest_floor : b ≤ t*j
  rows_floor : b ≤ t*r
  slots_floor : Q ≤ t*P
  sparse : 48*Q*r ≤ P*b
  size : maskCutoff t ≤ b
  precision : maskPrecision t ≤ H

namespace Bounds
variable {t P Q b j r H : Nat} (B : Bounds t P Q b j r H)

structure Ledger (t P Q b j r H u : Nat) : Prop where
  params : Bounds t P Q b j r H
  positive : 0 < b
  accuracy : 16000 ≤ H
  unit_floor : 1000 ≤ u
  u_size : b ≤ u*u
  mean_low : 4000*u*(Q*b) ≤ P*j*r
  mean_high : P*j*r ≤ 4004*u*(Q*b)
  scale : 2*j ≤ H*u
  diagonal : Q*Q*j ≤ (P*P)*(u*u)
  indiv : 4*(Q*Q) ≤ P*P*u
  indiv' : 4*Q ≤ P*u

include B in
theorem ledger : Ledger t P Q b j r H (maskUnit P Q b j r) := by
  let w := 8000*t*t*t
  let u := maskUnit P Q b j r
  have tp := B.tpos
  have p := B.Ppos
  have q := B.Qpos
  have wt : 8000 ≤ w := by
    have a := Nat.mul_le_mul_left 8000 tp
    have c := Nat.mul_le_mul_left (8000*t) tp
    have e := Nat.mul_le_mul_left (8000*t*t) tp
    simp only [Nat.mul_one] at a c e
    unfold w
    omega
  have sz : (w*t)*(w*t) ≤ b := by simpa [maskCutoff,w,Nat.pow_two] using B.size
  have w1 : w ≤ w*t := by simpa using Nat.mul_le_mul_left w tp
  have wb : w ≤ b := Nat.le_trans w1 (Nat.le_trans
    (by simpa using Nat.mul_le_mul_left (w*t) (show 1 ≤ w*t by omega)) sz)
  have bp : 0 < b := by omega
  have wp : 0 < w := by omega
  have hp : 2*w ≤ H := by
    have h := B.precision
    rw [show 2*w = maskPrecision t by unfold w maskPrecision; grind]
    exact h
  have den : 0 < 4000*(Q*b) := Nat.mul_pos (by decide) (Nat.mul_pos q bp)
  have down : 4000*u*(Q*b) ≤ P*j*r := by
    rw [Nat.mul_right_comm 4000]
    exact Nat.mul_div_le _ _
  have up : P*j*r < 4000*(Q*b)*(u+1) := by
    rw [Nat.mul_comm (4000*(Q*b)) (u+1)]
    exact (Nat.div_lt_iff_lt_mul den).mp (Nat.lt_succ_self u)
  have d : b*(Q*b) ≤ (P*j*r)*(t*t*t) := by
    have h := Nat.mul_le_mul B.guest_floor (Nat.mul_le_mul B.slots_floor B.rows_floor)
    apply Nat.le_trans h
    exact Nat.le_of_eq (by ac_rfl)
  have cap : b ≤ 4000*(t*t*t)*(u+1) := by
    have e := Nat.mul_le_mul_right (t*t*t) (Nat.le_of_lt up)
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos q bp)
    refine Nat.le_trans d (Nat.le_trans e ?_)
    exact Nat.le_of_eq (by ac_rfl)
  have ub : b ≤ w*u := by
    rw [show w = 2*(4000*(t*t*t)) by unfold w; grind] at wb ⊢
    rw [Nat.mul_add,Nat.mul_one] at cap
    rw [Nat.mul_assoc]
    omega
  have wu : w*(t*t) ≤ u := by
    apply Nat.le_of_mul_le_mul_left _ wp
    have h := Nat.le_trans sz ub
    rw [show w*t*(w*t) = w*(w*(t*t)) by ac_rfl] at h
    exact h
  have tt : 1 ≤ t*t := Nat.mul_pos tp tp
  have tw : t ≤ t*t := by simpa using Nat.mul_le_mul_left t tp
  have uf : w ≤ u := Nat.le_trans (by simpa using Nat.mul_le_mul_left w tt) wu
  have iv : 4*(t*t) ≤ u :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 4 ≤ w)) wu
  have bup : b ≤ u*u := Nat.le_trans ub (Nat.mul_le_mul_right u uf)
  have jup := Nat.le_trans B.guests ub
  have qr := Nat.mul_le_mul B.slots_floor B.slots_floor
  rw [show t*P*(t*P) = P*P*(t*t) by ac_rfl] at qr
  refine ⟨B,bp,by omega,by omega,bup,down,?_,?_,?_,?_,?_⟩
  · apply Nat.le_trans (Nat.le_of_lt up)
    rw [Nat.mul_right_comm 4000]
    apply Nat.mul_le_mul_right
    omega
  · have h := Nat.mul_le_mul_left 2 jup
    rw [←Nat.mul_assoc] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right u hp)
  · apply Nat.le_trans (Nat.mul_le_mul qr jup)
    have e := Nat.mul_le_mul_left (P*P*u) wu
    calc
      _ = (P*P*u)*(w*(t*t)) := by ac_rfl
      _ ≤ (P*P*u)*u := e
      _ = _ := by ac_rfl
  · apply Nat.le_trans (Nat.mul_le_mul_left 4 qr)
    rw [Nat.mul_left_comm 4]
    exact Nat.mul_le_mul_left _ iv
  · apply Nat.le_trans (Nat.mul_le_mul_left 4 B.slots_floor)
    rw [←Nat.mul_assoc,Nat.mul_comm _ P]
    exact Nat.mul_le_mul_left P (by omega)

end Bounds

end BHPT.PathCase
