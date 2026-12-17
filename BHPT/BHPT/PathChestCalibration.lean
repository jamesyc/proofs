module
public import BHPT.PathChestAssignment

@[expose] public section

/-! An arithmetic interface to the fourth-role theorem. Disjoint
row codegrees are tested on the entire guest set, not on a fifth
fixed name. No independent guest masks are postulated. -/

namespace BHPT.PathCase
open SmallCore

variable {b j u : Nat} {C : Chest b j}

/-- P/Q represents the product of the two open-slot densities.
The window 4000u is an integer scale on the typical number of
assignments available to one triangle. -/
structure Calibration (C : Chest b j) (u : Nat) where
  P : Nat
  Q : Nat
  low : Nat
  joint : Nat
  P_pos : 0 < P
  Q_pos : 0 < Q
  large : 0 < u
  size : b ≤ u*u
  degree : ∀ z, 3600*u*Q ≤ P*(C.jobs z).length
  side : ∀ s x, P*C.incidence s x ≤ 4020*u*Q
  triples : ∀ t : Triangle b, 3900*u ≤ (C.jobs t.z).countP (C.compat t) ∧
    (C.jobs t.z).countP (C.compat t) ≤ 4020*u
  four : ∀ (t : Triangle b) z, z ≠ t.x → z ≠ t.y → z ≠ t.z →
    48*Q*C.rowContact t z ≤ 4020*u*P
  simple : ∀ t, low ≤ (List.finRange j).countP (C.ready t)
  disjoint : ∀ t r : Triangle b,
    r.x ≠ t.x → r.x ≠ t.y → r.y ≠ t.x → r.y ≠ t.y →
    Rect.overlap C.ready (List.finRange j) t r ≤ joint
  first_error : 200*(P*P)*j ≤ 200*P*Q*low + 250*(P*P)*u
  pair_error : 100*(Q*Q)*joint ≤ 100*(P*P)*j + 250*(P*P)*u
  diagonal : 300*(Q*Q)*j ≤ 500000*(P*P)*(u*u)

theorem row_account {P Q u : Nat} (pp : 0 < P) (pq : 0 < Q) (up : 0 < u) :
    (4020*u*Q/P)*(4020*u*P/(48*Q)) + 3*(4020*u) ≤ (2000*u)*(180*u) := by
  let b := 4020*u*Q/P
  let c := 4020*u*P/(48*Q)
  have h : 48*(b*c) ≤ (4020*u)*(4020*u) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pp pq)
    have a : P*b ≤ 4020*u*Q := Nat.mul_div_le ..
    have w : 48*Q*c ≤ 4020*u*P := Nat.mul_div_le ..
    calc
      _ = P*b*(48*Q*c) := by ac_rfl
      _ ≤ (4020*u*Q)*(4020*u*P) := Nat.mul_le_mul a w
      _ = _ := by ac_rfl
  have square := Nat.mul_le_mul_left u (Nat.succ_le_of_lt up)
  rw [Nat.mul_one] at square
  change b*c + _ ≤ _
  rw [show 4020*u*(4020*u) = (4020*4020)*(u*u) by ac_rfl] at h
  rw [show 2000*u*(180*u) = (2000*180)*(u*u) by ac_rfl]
  omega

theorem col_account (u : Nat) :
    (4020*u)*(4020*u/48) ≤ (2000*u)*(180*u) := by
  have h := Nat.mul_le_mul_left (4020*u) (Nat.mul_div_le (4020*u) 48)
  rw [show 4020*u*(4020*u) = (4020*4020)*(u*u) by ac_rfl] at h
  rw [show 2000*u*(180*u) = (2000*180)*(u*u) by ac_rfl]
  rw [Nat.mul_left_comm (4020*u) 48] at h
  omega

namespace Calibration
variable (K : Calibration C u)

theorem variance :
    100*(K.Q*K.Q)*(K.joint*(1000*u)+3*j) + 100*(K.P*K.P)*(1000*u)*j ≤
    200*K.P*K.Q*(1000*u)*K.low + K.P*K.P*(1000*u)*(1000*u) := by
  have a := Nat.mul_le_mul_right (1000*u) K.first_error
  have b := Nat.mul_le_mul_right (1000*u) K.pair_error
  have c := K.diagonal
  grind

def scale (z : Fin b) : Rect.Scale u (C.jobs z).length (List.finRange j).length where
  P := K.P
  Q := K.Q
  low := K.low
  joint := K.joint
  u_pos := K.large
  P_pos := K.P_pos
  Q_pos := K.Q_pos
  minimum := K.degree z
  variance := by simp only [List.length_finRange]; exact K.variance

def masks : C.GuestTests u where
  scale := K.scale
  row := fun t => (K.triples t).1
  unary := fun _ t => K.simple t
  binary := fun _ t r => K.disjoint t r

def budgets : C.AlarmTests u where
  guest := K.masks
  positive := K.large
  width := K.size
  side := 4020*u*K.Q/K.P
  common := 4020*u*K.P/(48*K.Q)
  fibrePrice := 4020*u/48
  incident := fun s x => (Nat.le_div_iff_mul_le K.P_pos).mpr
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm ..)) (K.side s x))
  row_upper := fun t => (K.triples t).2
  four := fun t z hx hy hz =>
    (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) K.Q_pos)).mpr
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm ..)) (K.four t z hx hy hz))
  row_bank := row_account K.P_pos K.Q_pos K.large
  col_bank := col_account u

end Calibration

/-- Exactly the three projection estimates needed of the physical
selection. They impose no requirements on any not-yet-chosen guest. -/
structure Selected (C : Chest b j) (L : List (Triangle b)) (u : Nat) : Prop where
  physical : C.Physical L
  tasks : ∀ a ∈ C.pending, 3900*u ≤ (C.eligible L a).length ∧
    (C.eligible L a).length ≤ 4020*u
  sides : ∀ s g x, 48*L.countP (C.projection s g x) ≤ 4020*u

theorem Selected.asProjected {L : List (Triangle b)} (P : Selected C L u)
    (K : Calibration C u) : Chest.Projected K.budgets L where
  physical := P.physical
  fibre_lower := fun a h => (P.tasks a h).1
  fibre_upper := fun a h => (P.tasks a h).2
  side_upper := fun s g x => (Nat.le_div_iff_mul_le (by decide : 0 < 48)).mpr
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm ..)) (P.sides s g x))

theorem Selected.solve {L : List (Triangle b)} (P : Selected C L u)
    (K : Calibration C u) : C.Solved := (P.asProjected K).solve

theorem FStock.run_selection {S : SideLayout b} (F : FStock S j)
    (K : Calibration F.chest u) {L : List (Triangle b)} (P : Selected F.chest L u) :
    Nonempty F.PaidRuns :=
  F.realize (P.solve K)

end BHPT.PathCase
