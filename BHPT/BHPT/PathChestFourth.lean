module
public import BHPT.PathChestBounds

@[expose] public section

/-! Fourth-role theorem at concrete chest densities.  For a chest
of b paired labels, j guests and r requested paths per guest on
average, the mask-product density is P/Q.  All apparent fractions
are cross-multiplied finite tests, with an explicit threshold and no
chosen limit witness. -/
namespace BHPT.PathCase

variable {b j t P Q r H : Nat} {C : Chest b j}

/-- The ingredients from F.  Each mask count uses at most four
different physical labels in the guest-side test. -/
structure MaskCounts (C : Chest b j) (t P Q r H : Nat) : Prop where
  hierarchy : Bounds t P Q b j r H
  duties : ∀ z, Band H (j*r) b (C.jobs z).length
  side : ∀ s x, Band H (j*r) b (C.incidence s x)
  triples : ∀ v : Triangle b, Band H (P*j*r) (Q*b)
    ((C.jobs v.z).countP (C.compat v))
  four : ∀ (v : Triangle b) z, z ≠ v.x → z ≠ v.y → z ≠ v.z →
    Band H (P*j*r*r) (Q*b*b) (C.rowContact v z)
  simple : ∀ v, Band H (P*j) Q ((List.finRange j).countP (C.ready v))
  disjoint : ∀ v w : Triangle b,
    w.x ≠ v.x → w.x ≠ v.y → w.y ≠ v.x → w.y ≠ v.y →
    Band H (P*P*j) (Q*Q) (Rect.overlap C.ready (List.finRange j) v w)

/-- Projection estimates in their input scales. The upper bound
for an x or y role intentionally omits the additional density of its
opposite free site; indeed, all slot densities are at most one. -/
structure Rated (C : Chest b j) (D : List (Triangle b)) (P Q r : Nat) : Prop where
  physical : C.Physical D
  tasks : ∀ a ∈ C.pending,
    300*(P*j*r) ≤ 301*(Q*b*(C.eligible D a).length) ∧
    300*(Q*b*(C.eligible D a).length) ≤ 301*(P*j*r)
  sides : ∀ s g x, 300*(b*b*D.countP (C.projection s g x)) ≤ 301*(j*r*r)

def MaskCounts.calibrate (M : MaskCounts C t P Q r H) :
    Calibration C (maskUnit P Q b j r) :=
  let S := M.hierarchy.ledger
  { P := P
    Q := Q
    low := lowerNat H (P*j) Q
    joint := upperNat H (P*P*j) (Q*Q)
    P_pos := M.hierarchy.Ppos
    Q_pos := M.hierarchy.Qpos
    large := Nat.lt_of_lt_of_le (by decide) S.unit_floor
    size := S.u_size
    degree := fun z => (S.side_scaled (M.duties z)).1
    side := fun s x => (S.side_scaled (M.side s x)).2
    triples := fun v => S.triple_window ((M.triples v).weak S.accuracy).1
      ((M.triples v).weak S.accuracy).2
    four := fun v z hx hy hz => S.four_window (M.four v z hx hy hz)
    simple := fun v => (M.simple v).lower_bound
      (Nat.lt_of_lt_of_le (by decide) S.accuracy) M.hierarchy.Qpos
    disjoint := fun v w a b c d => (M.disjoint v w a b c d).upper_bound
      (Nat.lt_of_lt_of_le (by decide) S.accuracy) (Nat.mul_pos M.hierarchy.Qpos M.hierarchy.Qpos)
    first_error := S.low_gap
    pair_error := S.joint_gap
    diagonal := by have h := S.diagonal; grind }

theorem Rated.selected {D : List (Triangle b)} (R : Rated C D P Q r)
    (K : Bounds t P Q b j r H) : Selected C D (maskUnit P Q b j r) where
  physical := R.physical
  tasks := fun a h => K.ledger.triple_window (R.tasks a h).1 (R.tasks a h).2
  sides := fun s g x => K.ledger.pair_window (R.sides s g x)

/-- Finite fourth-role assignment theorem. In particular the output
is not an approximate matching or a fractional solution. -/
theorem fourth_role (M : MaskCounts C t P Q r H) {D : List (Triangle b)}
    (R : Rated C D P Q r) : C.Solved :=
  (R.selected M.hierarchy).solve M.calibrate

theorem FStock.fourth_runs {S : SideLayout b} (F : FStock S j)
    (M : MaskCounts F.chest t P Q r H) {D : List (Triangle b)}
    (R : Rated F.chest D P Q r) : Nonempty F.PaidRuns :=
  F.realize (fourth_role M R)

end BHPT.PathCase
