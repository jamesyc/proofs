module
public import BHPT.PathChestMenu

@[expose] public section

/-! Deterministic exponential potential for the sequential choice of
one matching per fibre. The invariant is an integer inequality:
it holds **before** a matching menu is chosen, so later menus may
depend on the full previous choices. No independence assumption. -/
namespace BHPT.PathCase
open SmallCore

namespace Monitor

variable {α β τ : Type}

def remaining (d : Nat) (fee : τ → β → Nat) (t : τ) (todo : List β) : Nat :=
  (todo.map fun z => d + fee t z).prod

theorem remaining_lower (d : Nat) (fee : τ → β → Nat) (t : τ) (todo : List β) :
    d ^ todo.length ≤ remaining d fee t todo := by
  induction todo with
  | nil => simp [remaining]
  | cons z zs ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul (Nat.le_add_right _ _) ih

def charge (alarm : τ → α → Bool) (d : Nat) (fee : τ → β → Nat)
    (todo : List β) (D : List α) (t : τ) : Nat :=
  2 ^ D.countP (alarm t) * remaining d fee t todo

def score (alarm : τ → α → Bool) (d : Nat) (fee : τ → β → Nat)
    (tests : List τ) (todo : List β) (D : List α) : Nat :=
  mass tests (charge alarm d fee todo D)

def Safe (alarm : τ → α → Bool) (d : Nat) (fee : τ → β → Nat)
    (tests : List τ) (cap : Nat) (todo : List β) (D : List α) : Prop :=
  score alarm d fee tests todo D < 2 ^ cap * d ^ todo.length

theorem mass_at (L : List α) (f : α → Nat) {a : α} (h : a ∈ L) :
    f a ≤ mass L f := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    change _ ≤ f x + mass xs f
    rcases List.mem_cons.mp h with rfl | ha
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih ha) (Nat.le_add_left _ _)

theorem interchange (L : List α) (K : List τ) (f : α → τ → Nat) :
    mass L (fun a => mass K (f a)) = mass K (fun t => mass L (fun a => f a t)) := by
  induction L with
  | nil =>
    change 0 = mass K (fun _ => 0)
    simp [mass_const]
  | cons x xs ih =>
    change mass K (f x) + mass xs (fun a => mass K (f a)) =
      mass K (fun t => f x t + mass xs (fun a => f a t))
    rw [ih,mass_add]

theorem Safe.below {alarm : τ → α → Bool} {d : Nat} {fee : τ → β → Nat}
    {tests : List τ} {cap : Nat} {todo : List β} {D : List α}
    (h : Safe alarm d fee tests cap todo D) {t : τ} (ht : t ∈ tests) :
    D.countP (alarm t) < cap := by
  apply Nat.lt_of_not_ge
  intro hcap
  have w := Nat.mul_le_mul (Nat.pow_le_pow_right (n:=2) (by decide) hcap)
    (remaining_lower d fee t todo)
  exact Nat.not_le_of_gt h (Nat.le_trans w (mass_at tests (charge alarm d fee todo D) ht))

theorem menu_charge (alarm : τ → α → Bool) (d : Nat) (fee : τ → β → Nat)
    (t : τ) (z : β) (todo : List β) (D : List α) (menu : List (List α))
    (size : menu.length = d)
    (single : ∀ E ∈ menu, E.countP (alarm t) ≤ 1)
    (spread : menu.flatten.countP (alarm t) ≤ fee t z) :
    mass menu (fun E => charge alarm d fee todo (D++E) t) ≤
      charge alarm d fee (z::todo) D t := by
  let a := charge alarm d fee todo D t
  have step (E : List α) (he : E ∈ menu) :
      charge alarm d fee todo (D++E) t ≤ a * (1 + E.countP (alarm t)) := by
    have one := single E he
    unfold a charge
    rw [List.countP_append,Nat.pow_add]
    rcases (show E.countP (alarm t) = 0 ∨ E.countP (alarm t) = 1 by omega) with h|h
    · simp [h]
    · simp [h,Nat.mul_right_comm]
  have estimate : mass menu (fun E => charge alarm d fee todo (D++E) t) ≤
      mass menu (fun E => a * (1 + E.countP (alarm t))) :=
    DegreeLedger.sum_map_le _ _ _ step
  rw [mass_scale,mass_add,mass_const,size,Nat.one_mul] at estimate
  rw [List.countP_flatten] at spread
  have hsum : mass menu (fun E => E.countP (alarm t)) ≤ fee t z := spread
  have h := Nat.le_trans estimate (Nat.mul_le_mul_left a (Nat.add_le_add_left hsum d))
  calc
    _ ≤ a * (d + fee t z) := h
    _ = charge alarm d fee (z::todo) D t := by
      simp [a,charge,remaining,Nat.mul_left_comm,Nat.mul_comm]

theorem choose {alarm : τ → α → Bool} {d : Nat} {fee : τ → β → Nat}
    {tests : List τ} {cap : Nat} {z : β} {todo : List β} {D : List α}
    (h : Safe alarm d fee tests cap (z::todo) D)
    (menu : List (List α)) (size : menu.length = d)
    (single : ∀ t ∈ tests, ∀ E ∈ menu, E.countP (alarm t) ≤ 1)
    (spread : ∀ t ∈ tests, menu.flatten.countP (alarm t) ≤ fee t z) :
    ∃ E ∈ menu, Safe alarm d fee tests cap todo (D++E) := by
  have cost : mass menu (fun E => score alarm d fee tests todo (D++E)) ≤
      score alarm d fee tests (z::todo) D := by
    unfold score
    rw [interchange menu tests (fun E => charge alarm d fee todo (D++E))]
    exact DegreeLedger.sum_map_le _ _ _ (fun t ht =>
      menu_charge _ _ _ t z todo D menu size (single t ht) (spread t ht))
  apply Classical.byContradiction
  intro no
  have all (E : List α) (he : E ∈ menu) :
      2 ^ cap * d ^ todo.length ≤ score alarm d fee tests todo (D++E) :=
    Nat.le_of_not_gt (fun h' => no ⟨E,he,h'⟩)
  have rev : mass menu (fun _ => 2 ^ cap * d ^ todo.length) ≤
      mass menu (fun E => score alarm d fee tests todo (D++E)) :=
    DegreeLedger.sum_map_le _ _ _ all
  rw [mass_const,size,Nat.mul_assoc,← Nat.pow_succ] at rev
  exact Nat.not_le_of_gt h (Nat.le_trans rev cost)

end Monitor
end BHPT.PathCase
