module
public import Pivot.Basic

/-!
# Augmented bidirected lines

In §1.1 the paper's position i is indexed by i−1 here. A label is
local to its tail, so two arcs whose heads agree after contraction
need not become the same arc.
The sink is represented by `none`. Every allowed choice at a tail has a head;
an immediate loop is allowed in the data but can never occur in a valid state.
-/
@[expose] public section
namespace Pivot

/-- The head of the designated left step at a vertex of the line. -/
def leftHead {n : Nat} (i : Fin n) : Option (Fin n) :=
  if h : 0 < i.val then
    some ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt h (Nat.succ_pos 0)) i.isLt⟩
  else none

/-- The head of the designated right step at a vertex of the line. -/
def rightHead {n : Nat} (i : Fin n) : Option (Fin n) :=
  if h : i.val + 1 < n then some ⟨i.val + 1, h⟩ else none

/-- A finite set of labeled choices containing the two baseline steps
at each vertex of a bidirected line. No assumption is made about the
other labels. The lists may repeat a label, without creating extra states. -/
structure Chain (n : Nat) where
  labels : Fin n → List Nat
  head : Fin n → Nat → Option (Fin n)
  left : Fin n → Nat
  right : Fin n → Nat
  left_mem : ∀ i, left i ∈ labels i
  right_mem : ∀ i, right i ∈ labels i
  diff : ∀ i, left i ≠ right i
  head_left : ∀ i, head i (left i) = leftHead i
  head_right : ∀ i, head i (right i) = rightHead i

namespace Chain

variable {n : Nat} (C : Chain n)

/-- The parent function of a labeled assignment. -/
def parent (p : Fin n → Nat) (i : Fin n) : Option (Fin n) := C.head i (p i)

/-- Permitted labels and termination at the common sink. -/
def Valid (p : Fin n → Nat) : Prop :=
  (∀ i, p i ∈ C.labels i) ∧ ∀ i, Escapes (C.parent p) i

/-- The cut with the first `k` vertices taking left steps. -/
def cut (k : Nat) (i : Fin n) : Nat :=
  if i.val < k then C.left i else C.right i

end Chain

/-- The endpoint form of the augmented-line assertion. -/
def H (n : Nat) : Prop :=
  ∀ C : Chain n, Hamilton C.Valid Flip C.left C.right

/-- The all-length augmented-line assertion. -/
def LineTheorem : Prop := ∀ n, H n

end Pivot
