module
public import Std

/-!
# Pivot Gray codes for spanning trees

In a finite connected undirected graph, fix any root. The spanning trees
oriented toward that root admit an ordering in which exactly one vertex changes
its parent edge at each step. Parallel edge copies remain distinct. Forgetting
the directions gives an ordering by single-edge exchanges at a common endpoint.

The line theorem prescribes both ends of an ordering of valid parent assignments
on a bidirected path with two exits and arbitrary additional labeled arcs.
Vertices use `Fin n`, and the common sink of a line is `none`.
-/

@[expose] public section
namespace Pivot

/-- Every consecutive pair in the list is related by `adj`. -/
def Steps {α : Type} (adj : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: xs => adj a b ∧ Steps adj (b :: xs)

/-- A duplicate-free listing of exactly the members of `S`, from `u` to `v`. -/
def Hamilton {α : Type} (S : α → Prop) (adj : α → α → Prop) (u v : α) : Prop :=
  ∃ xs : List α, xs.Nodup ∧ (∀ x, x ∈ xs ↔ S x) ∧ Steps adj xs ∧
    xs.head? = some u ∧ xs.getLast? = some v

/-- Two assignments differ at exactly one coordinate. -/
def Flip {ι α : Type} (f g : ι → α) : Prop :=
  ∃ i, f i ≠ g i ∧ ∀ j, j ≠ i → f j = g j

/-- Repeatedly following the parent map reaches the sink at `none`. -/
inductive Escapes {ι : Type} (p : ι → Option ι) : ι → Prop where
  | exit {i} : p i = none → Escapes p i
  | step {i j} : p i = some j → Escapes p j → Escapes p i

/-- The left step goes to the predecessor, or to the sink at the first vertex. -/
def leftHead {n : Nat} (i : Fin n) : Option (Fin n) :=
  if h : 0 < i.val then
    some ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt h (Nat.succ_pos 0)) i.isLt⟩
  else none

/-- The right step goes to the successor, or to the sink at the last vertex. -/
def rightHead {n : Nat} (i : Fin n) : Option (Fin n) :=
  if h : i.val + 1 < n then some ⟨i.val + 1, h⟩ else none

/-- Each position has the two distinguished steps and any finite list of
additional allowed labels. Different labels may point to the same head. -/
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

/-- The parent at `i` is the head of the label chosen there. -/
def parent (p : Fin n → Nat) (i : Fin n) : Option (Fin n) := C.head i (p i)

/-- Each label is allowed at its vertex and each parent trajectory reaches the sink. -/
def Valid (p : Fin n → Nat) : Prop :=
  (∀ i, p i ∈ C.labels i) ∧ ∀ i, Escapes (C.parent p) i

end Chain

/-- A listing on every line of length `n` from the all-left to the all-right assignment. -/
def H (n : Nat) : Prop :=
  ∀ C : Chain n, Hamilton C.Valid Flip C.left C.right

/-- The endpoint assertion for all lengths, including the empty induction base. -/
def LineTheorem : Prop := ∀ n, H n

/-- Theorem 1.2 gives a listing with both endpoints prescribed. -/
theorem lineTheorem : LineTheorem := by
  sorry

/-- An undirected simple graph on `Fin n`, with loops excluded. -/
structure Graph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ {x y}, adj x y → adj y x
  loopless : ∀ x, ¬ adj x x

/-- Following `f` from a vertex eventually reaches the specified root. -/
inductive Route {α : Type} (R : α → Prop) (f : α → α) : α → α → Prop where
  | stop {z} : R z → Route R f z z
  | step {x z} : ¬ R x → Route R f (f x) z → Route R f x z

namespace Graph
variable {n : Nat} (G : Graph n)

/-- Roots are fixed, nonroots choose incident edges, and every vertex reaches a root. -/
structure Forest (R : Fin n → Prop) (f : Fin n → Fin n) : Prop where
  fixed : ∀ x, R x → f x = x
  edge : ∀ x, ¬ R x → G.adj x (f x)
  terminates : ∀ x, ∃ z, Route R f x z

/-- A complete listing of rooted parent maps by single parent changes. -/
def Codes (R : Fin n → Prop) : Prop := ∃ f g, Hamilton (G.Forest R) Flip f g

/-- A walk of exactly the given length from a vertex to `r`. -/
def WalkTo (E : Fin n → Fin n → Prop) (r : Fin n) : Nat → Fin n → Prop
  | 0, u => u = r
  | d+1, u => ∃ v, E u v ∧ WalkTo E r d v

/-- Every ordered pair of vertices is joined by a finite walk. -/
def Connected (E : Fin n → Fin n → Prop) : Prop :=
  ∀ x y, ∃ d, WalkTo E y d x

/-- A spanning tree is a connected symmetric subgraph minimal under edge inclusion. -/
structure SpanningTree (G : Graph n) (E : Fin n → Fin n → Prop) : Prop where
  sub : ∀ x y, E x y → G.adj x y
  symm : ∀ {x y}, E x y → E y x
  connected : Connected E
  minimal : ∀ D, (∀ x y, D x y → E x y) → (∀ {x y}, D x y → D y x) →
    Connected D → ∀ x y, E x y → D x y

/-- The two orientations of the undirected edge with endpoints `u` and `v`. -/
def EdgeEq (u v x y : Fin n) : Prop := x = u ∧ y = v ∨ x = v ∧ y = u

/-- Only one edge is removed and only one is inserted, at a common endpoint. -/
def Exchange (E D : Fin n → Fin n → Prop) : Prop :=
  ∃ u v w, v ≠ w ∧ (∀ x y, E x y ∧ ¬ D x y ↔ EdgeEq u v x y) ∧
    (∀ x y, D x y ∧ ¬ E x y ↔ EdgeEq u w x y)

end Graph

/-- A multigraph is the simple support with a symmetric multiplicity on each pair. -/
structure MultiGraph (n : Nat) where
  base : Graph n
  count : Fin n → Fin n → Nat
  symm : ∀ x y, count x y = count y x
  adj : ∀ x y, base.adj x y ↔ 0 < count x y

namespace MultiGraph
variable {n : Nat} (M : MultiGraph n)

/-- Each vertex records a parent and an edge-copy index. -/
abbrev Word (n : Nat) := Fin n → Fin n × Nat

/-- The parent vertex after forgetting the index of the chosen edge copy. -/
def parent (x : Word n) (i : Fin n) := (x i).1

/-- A root has one dummy choice; a nonroot can use any copy of its parent edge. -/
def capacity (x : Word n) (i : Fin n) :=
  if parent x i = i then 1 else M.count i (parent x i)

/-- A rooted forest of the support with a legal edge-copy index at each vertex. -/
def Forest (R : Fin n → Prop) (x : Word n) : Prop :=
  M.base.Forest R (parent x) ∧ ∀ i, (x i).2 < M.capacity x i

/-- A complete listing of rooted parent maps with single changes of labeled edges. -/
def Codes (R : Fin n → Prop) := ∃ x y, Hamilton (M.Forest R) Flip x y

/-- An undirected spanning tree of the support with one legal copy per edge. -/
structure SpanningTree (E : Fin n → Fin n → Nat → Prop) : Prop where
  tree : M.base.SpanningTree (fun i j => ∃ a, E i j a)
  symm : ∀ {i j a}, E i j a → E j i a
  legal : ∀ {i j a}, E i j a → a < M.count i j
  unique : ∀ {i j a b}, E i j a → E i j b → a = b

/-- A pivot exchanging labeled edge copies at one shared vertex. -/
def Exchange (E F : Fin n → Fin n → Nat → Prop) : Prop :=
  ∃ i : Fin n, ∃ p q : Fin n × Nat, p ≠ q ∧
    (∀ u v a, E u v a ∧ ¬ F u v a ↔ Graph.EdgeEq i p.1 u v ∧ a = p.2) ∧
    (∀ u v a, F u v a ∧ ¬ E u v a ↔ Graph.EdgeEq i q.1 u v ∧ a = q.2)

end MultiGraph

variable {n : Nat}

/-- Theorem 1.1 for a simple graph with an arbitrary fixed root. -/
theorem rootedTreeGrayCode (G : Graph n) (r : Fin n) (conn : Graph.Connected G.adj) :
    G.Codes (· = r) := by
  sorry

/-- Theorem 1.1 for a multigraph with distinguishable parallel edges. -/
theorem rootedMultiTreeGrayCode (G : MultiGraph n) (r : Fin n)
    (conn : Graph.Connected G.base.adj) : G.Codes (· = r) := by
  sorry

/-- The undirected spanning trees of a simple graph admit a pivot listing. -/
theorem spanningTreeGrayCode (G : Graph n) (conn : Graph.Connected G.adj) :
    ∃ T U, Hamilton G.SpanningTree Graph.Exchange T U := by
  sorry

/-- The undirected spanning trees of a multigraph admit a labeled pivot listing. -/
theorem multiTreeGrayCode (G : MultiGraph n) (conn : Graph.Connected G.base.adj) :
    ∃ T U, Hamilton G.SpanningTree MultiGraph.Exchange T U := by
  sorry

end Pivot
