module
public import Std

@[expose] public section

/-!
# Unrestricted large-order tree packing

A finite indexed family of trees packs into the complete graph on `2*n+1`
vertices for all sufficiently large `n` if each tree has at most `n` edges
and the total is at most `n*(2*n+1)`. Different guests have disjoint image
edge sets. At equality, the image edges enumerate the complete host.
-/

namespace BHPT

/-- The two endpoints of an undirected edge are in increasing order. -/
abbrev Edge (v : Nat) := {xy : Fin v × Fin v // xy.1.val < xy.2.val}

namespace Edge

def low (e : Edge v) : Fin v := e.val.1
def high (e : Edge v) : Fin v := e.val.2

theorem low_ne_high (e : Edge v) : e.low ≠ e.high :=
  fun h => (Nat.ne_of_lt e.property) (congrArg Fin.val h)

def ofDistinct (x y : Fin v) (ne : x ≠ y) : Edge v :=
  if h : x.val < y.val then ⟨(x,y), h⟩
  else ⟨(y,x), Nat.lt_of_le_of_ne (Nat.le_of_not_gt h) (fun p => ne (Fin.ext p.symm))⟩

structure Embedding (v w : Nat) where
  toFun : Fin v → Fin w
  injective : ∀ {x y}, toFun x = toFun y → x = y

def map (f : Embedding v w) (e : Edge v) : Edge w :=
  ofDistinct (f.toFun e.low) (f.toFun e.high) (fun h => e.low_ne_high (f.injective h))

def lift (e : Edge v) : Edge (v+1) :=
  ⟨(e.low.castSucc, e.high.castSucc), e.property⟩

def last (x : Fin v) : Edge (v+1) :=
  ⟨(x.castSucc, Fin.last v), x.isLt⟩

/-- All edges of the complete graph on v vertices, once each. -/
def complete : (v : Nat) → List (Edge v)
  | 0 => []
  | v+1 => (complete v).map lift ++ (List.finRange v).map last

end Edge

/-- A graph is given by a list enumerating its simple edges. -/
structure Graph (v : Nat) where
  edges : List (Edge v)
  nodup : edges.Nodup

namespace Graph

def Adj (G : Graph v) (x y : Fin v) : Prop :=
  ∃ e ∈ G.edges, (x = e.low ∧ y = e.high) ∨ (x = e.high ∧ y = e.low)

def walk (G : Graph v) (x : Fin v) : List (Fin v) → Prop
  | [] => True
  | y :: ys => G.Adj x y ∧ G.walk y ys

/-- A simple path from x to y, listing only the vertices after x. -/
structure Path (G : Graph v) (x y : Fin v) where
  tail : List (Fin v)
  isWalk : G.walk x tail
  endpoint : (x :: tail).getLast? = some y
  distinct : (x :: tail).Nodup

def connected (G : Graph v) : Prop :=
  ∀ x y, Nonempty (G.Path x y)

/-- In a finite simple graph, the unique-simple-path condition expresses
absence of cycles, independently of how the vertices are labeled. -/
def acyclic (G : Graph v) : Prop :=
  ∀ {x y} (p q : G.Path x y), p.tail = q.tail

end Graph

structure Tree where
  order : Nat
  nonempty : 0 < order
  graph : Graph order
  connected : graph.connected
  acyclic : graph.acyclic

namespace Tree

def size (T : Tree) : Nat := T.graph.edges.length

end Tree

abbrev Family (m : Nat) := Fin m → Tree

def hostOrder (n : Nat) : Nat := 2*n+1
def hostBudget (n : Nat) : Nat := n*hostOrder n

def Series {m : Nat} (f : Fin m → Nat) : Nat :=
  (List.ofFn f).sum

def totalEdges (F : Family m) : Nat := Series fun i => (F i).size

def Fits (n : Nat) (F : Family m) : Prop :=
  (∀ i, (F i).size ≤ n) ∧ totalEdges F ≤ hostBudget n

def paidEdges (F : Family m)
    (f : (i : Fin m) → Edge.Embedding (F i).order (hostOrder n)) :
    List (Edge (hostOrder n)) :=
  (List.ofFn fun i => (F i).graph.edges.map (Edge.map (f i))).flatten

/-- Embed each guest injectively. Its edges are necessarily host edges.
The concatenated paid list has no repetition, including across guests. -/
structure Packing (n : Nat) (F : Family m) where
  embeddings : (i : Fin m) → Edge.Embedding (F i).order (hostOrder n)
  disjoint : (paidEdges F embeddings).Nodup

def BHPTAt (n : Nat) : Prop :=
  ∀ {m} (F : Family m), Fits n F → Nonempty (Packing n F)

def LargeOrderBHPT : Prop :=
  ∃ n₀, ∀ n, n₀ ≤ n → BHPTAt n

theorem largeOrderBHPT : LargeOrderBHPT := by
  sorry

namespace Paper

/-- At equality, an edge-disjoint packing lists each host edge exactly once. -/
theorem decomposes (P : Packing n F) (h : totalEdges F = hostBudget n) :
    (paidEdges F P.embeddings).Perm (Edge.complete (hostOrder n)) := by
  sorry

end Paper
end BHPT
