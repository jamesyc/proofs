module
public import Std

@[expose] public section

/-! A finite simple graph model with explicit undirected edges. -/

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

def capacity : Nat → Nat
  | 0 => 0
  | v+1 => capacity v + v

@[simp] theorem length_complete (v : Nat) : (complete v).length = capacity v := by
  induction v with
  | zero => rfl
  | succ v h => simp [complete, capacity, h]

theorem twice_capacity (v : Nat) : 2 * capacity v = v * (v-1) := by
  induction v with
  | zero => rfl
  | succ v ih =>
    change 2 * (capacity v + v) = (v+1) * v
    rw [Nat.mul_add, ih]
    cases v with
    | zero => rfl
    | succ k =>
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.succ_mul, Nat.mul_succ]
      omega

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

def degree (G : Graph v) (x : Fin v) : Nat :=
  (G.edges.filter fun e => decide (x = e.low ∨ x = e.high)).length

def leafParent (G : Graph v) (x : Fin v) : Bool :=
  G.edges.any fun e =>
    decide ((x = e.low ∧ G.degree e.high = 1) ∨
            (x = e.high ∧ G.degree e.low = 1))

end Graph

structure Tree where
  order : Nat
  nonempty : 0 < order
  graph : Graph order
  connected : graph.connected
  acyclic : graph.acyclic

namespace Tree

def size (T : Tree) : Nat := T.graph.edges.length

def coreCount (T : Tree) : Nat :=
  ((List.finRange T.order).filter fun x => decide (2 ≤ T.graph.degree x)).length

def coreExcess (T : Tree) : Nat := T.coreCount - 1

def leafParents (T : Tree) : Nat :=
  ((List.finRange T.order).filter T.graph.leafParent).length

end Tree

abbrev Family (m : Nat) := Fin m → Tree

def hostOrder (n : Nat) : Nat := 2*n+1
def hostBudget (n : Nat) : Nat := n*hostOrder n

theorem exactHostBudget (n : Nat) :
    (Edge.complete (hostOrder n)).length = hostBudget n := by
  rw [Edge.length_complete]
  have h := Edge.twice_capacity (hostOrder n)
  have hs : hostOrder n - 1 = 2*n := by unfold hostOrder; omega
  rw [hs, Nat.mul_comm (hostOrder n) (2*n), Nat.mul_assoc] at h
  change Edge.capacity (hostOrder n) = n * hostOrder n
  omega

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

end BHPT
