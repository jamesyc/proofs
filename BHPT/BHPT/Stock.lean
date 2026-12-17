module
public import BHPT.Model

@[expose] public section

/-! Exact counts for the deterministic stock reduction. -/

namespace BHPT

/-- Seventeen consecutive edges, with all 18 positions, including the
endpoints, having degree two in the original guest. -/
structure Bare17 (T : Tree) where
  label : Fin 18 → Fin T.order
  distinct : ∀ {a b}, label a = label b → a = b
  adjacent : ∀ i : Fin 17, T.graph.Adj (label i.castSucc) (label i.succ)
  degreeTwo : ∀ i, T.graph.degree (label i) = 2

structure BarePacking (T : Tree) where
  count : Nat
  paths : Fin count → Bare17 T
  vertexDisjoint : ∀ {a b} (_ha : a ≠ b) (x y : Fin 18),
    (paths a).label x ≠ (paths b).label y

def coreStock (F : Family m) : Nat := Series fun i => (F i).coreExcess

def leafStock (F : Family m) : Nat := Series fun i => (F i).leafParents

def bareStock (F : Family m) (P : (i : Fin m) → BarePacking (F i)) : Nat :=
  Series fun i => (P i).count

/-- The open graph-theoretic step: find sufficiently many disjoint bare paths
in every individual guest. No unproved statement is declared as an axiom. -/
def VertexStockLemma : Prop :=
  ∀ T : Tree, ∃ P : BarePacking T,
    T.coreExcess ≤ 36*T.leafParents + 18*P.count

theorem series_zero (f : Fin 0 → Nat) : Series f = 0 := by
  simp [Series]

theorem series_succ (f : Fin (m+1) → Nat) :
    Series f = f 0 + Series (fun i : Fin m => f i.succ) := by
  simp [Series, List.ofFn_succ]

theorem series_le (f g : Fin m → Nat) (h : ∀ i, f i ≤ g i) :
    Series f ≤ Series g := by
  induction m with
  | zero => simp [series_zero]
  | succ k ih =>
    rw [series_succ f, series_succ g]
    exact Nat.add_le_add (h 0) (ih _ _ (fun i => h i.succ))

theorem series_add (f g : Fin m → Nat) :
    Series (fun i => f i + g i) = Series f + Series g := by
  induction m with
  | zero => simp [series_zero]
  | succ k ih =>
    rw [series_succ, series_succ f, series_succ g]
    simp only [ih]
    omega

theorem series_mul (c : Nat) (f : Fin m → Nat) :
    Series (fun i => c * f i) = c * Series f := by
  induction m with
  | zero => simp [series_zero]
  | succ k ih => simp only [series_succ, ih, Nat.mul_add]

theorem aggregate (F : Family m) (stock : VertexStockLemma) :
    ∃ P : (i : Fin m) → BarePacking (F i),
      coreStock F ≤ 36*leafStock F + 18*bareStock F P := by
  let P : (i : Fin m) → BarePacking (F i) := fun i => (stock (F i)).choose
  refine ⟨P, ?_⟩
  have h := series_le (fun i => (F i).coreExcess)
    (fun i => 36 * (F i).leafParents + 18 * (P i).count)
    (fun i => (stock (F i)).choose_spec)
  simpa only [series_add, series_mul, coreStock, leafStock, bareStock] using h

def bareBlocks (componentOrders : List Nat) : Nat :=
  (componentOrders.map fun s => s/18).sum

/-- The count obtained by splitting each path into 18-vertex blocks and
a remainder of at most 17 vertices. Does not assume the graph split. -/
theorem path_order_sum (L : List Nat) :
    L.sum ≤ 18 * bareBlocks L + 17 * L.length := by
  induction L with
  | nil => decide
  | cons s L ih =>
    have hd := Nat.mod_add_div s 18
    have hr := Nat.mod_lt s (by decide : 0 < 18)
    simp only [List.sum_cons, List.length_cons, bareBlocks, List.map_cons] at ih ⊢
    omega

/-- Numerical part of the stock count once the core is partitioned into
the removed sites and the surviving degree-two chains. -/
theorem core_excess_of_chain_partition
    {s p b removed : Nat} (orders : List Nat)
    (hcover : s ≤ removed + orders.sum)
    (hremoved : removed ≤ 2*p) (hchains : orders.length ≤ 2*p)
    (hblocks : bareBlocks orders ≤ b) :
    s-1 ≤ 36*p+18*b := by
  have hb := path_order_sum orders
  omega

end BHPT
