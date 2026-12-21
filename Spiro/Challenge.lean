module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Signed simple paths and the extremal tree statement

A signing is defined on all unordered vertex pairs; only its values on edges
are ever used.  The score sums both orientations of each path, after taking
the absolute value of the *sum*, and includes a zero diagonal.

For `n ≥ 5`, the bounds establish the upper half of Spiro's
Conjecture 6.4. Every tree admits a signing at or below the bound, and a
balanced double star forces the bound for every signing. The bounds are
doubled to match the ordered-pair score. Only order four has a maximum different from this formula.
-/

@[expose] public section
namespace Spiro
open SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Convert a Boolean edge label to a sign, with `true` giving +1 and `false` giving −1. -/
def sign (b : Bool) : ℤ := if b then 1 else -1

/-- The unique simple path from `i` to `j` in the tree, represented as a walk. -/
noncomputable def route (h : G.IsTree) (i j : Fin n) : G.Walk i j :=
  (h.existsUnique_path i j).exists.choose

/-- Sum the edge signs along the unique simple path from `i` to `j`. -/
noncomputable def pathSum (h : G.IsTree) (σ : Sym2 (Fin n) → Bool) (i j : Fin n) : ℤ :=
  ((route h i j).edges.map (fun e => sign (σ e))).sum

/-- Sum the absolute signed path sums over ordered vertex pairs. The diagonal is zero,
so this score is twice the signed Wiener index over unordered distinct pairs. -/
noncomputable def score (h : G.IsTree) (σ : Sym2 (Fin n) → Bool) : ℕ :=
  ∑ i, ∑ j, (pathSum h σ i j).natAbs

/-- The candidate bound for the unordered-pair index is the floor of `(7n² − 20n + 24) / 12`. -/
def target (n : ℕ) : ℕ := (7*n^2 + 24 - 20*n) / 12

/-- A pair of adjacent centers meets every edge and has degrees differing by at most one.
In a tree, this says the two leaf populations differ by at most one. -/
def BalancedDoubleStar (G : SimpleGraph (Fin n)) : Prop :=
  ∃ u v : Fin n, G.Adj u v ∧
    (∀ i j, G.Adj i j → i = u ∨ i = v ∨ j = u ∨ j = v) ∧
    ((Nat.card {i // G.Adj u i} : ℤ) - Nat.card {i // G.Adj v i}).natAbs ≤ 1

/-- The minimum of the unordered-pair index is exactly k. -/
def MinIndex (h : G.IsTree) (k : ℕ) : Prop :=
  (∃ σ, score h σ = 2 * k) ∧ ∀ σ, 2 * k ≤ score h σ

/-- A vertex is adjacent to every other vertex. -/
def IsStar (G : SimpleGraph (Fin n)) : Prop :=
  ∃ u, ∀ i, i ≠ u → G.Adj u i

/-- The exceptional double star with one and four leaves, respectively. -/
def OneFour (G : SimpleGraph (Fin n)) : Prop :=
  ∃ u v : Fin n, G.Adj u v ∧
    (∀ i j, G.Adj i j → i = u ∨ i = v ∨ j = u ∨ j = v) ∧
    Nat.card {i // G.Adj u i} = 2 ∧ Nat.card {i // G.Adj v i} = 5

/- The nine placeholders below are intentional. -/

/-- Every tree admits a signing within the sharp bound. -/
theorem upper (n : ℕ) (hn : 5 ≤ n)
    (G : SimpleGraph (Fin n)) (h : G.IsTree) :
    ∃ σ : Sym2 (Fin n) → Bool, score h σ ≤ 2 * target n := by
  sorry

/-- A balanced double star forces the bound. -/
theorem attained (n : ℕ) (hn : 5 ≤ n) :
    ∃ G : SimpleGraph (Fin n), ∃ h : G.IsTree,
      BalancedDoubleStar G ∧
      ∀ σ : Sym2 (Fin n) → Bool, 2 * target n ≤ score h σ := by
  sorry

/-- From eight vertices on, precisely the balanced double stars attain the bound. -/
theorem unique_maximizer (n : ℕ) (hn : 8 ≤ n)
    (G : SimpleGraph (Fin n)) (h : G.IsTree) :
    MinIndex h (target n) ↔ BalancedDoubleStar G := by
  sorry

/-- Any two trees attaining the bound in the uniqueness range are isomorphic. -/
theorem maximizers_iso (n : ℕ) (hn : 8 ≤ n)
    (G H : SimpleGraph (Fin n)) (h : G.IsTree) (k : H.IsTree)
    (hg : MinIndex h (target n)) (hh : MinIndex k (target n)) :
    Nonempty (G ≃g H) := by
  sorry

/-- The additional maximizers at orders five, six, and seven. -/
theorem small_ties (n : ℕ) (hn : 5 ≤ n) (ht : n ≤ 7)
    (G : SimpleGraph (Fin n)) (h : G.IsTree) :
    MinIndex h (target n) ↔ BalancedDoubleStar G ∨ IsStar G ∨ (n = 7 ∧ OneFour G) := by
  sorry

/-- On four vertices the star has minimum five and the path has minimum four. -/
theorem four (G : SimpleGraph (Fin 4)) (h : G.IsTree) :
    target 4 = 4 ∧ ((IsStar G ∧ MinIndex h 5) ∨
      (¬ IsStar G ∧ BalancedDoubleStar G ∧ MinIndex h 4)) := by
  sorry

/-- For each smaller positive order there is a single shape and the formula agrees. -/
theorem below_four (n : ℕ) (hn : 1 ≤ n) (ht : n ≤ 3)
    (G : SimpleGraph (Fin n)) (h : G.IsTree) :
    target n = n-1 ∧ MinIndex h (n-1) ∧
      ∀ H : SimpleGraph (Fin n), H.IsTree → Nonempty (G ≃g H) := by
  sorry

/-- Stars exist at every positive order and have the stated exact index. -/
theorem stars (n : ℕ) (hn : 1 ≤ n) :
    (∃ G : SimpleGraph (Fin n), G.IsTree ∧ IsStar G) ∧
    ∀ (G : SimpleGraph (Fin n)) (h : G.IsTree), IsStar G → MinIndex h (((n-1)^2+1)/2) := by
  sorry

/-- Both exceptional nonstar examples exist, with their exact minima. -/
theorem small_witnesses :
    (∃ G : SimpleGraph (Fin 4), ∃ h : G.IsTree,
      ¬ IsStar G ∧ BalancedDoubleStar G ∧ MinIndex h 4) ∧
    (∃ G : SimpleGraph (Fin 7), ∃ h : G.IsTree,
      OneFour G ∧ ¬ IsStar G ∧ ¬ BalancedDoubleStar G ∧ MinIndex h 18) := by
  sorry

end Spiro
