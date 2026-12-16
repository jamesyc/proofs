module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Signed simple paths and the extremal tree statement

A signing is defined on all unordered vertex pairs; only its values on edges
are ever used.  The score sums both orientations of each path, after taking
the absolute value of the *sum*, and includes a zero diagonal.

For `n ≥ 5`, the two theorems establish the upper half of Spiro's
Conjecture 6.4. Every tree admits a signing at or below the bound, and a
balanced double star forces the bound for every signing. The bounds are
doubled to match the ordered-pair score.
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

/-- The sharp bound for the unordered-pair index: the floor of `(7n² − 20n + 24) / 12`. -/
def target (n : ℕ) : ℕ := (7*n^2 + 24 - 20*n) / 12

/-- A pair of adjacent centers meets every edge and has degrees differing by at most one.
In a tree, this says the two leaf populations differ by at most one. -/
def BalancedDoubleStar (G : SimpleGraph (Fin n)) : Prop :=
  ∃ u v : Fin n, G.Adj u v ∧
    (∀ i j, G.Adj i j → i = u ∨ i = v ∨ j = u ∨ j = v) ∧
    ((Nat.card {i // G.Adj u i} : ℤ) - Nat.card {i // G.Adj v i}).natAbs ≤ 1

/- The first claim supplies a signing on every tree. The second chooses
a single balanced double star before quantifying over its signings.
Together they give exactly the maximum of the minimum signed indices.
The following two holes are intentional and confined to this statement file. -/

/-- Every tree on `n ≥ 5` vertices admits a signing within the sharp upper bound. -/
theorem upper (n : ℕ) (hn : 5 ≤ n)
    (G : SimpleGraph (Fin n)) (h : G.IsTree) :
    ∃ σ : Sym2 (Fin n) → Bool, score h σ ≤ 2 * target n := by
  sorry

/-- Some balanced double star on `n ≥ 5` vertices meets or exceeds the bound under every signing. -/
theorem attained (n : ℕ) (hn : 5 ≤ n) :
    ∃ G : SimpleGraph (Fin n), ∃ h : G.IsTree,
      BalancedDoubleStar G ∧
      ∀ σ : Sym2 (Fin n) → Bool, 2 * target n ≤ score h σ := by
  sorry

end Spiro
