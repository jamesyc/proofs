module
public import Spiro.Attainment
public import Spiro.Orientation

/-!
# The sharp signed-tree upper bound

The two results together state the extremal value: every tree has a signing
at or below the target, and a balanced double star forces at least the target.
The score is doubled because the definition counts ordered pairs.
-/

@[expose] public section
namespace Spiro
open SimpleGraph

theorem upper (n : ℕ) (hn : 5 ≤ n)
    (G : SimpleGraph (Fin n)) (h : G.IsTree) :
    ∃ σ : Sym2 (Fin n) → Bool, score h σ ≤ 2 * target n := by
  exact upper_bound h hn

theorem attained (n : ℕ) (hn : 5 ≤ n) :
    ∃ G : SimpleGraph (Fin n), ∃ h : G.IsTree,
      BalancedDoubleStar G ∧
      ∀ σ : Sym2 (Fin n) → Bool, 2 * target n ≤ score h σ := by
  exact attainment hn

end Spiro
