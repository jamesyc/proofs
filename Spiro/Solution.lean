module
public import Spiro.Small
public import Spiro.Isomorphism

/-!
# The sharp signed-tree upper bound and all equality cases

The ordered-pair score is twice the signed Wiener index. The statement
`MinIndex h k` includes both attainment and a lower bound on every signing.
-/

@[expose] public section
namespace Spiro
open SimpleGraph

/-- Every tree admits a signing within the sharp bound. -/
theorem upper (n : ℕ) (hn : 5 ≤ n)
    (G : SimpleGraph (Fin n)) (h : G.IsTree) :
    ∃ σ : Sym2 (Fin n) → Bool, score h σ ≤ 2 * target n := by
  exact upper_bound h hn

/-- A balanced double star forces the bound. -/
theorem attained (n : ℕ) (hn : 5 ≤ n) :
    ∃ G : SimpleGraph (Fin n), ∃ h : G.IsTree,
      BalancedDoubleStar G ∧
      ∀ σ : Sym2 (Fin n) → Bool, 2 * target n ≤ score h σ := by
  exact attainment hn

/-- From eight vertices on, precisely the balanced double stars attain the bound. -/
theorem unique_maximizer (n : ℕ) (hn : 8 ≤ n)
    (G : SimpleGraph (Fin n)) (h : G.IsTree) :
    MinIndex h (target n) ↔ BalancedDoubleStar G := by
  rw [classification h (by omega)]
  simp [Listed, show ¬ n ≤ 7 by omega, show n ≠ 7 by omega]

/-- Any two trees attaining the bound in the uniqueness range are isomorphic. -/
theorem maximizers_iso (n : ℕ) (hn : 8 ≤ n)
    (G H : SimpleGraph (Fin n)) (h : G.IsTree) (k : H.IsTree)
    (hg : MinIndex h (target n)) (hh : MinIndex k (target n)) :
    Nonempty (G ≃g H) := by
  exact balanced_iso h k ((unique_maximizer n hn G h).mp hg)
    ((unique_maximizer n hn H k).mp hh)

/-- The additional maximizers at orders five, six, and seven. -/
theorem small_ties (n : ℕ) (hn : 5 ≤ n) (ht : n ≤ 7)
    (G : SimpleGraph (Fin n)) (h : G.IsTree) :
    MinIndex h (target n) ↔ BalancedDoubleStar G ∨ IsStar G ∨ (n = 7 ∧ OneFour G) := by
  rw [classification h hn]
  simp [Listed,ht]

/-- On four vertices the star has minimum five and the path has minimum four. -/
theorem four (G : SimpleGraph (Fin 4)) (h : G.IsTree) :
    target 4 = 4 ∧ ((IsStar G ∧ MinIndex h 5) ∨
      (¬ IsStar G ∧ BalancedDoubleStar G ∧ MinIndex h 4)) := by
  refine ⟨rfl,?_⟩
  by_cases hs : IsStar G
  · exact Or.inl ⟨hs,star_min h hs⟩
  · exact Or.inr ⟨hs,four_nonstar h hs⟩

/-- For each smaller positive order there is a single shape and the formula agrees. -/
theorem below_four (n : ℕ) (hn : 1 ≤ n) (ht : n ≤ 3)
    (G : SimpleGraph (Fin n)) (h : G.IsTree) :
    target n = n-1 ∧ MinIndex h (n-1) ∧
      ∀ H : SimpleGraph (Fin n), H.IsTree → Nonempty (G ≃g H) := by
  have hs := tiny_star h ht
  have he : target n = n-1 ∧ ((n-1)^2+1)/2 = n-1 := by
    have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl|rfl|rfl <;> decide
  exact ⟨he.1,he.2 ▸ star_min h hs,fun _ k => star_iso h k hs (tiny_star k ht)⟩

/-- Stars exist at every positive order and have the stated exact index. -/
theorem stars (n : ℕ) (hn : 1 ≤ n) :
    (∃ G : SimpleGraph (Fin n), G.IsTree ∧ IsStar G) ∧
    ∀ (G : SimpleGraph (Fin n)) (h : G.IsTree), IsStar G → MinIndex h (((n-1)^2+1)/2) := by
  exact ⟨star_exists hn,fun _ h => star_min h⟩

/-- Both exceptional nonstar examples exist, with their exact minima. -/
theorem small_witnesses :
    (∃ G : SimpleGraph (Fin 4), ∃ h : G.IsTree,
      ¬ IsStar G ∧ BalancedDoubleStar G ∧ MinIndex h 4) ∧
    (∃ G : SimpleGraph (Fin 7), ∃ h : G.IsTree,
      OneFour G ∧ ¬ IsStar G ∧ ¬ BalancedDoubleStar G ∧ MinIndex h 18) := by
  obtain ⟨G,h,hb,hm⟩ := path_four_exists
  obtain ⟨H,k,he,hl⟩ := extra_exists
  have hd := extra_distinct k he
  exact ⟨⟨G,h,balanced_nonstar h (by decide) hb,hb,hm⟩,⟨H,k,he,hd.1,hd.2,hl⟩⟩

end Spiro
