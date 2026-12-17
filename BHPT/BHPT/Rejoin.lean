module
public import BHPT.OriginalStock

@[expose] public section

/-! Rejoin the audited paper branches at a common sufficiently large
host order. Every branch result below is an explicit hypothesis. -/

namespace BHPT

/-- Reciprocal integer scales avoid a change in edge counts or rounding
a fixed quota at a different host order. The core density is 1/c. -/
def CoreBranch (c n : Nat) : Prop :=
  ∀ {m} (F : Family m), Fits n F → c*coreStock F ≤ n*n →
    Nonempty (Packing n F)

def LeafBranch (c n : Nat) : Prop :=
  ∀ {m} (F : Family m), Fits n F → hostBudget n ≤ 162*c*leafStock F →
    Nonempty (Packing n F)

def PathBranch (c n : Nat) : Prop :=
  ∀ {m} (F : Family m) (P : (i : Fin m) → BarePacking (F i)), Fits n F →
    hostBudget n ≤ 162*c*bareStock F P → Nonempty (Packing n F)

theorem host_budget_le_three_square (n : Nat) (hn : 1 ≤ n) :
    hostBudget n ≤ 3*(n*n) := by
  have h : hostOrder n ≤ 3*n := by unfold hostOrder; omega
  calc
    hostBudget n ≤ n*(3*n) := Nat.mul_le_mul_left n h
    _ = 3*(n*n) := by simp [Nat.mul_left_comm]

/-- Exhaustive integer case split; it does not pack trees. -/
theorem split_counts (n c q p b : Nat) (hn : 1 ≤ n)
    (stock : q ≤ 36*p + 18*b) :
    c*q ≤ n*n ∨ hostBudget n ≤ 162*c*p ∨ hostBudget n ≤ 162*c*b := by
  by_cases hc : c*q ≤ n*n
  · exact .inl hc
  by_cases hs : hostBudget n ≤ 162*c*p
  · exact .inr (.inl hs)
  by_cases hp : hostBudget n ≤ 162*c*b
  · exact .inr (.inr hp)
  exfalso
  have h₁ := host_budget_le_three_square n hn
  have h₂ := Nat.mul_le_mul_left c stock
  have e₁ : 162*c*p = 162*(c*p) := Nat.mul_assoc ..
  have e₂ : 162*c*b = 162*(c*b) := Nat.mul_assoc ..
  have e₃ : c*(36*p+18*b) = 36*(c*p)+18*(c*b) := by
    simp [Nat.mul_add, Nat.mul_left_comm]
  rw [e₁] at hs
  rw [e₂] at hp
  rw [e₃] at h₂
  omega

theorem join_at (n c : Nat) (hn : 1 ≤ n)
    (stock : VertexStockLemma) (core : CoreBranch c n)
    (leaf : LeafBranch c n) (path : PathBranch c n) : BHPTAt n := by
  intro m F fit
  obtain ⟨P,hP⟩ := aggregate F stock
  rcases split_counts n c (coreStock F) (leafStock F) (bareStock F P) hn hP with hC | hS | hP
  · exact core F fit hC
  · exact leaf F fit hS
  · exact path F P fit hP

/-- Conditional composition. This declaration by itself claims no
unconditional packing theorem; all three branch proofs and the graph
stock theorem remain separate obligations. -/
theorem large_order_of_branches (c : Nat) (stock : VertexStockLemma)
    (core : ∃ nc, ∀ n, nc ≤ n → CoreBranch c n)
    (leaf : ∃ ns, ∀ n, ns ≤ n → LeafBranch c n)
    (path : ∃ np, ∀ n, np ≤ n → PathBranch c n) :
    LargeOrderBHPT := by
  obtain ⟨nc, hC⟩ := core
  obtain ⟨ns, hS⟩ := leaf
  obtain ⟨np, hP⟩ := path
  refine ⟨max 1 (max nc (max ns np)), ?_⟩
  intro n hn
  exact join_at n c (by omega) stock (hC n (by omega)) (hS n (by omega)) (hP n (by omega))

/-- The deterministic graph stock theorem is proved. The three actual
packing constructions, and only those branches, are still premises. -/
theorem large_order_of_packing_branches (c : Nat)
    (core : ∃ nc, ∀ n, nc ≤ n → CoreBranch c n)
    (leaf : ∃ ns, ∀ n, ns ≤ n → LeafBranch c n)
    (path : ∃ np, ∀ n, np ≤ n → PathBranch c n) :
    LargeOrderBHPT :=
  large_order_of_branches c Tree.vertex_stock core leaf path

end BHPT
