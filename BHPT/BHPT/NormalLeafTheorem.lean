module
public import BHPT.PhysicalLeafClosure
public import BHPT.AtomDecompNormalize

@[expose] public section

namespace BHPT
open AtomPrep.Decomp.Stage

/-- Convert the host-order threshold for S to a threshold on guest
edge capacity. The complete host has order 2n+1, so floor is exact. -/
def normalLeafCutoff (c : Nat) (c0 : 0<c) : Nat := leafParentCutoff c c0 / 2

theorem normal_leaf_at (c : Nat) (c0 : 0<c) :
    ∀ n,normalLeafCutoff c c0≤n→NormalLeafBranch c n := by
  intro n h _ F s stock
  exact pack_leaf_parents s c0 stock (by unfold normalLeafCutoff at h;unfold hostOrder;omega)

/-- The two remaining branch thresholds suffice. Saturation, the
original-family refinement, and restoration happen in normal_join. -/
theorem normal_join_with_leaf (c nc np : Nat) (c0 : 0<c)
    (core : ∀ n,nc≤n→NormalCoreBranch c n)
    (path : ∀ n,np≤n→NormalPathBranch c n) :
    ∀ n,normalizedCutoff nc (normalLeafCutoff c c0) np≤n→BHPTAt n :=
  normal_join c nc _ np core (normal_leaf_at c c0) path

/-- Density is chosen by the core argument. Only then is the
corresponding fixed-density path theorem required. -/
theorem large_order_of_normal_core_and_paths
    (core : ∃ c : Nat,0<c ∧ ∃ nc,∀ n,nc≤n→NormalCoreBranch c n)
    (path : ∀ c : Nat,0<c→∃ np,∀ n,np≤n→NormalPathBranch c n) :
    LargeOrderBHPT := by
  obtain ⟨c,p,nc,C⟩ := core
  obtain ⟨np,P⟩ := path c p
  exact ⟨_,normal_join_with_leaf c nc np p C P⟩

end BHPT
