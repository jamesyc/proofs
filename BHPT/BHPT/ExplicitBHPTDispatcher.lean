module
public import BHPT.ExplicitPathLeafDispatcher
public import BHPT.SmallCoreActualDispatch

@[expose] public section

namespace BHPT
open SmallCore.Regular.Paper

def bhptDensity : Nat := coreFactor actualScale

theorem bhpt_density_pos : 0<bhptDensity := coreFactor_pos actualScale

abbrev BHPTCoreClosure : Prop :=
  ∀ n,jointOrder actualScale≤n→NormalCoreBranch bhptDensity n

/-- Named finite cutoff: maximum of 1, the actual core order, the
leaf-parent cutoff in guest-edge units, and the two bare-path bounds. -/
def explicitBHPTCutoff : Nat :=
  explicitBHPTCutoffFor bhpt_density_pos (jointOrder actualScale)
    (dispatcherPathSetup bhptDensity bhpt_density_pos)

theorem bhpt_at_explicit_cutoff (core : BHPTCoreClosure) :
    ∀ n,explicitBHPTCutoff≤n→BHPTAt n :=
  bhpt_at_explicit_cutoff_for bhpt_density_pos (jointOrder actualScale)
    (dispatcherPathSetup bhptDensity bhpt_density_pos) core

private theorem capacity_le_of_host_order_le {a b : Nat}
    (h : hostOrder a≤hostOrder b) : a≤b := by
  unfold hostOrder at h
  omega

/-- The original unrestricted family and complete host of order 2n+1.
Normalization and restoration take place inside the proved dispatcher. -/
theorem pack_original_at_explicit_host_order (core : BHPTCoreClosure)
    {n g : Nat} (F : Family g) (fits : Fits n F)
    (big : hostOrder explicitBHPTCutoff≤hostOrder n) : Nonempty (Packing n F) := by
  have order : explicitBHPTCutoff≤n := capacity_le_of_host_order_le big
  exact bhpt_at_explicit_cutoff core n order F fits

theorem large_order_bhpt_of_actual_core (core : BHPTCoreClosure) : LargeOrderBHPT :=
  ⟨explicitBHPTCutoff,bhpt_at_explicit_cutoff core⟩

end BHPT
