module
public import BHPT.ExplicitBHPTDispatcher
public import BHPT.SmallCoreSelectedNativeLightRollout

@[expose] public section

namespace BHPT

private theorem actualCoreClosure : BHPTCoreClosure := by
  intro n big
  exact SmallCore.Regular.Paper.actual_core_from_rollout n big
    (fun Z A P=>P.native_light_rollout Z A)

/-- Asymptotic arbitrary-tree packing with an explicit finite threshold
in guest-edge units. The complete host has order `2 * n + 1`. -/
theorem bhptAtExplicitCutoff (n : Nat) (large : explicitBHPTCutoff≤n) : BHPTAt n :=
  bhpt_at_explicit_cutoff actualCoreClosure n large

/-- The same result for the original (not pre-normalized) input family,
expressing the threshold in host-vertex units. -/
theorem packOriginalAtExplicitHostOrder {n g : Nat} (F : Family g) (fits : Fits n F)
    (large : hostOrder explicitBHPTCutoff≤hostOrder n) : Nonempty (Packing n F) :=
  pack_original_at_explicit_host_order actualCoreClosure F fits large

theorem largeOrderBHPT : LargeOrderBHPT :=
  ⟨explicitBHPTCutoff,bhptAtExplicitCutoff⟩

end BHPT
