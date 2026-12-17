module
public import BHPT.SharedDyadicSize
public import BHPT.BinaryExposureControls

@[expose] public section

/-! An explicit version of the dyadic initial sample rule for the
Stage G tests.  The order threshold is a closed function of the
roster degree, error and width.  It uses no eventual-choice witness. -/

namespace BHPT.PathCase
open Coins Nibble TerminalMoments

def sampleCost (K : Nat) (z A : Rat) := DyadicSize.cost K z A

def sampleCutoff (K : Nat) (z A : Rat) : Nat := DyadicSize.cutoff K z A

theorem sample_ready {N K : Nat} {z A : Rat} (big : sampleCutoff K z A ≤ N) :
    SizeReady N K z A := DyadicSize.ready K z A N big

/-- No independence between tests is required. Each supplied
test is a statistic of the very same independent coin table. -/
theorem sample_finite {α ι : Type} [DecidableEq α]
    {N K : Nat} {z A : Rat} (z0 : 0 < z) (A0 : 0 ≤ A) (big : sampleCutoff K z A ≤ N)
    (L : List α) (p : α → Rat) (T : List ι) (f : ι → (α → Bool) → Rat)
    (nd : L.Nodup) (law : ∀ a ∈ L, 0 ≤ p a ∧ p a ≤ 1) (size : T.length ≤ N^K)
    (bound : ∀ t ∈ T, Nonempty (ExposureBound L p ((N:Rat)⁻¹) A (f t))) :
    ∃ ω ∈ outcomes L, ∀ t ∈ T, -z < f t ω - expectation p L (f t) ∧
      f t ω - expectation p L (f t) < z := by
  apply sample_of_size_ready A0 z0 (sample_ready big) L p T f nd law size
  intro t ht
  obtain ⟨W⟩ := bound t ht
  exact ⟨W.width,W.each,W.square⟩

end BHPT.PathCase
