module
public import BHPT.PathChestProbeOutcomes

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.AtomPrep BHPT.Binary BHPT.Nibble NativeSplit WeightedSplit

variable {v g j K c d : Nat} {S : Fin j → AtomTemplate v g}
  {T : List (AtomChoice S)} {w : Fin T.length → Rat}
  {D μ τ h e E ε : Rat} {ω : BulkSite v g j → Bool}


/-- The exact, legal, disjoint paths and their uncolored vacancy
predictions hold simultaneously, using only pre-match hypotheses. -/
structure PaidReading (T : List (AtomChoice S)) (w : Fin T.length → Rat)
    (tests : List (BulkVacancy S)) (Δ : Rat) where
  paid : PaidOrdinaryAtoms S
  legal : paid.choices⊆T
  read : ∀ W∈tests, Read W paid (remain T w) Δ

theorem observe_split {tests : List (BulkVacancy S)}
    (P : SplitPayment T w h e ε tests)
    (p : TapePrice T w h e P.ω)
    (bound : ∀ W∈tests,W.Bound d) :
    ∀ W∈tests, Read W P.paid (remain T w) (transferError d h e ε) := by
  have z : 0≤(2*h+e)*(v:Rat) :=
    Rat.mul_nonneg (by have := p.e0;have := p.h0;grind) Rat.natCast_nonneg
  intro W m
  have H := bound W m
  apply p.vacancy W H P.paid (P.read W m)
  have a := reserve_hit_bound W H P.ω _ z P.stars
  unfold touched
  simpa only [show (d:Rat)^2=(d:Rat)*d by grind only] using a

theorem Read.shrink_price {W : BulkVacancy S} {P : PaidOrdinaryAtoms S}
    {a : BulkSite v g j → Rat} {Δ : Rat} (H : Read W P a Δ)
    (meet : Δ ≤ τ) : Read W P a τ :=
  Box.weaken H (Rat.mul_le_mul_of_nonneg_right meet Rat.natCast_nonneg)

end BHPT.PathCase.StageG
