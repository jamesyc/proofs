module
public import BHPT.PathChestLoadDeviation

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.AtomPrep BHPT.Binary BHPT.Nibble NativeSplit WeightedSplit

variable {v g j K c d : Nat} {S : Fin j → AtomTemplate v g}
  {T : List (AtomChoice S)} {w : Fin T.length → Rat}
  {D μ τ h e E ε : Rat} {ω : BulkSite v g j → Bool}


def remain (T : List (AtomChoice S)) (w : Fin T.length → Rat) (x : BulkSite v g j) :=
  1-baseLoad T w x

/-- All hypotheses refer to the same two-color assignment of the
unmixed candidate list. No independence after the matching step. -/
structure TapePrice (T : List (AtomChoice S)) (w : Fin T.length → Rat)
    (h e : Rat) (ω : BulkSite v g j → Bool) : Prop where
  ordinary : 0 < 1-h
  narrow : 0 < 1-e
  h0 : 0 ≤ h
  e0 : 0 ≤ e
  positive : ∀ i,0 ≤ w i
  unit : ∀ a,atomRawMass T a w=1
  base : ∀ x,baseLoad T w x≤1
  raw0 : ∀ i,0 ≤ rawWeight T w ω (1-h) true i
  measured : ∀ a,Box (atomRawMass (table T ω true) a (rawWeight T w ω (1-h) true)-1) e
  live : ∀ x,(∀ a,x≠jobToken a) → ω x=true →
    Box ((1-h)*baseLoad (table T ω true) (rawWeight T w ω (1-h) true) x - baseLoad T w x) e
  cap : ∀ x,baseLoad (table T ω true)
    (normalizedAtomWeight (table T ω true) (rawWeight T w ω (1-h) true)) x ≤ 1

def atTape (T : List (AtomChoice S)) (w : Fin T.length → Rat) (h : Rat)
    (ω : BulkSite v g j → Bool) :=
  remain (table T ω true)
    (normalizedAtomWeight (table T ω true) (rawWeight T w ω (1-h) true))

end BHPT.PathCase.StageG
