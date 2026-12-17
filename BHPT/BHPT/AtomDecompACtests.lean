module
public import BHPT.AtomDecompACseed

@[expose] public section

/-! Concrete ledger estimates for the observed one-site signed and
two-site directed role arrays. The seed is the only place the forms
of the static pulses enter. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble AtomDecomposition PinSample
variable {v g c K r N w k : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c) {L limit : Fin g→Nat} {z C : Rat}
    (A : U.Scaffold v) {Z : List (Fin v)}
    (W : FrozenHubCopies A.hub (A.actualPinPool Z r))
    (sound : ∀ i,(U i).Sound) (crop : D.Recrop U) (early : B.Earlier)
    (ready : U.Ready L w N k z C) (cost : D.Costed w N limit)
    {V : BulkSeed.Tests R v} {J : List (List W.Copy)} (paid : Joint W.stock J)
    (passed : B.seed.Passed A W V N z C paid)

noncomputable def pinDeviation (N : Nat) {i} (T : BulkReport B i) :=
  A.paidScore (W.allocation paid) (T.scaledRow N) - A.forecast W (T.scaledRow N)

include sound crop early ready cost passed in
theorem slot_review (i : Fin g) (y : Fin v) {q : B.Field Rat} (ok : B.coefficients q)
    (m : q∈V y) (peak : B.floor⁻¹ * B.amp≤C) :
    Box (B.pinDeviation A W paid N (B.census i y q ok)) z := by
  have p : (B.census i y q ok).peak≤C := by
    change B.floor⁻¹ * B.amp^1≤C
    rwa [Rat.pow_one]
  exact (B.census i y q ok).against_frozen A W (B.seed.atSlot i y q).raw
    ready cost crop p (B.slot_match A W sound crop early i y q ok) paid (passed.one i y q m)

include sound crop early ready cost passed in
theorem pair_review (i : Fin g) (y u : Fin v) (peak : B.floor⁻¹ * B.amp^2≤C) :
    Box (B.pinDeviation A W paid N (B.inner i y u)) z :=
  (B.inner i y u).against_frozen A W (B.seed.atEdge i y u).raw
    ready cost crop peak (B.edge_match A W sound crop early i y u) paid (passed.two i y u)

end BHPT.AtomPrep.PinMerge.BulkBoard
