module
public import BHPT.PathCaseAPairAlarm
public import BHPT.AtomDecompACtests

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble PinColor PinSample AtomDecomposition
variable {v g c K r w k : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c) (M : B.Changes)
    {L limit : Fin g→Nat} {e C : Rat} (X : U.Scaffold v) {Z : List (Fin v)}
    (W : FrozenHubCopies X.hub (X.actualPinPool Z r))
    {q : List (List W.Copy)} (paid : Joint W.stock q)
    (sound : U.Sound) (crop : D.Recrop U) (early : B.Earlier)
    (ready : U.Ready L w v k e C) (cost : D.Costed w v limit)
    (mark : Fin D.jobs.length→Nat→Bool) (same : ∀ a n,(M a).marked n=mark a n)

include sound crop early ready cost same in
/-- The pre-enrolled masked card quotes the exact original signed row,
including retained alternate copies, rather than the unmarked surrogate. -/
theorem path_reviewed_pin_center (i : Fin g) (y z : Fin v)
    (peak : B.floor⁻¹*B.amp^2≤C)
    (seen : X.Reviewed W paid v e C ⟨i,(B.seed.pathOrdinaryPair mark i y z).raw⟩) :
    Box (B.pinDeviation X W paid v (B.ordinaryInner M i y z)) e := by
  let T := B.ordinaryInner M i y z
  let raw := (B.seed.pathOrdinaryPair mark i y z).raw
  have matched : T.Matches X W raw := by
    change T.Matches X W (B.seed.pathOrdinaryPair mark i y z).raw
    rw [←B.ordinary_inner_static M mark same i y z]
    exact B.label_free X W sound crop early T
  exact T.against_frozen X W raw ready cost crop peak matched paid seen

end BHPT.AtomPrep.PinMerge.BulkBoard
