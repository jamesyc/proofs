module
public import BHPT.AtomDecompACbook

@[expose] public section

/-! Every old source has empty direct predecessor list, so the
unlabelled pulse agrees even at unused copies of that source. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble AtomDecomposition
variable {v g c K r : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c)
    (A : U.Scaffold v) {Z : List (Fin v)}
    (W : FrozenHubCopies A.hub (A.actualPinPool Z r))
    (sound : ∀ i,(U i).Sound) (crop : D.Recrop U) (early : B.Earlier)

include sound crop early in
theorem label_free {i} (T : BulkReport B i) :
    T.Matches A W T.pulse.raw := by
  apply T.matches_of_original
  intro a m u
  apply T.at_old early
  rw [crop.direct]
  exact (sound i).no_old_direct (List.mem_append_right _ m)

include sound crop early in
theorem slot_match (i : Fin g) (y : Fin v) (q : B.Field Rat)
    (ok : B.coefficients q) :
    (B.census i y q ok).Matches A W (B.seed.atSlot i y q).raw := by
  rw [←B.slot_static i y q ok]
  exact B.label_free A W sound crop early _

include sound crop early in
theorem edge_match (i : Fin g) (y u : Fin v) :
    (B.inner i y u).Matches A W (B.seed.atEdge i y u).raw := by
  rw [←B.edge_static i y u]
  exact B.label_free A W sound crop early _

end BHPT.AtomPrep.PinMerge.BulkBoard
