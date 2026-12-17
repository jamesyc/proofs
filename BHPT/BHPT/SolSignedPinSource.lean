module
public import BHPT.AtomPinJointNative
public import BHPT.AtomDecompAXactual

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies
open Coins Nibble PinColor Binary PinSample
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
    (B : FrozenHubCopies H M)

abbrev SignedSource (H : List (HubPlacement v g)) :=
  (h : {h // h∈H})→Fin h.val.pins→Fin v→Rat

/-- Actual observable of the same ordered injection used by the
main physical/slot allocation. Coefficients are permitted to depend
on the original pin rank and on the selected site's host label. -/
noncomputable def signedSourceRead (q : SignedSource H) (L : List (List B.Copy)) : Rat :=
  (H.attach.map fun h=>((List.finRange h.val.pins).map fun j=>
    (L[(B.hubIndex h).val]?).elim 0
      (PinSample.valueAt j.val (fun k=>q h j (B.copyName k).tip))).sum).sum

noncomputable def signedSourceMean (q : SignedSource H) : Rat :=
  (H.attach.map fun h=>((List.finRange h.val.pins).map fun j=>
    ((B.fibre h).bank.map (fun k=>q h j (B.copyName k).tip)).sum*
      ((B.fibre h).bank.length:Rat)⁻¹).sum).sum

theorem signed_read_mean (q : SignedSource H) :
    PinSample.jointMean B.stock (B.signedSourceRead q)=B.signedSourceMean q := by
  unfold signedSourceRead signedSourceMean
  rw [joint_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  rw [joint_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact B.allocated_one_fibre h j (fun k=>q h j (B.copyName k).tip)

theorem signed_read_actual (q : SignedSource H) {L : List (List B.Copy)}
    (paid : PinSample.Joint B.stock L) :
    B.signedSourceRead q L=
      (H.attach.map fun h=>((List.finRange h.val.pins).map fun j=>
        q h j ((B.allocation paid).assigned h j).tip).sum).sum := by
  unfold signedSourceRead
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact B.realized_one_fibre paid h j (fun name=>q h j name.tip)

theorem signed_mean_grouped (q : SignedSource H) :
    B.signedSourceMean q=
      (H.attach.map fun h=>((B.fibre h).bank.map (fun k=>
        (((List.finRange h.val.pins).map fun j=>q h j (B.copyName k).tip)).sum*
          ((B.fibre h).bank.length:Rat)⁻¹)).sum).sum := by
  unfold signedSourceMean
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  simp only [Rat.mul_comm _ ((B.fibre h).bank.length:Rat)⁻¹,rat_sum_map_scale]
  rw [rat_sum_map_swap]

end BHPT.AtomPrep.PinMerge.FrozenHubCopies

namespace BHPT.AtomPrep.AtomDecomposition.Routing
open Coins Nibble PinColor Binary PinMerge PinSample
variable {g K v : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {A : U.Scaffold v} (H : D.Routing A)
    {Z : List (Fin v)} {r : Nat}
    (B : FrozenHubCopies A.hub (A.actualPinPool Z r))
    {L : List (List B.Copy)} (paid : Joint B.stock L)

theorem signed_pin_receipt (q : D.LeafID→Fin v→Rat) :
    H.pinned (B.allocation paid) q=
      B.signedSourceRead (fun h j y=>H.pinPart q h j y) L := by
  rw [B.signed_read_actual _ paid]
  rfl

end BHPT.AtomPrep.AtomDecomposition.Routing
