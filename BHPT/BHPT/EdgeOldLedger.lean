module
public import BHPT.EdgeFarePins

@[expose] public section

/-! A two-direction identity at the actual old labels, including the
nonhub skeleton, with no resampling of the free pins. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge FamilyAnchorState FrozenHubCopies PinSample Coins Nibble
variable {g K v base Q : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {w : ChargeRow F} {a τ : Rat} {b c : SourceFare F} (f : Edge v)
    (X : U.Scaffold v) {Z : List (Fin v)} {r : Nat}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    (A : FamilyAnchorState D v O E) (empty : ∀ i,(A.A i).1=0)
    (same : ∀ i,(D i).old=(U i).old)
    (P : ActualHubAllocation X.hub (X.actualPinPool Z r))
    (stay : X.extendsOld P A.label)

include empty same stay in
theorem old_receipt {d : Coefficient F v}
    (silent : ∀ i,∀ x∈(U i).hubs,∀ y,d i x y=0) :
    ((List.finRange g).map fun i =>
      (((D i).placedIDs (A.A i).1).map fun x => d i x (A.label i x)).sum).sum=
      X.skelScore d+X.paidScore P d := by
  have t := X.signed_labels P stay d silent
  rw [newScore,chronNew,U.signed_gather] at t
  simp only [AnchorTopology.anchors,List.map_append,List.sum_append,rat_sum_map_add] at t
  simp only [empty,AnchorTopology.placedIDs,same,List.take_zero,List.append_nil]
  unfold evalAt at t
  grind

include empty same stay in
theorem pair_at_old (v0 : 0<v) (bb : Under b w a) (cc : Under c w a)
    (a0 : 0≤a) (off : U.offHubs w) :
    (v:Rat)⁻¹*(A.realizedFare b f.high+A.realizedFare c f.low)=
      X.skelScore (tipPair f b c)+X.paidScore P (tipPair f b c) := by
  rw [←old_receipt X A empty same P stay ((tip_pair_price f v0 bb cc a0).hubs off)]
  unfold realizedFare tipPair
  rw [←rat_sum_map_add,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [←rat_sum_map_add,←rat_sum_map_scale]

variable (B : FrozenHubCopies X.hub (X.actualPinPool Z r))
    (low : B.DriftBasis (X.pinRow w) Q) (price : U.RowPrice w v v base (12*v))
    (a0 : 0≤a) (bb : Under b w a) (cc : Under c w a)
    (τ0 : 0<τ) (large : sparseCut 4 base Q τ a≤v)

include empty same in
theorem pair_at_old_upper {L : List (List B.Copy)} (paid : Joint B.stock L)
    (agree : X.extendsOld (B.allocation paid) A.label)
    (hit : (tipAlarm f X B low price a0 bb cc τ0 large).signal L=false) :
    (v:Rat)⁻¹*(A.realizedFare b f.high+A.realizedFare c f.low) <
      X.skelScore (tipPair f b c)+X.forecast B (tipPair f b c)+τ := by
  rw [pair_at_old f X A empty same _ agree price.unit_pos bb cc a0 price.off]
  have m := pin_paid_close f X B low price a0 bb cc τ0 large paid hit
  grind

end BHPT.AtomPrep.AtomDecomposition.Scaffold
