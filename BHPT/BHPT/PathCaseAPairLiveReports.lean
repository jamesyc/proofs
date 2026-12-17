module
public import BHPT.PathCaseAPairAlarm
public import BHPT.PathCaseASlotEnrollment

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary Decomp AtomDecomposition FamilyAnchorState NativeAnchorRun
variable {v g c K w : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
    (B : BulkBoard R v c) (M : B.Changes)
    {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : U.Sound}
    {A Z : NativeAnchorState U v O E} {W : List (Fin g)} {tr : Trace v}
    {limit L : Fin g→Nat} {exp : Nat} {price C err : Rat}
    (dom : D.Recrop U) (early : B.Earlier)
    (run : NativeAnchorRun good p A W) (zero : ∀ i,(A.cur.A i).1=0) (names : B.label=Z.cur.label)
    (ready : U.Ready L w v exp price C) (cost : D.Costed w v limit)
    (X : U.Scaffold v) {Y : List (Fin v)} {r : Nat}
    (J : ActualHubAllocation X.hub (X.actualPinPool Y r)) (keep : X.extendsOld J B.label)
    (mark : Fin D.jobs.length→Nat→Bool) (same : ∀ a n,(M a).marked n=mark a n)

include dom early zero names ready cost keep same in
theorem path_pair_banked_from_original
    (bound : B.floor⁻¹*B.amp^2≤C)
    (review : ∀ card∈B.seed.pairCards mark U,
      BulkSeed.NewScore card.pulse run Z tr U err C)
    (i : Fin g) (y z : Fin v) (s t n : Rat)
    (sk : Box (X.skelScore ((B.ordinaryInner M i y z).scaledRow v)) s)
    (pin : Box (X.paidScore J ((B.ordinaryInner M i y z).scaledRow v)) t)
    (drift : Box (((B.ordinaryInner M i y z).pulse.onOriginal U).compensator run tr/(v:Rat)) n)
    (fee0 : 0≤s+t+(err+n)) :
    (B.ordinaryInner M i y z).Banked (s+t+(err+n)) := by
  let T := B.ordinaryInner M i y z
  have peak : T.peak≤C := bound
  have alarm := review _ (B.seed.native_pair_card mark U i y z)
  change BulkSeed.NewScore ((B.seed.pathOrdinaryPair mark i y z).onOriginal U) run Z tr U err C at alarm
  rw [←B.ordinary_inner_static M mark same i y z] at alarm
  exact T.bank_on_original dom early (zero i) names run ready cost X J peak keep sk pin alarm drift fee0

include dom early zero names ready cost keep same in
theorem path_parent_banked_from_original (bound : B.floor⁻¹*B.amp≤C)
    (V : BulkSeed.Tests R v)
    (review : ∀ i y,∀ q∈BulkSeed.withSpurParents V mark y,
      BulkSeed.NewScore ((B.seed.atSlot i y q).onOriginal U) run Z tr U err C)
    (i : Fin g) (y : Fin v) (s t n : Rat)
    (sk : Box (X.skelScore ((B.census i y (B.spurParents M) (B.spur_parents_coeffs M)).scaledRow v)) s)
    (pin : Box (X.paidScore J ((B.census i y (B.spurParents M) (B.spur_parents_coeffs M)).scaledRow v)) t)
    (drift : Box (((B.census i y (B.spurParents M) (B.spur_parents_coeffs M)).pulse.onOriginal U).compensator run tr/(v:Rat)) n)
    (fee0 : 0≤s+t+(err+n)) :
    (B.census i y (B.spurParents M) (B.spur_parents_coeffs M)).Banked (s+t+(err+n)) := by
  let T := B.census i y (B.spurParents M) (B.spur_parents_coeffs M)
  have peak : T.peak≤C := by
    change B.floor⁻¹*B.amp^1≤C
    rwa [Rat.pow_one]
  have alarm := review i y (B.spurParents M) (B.path_spur_parents_registered M V mark same y)
  rw [←B.slot_static i y (B.spurParents M) (B.spur_parents_coeffs M)] at alarm
  exact T.bank_on_original dom early (zero i) names run ready cost X J peak keep sk pin alarm drift fee0

end BHPT.AtomPrep.PinMerge.BulkBoard
