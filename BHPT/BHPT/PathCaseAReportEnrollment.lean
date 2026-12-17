module
public import BHPT.PathCaseASignedReportKinds
public import BHPT.PathCaseADegreeBankJoin
public import BHPT.PathCaseAPairCenteredPin

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary Decomp AtomDecomposition PinSample
open FamilyAnchorState FamilyAnchorState.NativeAnchorRun
variable {v g c K w : Nat} {F : Family g} {U D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c) (M : B.Changes)
    (mark : Fin D.jobs.length→Nat→Bool)
    (same : ∀ a n,(M a).marked n=mark a n)
    (pre : BulkSeed.Tests R v)
local notation "V" => BulkSeed.withPathDegree
  (BulkSeed.withSpurParents (BulkSeed.withPathSlots pre mark) mark) mark

include same in
theorem path_report_named_slots (y : Fin v) :
    B.ordinaryCoefficient M∈V y ∧ B.spurParents M∈V y ∧ B.plainPathDegree M∈V y := by
  have tag : ∀ a x,B.tagged M a x=mark a x.val := fun a x=>same a x.val
  exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (B.path_slot_enrolled_native M pre mark tag y)),
    List.mem_cons_of_mem _ (B.path_spur_parents_registered M (BulkSeed.withPathSlots pre mark) mark same y),
    B.path_degree_enrolled_native M (BulkSeed.withSpurParents (BulkSeed.withPathSlots pre mark) mark) mark tag y⟩

variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : U.Sound}
    {A Z : NativeAnchorState U v O E} {W : List (Fin g)} {tr : Trace v}
    (run : NativeAnchorRun good p A W) {err C : Rat}

include same in
theorem path_reports_selected_fresh
    (slots : ∀ i y,∀ q∈V y,BulkSeed.NewScore ((B.seed.atSlot i y q).onOriginal U) run Z tr U err C)
    (pairs : ∀ i y z,BulkSeed.NewScore ((B.seed.pathOrdinaryPair mark i y z).onOriginal U) run Z tr U err C) :
    ∀ i kind,BulkSeed.NewScore ((B.pathReport M i kind).pulse.onOriginal U) run Z tr U err C := by
  intro i kind
  cases kind with
  | occupation y =>
    change BulkSeed.NewScore (((B.census i y _ (B.ordinary_coefficient_good M)).pulse).onOriginal U) run Z tr U err C
    rw [B.slot_static]
    exact slots i y _ (B.path_report_named_slots M mark same pre y).1
  | parent y =>
    change BulkSeed.NewScore (((B.census i y _ (B.spur_parents_coeffs M)).pulse).onOriginal U) run Z tr U err C
    rw [B.slot_static]
    exact slots i y _ (B.path_report_named_slots M mark same pre y).2.1
  | degree y =>
    change BulkSeed.NewScore (((B.census i y _ (B.plain_path_coeffs M)).pulse).onOriginal U) run Z tr U err C
    rw [B.slot_static]
    exact slots i y _ (B.path_report_named_slots M mark same pre y).2.2
  | interior y z =>
    change BulkSeed.NewScore (((B.ordinaryInner M i y z).pulse).onOriginal U) run Z tr U err C
    rw [B.ordinary_inner_static M mark same i y z]
    exact pairs i y z

variable (X : U.Scaffold v) {Z₀ : List (Fin v)} {r : Nat}
    (stock : FrozenHubCopies X.hub (X.actualPinPool Z₀ r)) {q : List (List stock.Copy)}
    (paid : Joint stock.stock q) (sound : U.Sound) (crop : D.Recrop U) (early : B.Earlier)
    {L limit : Fin g→Nat} {exp : Nat} {z price : Rat}
    (ready : U.Ready L w v exp price C) (cost : D.Costed w v limit)

include same sound crop early ready cost in
theorem path_reports_selected_old (slot : B.floor⁻¹*B.amp≤C) (edge : B.floor⁻¹*B.amp^2≤C)
    (passed : B.seed.Passed X stock V v price C paid)
    (pairs : ∀ i y u,X.Reviewed stock paid v price C ⟨i,(B.seed.pathOrdinaryPair mark i y u).raw⟩) :
    ∀ i kind,Box (B.pinDeviation X stock paid v (B.pathReport M i kind)) price := by
  intro i kind
  cases kind with
  | occupation y =>
    exact B.slot_review X stock sound crop early ready cost paid passed i y
      (B.ordinary_coefficient_good M) (B.path_report_named_slots M mark same pre y).1 slot
  | parent y =>
    exact B.slot_review X stock sound crop early ready cost paid passed i y
      (B.spur_parents_coeffs M) (B.path_report_named_slots M mark same pre y).2.1 slot
  | degree y =>
    exact B.slot_review X stock sound crop early ready cost paid passed i y
      (B.plain_path_coeffs M) (B.path_report_named_slots M mark same pre y).2.2 slot
  | interior y u =>
    exact B.path_reviewed_pin_center M X stock paid sound crop early ready cost
      mark same i y u edge (pairs i y u)

end BHPT.AtomPrep.PinMerge.BulkBoard
