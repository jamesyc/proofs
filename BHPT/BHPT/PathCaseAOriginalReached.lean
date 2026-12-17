module
public import BHPT.PathCaseAOriginalRun
public import BHPT.TerminalOrdinaryDynamic

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge PinColor Coins Nibble FamilyAnchorState NativeAnchorRun
variable {v g K c : Nat} {F : Family g} {U : AtomDecomposition F K}
    (X : U.Scaffold v) {Z : List (Fin v)} {r : Nat}
    (O : ActualHubAllocation X.hub (X.actualPinPool Z r))
    {p : Rat} {good : U.Sound} {A Y : NativeAnchorState U v (X.oldSlots O) (X.oldEdges O)}
    {W : List (Fin g)} (R : NativeAnchorRun good p A W) {tr : Trace v} (hit : R.Reaches Y tr)

include hit in
theorem path_reached_old (start : X.extendsOld O A.cur.label) : X.extendsOld O Y.cur.label := by
  intro i a m
  exact (BulkPulse.retained R hit (List.mem_append_left _ m)).trans (start i a m)

include hit in
/-- Same chronology gives the true local masks, the original fixed labels,
and actual colored new occupancy for the P3 scoped board. -/
theorem path_reached_frame (P : NativeAnchorPaint v g c)
    (st : BulkStatus v g) (σ : BulkTape v g c) (pair cap b : Nat)
    (rule : R.Consistent (fun Q=>Q.ShortReady X.hub r pair cap b)
      (fun Q i h row=>row.tags=P.tags st σ ∧
        row.charge=anchorCharge U i ((U i).current (Q.cur.A i).1 h)))
    (startOld : X.extendsOld O A.cur.label) (startNew : PaintedNew P st σ A) :
    Y.ShortReady X.hub r pair cap b ∧ X.extendsOld O Y.cur.label ∧ PaintedNew P st σ Y :=
  ⟨NativeAnchorRun.Consistent.final R rule hit, X.path_reached_old O R hit startOld,
    R.reached_painted_new P st σ startNew (fun Q=>Q.ShortReady X.hub r pair cap b)
      (fun Q i h row=>row.charge=anchorCharge U i ((U i).current (Q.cur.A i).1 h)) rule hit⟩

/-- Matching packed inks see the same occupancy; stripping masks or
changing inverse-density weights cannot change a physical color. -/
theorem path_reached_retag (P Q : NativeAnchorPaint v g c) (st : BulkStatus v g) (σ : BulkTape v g c)
    (stock : P.stock=Q.stock) (slot : P.slotColor=Q.slotColor) (direct : P.directColor=Q.directColor)
    (seen : PaintedNew P st σ Y) : PaintedNew Q st σ Y := by
  constructor
  · intro i y m
    rw [←stock,←slot]
    exact seen.slots i y m
  · intro e m
    rw [←stock,←direct]
    exact seen.edges e m

end BHPT.AtomPrep.AtomDecomposition.Scaffold
