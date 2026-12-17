module
public import BHPT.SolPaidParentRadius
public import BHPT.SolActualWeightedTail

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState Binary TerminalMoments
variable {v g K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r : Nat) {p : Rat} {good : D.Sound}
    {A P : NativeAnchorState D v O E} {W : List (Fin g)}
    (run : NativeAnchorRun good p A W) {hist : Trace v} (reach : run.Reaches P hist)
    (empty : ∀ i,(A.cur.A i).1=0)
    (gfar : P.cur.GuestFar) (home : P.cur.S.fixedHubs=X.hub)
    (rad : r≤P.cur.S.radius)

local notation "paint" => T.colors.bulkPaint t scale protect
local notation "S" => settledTable (R:=R) run reach
local notation "prog(" x ")" => settledProgram T t scale protect r run reach empty gfar home rad x

set_option maxHeartbeats 800000 in
theorem settled_actual_parent_far (st : BulkStatus v g) (σ : BulkTape v g 5)
    {Q : State (atomChoiceHypergraph ((prog(false)).live st σ))} {m : Nat}
    (paid : BulkReceipt ((prog(false)).live st σ) ((prog(true)).live st σ) Q m)
    {Z : List (Fin v)} {r₀ : Nat} (pins : ActualHubAllocation X.hub (X.actualPinPool Z r₀))
    (same : ∀ i,∀ x∈(U i).old,(settledInstalled run reach).label i x=X.oldLabel pins i x)
    (h : Nat) (pinReach : h+h≤r₀) (ordinaryReach : h+h≤r)
    (u : D.LeafID) :
    let V := (settledInstalled run reach).ledger (R.pay paid.paid)
    ¬Within (hubIncidence (rosterHome X.hub)) (h+h) (.inl (V.image u)) (.inr (V.guest u)) := by
  exact J.route.paid_parent_far R (settledInstalled run reach) pins paid.paid J.same same (h+h) pinReach
    (fun inQ near=>settled_paid_slot_far T t scale protect r run reach empty gfar home rad st σ paid inQ
      (radius_widen ordinaryReach near)) u

end BHPT.AtomPrep.AtomDecomposition.Expansion
