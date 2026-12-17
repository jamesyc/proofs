module
public import BHPT.SolSettledSurvival
public import BHPT.SolFreshTerminalKeep
public import BHPT.PhysicalAdmission

@[expose] public section

namespace BHPT.AtomPrep.Decomp.Stage
open PinMerge PinColor Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition BulkSnapshot Binary PinSample TerminalMoments Expansion

variable {g K w l v n : Nat} {F : Family g} (S : Stage F K w l v)
    (crop : S.Crops) (X : S.uncut.Scaffold v)
    {R : (S.result crop).Expansion} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    {Z : List (Fin v)} {r : Nat}
    {A : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub}
    (M : BulkSelection A) (same : A.mask=X.actualPinPool Z r)
    {q : List (List (M.namedStock same).Copy)} (paid : PinSample.Joint (M.namedStock same).stock q)
    {p : Rat} {pair cap b : Nat}

variable {Q : NativeAnchorState (S.result crop) v (X.oldSlots ((M.namedStock same).allocation paid)) (X.oldEdges ((M.namedStock same).allocation paid))} {tr : Trace v}
    (run : NativeAnchorRun (S.sound crop) p (S.freshStart crop X ((M.namedStock same).allocation paid) pair cap) ((S.freshStart crop X ((M.namedStock same).allocation paid) pair cap)).cur.todo)
    (hit : run.Reaches Q tr)
    (rule : run.Consistent (fun Y=>Y.ShortReady X.hub r pair cap b) (fun Y i h row=>
      row.tags=(aux (T.actualAnchor t scale protect)).tags
        (BulkGauge.state (T.colors.bulkPaint t scale protect) M.d M.k M.ω) M.σ ∧
      row.charge=anchorCharge (S.result crop) i ((S.result crop i).current (Y.cur.A i).1 h)))

set_option quotPrecheck false
local notation "O" => (M.namedStock same).allocation paid
local notation "paint" => T.colors.bulkPaint t scale protect
local notation "st" => BulkGauge.state paint M.d M.k M.ω
local notation "installed" => settledInstalled run hit

set_option maxHeartbeats 850000 in
include rule in
noncomputable def settled_terminal_survive
    (away : Q.cur.GuestFar) (home : Q.cur.S.fixedHubs=X.hub) (rad : r≤Q.cur.S.radius)
    (ids : ∀ (h : {x // x∈X.hub}) j,∃ k∈nativeHubSelectedCopies (M.namedStock same).bank (M.namedStock same).n
      (M.namedStock same).d (M.namedStock same).keep (M.namedStock same).tape h.val,
      ((O).assigned h j)=(M.namedStock same).copyName k)
    : let empty := S.fresh_empty crop X O pair cap
      let S₁ := settledProgram T t scale protect r run hit empty away home rad false
      let S₂ := settledProgram T t scale protect r run hit empty away home rad true
      ∀ {Z : State (atomChoiceHypergraph (S₁.live st M.σ))} {u : Nat}
        (pay : BulkReceipt (S₁.live st M.σ) (S₂.live st M.σ) Z u),
      let frame := (installed).layout.frame (R.pay pay.paid)
      {H : ProtectedSurvival (notTerminal (paint).stock st M.σ)
          (Leaf.paidResidual frame) (Leaf.unpaidSeats frame) //
          H.old=X.skeletonEdges ∧ H.masked=X.occupied} := by
  intro empty S₁ S₂ Z u pay
  exact Expansion.settled_full_terminal_survival T t scale protect O r run hit empty away home rad
    M.d M.k M.ω M.σ A.named ids
    (S.fresh_keeps_terminal crop X (pair:=pair) (cap:=cap) O (notTerminal (paint).stock st M.σ))
    (fun Y=>Y.ShortReady X.hub r pair cap b)
    (fun Y i h row=>row.charge=anchorCharge (S.result crop) i
      ((S.result crop i).current (Y.cur.A i).1 h)) rule pay

end BHPT.AtomPrep.Decomp.Stage
