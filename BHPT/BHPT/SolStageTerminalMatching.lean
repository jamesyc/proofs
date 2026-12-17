module
public import BHPT.PhysicalPrimaryResidual
public import BHPT.SolSettledTerminalMatch

@[expose] public section

/-! Same-settlement paid terminal matching and residual degree. -/
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion
variable {v g K w l n : Nat} {F : Family g}
    (S : Stage F K w l v) (crop : S.Crops) (X : S.uncut.Scaffold v)
    {R : (S.result crop).Expansion} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (offer : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub)

    {L L' : Fin g→Nat} {exp : Nat} {z C₀ : Rat}
    (cost : (S.result crop).Costed w v L) (ready : S.uncut.Ready L' w v (exp+5) z C₀)
    (fit : Fits n F) (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (tag : Fin 5) (small : C.jointFloor≤1)

open TerminalMoments
variable (k : Nat) (u : Fin v) (d : Nat) (δ e ε μ : Rat)


variable (M : BulkSelection offer) (U : S.PressureReceipt crop X T t scale protect r D₀ b α α1 rate cap thin offer
  cost ready fit Q low tag small k u d δ e ε μ M)
  {H₀ j₁ : Nat} {uPin : Rat}
  (I : S.IncomingScale crop X T t scale protect r D₀ offer (exp:=exp+5) Q δ e H₀ j₁ uPin)
  {H j Ld c₀ pair : Nat} {bill err : Rat}
  (P : S.PressureScale crop X T t scale protect r D₀ b α offer k δ e ε μ Q H j Ld c₀ pair z bill err)

local notation "load" => thinLoad v Ld
local notation "Chart" => (TipBook.Tape.chartRate C.jointFloor)
local notation "Stock" => (T.colors.bulkPaint t scale protect)
variable (tests : BulkSeed.Tests R v)



open SmallMenu
variable (ξ : Nat)
local notation "p₀" => (2*Chart^4/(v:Rat))
local notation "guest" => skeletonPerGuest v w K
local notation "oldWidth" => (X.columnCap*guest)
local notation "edge" => (oldWidth+1)
local notation "slot" => (guest+(X.bound.fixedDegree+1)^X.bound.radius)
local notation "rail" => railWidth v w K l r D₀ pair load load
local notation "shadow" => ((D₀+1)^r+(b+2*(D₀+1)^r))
local notation "toll" => signedToll v rail slot edge D₀ b r Chart α δ e p₀ z bill err


local notation "collect" => captureCost v shadow ξ X.columnCap

local notation "st" => BulkGauge.state Stock M.d M.k M.ω
local notation "W" => M.namedStock I.mask

variable {a : Rat} (a0 : 0<a) (a1 : a≤C.leaf)
    (degreeCap : Nat) (amp gain : Nat) (gain0 : 0<gain) (bound : α≤(amp:Rat))
    (size : 3*gain*amp*((X.bound.fixedDegree+1)^r+X.columnCap)≤v)
    (G₀ h n' ℓ : Nat) (μ' η : Rat) (meterSize : (K+1:Nat)≤μ') (η0 : 0<η)
    (large : bulkPaidCutoff K 5 4 G₀ h α C.jointFloor ε μ μ' η≤v)
    (sizes : BulkSizes v G₀ h D₀ (b+2*(D₀+1)^r) r n' ℓ)
    (v4 : 4≤v) (sparse : pair*v.log2^3≤v) (nonhub : (S.result crop).NonhubCap pair)
    (sat : totalEdges F=hostBudget n)
    (fee : Rat)
    (testsOK : ∀ y,J.terminalCensus C M.k y ⊆ tests y)

set_option quotPrecheck false
local notation "start(" q ")" => S.freshStart crop X ((W).allocation q) pair load
local notation "empty(" q ")" => S.fresh_empty crop X ((W).allocation q) pair load
local notation "prog(" q "," run "," hit "," far "," home "," rad "," aux ")" =>
  settledProgram T t scale protect r run hit (empty(q)) far home rad aux
local notation "table(" run "," hit ")" => settledTable (R:=R) run hit
local notation "weighted(" q "," run "," hit "," far "," home "," rad ")" =>
  settledWeightedWatches T t scale protect r run hit (empty(q)) far home rad
    cost D₀ b α α1 rate cap thin st M.σ δ e ε μ U.window a0 a1
local notation "marks(" q "," run "," hit "," far "," home "," rad ")" =>
  settledMarkedWatches T t scale protect r run hit (empty(q)) far home rad
    cost D₀ b α α1 rate cap thin st M.σ δ e ε μ U.window M.k

set_option maxHeartbeats 4200000 in
include P amp gain gain0 bound size meterSize η0 large sizes v4 sparse nonhub sat testsOK in
theorem primary_paid_terminal
    {q : List (List (W).Copy)} (paid : PinSample.Joint (W).stock q)
    (inc : ∀ y,offer.incomingTarget uPin y≤((W).allocation paid).incomingDegree y)
    (run : NativeAnchorRun (S.sound crop) p₀ (start(paid)) (start(paid)).cur.todo)
    {Y : NativeAnchorState (S.result crop) v (X.oldSlots ((W).allocation paid)) (X.oldEdges ((W).allocation paid))}
    {hist : Trace v} (hit : run.Reaches Y hist) (far : Y.cur.GuestFar) (home : Y.cur.S.fixedHubs=X.hub)
    (rad : r≤Y.cur.S.radius) (short : Y.ShortReady X.hub r pair load load)
    (enough : BulkBoard.residualFee g v w J.a D₀ (X.columnCap*skeletonPerGuest v w K) (thinLoad v Ld)
      (captureCost v ((D₀+1)^r+(b+2*(D₀+1)^r)) ξ X.columnCap) gain α δ e η fee uPin C≤(degreeCap:Rat)) :
    let G := provisionalPressureBoard T t scale protect r run hit (empty(paid)) far home rad
      cost D₀ b α α1 rate cap thin st M.σ δ e ε μ U.window
    let NS := prog(paid,run,hit,far,home,rad,false)
    let NA := prog(paid,run,hit,far,home,rad,true)
    (∀ i y (f : G.Field Rat),∀ ok : G.coefficients f,f∈tests y→(G.census i y f ok).Banked toll) →
    S.uncut.SmallCapture G.radius collect G.label →
    (∀ y,G.sourcePlan (fun _=>1) y/(v:Rat) - fee≤G.primaryCount y) →
    (∀ y,G.uncoloredDegree y-G.degreeErase y-((v:Rat)*(v:Rat))*
        (3*δ+(6*α/C.jointFloor)*e)≤G.incidentPlan y) →
    (∀ a aux,(settledMenu T t scale protect r run hit (empty(paid)) far home rad a aux).LocalAdmitted st M.σ) →
    (∀ i y,((List.finRange (S.result crop).jobs.length).map fun a => (NS.menu a).atSlot st M.σ i y).sum≤1) →
    (∀ f,((List.finRange (S.result crop).jobs.length).map fun a => (NS.menu a).atPhysical st M.σ f).sum≤1) →
    ∃ B : State (atomChoiceHypergraph (NS.live st M.σ)),
    ∃ Pay : BulkReceipt (NS.live st M.σ) (NA.live st M.σ) B
      (PinColor.copiesAt v (bulkHostFraction K (bulkPointConstant K (α^K) C.jointFloor) μ μ' η)),
        (∀ X∈weighted(paid,run,hit,far,home,rad),Box
          (X.cost Pay.paid.choices-X.mean (NS.live st M.σ) (NS.normalized st M.σ)) (η*(v:Rat))) ∧
        (∀ X∈marks(paid,run,hit,far,home,rad),Box
          (X.cost Pay.paid.choices-X.mean (NS.live st M.σ) (NS.normalized st M.σ)) (η*(v:Rat))) ∧
        (∀ y,(Leaf.paidResidual ((settledInstalled run hit).layout.frame (R.pay Pay.paid))).degree y ≤
          (rawTerminalGraph Stock st M.σ 1).degree y+degreeCap) := by
  intro G NS NA census capture source color admit slots edges
  obtain ⟨B,Pay,weighted,marks,watched⟩ := settled_pay_terminal T t scale protect r run hit
    (empty(paid)) far home rad cost D₀ b α α1 rate cap thin st M.σ δ e ε μ U.window a0 a1 M.k
    short nonhub sparse ready.few v4 G₀ h n' ℓ μ' η meterSize η0 large sizes admit slots edges
  exact ⟨B,Pay,weighted,marks,S.primary_residual crop X T t scale protect r D₀ b α α1 rate cap thin
    offer cost ready fit Q low tag small k u d δ e ε μ M U I P tests ξ paid inc run hit far home rad
    short census capture fee source color η Pay.paid watched sat amp gain gain0 bound size testsOK degreeCap enough⟩

end BHPT.AtomPrep.Decomp.Stage
