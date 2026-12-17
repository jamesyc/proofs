module
public import BHPT.PhysicalCaptureRelease
public import BHPT.PhysicalOrdinaryColor

@[expose] public section

/-! One execution of the common pin and anchor choices with all
short-path capture tests, a banked census and the installed pressures.
Both auxiliary lists remain open for additional weighted readings. -/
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
local notation "chart" => (TipBook.Tape.chartRate C.jointFloor)
local notation "Stock" => (T.colors.bulkPaint t scale protect)
variable (V : BulkSeed.Tests R v)
   (extra : List (PinSample.Alarm (M.namedStock I.mask).stock))


open SmallMenu
variable (ξ : Nat)
local notation "p₀" => (2*chart^4/(v:Rat))
local notation "guest" => skeletonPerGuest v w K
local notation "old" => (X.columnCap*guest)
local notation "edge" => (old+1)
local notation "slot" => (guest+(X.bound.fixedDegree+1)^X.bound.radius)
local notation "rail" => railWidth v w K l r D₀ pair load load
local notation "shadow" => ((D₀+1)^r+(b+2*(D₀+1)^r))
local notation "toll" => signedToll v rail slot edge D₀ b r chart α δ e p₀ z bill err


local notation "collect" => captureCost v shadow ξ X.columnCap
local notation "degreeY" => ordinaryDegreeRows T t scale protect r α α1 rate cost
def PressureSettlement (credit : Option Nat := none) : Prop :=
    let W := M.namedStock I.mask
    ∃ q, ∃ paid : PinSample.Joint W.stock q,
    let st := BulkGauge.state (T.colors.bulkPaint t scale protect) M.d M.k M.ω
    (nativePinSeed T t scale protect r st M.σ).Passed X W V v z C₀ paid ∧
    (∀ y,offer.incomingTarget uPin y≤(W.allocation paid).incomingDegree y) ∧
    S.PinExtras X W q extra credit ∧
    (∀ y x,
        let test := TipBook.protectedSurvey (D:=S.result crop) W.keep y x (fun _=>1)
          (fun _=>⟨by decide,Rat.le_refl⟩) C.ρ
        W.fixedDrift (J.pinMarkWeight W.keep x) y-uPin*(v:Rat)-1<
          J.route.pinned (W.allocation paid) test.q) ∧
    (∀ h j,∃ k∈nativeHubSelectedCopies W.bank W.n W.d W.keep W.tape h.val,
        (W.allocation paid).assigned h j=W.copyName k) ∧
    let O := (M.namedStock I.mask).allocation paid
    let A := S.freshStart crop X O pair load
    let P := T.actualAnchor t scale protect
    let p := 2*chart^4/(v:Rat)
    ∃ run : NativeAnchorRun (S.sound crop) p A A.cur.todo,
      run.Consistent (fun Y=>Y.ShortReady X.hub r pair load load) (fun Y i h row=>
        row.tags=(aux P).tags st M.σ ∧
        row.charge=anchorCharge (S.result crop) i ((S.result crop i).current (Y.cur.A i).1 h)) ∧
      ∀ other : List run.Alarm,(other.map Alarm.cost).sum<21/32→
      ∃ Y hist,∃ hit : run.Reaches Y hist,∃ far : Y.cur.GuestFar,∃ home : Y.cur.S.fixedHubs=X.hub,
      ∃ rad : r≤Y.cur.S.radius,
      let empty := S.fresh_empty crop X O pair load
      let G := provisionalPressureBoard T t scale protect r run hit empty far home rad
        cost D₀ b α α1 rate cap thin st M.σ δ e ε μ U.window
      let U := settledProgram T t scale protect r run hit empty far home rad false
      Y.ShortReady X.hub r pair load load ∧
      (∀ a∈other,a.fail Y hist=false) ∧
      (∀ i y (f : G.Field Rat),∀ ok : G.coefficients f,f∈V y→
        (G.census i y f ok).Banked toll) ∧
      S.uncut.SmallCapture G.radius collect G.label ∧
      (∀ y,G.uncoloredDegree y-G.degreeErase y-((v:Rat)*(v:Rat))*
        (3*δ+(6*α/C.jointFloor)*e)≤G.incidentPlan y) ∧
      (∀ a backup,(settledMenu T t scale protect r run hit empty far home rad a backup).LocalAdmitted st M.σ) ∧
      (∀ i y,((List.finRange (S.result crop).jobs.length).map fun a =>
        (U.menu a).atSlot st M.σ i y).sum≤1) ∧
      (∀ f,((List.finRange (S.result crop).jobs.length).map fun a =>
        (U.menu a).atPhysical st M.σ f).sum≤1)


private theorem pin_price {x y : Rat} (h : x<1/64) (u : y<1/8) : x+y<5/32 := by grind
private theorem row_price {x y : Rat} (h : x<1/64) (u : y<21/32) : x+y<11/16 := by grind

set_option maxHeartbeats 4000000 in
include P in
theorem settle_pressure (plain : ∀ y,(fun _ _=>1)∈V y)
    (feeOne : C.jointFloor⁻¹*α≤C₀) (feeTwo : C.jointFloor⁻¹*α^2≤C₀)
    (history : SkeletalHistory v g 1)
    (bills : history.map Prod.fst=S.nonhubDegreeBills)
    (chron : X.skel=(history.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse)
    (skelLedger : ∀ y,(labelMultiplicity (history.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1)
    (wide : ∀ y,(V y).length+1≤v^exp)
    (large : bulkAlarmCutoff K (exp+5) err C₀≤v)
    (scr : Screen v shadow ξ)
    (mesh : 4*shadow*Q≤blockSize v ξ)
    (toll' : 4*2^ξ*shadow*c₀≤v)
    (read : ∀ q∈degreeY,q.Read Stock M.d M.k M.ω M.σ δ e)
    (budget : (extra.map PinSample.Alarm.cost).sum<1/8) (request : Bool := false) :
    S.PressureSettlement crop X T t scale protect r D₀ b α α1 rate cap thin offer cost ready fit Q low
      tag small k u d δ e ε μ M U I (Ld:=Ld) (pair:=pair) (err:=err) (bill:=bill) V extra ξ (if request then some c₀ else none) := by

  let B₀ := M.namedStock I.mask
  let arms := X.maskPinAlarms B₀ low ready.few J.v0 ready.original ready.fits mesh
  have price : (arms.map PinSample.Alarm.cost).sum<1/64 :=
    X.mask_pin_cost B₀ low ready.few J.v0 ready.original ready.fits mesh scr
  have per : ((arms++extra).map PinSample.Alarm.cost).sum<5/32 := by
    rw [List.map_append,List.sum_append]
    exact pin_price price budget
  have draw := S.pressure_run crop X T t scale protect r D₀ b α α1 rate cap thin offer
    cost ready fit Q low tag small k u d δ e ε μ M U I P V (arms++extra) plain
    feeOne feeTwo history bills chron skelLedger wide large per request
  obtain ⟨q,paid,passed,incoming,paidRows,mark,win,run,rule,advance⟩ := draw
  refine ⟨q,paid,passed,incoming,S.pin_extras_tail X paidRows,
    mark,win,run,rule,?_⟩
  intro other otherFee
  let A := S.freshStart crop X (B₀.allocation paid) pair load
  have terms := S.pressure_terms crop X T t scale protect r D₀ b α offer k δ e ε μ Q H j Ld
    c₀ pair z bill err P fit
  let alarms := run.screenAlarms A.cur.todo_balanced J.same ready.original X.valid.no_hub ready.fits
    ready.few J.v0 terms.lawful terms.rate toll'
  have price' : (alarms.map Alarm.cost).sum<1/64 :=
    run.screen_alarm_cost A.cur.todo_balanced J.same ready.original X.valid.no_hub ready.fits
      ready.few J.v0 terms.lawful terms.rate toll' scr
  have per' : ((alarms++other).map Alarm.cost).sum<11/16 := by
    rw [List.map_append,List.sum_append]
    exact row_price price' otherFee
  obtain ⟨Y,hist,hit,far,home,rad,short,safe,census,admit,slots,edges⟩ :=
    advance (alarms++other) per'
  refine ⟨Y,hist,hit,far,home,rad,short,fun a m=>safe a (List.mem_append_right _ m),?_,?_,?_,
    admit,slots,edges⟩
  · exact S.pressure_census crop X T t scale protect r D₀ b α α1 rate cap thin offer
      cost ready fit Q low tag small k u d δ e ε μ M U I P V paid feeOne passed
      run rule hit far home rad census
  · exact S.screen_release crop X B₀ low ready.few J.v0 ready.original ready.fits mesh paid
      (S.pin_extras_head X paidRows) terms.lawful terms.rate toll'
      run J.same A.cur.todo_balanced hit (fun a m=>safe a (List.mem_append_left _ m))
  · exact settled_ordinary_color T t scale protect r D₀ b α α1 rate cap thin cost offer run hit
      (S.fresh_empty crop X (B₀.allocation paid) pair load) far home rad M δ e ε μ U.window
      read ready.few I.e0

end BHPT.AtomPrep.Decomp.Stage
