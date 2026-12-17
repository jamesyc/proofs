module
public import BHPT.PhysicalPrimaryPressure

@[expose] public section

/-! Actual pressure settlement with the complete signed source lower
estimate and all earlier degree, slot, physical and census controls.
The extra alarm list can be the registered weighted terminal readings. -/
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
   (extra : List (PinSample.Alarm (M.namedStock I.mask).stock))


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
local notation "degreeY" => ordinaryDegreeRows T t scale protect r α α1 rate cost
def PrimarySettlement (fee : Rat) : Prop :=
    let W := M.namedStock I.mask
    ∃ q, ∃ paid : PinSample.Joint W.stock q,
    let st := BulkGauge.state (T.colors.bulkPaint t scale protect) M.d M.k M.ω
    (nativePinSeed T t scale protect r st M.σ).Passed X W tests v z C₀ paid ∧
    (∀ y,offer.incomingTarget uPin y≤(W.allocation paid).incomingDegree y) ∧
    (∀ a∈extra,a.signal q=false) ∧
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
    let p := 2*Chart^4/(v:Rat)
    ∃ run : NativeAnchorRun (S.sound crop) p A A.cur.todo,
      run.Consistent (fun Y=>Y.ShortReady X.hub r pair load load) (fun Y i h row=>
        row.tags=(aux P).tags st M.σ ∧
        row.charge=anchorCharge (S.result crop) i ((S.result crop i).current (Y.cur.A i).1 h)) ∧
      ∃ Y hist,∃ hit : run.Reaches Y hist,∃ far : Y.cur.GuestFar,∃ home : Y.cur.S.fixedHubs=X.hub,
      ∃ rad : r≤Y.cur.S.radius,
      let empty := S.fresh_empty crop X O pair load
      let G := provisionalPressureBoard T t scale protect r run hit empty far home rad
        cost D₀ b α α1 rate cap thin st M.σ δ e ε μ U.window
      let U := settledProgram T t scale protect r run hit empty far home rad false
      Y.ShortReady X.hub r pair load load ∧
      (∀ i y (f : G.Field Rat),∀ ok : G.coefficients f,f∈tests y→
        (G.census i y f ok).Banked toll) ∧
      S.uncut.SmallCapture G.radius collect G.label ∧
      (∀ y,G.sourcePlan (fun _=>1) y/(v:Rat) - fee≤G.primaryCount y) ∧
      (∀ y,G.uncoloredDegree y-G.degreeErase y-((v:Rat)*(v:Rat))*
        (3*δ+(6*α/C.jointFloor)*e)≤G.incidentPlan y) ∧
      (∀ a backup,(settledMenu T t scale protect r run hit empty far home rad a backup).LocalAdmitted st M.σ) ∧
      (∀ i y,((List.finRange (S.result crop).jobs.length).map fun a =>
        (U.menu a).atSlot st M.σ i y).sum≤1) ∧
      (∀ f,((List.finRange (S.result crop).jobs.length).map fun a =>
        (U.menu a).atPhysical st M.σ f).sum≤1)

variable {m s Q₀ h χ : Nat} {τ : Rat}
   (Z : PrimaryScale v w K Q D₀ r m s Q₀ h χ Ld c₀ t (TipBook.Tape.chartRate C.jointFloor) (B.scale*offer.upper) C.ζ τ)
   (obs : ∀ u∈S.primaryColumns crop X T t scale protect D₀ cap offer cost ready Q low tag,
     u.Read (T.colors.bulkPaint t scale protect) M.d M.k M.ω M.σ δ e)


local notation "Raw" => (T.actualAnchor t scale protect)
local notation "Snap" => (T.nativeSnapshot t scale protect)
local notation "g₀" => M.guardCap D₀ oldWidth guest
local notation "linkFee" => X.edgeLink J offer M Q (a:=C.jointFloor) (δ:=δ) (e:=e) g₀ edge
local notation "V" => (v:Rat)
local notation "st" => BulkGauge.state Stock M.d M.k M.ω
local notation "T₀" => NativeAnchorPaint.tags (aux Raw) st M.σ
local notation "W" => M.namedStock I.mask
local notation "price₀" => Scaffold.predecessorToll v X.gateWidth edge Chart δ e linkFee τ
local notation "nSites" => ((X.bound.fixedDegree+1)^X.bound.radius+X.columnCap)
local notation "pHub" => (V*(2*(V/(s:Rat)))+hubBudget v C.ζ J.M (B.scale*offer.upper) δ e)
local notation "bookFee" => sourceFee v g w J.book.badGuests.length nSites J.M Chart δ e pHub price₀

local notation "reg" => S.primaryRegister crop X T t scale protect r D₀ b α cap offer cost ready Q low tag
  k δ e ε μ M I P Z obs

local notation "terms" => S.pressure_terms crop X T t scale protect r D₀ b α offer k δ e ε μ Q H j Ld c₀ pair z bill err P fit

local notation "slope" => (Scaffold.Price.pressureTick Chart α C.jointFloor J.M C.ε c₀*Scaffold.Price.rowSlope Chart)
local notation "fresh" => fun u₀:Nat=>activeFee v rail w c₀
  (stopBudget v r D₀ load X.columnCap (wideCost v h χ) u₀) Chart slope τ


private theorem combined_price {x y : Rat} (h : x<1/32) (u : y≤3/32) : x+y<1/8 := by grind
private theorem lower_afford {x : Rat} (h : x<13/64) : x<21/32 := by grind

set_option maxHeartbeats 6000000 in
include P Z obs in
theorem settle_primary (aligned : M.p=M.q) (plain : ∀ y,(fun _ _=>1)∈tests y)
    (feeOne : C.jointFloor⁻¹*α≤C₀) (feeTwo : C.jointFloor⁻¹*α^2≤C₀)
    (history : SkeletalHistory v g 1)
    (bills : history.map Prod.fst=S.nonhubDegreeBills)
    (chron : X.skel=(history.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse)
    (skelLedger : ∀ y,(labelMultiplicity (history.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1)
    (wide : ∀ y,(tests y).length+1≤v^exp)
    (large : bulkAlarmCutoff K (exp+5) err C₀≤v)
    (scr : Screen v shadow ξ)
    (mesh : 4*shadow*Q≤blockSize v ξ)
    (toll' : 4*2^ξ*shadow*c₀≤v)
    (read : ∀ q∈degreeY,q.Read Stock M.d M.k M.ω M.σ δ e)
    (budget : (extra.map PinSample.Alarm.cost).sum≤3/32)
    (helmet : ∀ y,X.oldPaid (S.uncut.tariff [Hop.both]) [y]≤2329*v) :
    S.PrimarySettlement crop X T t scale protect r D₀ b α α1 rate cap thin offer cost ready fit Q low
      tag small k u d δ e ε μ M U I (Ld:=Ld) (pair:=pair) (err:=err) (bill:=bill) tests extra ξ (bookFee ((fresh) collect)) := by

  have readyPrice := S.primary_register_price crop X T t scale protect r D₀ b α cap offer cost ready Q low tag
    k δ e ε μ M I P Z obs
  have both : (((reg)++extra).map PinSample.Alarm.cost).sum<1/8 := by
    rw [List.map_append,List.sum_append]
    exact combined_price readyPrice budget
  obtain ⟨q,paid,passed,retained,extras,marks,ids,run,rule,find⟩ :=
    S.settle_pressure crop X T t scale protect r D₀ b α α1 rate cap thin offer
    cost ready fit Q low tag small k u d δ e ε μ M U I P tests
      ((reg)++extra) ξ plain feeOne feeTwo history bills chron skelLedger wide large scr mesh toll'
      read both true
  have testsPaid : ∀ a∈((reg)++extra),a.signal q=false := extras.1
  let A := S.freshStart crop X ((W).allocation paid) pair load
  let alarms := S.negativeMenu crop X R cost ready J.same P.small P.sc P.cheap terms
    k T₀ ((Snap).bounded st M.σ) run A.cur.todo_balanced Z.mask Z.τ0 Z.host Z.direct
  have ok : (alarms.map Alarm.cost).sum<21/32 := lower_afford
    (S.negative_cost crop X R cost ready J.same P.small P.sc P.cheap terms
      k T₀ ((Snap).bounded st M.σ) run A.cur.todo_balanced Z.mask Z.τ0 Z.host Z.direct Z.scr)
  obtain ⟨Y,hist,hit,far,home,rad,short,safe,census,capture,color,localOK,slots,edges⟩ := find alarms ok
  have primary := S.primary_pressure crop X T t scale protect r D₀ b α α1 rate cap thin offer
    cost ready fit Q low tag small k u d δ e ε μ M U I P Z obs aligned
    history bills chron skelLedger helmet paid (fun a ma=>testsPaid a (List.mem_append_left _ ma))
    extras.2 run rule hit far home rad short safe collect capture
  exact ⟨q,paid,passed,retained,fun a ma=>testsPaid a (List.mem_append_right _ ma),
    marks,ids,run,rule,Y,hist,hit,far,home,rad,short,census,capture,primary,color,localOK,slots,edges⟩

end BHPT.AtomPrep.Decomp.Stage
