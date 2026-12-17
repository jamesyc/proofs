module
public import BHPT.PhysicalSchedule

@[expose] public section

/-! The actual simultaneous ink/slot/edge run. The anchor and pin tapes
are selected only once, even when read against extra terminal alarms. -/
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

/-- A single outcome with both pre-activation menus available, all
primary pressures ≤1, and the cut-forest census available for every
test on the ledger. Marked and unmarked pin readings share the q. -/
def PressureOutcome (credit : Option Nat := none) : Prop :=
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
      ∀ other : List run.Alarm,(other.map Alarm.cost).sum<11/16→
      ∃ Y hist,∃ hit : run.Reaches Y hist,∃ far : Y.cur.GuestFar,∃ home : Y.cur.S.fixedHubs=X.hub,
      ∃ rad : r≤Y.cur.S.radius,
      let empty := S.fresh_empty crop X O pair load
      let G := provisionalPressureBoard T t scale protect r run hit empty far home rad
        cost D₀ b α α1 rate cap thin st M.σ δ e ε μ U.window
      let U := settledProgram T t scale protect r run hit empty far home rad false
      Y.ShortReady X.hub r pair load load ∧
      (∀ a∈other,a.fail Y hist=false) ∧
      (∀ i y (f : G.Field Rat),∀ ok : G.coefficients f,f∈V y→
        Box ((G.census i y f ok).update S.uncut run hist) err) ∧
      (∀ a backup,(settledMenu T t scale protect r run hit empty far home rad a backup).LocalAdmitted st M.σ) ∧
      (∀ i y,((List.finRange (S.result crop).jobs.length).map fun a =>
        (U.menu a).atSlot st M.σ i y).sum≤1) ∧
      (∀ f,((List.finRange (S.result crop).jobs.length).map fun a =>
        (U.menu a).atPhysical st M.σ f).sum≤1)

set_option maxHeartbeats 2400000 in
include P in
theorem pressure_run (plain : ∀ y,(fun _ _=>1)∈V y)
    (feeOne : C.jointFloor⁻¹*α≤C₀) (feeTwo : C.jointFloor⁻¹*α^2≤C₀)
    (history : SkeletalHistory v g 1)
    (bills : history.map Prod.fst=S.nonhubDegreeBills)
    (chron : X.skel=(history.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse)
    (skelLedger : ∀ y,(labelMultiplicity (history.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1)
    (wide : ∀ y,(V y).length+1≤v^exp)
    (large : bulkAlarmCutoff K (exp+5) err C₀≤v)
    (budget : (extra.map PinSample.Alarm.cost).sum<5/32) (request : Bool := false) :
    S.PressureOutcome crop X T t scale protect r D₀ b α α1 rate cap thin offer cost ready fit Q low
      tag small k u d δ e ε μ M U I (Ld:=Ld) (pair:=pair) (err:=err) V extra (if request then some c₀ else none) := by
  obtain ⟨lp,afford,charge,tp,e1,δ1,p1,p2,row0,fee0,fee,mid,room,fits,calibration⟩ :=
    S.pressure_valid crop X T t scale protect r D₀ b α α1 rate offer k δ e ε μ Q H j Ld c₀ pair z
      bill err M P ready.few I.degree I.radius (U.radius.trans I.depth) U.marked U.excess
      (Rat.le_of_lt I.δ0) I.e0 I.δs I.es
  have terms := S.pressure_terms crop X T t scale protect r D₀ b α offer k δ e ε μ Q H j Ld
    c₀ pair z bill err P fit
  obtain ⟨degree,link,reg,read⟩ := S.pressure_column_reads crop X T t scale protect
    r D₀ α α1 rate cap offer cost ready fit Q low tag small M U.columns
  obtain ⟨gap,ret⟩ := S.pressure_incoming crop X T t scale protect r D₀ b α α1 rate cap thin
    offer cost ready fit Q low tag small k u d δ e ε μ M U I
  exact S.joint_capacity crop X T t scale protect r D₀ b α α1 rate cap thin cost M δ e ε μ
    U.window I.profile U.pins I.mask ready (Rat.le_of_lt P.b0) p1 (fun a=>low a.val a.property)
    (U.skeleton.trans I.old) (U.occupation.trans I.occupied) (U.excess.symm ▸ C.ζ0) p2
    V plain feeOne feeTwo P.z0 (T.nativeSnapshot t scale protect) U.heard fee history bills chron
    skelLedger P.small P.later I.radius.symm afford charge P.rank P.quota lp mid row0 I.e0
    (Rat.le_of_lt I.δ0) small P.sc fit terms wide P.err0 large reg read fee0 tp tp P.phys P.direct
    room fits P.align calibration P.pins P.gate tp tp e1 δ1 P.marker P.cheap tag degree link
    (offer.incomingTarget uPin) uPin I.eps gap ret extra budget request

end BHPT.AtomPrep.Decomp.Stage
