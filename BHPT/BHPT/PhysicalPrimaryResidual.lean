module
public import BHPT.PhysicalPrimarySettlement
public import BHPT.PhysicalResidualDegree
public import BHPT.PhysicalTerminalCensus

@[expose] public section

/-! The residual theorem specialized to the genuine one-run bulk
settlement and its pre-registered degree row. -/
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

set_option maxHeartbeats 4200000 in
include P fit in
theorem primary_residual
    {q : List (List (W).Copy)} (paid : PinSample.Joint (W).stock q)
    (inc : ∀ y,offer.incomingTarget uPin y≤((W).allocation paid).incomingDegree y)
    (run : NativeAnchorRun (S.sound crop) p₀
      (S.freshStart crop X ((W).allocation paid) pair load)
      (S.freshStart crop X ((W).allocation paid) pair load).cur.todo)
    {Y : NativeAnchorState (S.result crop) v (X.oldSlots ((W).allocation paid)) (X.oldEdges ((W).allocation paid))}
    {hist : Trace v} (hit : run.Reaches Y hist) (far : Y.cur.GuestFar) (home : Y.cur.S.fixedHubs=X.hub)
    (rad : r≤Y.cur.S.radius)
    (short : Y.ShortReady X.hub r pair load load)
    : let empty := S.fresh_empty crop X ((W).allocation paid) pair load
      let G := provisionalPressureBoard T t scale protect r run hit empty far home rad
        cost D₀ b α α1 rate cap thin st M.σ δ e ε μ U.window
      (∀ i y (f : G.Field Rat),∀ ok : G.coefficients f,f∈tests y→
        (G.census i y f ok).Banked toll) →
      S.uncut.SmallCapture G.radius collect G.label →
      ∀ fee : Rat, (∀ y,G.sourcePlan (fun _=>1) y/(v:Rat) - fee≤G.primaryCount y) →
      (∀ y,G.uncoloredDegree y-G.degreeErase y-((v:Rat)*(v:Rat))*
        (3*δ+(6*α/C.jointFloor)*e)≤G.incidentPlan y) →
      ∀ η : Rat, ∀ complete : PaidOrdinaryAtoms (settledTable (R:=R) run hit),
      (∀ y,Box ((count (complete.choices.flatMap AtomChoice.edges) (fun f=>backupTouches f y):Rat)-
        ((G.contacts y:Rat)+(BulkProgram.ordinaryDegreeWatch G.job y).mean
          (G.program.live st M.σ) (G.program.normalized st M.σ))) (η*(v:Rat))) →
      totalEdges F=hostBudget n → ∀ amp gain : Nat,0<gain → α≤(amp:Rat) →
      3*gain*amp*((X.bound.fixedDegree+1)^r+X.columnCap)≤v →
      (∀ y,J.terminalCensus C M.k y ⊆ tests y) →
      ∀ budget : Nat,
      BulkBoard.residualFee g v w J.a D₀ oldWidth load collect gain α δ e η fee uPin C ≤ (budget:Rat) →
      ∀ y,(Leaf.paidResidual ((settledInstalled run hit).layout.frame (R.pay complete))).degree y ≤
        (rawTerminalGraph Stock st M.σ 1).degree y + budget := by
  intro empty G census capture fee source color η complete watched sat amp gain gain0 bound size testsOK budget enough y
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,precision⟩ :=
    S.pressure_valid crop X T t scale protect r D₀ b α α1 rate offer k δ e ε μ Q H j Ld c₀ pair z
      bill err M P ready.few I.degree I.radius (U.radius.trans I.depth) U.marked U.excess
      (Rat.le_of_lt I.δ0) I.e0 I.δs I.es
  have keep := S.reached_old crop X T t scale protect M I.mask paid run hit
  have w0 := Nat.lt_of_lt_of_le
    (Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0<8) (Nat.le_add_right _ _))
      (Nat.lt_of_lt_of_le (Nat.succ_pos _) P.width)) P.rich
  have rows (i : Fin g) (x : Fin v) : (G.degreeReport i x).Banked toll :=
    census i x _ G.degree_coeffs (testsOK x (J.terminal_census_degree C M.k G x))
  exact settled_residual_degree ((W).allocation paid) T t scale protect r run hit empty far home rad
    cost D₀ b α α1 rate cap thin st M.σ δ e ε μ U.window ready.fits amp gain gain0 bound size
    complete rows capture color watched fee source sat ready.few w0 precision short keep guest
    S.uncut_skeleton_small offer I.profile uPin inc U.printed budget enough y

end BHPT.AtomPrep.Decomp.Stage
