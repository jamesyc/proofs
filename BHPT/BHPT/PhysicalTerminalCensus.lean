module
public import BHPT.PhysicalOrderedOutcome
public import BHPT.SolSignedCensusBank

@[expose] public section

/-! Every signed survey registered in the run has a genuine census bank. -/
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

variable {q : List (List (M.namedStock I.mask).Copy)}
  (paid : PinSample.Joint (M.namedStock I.mask).stock q)

local notation "W" => (M.namedStock I.mask)
local notation "p₀" => (2*chart^4/(v:Rat))
local notation "st" => (BulkGauge.state Stock M.d M.k M.ω)
local notation "palette" => (T.actualAnchor t scale protect)
local notation "guest" => skeletonPerGuest v w K
local notation "old" => (X.columnCap*guest)
local notation "edge" => (old+1)
local notation "slot" => (guest+(X.bound.fixedDegree+1)^X.bound.radius)
local notation "rail" => railWidth v w K l r D₀ pair load load
local notation "shadow" => ((D₀+1)^r+(b+2*(D₀+1)^r))
local notation "toll" => signedToll v rail slot edge D₀ b r chart α δ e p₀ z bill err

set_option maxHeartbeats 2000000 in
include P in
theorem pressure_census (feeOne : C.jointFloor⁻¹*α≤C₀)
    (passed : (nativePinSeed T t scale protect r st M.σ).Passed X W V v z C₀ paid)
    (run : NativeAnchorRun (S.sound crop) p₀
      (S.freshStart crop X ((M.namedStock I.mask).allocation paid) pair load)
      (S.freshStart crop X ((M.namedStock I.mask).allocation paid) pair load).cur.todo)
    (rule : run.Consistent (fun Y=>Y.ShortReady X.hub r pair load load) (fun Y i h row=>
        row.tags=(aux palette).tags st M.σ ∧
        row.charge=anchorCharge (S.result crop) i ((S.result crop i).current (Y.cur.A i).1 h)))
    {Y : NativeAnchorState (S.result crop) v (X.oldSlots ((M.namedStock I.mask).allocation paid)) (X.oldEdges ((M.namedStock I.mask).allocation paid))}
    {hist : Trace v} (hit : run.Reaches Y hist) (far : Y.cur.GuestFar) (home : Y.cur.S.fixedHubs=X.hub)
    (rad : r≤Y.cur.S.radius) :
    let empty := S.fresh_empty crop X ((M.namedStock I.mask).allocation paid) pair load
    let G := provisionalPressureBoard T t scale protect r run hit empty far home rad
      cost D₀ b α α1 rate cap thin st M.σ δ e ε μ U.window
    (∀ i y (f : G.Field Rat),∀ ok : G.coefficients f,f∈V y→
      Box ((G.census i y f ok).update S.uncut run hist) err) →
    ∀ i y (f : G.Field Rat),∀ ok : G.coefficients f,f∈V y→(G.census i y f ok).Banked toll := by
  intro empty G read
  obtain ⟨lp,_,_,_,_,_,p1,p2,_,_,fee,mid,_,_,_⟩ :=
    S.pressure_valid crop X T t scale protect r D₀ b α α1 rate offer k δ e ε μ Q H j Ld c₀ pair z
      bill err M P ready.few I.degree I.radius (U.radius.trans I.depth) U.marked U.excess
      (Rat.le_of_lt I.δ0) I.e0 I.δs I.es
  have terms := S.pressure_terms crop X T t scale protect r D₀ b α offer k δ e ε μ Q H j Ld
    c₀ pair z bill err P fit
  have degree (h : HubPlacement v g) (_ : h∈X.hub) : (oldNeighbors M.old h.site).length≤old := by
    rw [U.skeleton,I.old]
    exact X.physical_skeleton_degree _ S.uncut_skeleton_small h.site
  have skel (i) : (M.sk i).length≤guest := by
    rw [U.occupation,I.occupied,Scaffold.occupied,List.length_map]
    exact S.uncut_skeleton_small i
  have keep := S.reached_old crop X T t scale protect M I.mask paid run hit
  have post : G.Posted palette pair load load run := rule
  have rails : ∀ i,G.Rails k pair load load rail i :=
    S.nativeRails crop ready.positive P.small ready.few G cap P.rank P.quota lp
  have q0 := BulkBoard.quote_nonneg (d:=rail) (j:=slot) (m:=edge) (l:=shadow) J.v0
    (T.actual_spokes t scale protect).C0 (Rat.le_trans (by decide : (0:Rat)≤1) α1)
    (Rat.le_of_lt I.δ0) I.e0 terms.lawful
  have rejection (i) : anchorReject ((palette).staticSlot i)≤slot := by
    apply Nat.le_trans (T.actual_anchor_slot_loss t scale protect i)
    apply Nat.add_le_add_right
    rw [Scaffold.occupied,List.length_map]
    exact S.uncut_skeleton_small i
  let raw := T.colors.anchorPaint t scale protect (TipBook.Tape.guestOpen X) (fun _=>true) (J.law none).first
  exact S.signed_census_banked_native crop X T t scale protect r D₀ b α α1 rate cap thin
    run hit empty far home rad cost M δ e ε μ U.window I.profile U.pins I.mask ready
    (Rat.le_of_lt P.b0) p1 (fun h=>low h.val h.property) degree skel (U.excess.symm ▸ C.ζ0)
    p2 paid V passed keep feeOne (Rat.le_of_lt P.z0) (T.nativeSnapshot t scale protect) U.heard
    rejection (S.uncut_static_edge_loss X raw (fun _=>rfl)) fee mid q0 post rails read

end BHPT.AtomPrep.Decomp.Stage

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open PinMerge PinColor Coins Nibble FamilyAnchorState Expansion
variable {v g K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} (J : TipBook R X n) (C : SColorScale)
    (keep : BulkKeep v g)

noncomputable def terminalCensus : BulkSeed.Tests R v :=
  fun y => (fun _ _=>1) :: (fun a x=>(localDegree (BulkSeed.emptyRow (R:=R) y a) x:Rat)) ::
    nativeMarkedCensus (C:=C) (J:=J) keep y

theorem terminal_census_count (v3 : 3≤v) (y : Fin v) :
    (J.terminalCensus C keep y).length+1≤v^2 := by
  have h := native_marked_census_length (C:=C) (J:=J) keep y
  have a := Nat.mul_le_mul_left v v3
  rw [Nat.pow_two,terminalCensus,List.length_cons,List.length_cons]
  omega

theorem terminal_census_plain (y : Fin v) :
    (fun _ _=>1)∈J.terminalCensus C keep y := List.mem_cons_self

theorem terminal_census_degree (G : BulkBoard R v 5) (y : Fin v) :
    G.degreeField∈J.terminalCensus C keep y := List.mem_cons_of_mem _ List.mem_cons_self

theorem terminal_census_marks (y : Fin v) :
    nativeMarkedCensus (C:=C) (J:=J) keep y ⊆ J.terminalCensus C keep y :=
  fun _ h=>List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

end BHPT.AtomPrep.AtomDecomposition.TipBook
