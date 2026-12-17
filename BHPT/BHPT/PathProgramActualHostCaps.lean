module
public import BHPT.PathProgramActualReports
public import BHPT.PathCaseAPairProjectionBridge
public import BHPT.PathProgramPairProjection

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage Coins Nibble PathCase StageG PinMerge PinColor TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot FamilyAnchorState NativeAnchorRun PinSample
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G) (l0 : 1≤l)
local notation "N" => (hostOrder n)
local notation "r" => A.X.bound.radius
local notation "Seat" => (A.working c0 cut s stock fine)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "Cat" => (A.priorCatalogue s c0 stock cut fine B T prices)
local notation "C₀" => (2+(PColorTargets.anchorFloor G)⁻¹)
local notation "crop" => (A.S.trim A.C A.high A.ok)
local notation "mark" => (A.S.pathPreMark A.C A.high A.ok A.R)
variable (M : BulkSelection (A.offer c0 B T))
set_option quotPrecheck false
local notation "Bank" => (M.namedStock (show (A.offer c0 B T).mask=
  A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl))
variable {q : List (List (M.namedStock rfl).Copy)} (paid : Joint (M.namedStock rfl).stock q)
    (pair cap bonus : Nat)
local notation "alloc" => (FrozenHubCopies.allocation (M.namedStock rfl) paid)
local notation "start" => (A.X.chargedAnchors alloc r pair cap)
local notation "pRun" => (2*C₀^4/(N:Rat))
variable (run : NativeAnchorRun A.S.sound (2*(2+(PColorTargets.anchorFloor G)⁻¹)^4/(hostOrder n:Rat))
      (A.X.chargedAnchors ((M.namedStock rfl).allocation paid) A.X.bound.radius pair cap)
      (A.X.chargedAnchors ((M.namedStock rfl).allocation paid) A.X.bound.radius pair cap).cur.todo)
    {Y : NativeAnchorState A.S.D (hostOrder n)
      (A.X.oldSlots ((M.namedStock rfl).allocation paid))
      (A.X.oldEdges ((M.namedStock rfl).allocation paid))}
    {tr : Trace (hostOrder n)} (hit : run.Reaches Y tr)
    (live : Y.ShortReady A.X.hub A.X.bound.radius pair cap bonus)
    {δ e εb μ : Rat}
local notation "st" => (BulkGauge.state Paint M.d M.k M.ω)
variable (win : BulkWindow (A.priorCatalogue s c0 stock cut fine B T prices)
  (M.namedStock rfl).actualState M.σ δ e εb μ)
local notation "H" => (A.priorBoard s c0 stock cut fine B T prices l0 M paid pair cap bonus run hit live win)

local notation "preGround" => (A.X.scaffoldPalette.ground A.X.hub A.X.bound.radius)
local notation "AP" => (A.priorPaint B T)
local notation "ink" => SColorScale.ink

theorem prior_board_actual_host_caps
    (w0 : 0<w) (k0 : 0<K) (logs : 16≤(N).log2) (δ1 : δ≤1) (loss1 : A.Z.loss≤1)
    (degreeRead : ∀ y∈A.priorHostDegreeColumns s c0 B T,
      y.Read Paint M.d M.k M.ω M.σ δ A.Z.loss)
    (old : ∀ h∈A.priorHostDegreeAlarms s c0 B T prices M δ1 loss1 degreeRead logs,h.signal q=false)
    (bal : (start).cur.todoBalance (start).cur.todo)
    {Cc : Nat} (terms : DegreeTerms A.S.D N Cc pRun)
    (fresh : ∀ h∈run.nonhubMenu bal terms,h.fail Y tr=false)
    (strict : ∀ z,labelMultiplicity Y.cur.S.charges z<Y.cur.S.hostCap) :
    (∀ z,(H).hostLedger z (fun i=>(A.deck.batch.family i).graph.degree)≤(8+loadMultiple (oldFullDegreeCap c)+loadMultiple Cc)*N) ∧
    ∀ z,(H).hostLedger z (fun i=>((crop).body i).linkDegree)≤cap := by
  let J := H
  have ids := A.prior_board_ids s c0 stock cut fine B T prices l0 M paid pair cap bonus run hit live win
  have init := A.prior_host_degree_alarms_paid s c0 B T prices M δ1 loss1 degreeRead logs w0 k0
    paid start (fun _=>rfl) (fun _ _ _=>rfl) old
  have pr := live.1
  have tight : Y.Priced 0 := ⟨pr.links,pr.ordered,pr.stocks,fun x=>by simpa using Nat.le_of_lt (strict x)⟩
  refine ⟨fun z=>J.path_host_degree_paid ids.2.2 run bal hit terms fresh init z,fun z=>?_⟩
  have eq : Y.cur.S.hostCap=cap := live.2.2.2.2.2.2
  simpa only [eq,Nat.add_zero] using J.path_host_link_paid (hit.length_done run).2 ids.2.2 tight z

end BHPT.AtomPrep.Parity.PathOpening
