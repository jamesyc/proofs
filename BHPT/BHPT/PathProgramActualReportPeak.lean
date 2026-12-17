module
public import BHPT.PathProgramPriorBoard
public import BHPT.PathProgramNativeReportPeak
public import BHPT.PathCaseAOneLedgerReports
public import BHPT.PathProgramHostDegree
public import BHPT.PathCaseAOriginalMark
public import BHPT.PathCaseAHostLedger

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
    (prices : PathPrices U n a ζ G) (l0 : 1≤l) (w0 : 0<w)
local notation "N" => (hostOrder n)
local notation "r" => A.X.bound.radius
local notation "D₀" => (2*hubQuota w K N)
local notation "Seat" => (A.working c0 cut s stock fine)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "Cat" => (A.priorCatalogue s c0 stock cut fine B T prices)
local notation "C₀" => (2+(PColorTargets.anchorFloor G)⁻¹)
local notation "lib" => (A.priorPinLibrary s c0 stock cut fine B T prices)
local notation "writers" => (A.priorWriters s c0 stock cut fine)
local notation "clean" => (A.S.expand_clean A.C A.high A.ok)
local notation "crop" => (A.S.trim A.C A.high A.ok)
local notation "mark" => (A.S.pathPreMark A.C A.high A.ok A.R)
variable (tests : BulkSeed.Tests A.R (hostOrder n))
    (M : BulkSelection (A.offer c0 B T))
set_option quotPrecheck false
local notation "Bank" => (M.namedStock (show (A.offer c0 B T).mask=
  A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl))
local notation "seed" => (A.X.pathPriorSeed A.R (A.offer c0 B T) M SColorScale.ink r
    (Seat).p (Seat).law (Seat).trials)
local notation "V" => (BulkSeed.withPathDegree (BulkSeed.withSpurParents (BulkSeed.withPathSlots tests mark) mark) mark)
variable {q : List (List (M.namedStock rfl).Copy)} (paid : Joint (M.namedStock rfl).stock q)
    (pair cap bonus : Nat) (pair0 : 0<pair) (cap0 : 0<cap)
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
local notation "Q" => (A.S.pathChanges A.C A.high A.ok clean H)
local notation "pWidth" => (Program.pathRailWidth N w K l A.X.bound.radius D₀ pair cap bonus)

include l0 w0 pair0 cap0 in
set_option maxHeartbeats 4000000 in
theorem prior_board_paid_reports_with_peak
    (rule : run.Consistent (fun Y=>Y.ShortReady A.X.hub r pair cap bonus)
      (fun Y i h row=>row.tags=(aux (A.priorPaint B T)).tags st M.σ ∧
        row.charge=anchorCharge A.S.D i ((A.S.D i).current (Y.cur.A i).1 h)))
    (stays : A.X.extendsOld alloc Y.cur.label)
    {εold εnew εprice εdrift Γ : Rat} {L : Fin g→Nat} {exp : Nat}
    (ready : A.S.D.Ready L w N exp εold Γ)
    (oldSlots : (seed).Passed A.X (Bank) V N εold Γ paid)
    (oldPairs : ∀ i y u,A.X.Reviewed (Bank) paid N εold Γ ⟨i,((seed).pathOrdinaryPair mark i y u).raw⟩)
    (freshSlots : ∀ i y,∀ o∈V y,BulkSeed.NewScore (((seed).atSlot i y o).onOriginal A.S.D)
      run Y tr A.S.D εnew Γ)
    (freshPairs : ∀ i y u,BulkSeed.NewScore (((seed).pathOrdinaryPair mark i y u).onOriginal A.S.D)
      run Y tr A.S.D εnew Γ)
    (pinColor : ∀ q∈(lib).columns K (A.offer c0 B T),q.Read Paint M.d M.k M.ω M.σ δ e)
    (quotes : ∀ i,(H).AllRows (A.priorPaint B T) (prepRadius A.Z) pWidth i pRun εdrift)
    (slotPeak : (H).floor⁻¹*(H).amp≤Γ) (pairPeak : (H).floor⁻¹*(H).amp^2≤Γ)
    (repair : PinFill.base N (admissionLimit D₀) (primaryMax c+primaryMin c/2)≤1/4)
    (tol0 : 0≤εprice) (drift0 : 0≤εdrift)
    (Y₀ J₀ D₁ s₀ : Nat)
    (low : ∀ h : A.X.HostHub,N≤Y₀*h.val.pins)
    (inc : ∀ u,(rosterIncidence A.X.hub u).length≤J₀)
    (degree : ∀ h∈A.X.hub,(oldNeighbors M.old h.site).length≤D₁)
    (skel : ∀ j,(M.sk j).length≤s₀) (margin : 0≤M.ζ)
    (fee : M.limit Y₀ (M.guardCap J₀ D₁ s₀) (3*(H).radius) (H).amp (H).floor (primaryMax c+primaryMin c/2)
      e δ (PinFill.cost N (admissionLimit D₀) (primaryMax c+primaryMin c/2))≤εprice)
    (thin : (H).Sparse) (e0 : 0≤e)
    (budget : 0≤εold+6*εprice+(εnew+6*εdrift)) :
    ∀ i kind,((H).pathReport Q i kind).Banked (εold+6*εprice+(εnew+6*εdrift)) := by
  let J := H
  let Ch := Q
  have IDs := A.prior_board_ids s c0 stock cut fine B T prices l0 M paid pair cap bonus run hit live win
  have eq := A.prior_board_seed s c0 stock cut fine B T prices l0 M paid pair cap bonus run hit live win
  have tk : ∀ a x,(Ch a).marked x=mark a x :=
    A.S.path_mark_before_board A.C A.high A.ok A.R J clean
  have law : ∀ a,(J.cell a).source=(Seat).law a :=
    fun a=>congrFun (congrArg BulkSeed.law eq) a
  have LibEq : J.library (writers)=lib := eq_of_heq
    (A.prior_pin_library_same_board s c0 stock cut fine B T prices J rfl rfl rfl rfl rfl rfl rfl)
  have near := A.prior_pin_profile_alignment s c0 stock cut fine J (A.offer c0 B T) rfl law repair
  have kf := (primary_floor_ranges c0).2.2.2.2
  have base0 := Rat.le_of_lt kf.1
  have h1 : 1≤primaryMax c+primaryMin c/2 := by have := kf.2.2;grind
  have names : J.label=Y.cur.label := IDs.2.2
  have post : run.Consistent (fun Y=>Y.ShortReady A.X.hub r pair cap bonus)
      (fun Y i h row=>row.tags=(aux (A.priorPaint B T)).tags J.status J.tape ∧
        row.charge=anchorCharge A.S.D i ((A.S.D i).current (Y.cur.A i).1 h)) := by
    change run.Consistent _ _
    rw [show J.status=st from IDs.1,show J.tape=M.σ from IDs.2.1]
    exact rule
  exact J.path_pay_all_native_reports Ch mark tk tests A.S.sound run A.X M rfl paid crop rfl
    (crop).recrop rfl (fun _=>rfl) names ready (A.S.costed A.C A.high A.ok l0)
    (names.symm ▸ stays) slotPeak pairPeak (eq.symm ▸ oldSlots)
    (fun i y u=>by rw [eq]; exact oldPairs i y u)
    (fun i y o mem=>by rw [eq]; exact freshSlots i y o mem)
    (fun i y u=>by rw [eq]; exact freshPairs i y u)
    IDs.1 IDs.2.1 rfl writers (A.prior_pin_library_listed s c0 stock cut fine J rfl law)
    lib LibEq pinColor near base0 h1 e0 tol0 thin Y₀ J₀ D₁ s₀ low inc degree skel margin fee
    (fun i kind live=>A.prior_native_report_fresh_with_peak s c0 stock cut fine B T J
      rfl rfl rfl law w0 l0 pair cap bonus pair0 cap0 run (start).cur.todo_balanced hit
      names post drift0 ready quotes i (J.pathReport Ch i kind) live)
    budget

end BHPT.AtomPrep.Parity.PathOpening
