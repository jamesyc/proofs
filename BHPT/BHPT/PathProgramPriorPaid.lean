module
public import BHPT.PathProgramPriorBoard
public import BHPT.PathProgramFreshInputs

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot FamilyAnchorState NativeAnchorRun
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G) (l0 : 1≤l)
local notation "N" => (hostOrder n)
local notation "r" => A.X.bound.radius
local notation "D₀" => (2*hubQuota w K N)
local notation "K₀" => (max D₀ (prepMask w K N))
local notation "Seat" => (A.working c0 cut s stock fine)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "Cat" => (A.priorCatalogue s c0 stock cut fine B T prices)
local notation "Cut" => (A.S.costed A.C A.high A.ok l0)
local notation "clean" => (A.S.expand_clean A.C A.high A.ok)
set_option quotPrecheck false
local notation "D" => (A.S.trim A.C A.high A.ok)
local notation "f" => (PColorTargets.anchorFloor G)
local notation "chart" => (2+f⁻¹)
local notation "Snapshot" => (A.priorSnapshot B T c0)
local notation "Old" => (pathOld w K N A.X.columnCap)
local notation "Sk" => (pathSkeleton w K N)
local notation "H" => (primaryMax c)
local notation "C₀" => (pathGuardCoeff w K)

set_option maxHeartbeats 4300000 in
theorem prior_source_paid
    (M : BulkSelection (A.offer c0 B T))
    {q : List (List (M.namedStock (show (A.offer c0 B T).mask=
      A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl)).Copy)}
    (paid : PinSample.Joint (M.namedStock (show (A.offer c0 B T).mask=
      A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl)).stock q)
    (pair hostCap slack : Nat)
    {p : Rat}
    (R₀ : NativeAnchorRun A.S.sound p
      (A.X.chargedAnchors ((M.namedStock rfl).allocation paid) A.X.bound.radius pair hostCap)
      (A.X.chargedAnchors ((M.namedStock rfl).allocation paid) A.X.bound.radius pair hostCap).cur.todo)
    {Y : NativeAnchorState A.S.D (hostOrder n)
      (fun i=>A.X.occupied i++((M.namedStock rfl).allocation paid).paidSites i)
      (A.X.skeletonEdges++((M.namedStock rfl).allocation paid).physicalEdges)} 
    {tr : Trace (hostOrder n)} (reach : R₀.Reaches Y tr)
    (live : Y.ShortReady A.X.hub A.X.bound.radius pair hostCap slack)
    {δ e εb μ : Rat}
    (win : BulkWindow (A.priorCatalogue s c0 stock cut fine B T prices)
      (FrozenHubCopies.actualState (M.namedStock rfl)) M.σ δ e εb μ)
    {δ₀ u τ : Rat}
    (ticks : PriorTicks c a u δ₀ ζ π τ)
    (limit : pathPriorCutoff w K c a u τ≤N)
    (δ0 : 0≤δ₀) (loss1 : A.Z.loss≤1) (δ1 : δ₀≤1)
    (margin : M.ζ=G.ζ) (old : M.old=A.X.skeletonEdges) (occupied : M.sk=A.X.occupied)
    (rare : M.Z=A.J.pin.exceptional) (rad : M.radius=A.X.bound.radius)
    (read : ∀ y∈A.priorColumns s l0 (A.calibrate_prior c0 prices ticks limit B T M margin s).logs c0 B T prices,
      y.Read Paint M.d M.k M.ω M.σ δ₀ A.Z.loss)
    (pin : ∀ x∈A.X.originalPrimaryPinAlarms A.R Cut (D).recrop 
      (A.prior_geometry s l0 (A.calibrate_prior c0 prices ticks limit B T M margin s).logs).2.2.2.1
      (A.calibrate_prior c0 prices ticks limit B T M margin s).logs (M.namedStock (show (A.offer c0 B T).mask=A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl))
      (A.calibrate_prior c0 prices ticks limit B T M margin s).width_pos,x.signal q=false)
    (gate : ∀ x∈A.X.plainGateAlarms (A.S.uncut_costed l0) (D).recrop
      ((Snapshot).bounded (BulkGauge.state Paint M.d M.k M.ω) M.σ) A.R Cut (M.namedStock (show (A.offer c0 B T).mask=A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl))
      (A.prior_geometry s l0 (A.calibrate_prior c0 prices ticks limit B T M margin s).logs).2.2.2.2
      ticks.step (prior_cuts prices limit).2.2.2.2,x.signal q=false) :
    A.X.PathPriorReceipts (A.priorBoard s c0 stock cut fine B T prices l0 M paid pair hostCap slack R₀ reach live win) A.J (A.X.chargedAnchors ((M.namedStock rfl).allocation paid) A.X.bound.radius pair hostCap) (A.priorPaint B T) u := by
  have cal := A.calibrate_prior c0 prices ticks limit B T M margin s
  have geom := A.prior_geometry s l0 cal.logs
  have obs := A.prior_read s l0 cal.logs c0 B T prices M δ₀ read
  have eqs := A.prior_board_ids s c0 stock cut fine B T prices l0 M paid pair hostCap slack R₀ reach live win
  have hg := (primary_floor_ranges c0).2.2.2.2.2.2
  have z0 : 0≤M.ζ := margin.symm ▸ G.ζ0
  obtain ⟨old₀,sk₀,guard,link⟩ := A.prior_guard M old occupied rare rad
  have cuts := prior_cuts prices limit
  exact A.X.path_prior_paid_calibrated Cut (A.S.uncut_costed l0) (D).recrop (A.priorBoard s c0 stock cut fine B T prices l0 M paid pair hostCap slack R₀ reach live win)
    (A.priorPaint B T) Snapshot A.J (A.offer c0 B T) M rfl (by grind only) s.upper rfl eqs.1 eqs.2.1
    geom.2.2.1 geom.2.1 D₀ A.frame.low D₀ A.incidence SColorScale.ink.ordinaryEdge
    δ0 A.Z.loss_pos loss1 δ1 z0 u (8*H) τ ticks.pos ticks.step cal geom.2.2.2.1 geom.2.2.2.2
    obs.2.1 obs.2.2.2.1 (prior_floor_small c0 prices)
    (fun h=>A.J.pin.normalized h.val.site) cuts.2.2.2.2 obs.2.2.2.2 paid pin gate (fun _=>rfl)
    pair hostCap C₀ 20 guard cuts.2.1 Old Old Sk C₀ 20 old₀ sk₀ (A.fresh_edge_budget B T)
    (Nat.le_refl _) link cuts.2.2.1 A.prior_direct_width cuts.2.2.2.1

end BHPT.AtomPrep.Parity.PathOpening
