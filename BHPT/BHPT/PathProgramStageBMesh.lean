module
public import BHPT.PathProgramSettlementMesh
public import BHPT.PathProgramSettlementStageB

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments FrozenHubCopies
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot FamilyAnchorState NativeAnchorRun
variable {g n c d h w K k l b : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π δ τ u εb : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G) (l0 : 1≤l) (lv : 16≤(hostOrder n).log2)
    (allow : Fin g→Fin (hostOrder n)→Bool) (excluded : Fin (hostOrder n)→Fin (hostOrder n)→Bool)
    (rates : Fin g→Rat)
local notation "N" => (hostOrder n)
local notation "Chart" => (2+(PColorTargets.anchorFloor G)⁻¹)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "Seat" => (A.working c0 cut s stock fine)
local notation "Cut" => (A.S.costed A.C A.high A.ok l0)
local notation "Uncut" => (A.S.uncut_costed l0)
local notation "Crop" => (A.S.trim A.C A.high A.ok)
local notation "r" => A.X.bound.radius
local notation "ρ" => G.jointFloor
local notation "α" => (pathAmp c)
local notation "Ink" => SColorScale.ink
local notation "Offer" => (A.offer c0 B T)
local notation "Extra" => (A.priorPairPortfolio s c0 stock cut fine B T prices l0 lv)
local notation "Mark" => (A.mark)
local notation "Tests" => (fun (_ : Fin N)=>[])
local notation "V" => (BulkSeed.withPathDegree (BulkSeed.withSpurParents (BulkSeed.withPathSlots (R:=A.R) Tests Mark) Mark) Mark)
local notation "Snapshot" => (A.priorSnapshot B T c0)
set_option quotPrecheck false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
set_option Elab.async false
variable (Q : A.Traced s c0 stock cut fine B T prices l0 lv (A.priorPairPortfolio s c0 stock cut fine B T prices l0 lv) allow excluded rates δ)
local notation "M" => Q.m
local notation "st" => (BulkGauge.state Paint (M).d (M).k (M).ω)
local notation "tags" => ((aux (A.priorPaint B T)).tags st (M).σ)
local notation "Bank" => ((M).namedStock (show (Offer).mask=A.X.actualPinPool A.J.pin.exceptional r from rfl))
local notation "Seed" => (A.X.pathPriorSeed A.R Offer M Ink r (Seat).p (Seat).law (Seat).trials)
local notation "ground" => (A.X.scaffoldPalette.ground A.X.hub r)
local notation "supply" => (T.ink_supply A.Z.steps B.scale ground)
local notation "α0" => (Rat.le_trans (by decide : (0:Rat)≤1) (amp c).1)
local notation "rate" => (A.rate c0 cut s stock fine)
local notation "Geom" => (A.prior_geometry s l0 lv)
local notation "Dep" => ((Snapshot).bounded st (M).σ)
variable {L pair : Nat}
    (R : A.NativeRails (a:=a) (G:=G) L pair u τ εb) (P₀ : PriorTicks c a u δ ζ π τ)
    (d1 : δ≤1) (e1 : A.Z.loss≤1)
variable (a0 : 0<a) (τ0 : 0<τ) (ε0 : 0<ε) {μ : Rat}
local notation "Cap" => (thinLoad N L)
local notation "pRun" => (2*Chart^4/(N:Rat))
local notation "StartOf" => (fun {q : List (List (Bank).Copy)} (p : PinSample.Joint (Bank).stock q)=>
  A.X.chargedAnchors ((Bank).allocation p) r pair Cap)
variable (moreOld : List (PinSample.Alarm (Q.m.namedStock (show (A.offer c0 B T).mask=
    A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl)).stock))
    (moreFresh : let B₀ := Q.m.namedStock (show (A.offer c0 B T).mask=
      A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl)
      {q : List (List B₀.Copy)} → (p : PinSample.Joint B₀.stock q) →
        let Z := A.X.chargedAnchors (B₀.allocation p) A.X.bound.radius pair (thinLoad (hostOrder n) L)
        (E : NativeAnchorRun A.S.sound (2*(2+(PColorTargets.anchorFloor G)⁻¹)^4/(hostOrder n:Rat)) Z Z.cur.todo)→List E.Alarm)
local notation "Old" => (A.MasterOld s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 moreOld)
local notation "Fresh" => (fun (W : Old)=>A.MasterFresh s c0 stock cut fine B T prices l0 lv allow excluded rates Q R W.paid a0 τ0 ε0 (moreFresh W.paid))
local notation "Cat" => (A.priorCatalogue s c0 stock cut fine B T prices)
local notation "clean" => (A.S.expand_clean A.C A.high A.ok)
local notation "Window" => (BulkWindow Cat (Bank).actualState (M).σ δ A.Z.loss εb μ)

variable (W : A.MasterSettlement s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0 moreOld moreFresh (μ:=μ))
local notation "Y" => W.run.Y
local notation "H" => (A.priorBoard s c0 stock cut fine B T prices l0 M W.held.paid pair Cap Cap W.run.tape W.run.hit W.run.live W.window)
local notation "Ch" => (A.S.pathChanges A.C A.high A.ok clean H)
local notation "Inst" => ((Y).install A.S.sound (W.run.hit.length_done W.run.tape).2)


local notation "D₀" => (2*hubQuota w K N)
local notation "Small" => (prepRadius A.Z)
local notation "Stat" => (pathSkeleton w K N+(D₀+1)^r)
local notation "Mask" => (pathOld w K N A.X.columnCap)
local notation "Width" => (Program.pathRailWidth N w K l r D₀ pair Cap Cap)
local notation "AP" => (A.priorPaint B T)
local notation "Beta" => (τ*Price.rowSlope Chart)
local notation "BookFee" => (BulkBoard.quoteCost N Chart α δ A.Z.loss Width Stat Mask (H).radius pRun)
local notation "PaidError" => (ε+6*u+(ε+6*BookFee))
local notation "hcap" => (prior_floor_small c0 prices)
local notation "gconn" => (A.prior_guard M Q.old Q.occupied Q.exceptional Q.radius)
local notation "Φ" => (pathScoreChart c a)
local notation "Writers" => (A.priorWriters s c0 stock cut fine)
local notation "Terms" => (A.fresh_degree_terms (A.prior_host_degree_fits s) c0 a0 prices lv R.degree)


local notation "face" => (fun a x=>(Ch a).marked x)
local notation "iCap" => (2*α^2+4)
local notation "Π" => (pathPressureTick α ρ G.κ G.slack)
local notation "degreeCap" => (8+loadMultiple (oldFullDegreeCap c)+loadMultiple (pathFreshScale c a))
local notation "clip" => ((N:Rat)^2*(a*a/8))


local notation "rho" => (pathFloor c a)
local notation "Factor" => (windowFactor α rho μ)
local notation "Wmark" => ((H).withDegrees (A.rows.markWatches (RawThin.raw Q.outer.tape) ((H).tagged Ch)))
local notation "Wp" => (((K+1:Nat):Rat))
open CPanel


set_option maxHeartbeats 12000000 in
theorem MasterSettlement.stage_b_with_mesh {σ : Rat}
    (pre : PathPressureMesh c a σ u τ) (post : PathPostTicks c K a μ τ ζ δ π εb)
    (eps : ε=u) (k0 : 0<K) (pairs : pair=topCut w K N) (μ0 : 0<μ)
    (thin : thinFactor (τ/4) Factor τ≤L) (thinFit : L≤N)
    (width : pathPressureCut c a μ≤w)
    (bad : pathBadCutoff w K σ≤N)
    (pinCut : pathPinTollCutoff w K c a u≤N)
    (clipCut : pathClipCutoff w K c a≤N)
    (target : T.remainder=A.J.residual) (markTarget : T.ordinary=(Seat).pathIdealDensity Mark)
    {η : Rat} (η0 : 0<η)
    (cutoff : bulkPaidCutoff K 5 5 (pathGuardCoeff w K) 20 α ρ εb μ Wp η≤N)
    (matching : path_stage_b_cutoff w K c a μ η c0 a0 μ0 η0≤N) :
    let scope := MasterSettlement.scope A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀
      d1 e1 a0 τ0 ε0 moreOld moreFresh W
    ∃ U : (H).Built Ch (M).k Wmark η,∀ x y,x≠y→
      (allSevenPairs (A.S.exterior_from_scoped A.C A.high A.ok Inst H Ch scope U)).countP (pairTest x y)
      ≤fourthUp N+11 := by
  have pair0 : 0<pair := pairs.symm ▸ A.path_pair_positive
  have p := MasterSettlement.pressure_with_mesh A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀
    d1 e1 a0 τ0 ε0 moreOld moreFresh W pre post eps k0 pair0 μ0 thin thinFit width bad pinCut clipCut target markTarget
  exact MasterSettlement.stage_b_paid A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀
    d1 e1 a0 τ0 ε0 moreOld moreFresh W pairs μ0 η0 cutoff matching p.1 p.2

set_option maxHeartbeats 12000000 in
theorem MasterSettlement.stage_b_all_with_mesh {σ : Rat}
    (pre : PathPressureMesh c a σ u τ) (post : PathPostTicks c K a μ τ ζ δ π εb)
    (eps : ε=u) (k0 : 0<K) (pairs : pair=topCut w K N) (μ0 : 0<μ)
    (thin : thinFactor (τ/4) Factor τ≤L) (thinFit : L≤N)
    (width : pathPressureCut c a μ≤w)
    (bad : pathBadCutoff w K σ≤N)
    (pinCut : pathPinTollCutoff w K c a u≤N)
    (clipCut : pathClipCutoff w K c a≤N)
    (target : T.remainder=A.J.residual) (markTarget : T.ordinary=(Seat).pathIdealDensity Mark)
    {η : Rat} (η0 : 0<η)
    (cutoff : bulkPaidCutoff K 5 5 (pathGuardCoeff w K) 20 α ρ εb μ Wp η≤N)
    (matching : path_all_tickets_cutoff w K c a μ η c0 a0 μ0 η0≤N) :
    let scope := MasterSettlement.scope A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀
      d1 e1 a0 τ0 ε0 moreOld moreFresh W
    ∃ U : (H).Built Ch (M).k Wmark η,∀ x y,x≠y→
      (tickets A.C).countP (actualPairHit (A.S.exterior_from_scoped A.C A.high A.ok Inst H Ch scope U) x y)
      ≤fourthUp N+11 := by
  have pair0 : 0<pair := pairs.symm ▸ A.path_pair_positive
  have p := MasterSettlement.pressure_with_mesh A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀
    d1 e1 a0 τ0 ε0 moreOld moreFresh W pre post eps k0 pair0 μ0 thin thinFit width bad pinCut clipCut target markTarget
  exact MasterSettlement.stage_b_all_tickets A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀
    d1 e1 a0 τ0 ε0 moreOld moreFresh W pairs μ0 η0 cutoff matching p.1 p.2

end BHPT.AtomPrep.Parity.PathOpening
