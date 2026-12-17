module
public import BHPT.PathProgramMasterSettle
public import BHPT.PathProgramActualAnchorRead
public import BHPT.PathProgramActualAnchorHeard
public import BHPT.PathProgramArrivalCards
public import BHPT.PathProgramPinToll
public import BHPT.PhysicalNativeCapacity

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

set_option maxHeartbeats 6800000 in
theorem MasterSettlement.original_reads
    (δτ : δ≤τ) (πτ : π≤τ) (room : τ*Price.rowCap (pathChart c a)≤1/2) :
    (ThreeRows H AP Small Beta ∧ ∀ i,(H).AllRows AP Small Width i pRun BookFee) ∧
    rowLoss N Width Chart Beta≤(N:Rat)/2 := by
  have rates := A.native_fresh_errors prices R δτ πτ room
  exact ⟨A.prior_board_original_heard s c0 stock cut fine B T prices l0 M W.held.paid
      pair Cap Cap W.run.tape W.run.hit W.run.live W.window Q.heard rates.1 rates.2,
    rates.2⟩

set_option maxHeartbeats 6800000 in
theorem MasterSettlement.signed_arrivals
    (δτ : δ≤τ) (πτ : π≤τ) (room : τ*Price.rowCap (pathChart c a)≤1/2)
    (pair0 : 0<pair)
    (β0 : 0≤Beta) (u0 : 0≤priorLinkRate u Chart) {η : Rat}
    (budget : ∀ f : Edge N,A.priorPairDetCharge s c0 stock cut fine B T l0 M
      (δ:=δ) (e:=A.Z.loss) (u:=priorLinkRate u Chart) f+
       ((N:Rat)^2*τ+2*driftBill N Width w (pathFreshScale c a) (ρ⁻¹*α) Chart Beta)+
        (N:Rat)^2*(skeletonFee N w (ρ⁻¹*α)+τ+τ)+(N:Rat)*((N:Rat)*τ) ≤ (N:Rat)^2*η) :
    (∀ f : Edge N,f.low∉(H).ground.banned (.inl f.high) →
      (N:Rat)*(H).pathArrivalMean W.run.tape f W.run.tr-(H).before.pairTarget f≤(N:Rat)^2*η-(N:Rat)^2*τ) ∧
    ∀ f,(H).pathArrivalNoise W.run.tape f W.run.tr≤(N:Rat)*τ := by
  let J := H
  let P := W.held.paid
  let E := W.run.tape
  let Start := StartOf P
  have old := A.prior_board_old_arrival_card s c0 stock cut fine B T prices l0 M P
    pair Cap Cap E W.run.hit W.run.live W.window lv d1 e1 Q.variance P₀.step R.oldPair R.oldGate W.held.pairPin W.held.gatePin
  have pass := (Seat).path_fresh_originals_paid ground Paint Ink st (M).σ E (Start).cur.todo_balanced
    Cut Uncut (Crop).recrop supply G.joint_floor.1 α0 rate tags Dep Small (Geom).2.2.2.1 (Geom).2.2.2.2
    τ0 (Terms).lawful (Terms).rate R.newPair R.newTurn ε0 R.priced R.slot Mark Seed W.run.physical
  have rows := MasterSettlement.original_reads A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0 moreOld moreFresh W δτ πτ room
  have fresh := A.prior_board_fresh_arrival_cards s c0 stock cut fine B T prices l0 M P
    pair Cap Cap E W.run.hit W.run.live W.window lv R.wpos pair0 (Nat.succ_pos _) W.run.rule
    τ0 β0 rows.1.1 rows.2 Terms R.newPair R.newTurn pass.1 pass.2
  have t := A.prior_read s l0 lv c0 B T prices M δ Q.source
  have quote := A.prior_link_for_edge c0 prices P₀ R.prior B T M Q.margin s Q.old Q.occupied
    Q.exceptional Q.radius (A.freshPaint B T) (fun _=>rfl) hcap Snapshot
  have actual := A.prior_board_arrival_mean s c0 stock cut fine B T prices l0 M P pair Cap Cap E W.run.hit
    W.run.live W.window lv A.Z.loss_pos (by rw [Q.margin];exact G.ζ0) u0
    (fun z hz=>Q.columns z ((A.prior_pair_portfolio_members s c0 stock cut fine B T prices l0 lv).1 hz))
    (fun z h m=>⟨t.2.2.2.2 z h m,quote z h⟩) fresh.1 old budget
  refine ⟨fun f on=>?_,fresh.2⟩
  have h := actual f on
  have same : (N:Rat)*((N:Rat)*τ)=(N:Rat)^2*τ := by grind only
  rwa [same] at h

set_option maxHeartbeats 6800000 in
theorem MasterSettlement.signed_reports
    (δτ : δ≤τ) (πτ : π≤τ) (room : τ*Price.rowCap (pathChart c a)≤1/2)
    (pair0 : 0<pair) (d0 : 0≤δ) (cutoff : pathPinTollCutoff w K c a u≤N)
    (pinRates : PinTicks c a u δ ζ π) :
    ∀ i kind,((H).pathReport Ch i kind).Banked PaidError := by
  let J := H
  let P := W.held.paid
  let E := W.run.tape
  have rows := MasterSettlement.original_reads A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0 moreOld moreFresh W δτ πτ room
  have Γ : (H).floor⁻¹*(H).amp^2≤Φ := by
    change G.jointFloor⁻¹*α^2≤_
    rw [prices.floor]
    exact path_score_pair c a
  have peak := A.prior_board_report_peaks s c0 stock cut fine B T prices l0 M P pair Cap Cap E W.run.hit W.run.live W.window Γ
  have price := A.pin_toll_for_original c0 a0 prices pinRates cutoff B T M Q.margin Q.old Q.occupied Q.exceptional Q.radius
  have pinRead := (A.prior_pair_portfolio_members s c0 stock cut fine B T prices l0 lv).2.1
  have thin := A.prior_board_sparse s c0 stock cut fine B T prices l0 M P pair Cap Cap E W.run.hit W.run.live W.window
  have p0 := (Terms).lawful
  have book0 : 0≤BookFee := BulkBoard.quote_nonneg (d:=Width) (j:=Stat) (m:=Mask) (l:=(H).radius)
    (Nat.succ_pos _) (Rat.add_nonneg (by decide : (0:Rat)≤2)
      (Rat.le_of_lt (Rat.inv_pos.mpr PColorTargets.anchor_floor_pos))) α0 d0 A.Z.loss_pos p0
  have u0 := Rat.le_of_lt pinRates.pos
  have budget : 0≤PaidError := by have ep := Rat.le_of_lt ε0; grind only
  exact A.prior_board_paid_reports_with_peak s c0 stock cut fine B T prices l0 R.wpos Tests M P
    pair Cap Cap pair0 (Nat.succ_pos _) E W.run.hit W.run.live W.window W.run.rule W.run.retained R.priced
    W.held.slot W.held.masked W.run.slot W.run.masked (fun z hz=>Q.columns z (pinRead hz)) rows.1.2
    peak.1 peak.2 price.1 u0 book0 D₀ D₀ Mask (pathSkeleton w K N)
    (fun h=>A.frame.low h.val h.property) A.incidence gconn.1 gconn.2.1
    (show 0≤(M).ζ by rw [Q.margin];exact G.ζ0) price.2 thin A.Z.loss_pos budget

end BHPT.AtomPrep.Parity.PathOpening
