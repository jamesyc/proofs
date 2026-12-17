module
public import BHPT.PathProgramSettlementReceipts
public import BHPT.PathCaseAPairStageBHook
public import BHPT.PathProgramPriorWindow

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


local notation "native" => ((Crop).body.native (H).label (H).slots (H).edges)
local notation "gsize" => (pathGuardCoeff w K)

include A in
theorem path_pair_fit : topCut w K N*(N).log2^3≤N := by
  have h := A.frame.sc.sparse
  unfold logPower at h
  have t := Nat.pow_le_pow_left (Nat.le_max_right 2 (N).log2) 3
  have p := Nat.pow_le_pow_right (show 0<max 2 (N).log2 by omega) (show 3≤10 by decide)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans t p)) h

include A in
theorem path_pair_positive : 0<topCut w K N := by
  have h := A.frame.sc.room
  unfold topCut
  exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide))

set_option maxHeartbeats 7000000 in
theorem MasterSettlement.boundary (wide : topCut w K N≤pair) : BulkBoundaryCap native pair := by
  let J := H
  have q : (Y).cur.S.pairCap=pair := W.run.live.2.2.2.2.2.1
  have cap' : A.S.D.NonhubCap (Y).cur.S.pairCap := q.symm ▸ (fun i x m=>Nat.le_trans (R.priced.bounded i x m) wide)
  have C := (Y).native_boundary A.S.sound ((W.run.hit.length_done W.run.tape).2) cap'
  have cap := (Crop).caps Inst (q ▸ C)
  have same : J.label=(Y).cur.label :=
    (A.prior_board_ids s c0 stock cut fine B T prices l0 M W.held.paid pair Cap Cap W.run.tape
      W.run.hit W.run.live W.window).2.2
  change BulkBoundaryCap ((Crop).body.native J.label J.slots J.edges) pair
  rw [same]
  exact ⟨cap.guest,cap.linked⟩

set_option maxHeartbeats 7000000 in
theorem MasterSettlement.private_ink : (H).paint.PrivateInk (H).ink := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i x;change (0:Fin 5)≠1;decide
  · intro e;change (0:Fin 5)≠1;decide
  · intro e;change (3:Fin 5)≠1;decide
  · intro i x;change (4:Fin 5)≠1;decide
  · intro e;change (4:Fin 5)≠1;decide

set_option maxHeartbeats 7000000 in
theorem MasterSettlement.keep_bits :
    ∀ x,((H).status x).protectedBit= !((M).k x) := by
  have sid := (A.prior_board_ids s c0 stock cut fine B T prices l0 M W.held.paid pair Cap Cap W.run.tape W.run.hit W.run.live W.window).1
  intro x
  rw [sid]
  rfl

set_option maxHeartbeats 7000000 in
theorem MasterSettlement.stageB_ready
    (pairs : pair=topCut w K N)
    {d : Nat} {u₁ η : Rat} (wide : 1≤u₁) (small : 0<η)
    (cutoff : bulkPaidCutoff K 5 d gsize 20 α ρ εb μ u₁ η≤N)
    (tests : List (BulkWatch (H).job))
    (meter : ∀ X∈tests,BulkMeter (H).job u₁ X) (count : tests.length≤N^d) :
    (H).Ready Ch gsize 20 0 d 0 pair u₁ η tests := by
  have ports := MasterSettlement.boundary A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0 moreOld moreFresh W (Nat.le_of_eq pairs.symm)
  have reg := MasterSettlement.registered A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0 moreOld moreFresh W
  have ink := MasterSettlement.private_ink A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0 moreOld moreFresh W
  refine ⟨Nat.succ_pos _,cutoff,A.prior_bulk_sizes,reg.2.1,reg.2.2.2,?_,s.upper,ports,wide,small,meter,count,ink⟩
  rw [pairs]
  exact A.path_pair_fit

end BHPT.AtomPrep.Parity.PathOpening
