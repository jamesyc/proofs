module
public import BHPT.PathProgramMasterFresh
public import BHPT.PathProgramPriorPaid
public import BHPT.PathProgramPriorScope
public import BHPT.PathProgramActualHostCaps

@[expose] public section

/-! The final Stage A installation is the reached original anchor
state, with the exact paid old pin word and no substitute favorable
bulk tape. -/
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

structure MasterSettlement where
  held : A.MasterOld s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 moreOld
  run : A.MasterFresh s c0 stock cut fine B T prices l0 lv allow excluded rates Q R held.paid a0 τ0 ε0 (moreFresh held.paid)
  window : BulkWindow (A.priorCatalogue s c0 stock cut fine B T prices)
    (Q.m.namedStock (show (A.offer c0 B T).mask=
      A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl)).actualState Q.m.σ δ A.Z.loss εb μ

include Q R P₀ d1 e1 in
set_option maxHeartbeats 5400000 in
theorem master_settle (ζ0 : 0<ζ) (ps : π≤ζ) (d0 : 0≤δ) (k2 : 2≤k) (pair0 : 0<pair)
    (dτ : δ≤τ) (pτ : π≤τ) (priceRoom : τ*Price.rowCap (pathChart c a)≤1/2)
    (inc : 3*δ+B.bank.scale*primaryMax c*A.Z.loss+ζ*(primaryMax c+1/2)≤ε)
    (oldRoom : (moreOld.map PinSample.Alarm.cost).sum≤1/32)
    (freshRoom : ∀ {q} (paid : PinSample.Joint (Bank).stock q) E,((moreFresh paid E).map Alarm.cost).sum≤1/8)
    (εb0 : 0<εb) (μ0 : 0<μ)
    (windowRoom : μ+rowError K (pathAmp c) (pathFloor c a) δ A.Z.loss+εb≤1) :
    Nonempty (A.MasterSettlement s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0 moreOld moreFresh (μ:=μ)) := by
  have win := A.prior_window_native s c0 stock cut fine B T prices M Q.sample R.bulk εb0 μ0 d0 windowRoom
  obtain ⟨old⟩ := A.master_old s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 moreOld ζ0 ε0 ps d0 k2 inc oldRoom
  obtain ⟨new⟩ := A.master_fresh s c0 stock cut fine B T prices l0 lv allow excluded rates Q R old.paid a0 τ0 ε0 (moreFresh old.paid)
    pair0 k2 dτ pτ priceRoom (freshRoom old.paid) old.weighted
  exact ⟨⟨old,new,win⟩⟩

variable (W : A.MasterSettlement s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0 moreOld moreFresh (μ:=μ))
local notation "Y" => W.run.Y
local notation "H" => (A.priorBoard s c0 stock cut fine B T prices l0 M W.held.paid pair Cap Cap W.run.tape W.run.hit W.run.live W.window)
local notation "Ch" => (A.S.pathChanges A.C A.high A.ok clean H)
local notation "Inst" => ((Y).install A.S.sound (W.run.hit.length_done W.run.tape).2)

set_option maxHeartbeats 5000000 in
noncomputable def MasterSettlement.board := H

set_option maxHeartbeats 6800000 in
theorem MasterSettlement.scope :
    ScopedActivation ((H).policyAt Ch false) ((H).policyAt Ch true) (H).status (H).tape
      (A.R.table (Inst).label (Inst).slotOK (Inst).edgeOK) :=
  A.prior_board_scope s c0 stock cut fine B T prices l0 M W.held.paid pair Cap Cap W.run.tape
    W.run.hit W.run.live W.window W.run.painted

set_option maxHeartbeats 6800000 in
theorem MasterSettlement.registered :
    (H).Earlier ∧ (H).Current Ch ∧ (∀ j,((H).cell j).Loose (Ch j)) ∧
      ∀ j,(H).bank.Active (H).status (H).tape (((H).policyAt Ch true).menu j) :=
  A.prior_board_registered s c0 stock cut fine B T prices l0 M W.held.paid pair Cap Cap W.run.tape
    W.run.hit W.run.live W.window

set_option maxHeartbeats 7200000 in
theorem MasterSettlement.sources (d0 : 0≤δ) :
    A.X.PathPriorReceipts H A.J (A.X.chargedAnchors ((Bank).allocation W.held.paid) r pair Cap) (A.priorPaint B T) u :=
  A.prior_source_paid s c0 stock cut fine B T prices l0 M W.held.paid pair Cap Cap W.run.tape
    W.run.hit W.run.live W.window P₀ R.prior d0 e1 d1 Q.margin Q.old Q.occupied Q.exceptional Q.radius
    Q.source W.held.pin W.held.gate

set_option maxHeartbeats 7200000 in
theorem MasterSettlement.host_ledgers (k0 : 0<K) :
    (∀ z,(H).hostLedger z (fun i=>(A.deck.batch.family i).graph.degree)≤
      (8+loadMultiple (oldFullDegreeCap c)+loadMultiple (pathFreshScale c a))*N) ∧
    (∀ z,(H).hostLedger z (fun i=>((Crop).body i).linkDegree)≤Cap) := by
  let fit := A.prior_host_degree_fits s
  let terms := A.fresh_degree_terms fit c0 a0 prices lv R.degree
  exact A.prior_board_actual_host_caps s c0 stock cut fine B T prices l0 M W.held.paid pair Cap Cap
    W.run.tape W.run.hit W.run.live W.window R.wpos k0 lv d1 e1
    (A.master_host_degree_reads s c0 stock cut fine B T prices l0 lv allow excluded rates Q)
    W.held.degree _ terms W.run.degree W.run.strict
end BHPT.AtomPrep.Parity.PathOpening
