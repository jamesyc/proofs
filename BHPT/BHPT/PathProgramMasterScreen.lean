module
public import BHPT.PathProgramMasterSettle
public import BHPT.PathProgramScreenApplied

@[expose] public section

/-! The complete mask menu is a simultaneous observer on the original
old and fresh tapes. Strengthen the actual board's radius check using
that sampled larger menu; never swap in a new favorable state. -/
namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments FrozenHubCopies
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot FamilyAnchorState NativeAnchorRun SmallMenu
variable {g n c d h w K k l b χ : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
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
local notation "D₀" => (2*hubQuota w K N)
local notation "K₀" => (max D₀ (prepMask w K N))
local notation "Win" => (pathPanel D₀ (prepMask w K N) r)
local notation "Terms" => (A.fresh_degree_terms (A.prior_host_degree_fits s) c0 a0 prices lv R.degree)
variable (S₀ : ScreenPackage (hostOrder n) (pathPanel (2*hubQuota w K (hostOrder n))
  (prepMask w K (hostOrder n)) A.X.bound.radius) χ (2*hubQuota w K (hostOrder n))
  A.X.columnCap (pathFreshScale c a) τ)
local notation "OldAlarm" => (A.screen_old s l0 S₀ Bank)
local notation "NewAlarm" => (fun {q : List (List (Bank).Copy)} (paid : PinSample.Joint (Bank).stock q)=>
  A.screen_new s l0 S₀ Bank Terms paid pair Cap)
local notation "Settled" => (A.MasterSettlement s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0
  OldAlarm NewAlarm (μ:=μ))
include Q R P₀ d1 e1 in
set_option maxHeartbeats 10000000 in
theorem master_settle_screen (ζ0 : 0<ζ) (ps : π≤ζ) (d0 : 0≤δ) (k2 : 2≤k) (pair0 : 0<pair)
    (dτ : δ≤τ) (pτ : π≤τ) (priceRoom : τ*Price.rowCap (pathChart c a)≤1/2)
    (inc : 3*δ+B.bank.scale*primaryMax c*A.Z.loss+ζ*(primaryMax c+1/2)≤ε)
    (εb0 : 0<εb) (μ0 : 0<μ)
    (windowRoom : μ+rowError K (pathAmp c) (pathFloor c a) δ A.Z.loss+εb≤1) :
    Nonempty Settled :=
  A.master_settle s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0 OldAlarm NewAlarm
    ζ0 ps d0 k2 pair0 dτ pτ priceRoom inc (Rat.le_trans (A.screen_old_room s l0 S₀ Bank) (by decide +kernel))
    (fun p E=>A.screen_new_room s l0 S₀ Bank Terms p pair Cap E) εb0 μ0 windowRoom

variable (W : let B₀ := Q.m.namedStock (show (A.offer c0 B T).mask=
      A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl)
    let deg := A.fresh_degree_terms (A.prior_host_degree_fits s) c0 a0 prices lv R.degree
    A.MasterSettlement s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0
      (A.screen_old s l0 S₀ B₀) (fun p=>A.screen_new s l0 S₀ B₀ deg p pair (thinLoad (hostOrder n) L)) (μ:=μ))
local notation "H" => (A.priorBoard s c0 stock cut fine B T prices l0 M W.held.paid pair Cap Cap W.run.tape W.run.hit W.run.live W.window)

set_option maxHeartbeats 10000000 in
theorem master_small_capture :
    A.S.D.SmallCapture (H).radius (captureCost N Win χ A.X.columnCap) (H).label := by
  have cap := A.screen_applied s l0 S₀ Bank Terms W.held.paid pair Cap W.held.passed W.run.tape W.run.hit W.run.passed
  have rbound : (H).radius≤Win := by
    exact Nat.le_refl _
  have names := (A.prior_board_ids s c0 stock cut fine B T prices l0 M W.held.paid pair Cap Cap
    W.run.tape W.run.hit W.run.live W.window).2.2
  rw [names]
  intro t m
  obtain ⟨short,hs⟩ := tested.mp m
  obtain ⟨sub,width⟩ := SmallMenu.mem.mp hs
  exact cap t (tested.mpr ⟨short,SmallMenu.mem.mpr ⟨sub,Nat.le_trans width rbound⟩⟩)

set_option maxHeartbeats 3600000 in
theorem master_screen_sparse : (H).Sparse := by
  intro x
  change (A.X.scaffoldPalette.forbidden x).length≤K₀+2*(K₀+1)^r
  exact Nat.le_trans (A.frame.thin x) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_add_right ..))

end BHPT.AtomPrep.Parity.PathOpening
