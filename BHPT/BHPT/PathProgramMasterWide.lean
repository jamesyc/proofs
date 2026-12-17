module
public import BHPT.PathProgramMasterScreen
public import BHPT.PathProgramWideApplied

@[expose] public section

/-! Short two-hop and linear-width one-hop exclusions are measured on
the same colored old permutation and native rooted walk. -/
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
variable (S₁ : A.WideRails L χ a τ)
local notation "Tariffs" => (fun y hy=>Q.columns y
  ((A.prior_wide_tariff_portfolio_members s c0 stock cut fine B T prices l0 lv) hy))
local notation "SmallOld" => (A.screen_old s l0 S₀ Bank)
local notation "WideOld" => (A.nativeWideOld s c0 B T prices l0 M d1 e1 Tariffs S₁)
local notation "OldMenu" => (SmallOld++WideOld)
local notation "SmallFresh" => (fun {q : List (List (Bank).Copy)} (p : PinSample.Joint (Bank).stock q)=>
  A.screen_new s l0 S₀ Bank Terms p pair Cap)
local notation "WideFresh" => (fun {q : List (List (Bank).Copy)} (p : PinSample.Joint (Bank).stock q)=>
  A.nativeWideNew s c0 B T l0 M S₁ p Terms)
local notation "NewMenu" => (fun {q : List (List (Bank).Copy)} (p : PinSample.Joint (Bank).stock q) E=>
  (SmallFresh p E)++(WideFresh p E))

include Q R P₀ d1 e1 in
set_option maxHeartbeats 12000000 in
theorem master_settle_wide (ζ0 : 0<ζ) (ps : π≤ζ) (d0 : 0≤δ) (k2 : 2≤k) (pair0 : 0<pair)
    (dτ : δ≤τ) (pτ : π≤τ) (priceRoom : τ*Price.rowCap (pathChart c a)≤1/2)
    (inc : 3*δ+B.bank.scale*primaryMax c*A.Z.loss+ζ*(primaryMax c+1/2)≤ε)
    (εb0 : 0<εb) (μ0 : 0<μ)
    (windowRoom : μ+rowError K (pathAmp c) (pathFloor c a) δ A.Z.loss+εb≤1) :
    Nonempty (A.MasterSettlement s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0
      OldMenu NewMenu (μ:=μ)) := by
  have oldRoom : ((OldMenu).map PinSample.Alarm.cost).sum≤1/32 := by
    rw [List.map_append,List.sum_append]
    exact Rat.le_trans (rat_add_le (A.screen_old_room s l0 S₀ Bank)
      (A.native_wide_old_room s c0 B T prices l0 M d1 e1 Tariffs S₁)) (by decide +kernel)
  refine A.master_settle s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0 OldMenu NewMenu
    ζ0 ps d0 k2 pair0 dτ pτ priceRoom inc oldRoom ?_ εb0 μ0 windowRoom
  intro q p E
  show (((SmallFresh p E)++(WideFresh p E)).map Alarm.cost).sum≤1/8
  rw [List.map_append,List.sum_append]
  have small : ((SmallFresh p E).map Alarm.cost).sum≤1/64 := by
    unfold screen_new
    exact Rat.le_of_lt (E.screen_alarm_cost _ _ _ _ _ _ _ _ _ _ S₀.screen)
  exact Rat.le_trans (rat_add_le small (A.native_wide_new_room s c0 B T l0 M S₁ p Terms E)) (by decide +kernel)

theorem joined_capture_on_board
    (W : A.MasterSettlement s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0
      OldMenu NewMenu (μ:=μ)) :
    let H := A.priorBoard s c0 stock cut fine B T prices l0 M W.held.paid pair Cap Cap W.run.tape W.run.hit W.run.live W.window
    A.S.D.SmallCapture H.radius (captureCost N Win χ A.X.columnCap) H.label ∧ H.Sparse ∧
      ∀ J : List (Fin N),J.length≤longMenu N L→
        A.S.D.mass (onSet (A.S.D.tariff [Hop.both]) W.run.Y.cur.label J)≤wideCost N (longMenu N L) χ := by
  intro H
  have short := A.screen_applied s l0 S₀ Bank Terms W.held.paid pair Cap
    (fun x h=>W.held.passed x (List.mem_append_left _ h)) W.run.tape W.run.hit
    (fun x h=>W.run.passed x (List.mem_append_left _ h))
  have ids := (A.prior_board_ids s c0 stock cut fine B T prices l0 M W.held.paid pair Cap Cap
    W.run.tape W.run.hit W.run.live W.window).2.2
  refine ⟨?_,?_,A.native_wide_applied s c0 B T prices l0 M d1 e1 Tariffs S₁ W.held.paid Terms
    W.run.tape W.run.hit (fun x h=>W.held.passed x (List.mem_append_right _ h))
      (fun x h=>W.run.passed x (List.mem_append_right _ h))⟩
  · change A.S.D.SmallCapture Win (captureCost N Win χ A.X.columnCap) H.label
    rwa [ids]
  · intro x
    change (A.X.scaffoldPalette.forbidden x).length≤max D₀ (prepMask w K N)+2*(max D₀ (prepMask w K N)+1)^r
    exact Nat.le_trans (A.frame.thin x) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_add_right ..))
end BHPT.AtomPrep.Parity.PathOpening
