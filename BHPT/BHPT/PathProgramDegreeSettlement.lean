module
public import BHPT.PathProgramMasterWide
public import BHPT.PathProgramDegreePhysical
public import BHPT.PathCaseAFreshPaid
public import BHPT.PathProgramActualAnchorHeard
public import BHPT.PathProgramSourceStop

@[expose] public section

/-! Charge original source arrivals and clipped paths on the same
native walk as the scoped edge and slot payments. -/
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
local notation "Short" => (prepRadius A.Z)
local notation "Width" => (Program.pathRailWidth N w K l r D₀ pair Cap Cap)
local notation "Pnt" => (A.priorPaint B T)
local notation "Alloc" => ((Bank).allocation W.held.paid)
local notation "Start" => (A.X.chargedAnchors Alloc r pair Cap)
local notation "Beta" => (τ*Price.rowSlope Chart)
local notation "Terms" => (A.fresh_degree_terms (A.prior_host_degree_fits s) c0 a0 prices lv R.degree)
local notation "Charge" => (pathFreshScale c a)
local notation "Win" => (pathPanel D₀ (prepMask w K N) r)


set_option maxHeartbeats 7000000 in
theorem MasterSettlement.residual_from_color
    {tests : List (BulkWatch (H).job)} {η : Rat}
    (measured : (H).Built Ch (M).k ((H).withDegrees tests) η)
    (lbig : natCeil (256*(primaryMax c+primaryMin c/2)/a)≤l)
    (large : Program.p1GeometryCutoff w K (2*prepCoeff w K) 10 (primaryMin c) (primaryMax c) a≤N)
    (color : ∀ y,((H).pathOrdinaryNominal Ch y+(H).sourcePlan (fun _=>1) y)/(N:Rat)-a*(N:Rat)/16≤
      ((H).contacts y:Rat)+(H).pathDegreePrice Ch y)
    (room : 16≤a*(N:Rat)) (smallRaw : δ≤a/8) (smallPin : ε≤a/24)
    (smallPaid : η≤a/8) (s0 : ∀ i,0≤rates i ∧ rates i≤1) :
    let scope := MasterSettlement.scope A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0 moreOld moreFresh W
    let paid := A.R.pay (scope.paid measured.paid measured.purchased)
    ∀ y,((Crop).residual Inst paid).degree y≤(rawGraph (RawThin.raw Q.outer.tape)).degree y+natCeil (3*a*(N:Rat)) := by
  intro sc pay y
  have seed := A.prior_board_seed s c0 stock cut fine B T prices l0 M W.held.paid pair Cap Cap W.run.tape
    W.run.hit W.run.live W.window
  have law : ∀ j,((H).cell j).source=(Seat).law j := fun j=>congrFun (congrArg BulkSeed.law seed) j
  have p0 : 0≤G.reserve ∧ G.reserve≤1 := G.reserve_range.imp Rat.le_of_lt Rat.le_of_lt
  have n0 := Rat.natCast_nonneg (a:=N)
  have pin := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left smallPin (by decide : (0:Rat)≤3)) n0
  have hpin : 3*ε*(N:Rat)≤a*(N:Rat)/8 := by
    simp only [Rat.div_def] at pin ⊢
    have eq : 3*(a*(24:Rat)⁻¹)*(N:Rat)=a*(N:Rat)*(8:Rat)⁻¹ := by
      calc
        _ = a*(N:Rat)*(3*(24:Rat)⁻¹) := by grind only
        _ = _ := by rw [show 3*(24:Rat)⁻¹=(8:Rat)⁻¹ by decide +kernel]
    rwa [eq] at pin
  have payRoom := Rat.mul_le_mul_of_nonneg_right smallPaid n0
  have cRoom : a*(N:Rat)/16+a*(N:Rat)/16≤a*(N:Rat)/8 := by
    simp only [Rat.div_def]; grind only
  exact A.master_residual_degree s c0 stock cut fine l0 B T prices lv Extra allow excluded rates Q
    Inst Alloc H measured sc W.run.retained W.held.incoming R.wpos a0 lbig large law y (a*(N:Rat)/16) (color y)
    room smallRaw hpin cRoom (by simp only [Rat.div_def] at payRoom ⊢;grind only)
    (natCeil (3*a*(N:Rat))) ((natCeil_between _ (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt a0)) n0)).1) p0 s0

end BHPT.AtomPrep.Parity.PathOpening
