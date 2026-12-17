module
public import BHPT.PathProgramMasterWide
public import BHPT.PathProgramDegreeColumns
public import BHPT.PathProgramDegreeScreenFee
public import BHPT.PathCaseASignedReportKinds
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


local notation "ρs" => G.jointFloor
local notation "Er" => (3*δ+(6*α/ρs)*A.Z.loss)
local notation "Mdark" => ((D₀+1)^r+A.X.columnCap)
local notation "Coll" => (ρs⁻¹*(ρs⁻¹*α))

set_option maxHeartbeats 3500000 in
theorem MasterSettlement.degree_observer (y : Fin N) :
    Box ((H).pathTwoPartPlan Ch y-((H).pathOrdinaryNominal Ch y-(H).pathDegreeErase Ch y))
      (((N:Rat)*(N:Rat))*Er) := by
  let J := H
  let Change := Ch
  have frame := A.prior_board_ids s c0 stock cut fine B T prices l0 M W.held.paid pair Cap Cap W.run.tape
    W.run.hit W.run.live W.window
  have seed := A.prior_board_seed s c0 stock cut fine B T prices l0 M W.held.paid pair Cap Cap W.run.tape
    W.run.hit W.run.live W.window
  have laws : ∀ j,(J.cell j).source=(Seat).law j := fun j=>congrFun (congrArg BulkSeed.law seed) j
  have rateSame : J.p=(Seat).p := congrArg BulkSeed.p seed
  have tag : ∀ j x,J.tagged Change j x=A.mark j x.val :=
    fun j x=>A.S.path_mark_before_board A.C A.high A.ok A.R J clean j x.val
  have read : ∀ q∈A.degreeColumns s c0 stock cut fine B T l0,q.Read J.paint (M).d (M).k (M).ω J.tape δ A.Z.loss := by
    intro q h
    rw [frame.2.1]
    exact Q.degree q h
  exact A.degree_observed s c0 stock cut fine B T l0 J Change tag rateSame laws rfl rfl rfl rfl rfl
    (M).d (M).k (M).ω frame.1 δ A.Z.loss A.Z.loss_pos read y

set_option maxHeartbeats 4500000 in
theorem MasterSettlement.degree_color {χ W₀ E₀ : Nat} {paidFee : Rat}
    (Wpos : 0<W₀) (Wbig : 80/a≤(W₀:Rat)) (Ebig : α≤(E₀:Rat))
    (erased : 3*W₀*E₀*Mdark≤N)
    (capture : A.S.D.SmallCapture Win (captureCost N Win χ A.X.columnCap) W.run.Y.cur.label)
    (captureRate : (captureCost N Win χ A.X.columnCap:Rat)≤τ*((N:Rat)*(N:Rat)))
    (radiusRate : ((Mdark:Nat):Rat)≤τ*(N:Rat))
    (sparseRate : τ*BulkBoard.pathPaintSparseCap Coll ρs≤a/80)
    (role0 : 0≤(H).pathRoleError)
    (role : Er+18*(H).pathRoleError≤a/80)
    (plain : ∀ i y,(H).debit ((H).census i y _ (H).plain_coeffs) paidFee≤(a/160)*(N:Rat))
    (banked : ∀ i y,((H).pathReport Ch i (.degree y)).Banked paidFee)
    (source : ∀ y,(H).sourcePlan (fun _=>1) y/(N:Rat)-(a/80)*(N:Rat)≤(H).primaryCount y) :
    ∀ y,((H).pathOrdinaryNominal Ch y+(H).sourcePlan (fun _=>1) y)/(N:Rat)-
      a*(N:Rat)/16≤((H).contacts y:Rat)+(H).pathDegreePrice Ch y := by
  intro y
  let J := H
  let Change := Ch
  have live := MasterSettlement.registered A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0 moreOld moreFresh W
  have name : J.label=W.run.Y.cur.label := rfl
  have paint := MasterSettlement.degree_observer A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0 moreOld moreFresh W y
  have sparse := A.prior_board_sparse s c0 stock cut fine B T prices l0 M W.held.paid pair Cap Cap W.run.tape
    W.run.hit W.run.live W.window
  have mask : A.S.D.SmallCapture J.radius (captureCost N Win χ A.X.columnCap) J.label := name.symm ▸ capture
  have cnt : 3*W₀*E₀*((A.X.bound.fixedDegree+1)^J.reach+A.X.columnCap)≤N := by
    change 3*W₀*E₀*((A.X.bound.fixedDegree+1)^r+A.X.columnCap)≤N
    rw [A.frame.degree]
    exact erased
  have darkRate : (((A.X.bound.fixedDegree+1)^J.reach+A.X.columnCap:Nat):Rat)≤τ*(N:Rat) := by
    change (((A.X.bound.fixedDegree+1)^r+A.X.columnCap:Nat):Rat)≤_
    rw [A.frame.degree]
    exact radiusRate
  have col : ∀ i,ρs≤J.paint.density (guestSlotPort i y,J.ink.ordinarySlot) :=
    fun i=>Rat.le_trans G.joint_floor.2.2.1 (T.path_degree_slot_floor A.Z.steps B.scale i y)
  have p := J.path_paint_fee_quote Change live.1 Cut (A.deck.batch.orders s) s.upper (Crop).recrop A.X
    rfl rfl mask sparse W₀ E₀ Wpos Ebig cnt live.2.2.1 live.2.1
    (A.S.canonical_spur_degree_one A.C A.high A.ok clean J) role0 y paidFee ((a/160)*(N:Rat)) ρs G.joint_floor.1 col
    (fun i=>plain i y) (fun i=>banked i y) ((a/80)*(N:Rat)) Er (source y) paint
  have tick := J.path_paint_from_screen A.X (captureCost N Win χ A.X.columnCap) W₀ ((a/160)*(N:Rat)) ρs ((a/80)*(N:Rat)) Er a τ Coll
    a0 G.joint_floor.1 (Nat.succ_pos _) s.upper Wpos Wbig role0 Rat.le_refl
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt a0) (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<160)))) Rat.natCast_nonneg)
    Rat.le_refl Rat.le_refl role captureRate darkRate sparseRate
  apply Rat.le_trans _ p
  simp only [Rat.sub_eq_add_neg]
  exact rat_add_le Rat.le_refl (Rat.neg_le_neg tick)
end BHPT.AtomPrep.Parity.PathOpening
