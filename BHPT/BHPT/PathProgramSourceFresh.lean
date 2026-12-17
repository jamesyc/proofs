module
public import BHPT.PathProgramMasterWide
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

set_option maxHeartbeats 10000000 in
theorem MasterSettlement.fresh_source_receipt {χ : Nat} (pair0 : 0<pair) (dτ : δ≤τ) (pτ : π≤τ)
    (room : τ*Price.rowCap (pathChart c a)≤1/2) (beta0 : 0≤Beta)
    (S₁ : A.WideRails L χ a τ)
    (short : A.S.D.SmallCapture Win (captureCost N Win χ A.X.columnCap) W.run.Y.cur.label)
    (wide : ∀ J : List (Fin N),J.length≤longMenu N L→A.S.D.mass
      (onSet (A.S.D.tariff [Hop.both]) W.run.Y.cur.label J)≤wideCost N (longMenu N L) χ) :
    PathFreshReceipt H Start Pnt w Charge Width
      (stopBudget N r D₀ Cap A.X.columnCap (wideCost N (longMenu N L) χ)
        (captureCost N Win χ A.X.columnCap)) Chart Beta τ := by
  let J := H
  let E := W.run.tape
  have ids := A.prior_board_ids s c0 stock cut fine B T prices l0 M W.held.paid pair Cap Cap E
    W.run.hit W.run.live W.window
  have b := A.native_fresh_errors prices R dτ pτ room
  have heard := (A.prior_board_original_heard s c0 stock cut fine B T prices l0 M W.held.paid
    pair Cap Cap E W.run.hit W.run.live W.window Q.heard b.1 b.2).1
  have base := A.S.uncut_costed l0
  have fixed : 2*Short≤J.reach := by change 2*Short≤r;rw [A.frame.radius,Nat.two_mul]; exact Nat.le_refl _
  have rails i := A.S.path_native_report_rails J A.X R.wpos l0 s.upper rfl Short pair Cap Cap D₀ fixed
    pair0 (Nat.succ_pos _) A.incidence i
  have rule : J.OriginalPosted Pnt pair Cap Cap E := by
    unfold BulkBoard.OriginalPosted
    rw [ids.1,ids.2.1]
    exact W.run.rule
  have tagsBound : ((aux Pnt).tags J.status J.tape).Bounded Chart := by
    rw [ids.1,ids.2.1]
    exact Dep
  have no : ∀ i,((Start).cur.A i).1=0 := fun _=>rfl
  have ordinary : ∀ x∈E.originalLowerMenu A.R Cut Uncut (Crop).recrop (Geom).2.2.2.1 (Geom).2.2.2.2 Short
    J.bank.roster ((aux Pnt).tags J.status J.tape) tagsBound (Start).cur.todo_balanced
    (Terms).lawful (Terms).rate τ0 R.newSource R.newGate,x.fail W.run.Y W.run.tr=false := by
    have eq : ((aux Pnt).tags J.status J.tape)=tags := by
      change ((aux Pnt).tags (H).status (H).tape)=_
      rw [ids.1,ids.2.1]
    have moved (t₀ : AnchorTags N g) (tb : t₀.Bounded Chart) (et : t₀=tags) :
        ∀ x∈E.originalLowerMenu A.R Cut Uncut (Crop).recrop (Geom).2.2.2.1 (Geom).2.2.2.2 Short
          A.X.hub t₀ tb (Start).cur.todo_balanced (Terms).lawful (Terms).rate τ0 R.newSource R.newGate,
          x.fail W.run.Y W.run.tr=false := by
      subst t₀
      exact W.run.lower
    exact moved _ tagsBound eq
  have stay (i : Fin g) (x : Fin (A.deck.batch.family i).order) (h : x∈(A.S.D i).skeleton) :
      W.run.Y.cur.label i x∈A.X.occupied i := by
    rw [W.run.retained i x (List.mem_append_left _ h),A.X.label_keeps_scaffold Alloc h]
    exact List.mem_map.mpr ⟨x,h,rfl⟩
  exact path_fresh_paid_actual J Pnt Cut R.wpos s.upper base (Crop).recrop tagsBound rails
    (fun _=>rfl) heard b.2 beta0 E (Start).cur.todo_balanced rule W.run.hit no
    (Geom).2.2.2.1 (Geom).2.2.2.2 (Terms).lawful (Terms).rate τ0 R.newSource R.newGate ids.2.2
    ordinary A.X (A.deck.batch.orders s) stay W.run.strict W.run.live pair0 A.incidence
    (Nat.le_add_right ..) S₁.width short wide
end BHPT.AtomPrep.Parity.PathOpening
