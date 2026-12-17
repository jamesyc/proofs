module
public import BHPT.PathProgramSettlementReceipts
public import BHPT.PathProgramActualArrivalBudget
public import BHPT.PathCaseAPressureTicks
public import BHPT.PathProgramPairInteriorReads
public import BHPT.PathProgramLeading
public import BHPT.PathCaseAPairStageBHook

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

set_option maxHeartbeats 9000000 in
theorem MasterSettlement.signed_pressure
    (k0 : 0<K) (pair0 : 0<pair) (d0 : 0≤δ) (δτ : δ≤τ) (πτ : π≤τ)
    (room : τ*Price.rowCap (pathChart c a)≤1/2)
    (ledger : pathPinTollCutoff w K c a u≤N) (pinRates : PinTicks c a u δ ζ π)
    (clipCut : pathClipCutoff w K c a≤N)
    (sameTarget : T.remainder=A.J.residual)
    (sameSeat : T.ordinary=(Seat).pathIdealDensity Mark)
    (b0 : 0≤Beta) (u0 : 0≤priorLinkRate u Chart)
    (arrival : ∀ f : Edge N,A.priorPairDetCharge s c0 stock cut fine B T l0 M
      (δ:=δ) (e:=A.Z.loss) (u:=priorLinkRate u Chart) f+
       ((N:Rat)^2*τ+2*driftBill N Width w (pathFreshScale c a) (ρ⁻¹*α) Chart Beta)+
        (N:Rat)^2*(skeletonFee N w (ρ⁻¹*α)+τ+τ)+(N:Rat)*((N:Rat)*τ) ≤ (N:Rat)^2*(a*a/8))
    (interior : 3*δ+4*(iCap*(ρ⁻¹*ρ⁻¹))*A.Z.loss≤a*a/8)
    (wh : (H).pathRoleError*(((degreeCap:Nat):Rat)*(N:Rat))+
      BulkDemand.publicCap K (H).amp (H).floor (H).δ (H).error (H).μ*(Cap:Rat)≤(N:Rat)*Π)
    (role : (H).pathRoleError≤Π)
    (tariff : slotStructuralTariff (H).amp (H).floor (H).μ ((20*Π)/2)≤w)
    (sm : (H).δ≤slotTolerance K (H).amp (H).floor (H).μ ((20*Π)/2))
    (em : (H).error≤slotTolerance K (H).amp (H).floor (H).μ ((20*Π)/2))
    (pm : (H).ε≤slotTolerance K (H).amp (H).floor (H).μ ((20*Π)/2))
    (fee : PaidError≤slotBankCap (20*Π) (H).floor) :
    (∀ i y,(H).occupation Ch i y≤1) ∧ ∀ f,(H).wholeAt Ch f≤1 := by
  let J := H
  let Chg := Ch
  let Q0 := W.held.paid
  let E := W.run.tape
  have ids := A.prior_board_ids s c0 stock cut fine B T prices l0 M Q0 pair Cap Cap E W.run.hit W.run.live W.window
  have eq := A.prior_board_seed s c0 stock cut fine B T prices l0 M Q0 pair Cap Cap E W.run.hit W.run.live W.window
  have law : ∀ a,(J.cell a).source=(Seat).law a := fun j=>congrFun (congrArg BulkSeed.law eq) j
  have marks : ∀ a x,Mark a x=(Chg a).marked x :=
    fun a x=>(A.S.path_mark_before_board A.C A.high A.ok A.R J clean a x).symm
  have readSeat := A.prior_board_read_seat_eq s c0 stock cut fine B T prices l0 M Q0 pair Cap Cap E W.run.hit W.run.live W.window
  have tgt : T.ordinary=J.readSeat.pathIdealDensity (fun a x=>(Chg a).marked x) := by
    rw [←funext (fun j=>funext (marks j)),readSeat]
    exact sameSeat
  have v0 := Nat.succ_pos (2*n)
  have α1 := (amp c).1
  have η0 : 0≤a*a/8 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt a0) (Rat.le_of_lt a0))
    (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<8)))
  have t0 := path_pressure_tick_pos α1 G.joint_floor.1 G.κ0 (prices.slack.symm ▸ a0)
  have k20 := Rat.mul_pos (by decide : (0:Rat)<20) t0
  have bkd := MasterSettlement.signed_reports A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0 moreOld moreFresh W δτ πτ room pair0 d0 ledger pinRates
  have cash : 0≤PaidError := by
    have po : 0≤BookFee := BulkBoard.quote_nonneg (d:=Width) (j:=Stat) (m:=Mask) (l:=J.radius) v0
      (Rat.add_nonneg (by decide : (0:Rat)≤2) (Rat.le_of_lt (Rat.inv_pos.mpr PColorTargets.anchor_floor_pos)))
      α0 d0 A.Z.loss_pos (Terms).lawful
    have a := Rat.le_of_lt pinRates.pos
    have b := Rat.le_of_lt ε0
    grind only
  have debit (i : Fin g) (y : Fin N) :=
    J.census_debit_independent_bank Cut k20 tariff sm em pm fee i y
  have fin (i : Fin g) (y : Fin N) : J.debit (J.census i y _ J.plain_coeffs) PaidError≤(N:Rat)*Π := by
    have n := debit i y
    rw [show 20*Π/20=Π by rw [Rat.mul_comm 20 Π]; exact Rat.mul_div_cancel (by decide : (20:Rat)≠0)] at n
    exact Rat.le_trans n (show Π*(N:Rat)≤(N:Rat)*Π by rw [Rat.mul_comm Π];exact Rat.le_refl)
  have caps := MasterSettlement.host_ledgers A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0 moreOld moreFresh W k0
  have debt := J.path_host_debt_paid degreeCap Cap caps.1 caps.2 wh
  have feeRoom := path_pressure_tick_budget α1 G.joint_floor.1 G.κ0 (prices.slack.symm ▸ a0)
    (q:=Π) (h:=Π) Rat.le_refl Rat.le_refl role
  have ledger := MasterSettlement.signed_arrivals A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0 moreOld moreFresh W δτ πτ room pair0 b0 u0 arrival
  have ready := MasterSettlement.registered A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0 moreOld moreFresh W
  have interiorRead := A.prior_interior_reads_actual s c0 stock cut fine B T prices l0 lv J Chg
    rfl rfl rfl rfl rfl readSeat.symm marks (M).d (M).k (M).ω δ A.Z.loss
    (fun z h=>Q.columns z ((A.prior_pair_portfolio_members s c0 stock cut fine B T prices l0 lv).1 h)) supply
  have interiorCap := A.prior_interior_cap_actual s c0 stock cut fine J Chg readSeat.symm marks
  have posCap : 0≤iCap := Rat.add_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) (Rat.pow_nonneg α0)) (by decide : (0:Rat)≤4)
  have mean : ∀ f : Edge N,f.low∉J.ground.banned (.inl f.high)→
     (N:Rat)*J.pathArrivalMean E f W.run.tr-J.before.pairTarget f≤(N:Rat)^2*(a*a/8)-(N:Rat)*((N:Rat)*τ) := by
    intro f on
    have h := ledger.1 f on
    rw [show (N:Rat)*((N:Rat)*τ)=(N:Rat)^2*τ by grind only]
    exact h
  have actualIdeal := A.leading c0 a0 prices cut s stock fine Inst ((Bank).allocation Q0) J B T sameTarget law l0 clipCut
  have comp (f : Edge N) :
     (N:Rat)^2*(3*δ+(g:Rat)*(2*PathInteriorProbe.amplitude N iCap ρ)*A.Z.loss)+(N:Rat)^2*(a*a/8)+clip≤
       (N:Rat)^2*((G.slack/2)*(T.remainder f.low f.high-G.path+G.slack)) := by
    rw [prices.slack]
    have q := (T.remainderRoom f.low f.high).1
    have p := G.margin
    have h : 0≤T.remainder f.low f.high-G.path := by have := G.δ0;grind only
    exact path_clip_budget v0 s.upper a0 posCap G.joint_floor.1 A.Z.loss_pos Rat.le_refl interior h
  have stEq : J.status=BulkGauge.state J.paint (M).d (M).k (M).ω := ids.1
  exact BulkBoard.path_pair_slot_pressure T A.Z.steps B.scale J Chg rfl rfl v0 PaidError cash ready.2.1 ready.2.2.1 ready.1
    Cut (A.deck.batch.orders s) tgt bkd (Rat.le_of_lt t0) fin feeRoom.1 s.upper debt feeRoom.2
    (Crop).recrop E W.run.hit ids.2.2 supply G.joint_floor.1 posCap interiorCap (M).d (M).k (M).ω stEq
    δ A.Z.loss A.Z.loss_pos interiorRead (a*a/8) ((N:Rat)*τ) clip η0 mean ledger.2 actualIdeal comp

end BHPT.AtomPrep.Parity.PathOpening
