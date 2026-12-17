module
public import BHPT.PathProgramActualArrival
public import BHPT.PathProgramNativeReportDrift
public import BHPT.PathProgramFreshInputs

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage Coins Nibble PathCase StageG PinMerge PinColor TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot FamilyAnchorState NativeAnchorRun PinSample
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G) (l0 : 1≤l)
local notation "N" => (hostOrder n)
local notation "r" => A.X.bound.radius
local notation "Seat" => (A.working c0 cut s stock fine)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "Cat" => (A.priorCatalogue s c0 stock cut fine B T prices)
local notation "C₀" => (2+(PColorTargets.anchorFloor G)⁻¹)
local notation "crop" => (A.S.trim A.C A.high A.ok)
variable (M : BulkSelection (A.offer c0 B T))
set_option quotPrecheck false
local notation "Bank" => (M.namedStock (show (A.offer c0 B T).mask=
  A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl))
variable {q : List (List (M.namedStock rfl).Copy)} (paid : Joint (M.namedStock rfl).stock q)
    (pair cap bonus : Nat)
local notation "alloc" => (FrozenHubCopies.allocation (M.namedStock rfl) paid)
local notation "start" => (A.X.chargedAnchors alloc r pair cap)
local notation "pRun" => (2*C₀^4/(N:Rat))
variable (run : NativeAnchorRun A.S.sound (2*(2+(PColorTargets.anchorFloor G)⁻¹)^4/(hostOrder n:Rat))
      (A.X.chargedAnchors ((M.namedStock rfl).allocation paid) A.X.bound.radius pair cap)
      (A.X.chargedAnchors ((M.namedStock rfl).allocation paid) A.X.bound.radius pair cap).cur.todo)
    {Y : NativeAnchorState A.S.D (hostOrder n)
      (A.X.oldSlots ((M.namedStock rfl).allocation paid))
      (A.X.oldEdges ((M.namedStock rfl).allocation paid))}
    {tr : Trace (hostOrder n)} (hit : run.Reaches Y tr)
    (live : Y.ShortReady A.X.hub A.X.bound.radius pair cap bonus)
    {δ e εb μ : Rat}
local notation "st" => (BulkGauge.state Paint M.d M.k M.ω)
variable (win : BulkWindow (A.priorCatalogue s c0 stock cut fine B T prices)
  (M.namedStock rfl).actualState M.σ δ e εb μ)
local notation "H" => (A.priorBoard s c0 stock cut fine B T prices l0 M paid pair cap bonus run hit live win)

local notation "preGround" => (A.X.scaffoldPalette.ground A.X.hub A.X.bound.radius)
local notation "AP" => (A.priorPaint B T)
local notation "ink" => SColorScale.ink



local notation "k₁" => (prepRadius A.Z)
local notation "α" => (pathAmp c)
local notation "ρ" => G.jointFloor
local notation "ρ0" => G.joint_floor.1
local notation "amp0" => (Rat.le_trans (by decide : (0:Rat)≤1) (amp c).1)
local notation "rate" => (A.rate c0 cut s stock fine)
local notation "cutCost" => (A.S.costed A.C A.high A.ok l0)
local notation "baseCost" => (A.S.uncut_costed l0)
local notation "sup" => (T.ink_supply A.Z.steps B.scale preGround)
local notation "dom" => (crop).recrop
local notation "tags" => ((aux AP).tags st M.σ)
local notation "bound" => ((A.priorSnapshot B T c0).bounded st M.σ)
local notation "D₀" => (2*hubQuota w K N)
local notation "width" => (Program.pathRailWidth N w K l r D₀ pair cap bonus)
local notation "bal" => (start).cur.todo_balanced
local notation "charge" => (pathFreshScale c a)

variable (logMin : 16≤(hostOrder n).log2)
local notation "pr" => (A.prior_geometry s l0 logMin).2.2.2.1
local notation "di" => (A.prior_geometry s l0 logMin).2.2.2.2

set_option maxHeartbeats 4000000 in
theorem prior_board_old_arrival_card
    (δ1 : δ≤1) (loss1 : A.Z.loss≤1)
    (readVar : ∀ y∈A.priorVarianceColumns s l0 c0 B T,y.Read Paint M.d M.k M.ω M.σ δ A.Z.loss)
    {τ : Rat} (τ0 : 0<τ)
    (qp : FrozenHubCopies.sparseCut 4 (5*K) (priorVarianceCap c) τ (ρ⁻¹*α)≤N)
    (gd : priceLimit 4 24 48 τ (2*(ρ⁻¹*α*C₀^3))≤N)
    (pins : ∀ alarm∈(Seat).pairPinMenu preGround Paint ink st M.σ cutCost dom sup ρ0 amp0 rate A.X Bank
      (A.prior_variance_basis s l0 c0 B T prices M A.Z.loss_pos loss1 δ1 readVar) pr τ0 qp,
      alarm.signal q=false)
    (gates : ∀ alarm∈(Seat).oldGateMenu preGround Paint ink st M.σ cutCost baseCost dom sup ρ0 amp0 rate
      tags bound A.X Bank di τ0 gd,alarm.signal q=false) :
    ∀ f,(H).pathPaidArrivalBank AP start f≤(H).pathPaidProjection AP A.X Bank f+
      (N:Rat)^2*(skeletonFee N w (ρ⁻¹*α)+τ+τ) := by
  let J := H
  have ids := A.prior_board_ids s c0 stock cut fine B T prices l0 M paid pair cap bonus run hit live win
  have before := A.prior_board_before_eq s c0 stock cut fine B T prices l0 M paid pair cap bonus run hit live win
  have move (s' : SeatPlan A.R N) (st' : BulkStatus N g) (σ' : BulkTape N g 5)
      (hs : s'=Seat) (ht : st'=st) (hw : σ'=M.σ)
      (bd : ((aux AP).tags st' σ').Bounded C₀)
      (rr : (N:Rat)*s'.p≤α) :
      (∀ alarm∈s'.pairPinMenu preGround Paint ink st' σ' cutCost dom sup ρ0 amp0 rr A.X Bank
        (A.prior_variance_basis s l0 c0 B T prices M A.Z.loss_pos loss1 δ1 readVar) pr τ0 qp,
        alarm.signal q=false) ∧
      ∀ alarm∈s'.oldGateMenu preGround Paint ink st' σ' cutCost baseCost dom sup ρ0 amp0 rr
        ((aux AP).tags st' σ') bd A.X Bank di τ0 gd,alarm.signal q=false := by
    subst s' st' σ'
    exact ⟨pins,gates⟩
  have tags' : ((aux AP).tags J.status J.tape).Bounded C₀ := by rw [ids.1,ids.2.1];exact bound
  have rr : (N:Rat)*J.before.p≤α := by rw [before];exact rate
  have p := move J.before J.status J.tape before ids.1 ids.2.1 tags' rr
  exact A.S.path_old_arrival_payment crop J AP baseCost dom cutCost sup ρ0 amp0 rr A.X Bank
    (A.prior_variance_basis s l0 c0 B T prices M A.Z.loss_pos loss1 δ1 readVar) pr τ0 qp
    tags' di τ0 gd start (fun _=>rfl) paid (fun _ _ _=>rfl) l0 (Nat.succ_pos _) A.frame.weights p.1 p.2

set_option maxHeartbeats 4000000 in
theorem prior_board_fresh_arrival_cards
    (w0 : 0<w) (pair0 : 0<pair) (cap0 : 0<cap)
    (rule : run.Consistent (fun Q=>Q.ShortReady A.X.hub r pair cap bonus)
      (fun Q i h row=>row.tags=tags ∧ row.charge=anchorCharge A.S.D i ((A.S.D i).current (Q.cur.A i).1 h)))
    {τ β : Rat} (τ0 : 0<τ) (β0 : 0≤β)
    (full : ThreeRows (H) AP k₁ β) (room : rowLoss N width C₀ β≤(N:Rat)/2)
    (terms : DegreeTerms A.S.D N charge pRun)
    (lp : nativeSignedCutoff 4 τ (pairCharge (5*K) charge (ρ⁻¹*α))≤N)
    (ld : nativeSignedCutoff 4 τ (BulkPulse.levy 24 48 (2*(ρ⁻¹*α*C₀^3)))≤N)
    (edge : ∀ alarm∈(Seat).pathEdgeMenu preGround Paint ink st M.σ run bal cutCost dom sup ρ0 amp0
      rate pr τ0 terms.lawful terms.rate lp,alarm.fail Y tr=false)
    (pred : ∀ alarm∈(Seat).pathPredMenu preGround Paint ink st M.σ run bal cutCost baseCost dom sup ρ0 amp0
      rate tags bound k₁ di τ0 ld,alarm.fail Y tr=false) :
    (∀ f,(N:Rat)*(H).pathArrivalMean run f tr≤(H).pathPaidArrivalBank AP start f+
      ((N:Rat)^2*τ+2*driftBill N width w charge (ρ⁻¹*α) C₀ β)) ∧
    ∀ f,(H).pathArrivalNoise run f tr≤(N:Rat)*τ := by
  let J := H
  have ids := A.prior_board_ids s c0 stock cut fine B T prices l0 M paid pair cap bonus run hit live win
  have before := A.prior_board_before_eq s c0 stock cut fine B T prices l0 M paid pair cap bonus run hit live win
  have radius : 2*k₁≤J.reach := by change _≤r;rw [A.frame.radius];omega
  have rails := A.S.path_native_report_rails J A.X w0 l0 s.upper rfl k₁
    pair cap bonus D₀ radius pair0 cap0 A.incidence
  have tags' : ((aux AP).tags J.status J.tape).Bounded C₀ := by rw [ids.1,ids.2.1];exact bound
  have rr : (N:Rat)*J.before.p≤α := by rw [before];exact rate
  have post : J.OriginalPosted AP pair cap bonus run := by
    unfold BulkBoard.OriginalPosted
    rw [ids.1,ids.2.1]
    exact rule
  have transport (s' : SeatPlan A.R N) (st' : BulkStatus N g) (σ' : BulkTape N g 5)
      (hs : s'=Seat) (ht : st'=st) (hw : σ'=M.σ)
      (bd : ((aux AP).tags st' σ').Bounded C₀) (rr' : (N:Rat)*s'.p≤α) :
      ∀ alarm∈s'.pathPredMenu preGround Paint ink st' σ' run bal cutCost baseCost dom sup ρ0 amp0
        rr' ((aux AP).tags st' σ') bd k₁ di τ0 ld,alarm.fail Y tr=false := by
    subst s' st' σ'
    exact pred
  have passed := transport J.before J.status J.tape before ids.1 ids.2.1 tags' rr
  refine ⟨fun f=>?_,fun f=>?_⟩
  · have gain := J.path_pair_compensator_banked (U:=A.S.D) (D:=(crop).body) AP (fun _=>rfl) run hit baseCost dom cutCost
      w0 s.upper sup ρ0 amp0 rr tags' rails full room β0 bal post (fun _=>rfl) pr di
      terms.lawful terms.rate τ0 ld passed f
    have sameReach : J.reach=r := rfl
    rw [Rat.add_assoc,sameReach] at gain
    exact gain
  · rw [SeatPlan.path_anchor_noise_matches Seat Paint ink st M.σ run J before
        rfl rfl ids.1 ids.2.1]
    exact (Seat).path_edge_menu_pass preGround Paint ink st M.σ run bal cutCost dom sup ρ0 amp0
      rate pr τ0 terms.lawful terms.rate lp edge f

end BHPT.AtomPrep.Parity.PathOpening
