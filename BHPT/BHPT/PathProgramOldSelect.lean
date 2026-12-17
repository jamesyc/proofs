module
public import BHPT.PathProgramPriorIncoming
public import BHPT.PathProgramPriorVariance
public import BHPT.PathCaseABoundedOldJoin
public import BHPT.PathCaseASlotEnrollment

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments FrozenHubCopies
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot FamilyAnchorState NativeAnchorRun
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π δ u τ : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (l0 : 1≤l) (c0 : 0<c)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G)
local notation "N" => (hostOrder n)
local notation "D₀" => (2*hubQuota w K N)
local notation "Crop" => (A.S.trim A.C A.high A.ok)
local notation "f" => (PColorTargets.anchorFloor G)
local notation "chart" => (2+f⁻¹)
local notation "Ord" => SColorScale.ink.ordinaryEdge
local notation "Offer" => (A.offer c0 B T)
local notation "Cut" => (A.S.costed A.C A.high A.ok l0)
local notation "Uncut" => (A.S.uncut_costed l0)
local notation "Snapshot" => (A.priorSnapshot B T c0)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "r" => A.X.bound.radius
local notation "ink" => SColorScale.ink
local notation "H" => (primaryMax c)
local notation "rho" => G.jointFloor
local notation "ampC" => (pathAmp c)

variable (M : BulkSelection (A.offer c0 B T))
    (seat : SeatPlan A.R (hostOrder n))
    (tests : BulkSeed.Tests A.R (hostOrder n))
    (mark : Fin (A.S.trim A.C A.high A.ok).body.jobs.length→Nat→Bool)

set_option quotPrecheck false
local notation "st" => (BulkGauge.state Paint M.d M.k M.ω)
local notation "tags" => ((aux (A.priorPaint B T)).tags st M.σ)
local notation "Bank" => (M.namedStock (show (Offer).mask=A.X.actualPinPool A.J.pin.exceptional r from rfl))
local notation "Seed" => (A.X.pathPriorSeed A.R Offer M ink r (seat).p (seat).law (seat).trials)
local notation "V" => (BulkSeed.withPathDegree (BulkSeed.withSpurParents (BulkSeed.withPathSlots tests mark) mark) mark)

set_option maxHeartbeats 1900000 in
theorem select_old
    (mζ : M.ζ=G.ζ) (old : M.old=A.X.skeletonEdges) (occupied : M.sk=A.X.occupied)
    (rare : M.Z=A.J.pin.exceptional) (radius : M.radius=A.X.bound.radius)
    (ζ0 : 0<ζ) (ε0 : 0<ε) (πζ : π≤ζ) (δ0 : 0≤δ) (δ1 : δ≤1) (loss1 : A.Z.loss≤1)
    (v6 : 6≤N) (vp : w≤N) (lcheap : w≤(max 2 (Nat.log2 (hostOrder n)))^2)
    (ticks : PriorTicks c a u δ ζ π τ)
    (priorCut : pathPriorCutoff w K c a u τ≤N)
    (incomingFee : 3*δ+(T.bulkPaint A.Z.steps B.scale).bank.scale*(primaryMax c)*A.Z.loss+
      ζ*(primaryMax c+1/2)≤ε)
    {Γ : Rat} (R : A.S.D.Ready (fun i=>(A.S.plans i).lowCut) w N (k+5) ε Γ)
    (vw : ∀ y,(V y).length≤N^k)
    (seatRate : (N:Rat)*(seat).p≤ampC)
    (qp : FrozenHubCopies.sparseCut 4 (5*K) (priorVarianceCap c) τ (rho⁻¹*ampC)≤N)
    (gd : priceLimit 4 24 48 τ (2*(rho⁻¹*ampC*(chart)^3))≤N)
    (readPrior : ∀ y∈A.priorColumns s l0 R.log_min c0 B T prices,
      y.Read Paint M.d M.k M.ω M.σ δ A.Z.loss)
    (readLinks : ∀ y∈A.priorLinks c0 B T,y.Read Paint M.d M.k M.ω M.σ δ A.Z.loss)
    (readVar : ∀ y∈A.priorVarianceColumns s l0 c0 B T,
      y.Read Paint M.d M.k M.ω M.σ δ A.Z.loss)
    (also : List (PinSample.Alarm (Bank).stock))
    (alsoRoom : (also.map PinSample.Alarm.cost).sum≤10/64) :
    let q₀ := priorChordWidth u (8*H)
    let prices₀ := A.prior_geometry s l0 R.log_min
    let cost := prices₀.2.2.2.1
    let drv := prices₀.2.2.2.2
    let depart := (Snapshot).bounded st M.σ
    let gateTime := (prior_cuts prices priorCut).2.2.2.2
    let room := T.ink_supply A.Z.steps B.scale (A.X.scaffoldPalette.ground A.X.hub r)
    let variance := A.prior_variance_basis s l0 c0 B T prices M A.Z.loss_pos loss1 δ1 readVar
    let amp0 := Rat.le_trans (by decide : (0:Rat)≤1) (amp c).1
    let pairAlarms := (seat).pairPinMenu (A.X.scaffoldPalette.ground A.X.hub r) Paint ink st M.σ Cut
      (Crop).recrop room G.joint_floor.1 amp0 seatRate A.X Bank variance cost ticks.step qp
    let turnAlarms := (seat).oldGateMenu (A.X.scaffoldPalette.ground A.X.hub r) Paint ink st M.σ Cut Uncut
      (Crop).recrop room G.joint_floor.1 amp0 seatRate tags depart A.X Bank drv ticks.step gd
    ∃ q,∃ paid : PinSample.Joint (Bank).stock q,
      (Seed).Passed A.X Bank V N ε Γ paid ∧
      (∀ alarm∈A.X.originalPrimaryPinAlarms A.R Cut (Crop).recrop cost R.log_min (Bank)
        (show 0<q₀ from (A.calibrate_prior c0 prices ticks priorCut B T M mζ s).width_pos),alarm.signal q=false) ∧
      (∀ alarm∈A.X.plainGateAlarms Uncut (Crop).recrop depart A.R Cut Bank drv ticks.step gateTime,
        alarm.signal q=false) ∧
      (∀ y,(Offer).incomingTarget ε y≤((Bank).allocation paid).incomingDegree y) ∧
      (∀ i y z,A.X.Reviewed Bank paid N ε Γ ⟨i,((Seed).pathOrdinaryPair mark i y z).raw⟩) ∧
      (∀ alarm∈pairAlarms,alarm.signal q=false) ∧ (∀ alarm∈turnAlarms,alarm.signal q=false) ∧
      (∀ y,w*labelMultiplicity (A.X.initialCharges ((Bank).allocation paid)) y
        ≤(8+loadMultiple (pathSamplerCost c))*N) ∧ (∀ x∈also,x.signal q=false) := by
  intro width geom primary direct dep gateTime room varPrice ampPrice pairAlarms turnAlarms
  have zl := mζ.trans prices.zeta
  have e0 := A.Z.loss_pos
  have z0 : 0≤M.ζ := Rat.le_of_lt (zl.symm ▸ ζ0)
  have cal := A.calibrate_prior c0 prices ticks priorCut B T M mζ s
  obtain ⟨incoming,_,_,_,_⟩ := A.prior_read s l0 R.log_min c0 B T prices M δ readPrior
  have few := s.upper
  have variance := A.prior_variance_basis s l0 c0 B T prices M e0 loss1 δ1 readVar
  have ph := (primary_floor_ranges c0).2.2.2.2.2.2
  have amp0 : 0≤ampC := Rat.le_trans (by decide) (amp c).1
  have stock : (Paint).bank.scale*(Offer).upper≤8*H := by
    change B.bank.scale*H≤_
    rw [B.scale]
    exact Rat.mul_le_mul_of_nonneg_right (prices.inflate c0) (by grind only)
  have lc := (natCeil_between (3+2*(8*H)) (by grind only : 0≤3+2*(8*H))).1
  have b0 : 0<pathSamplerCost c := by
    apply Rat.natCast_pos.mp
    have low : (0:Rat)<3+2*(8*H) := by grind only
    exact Rat.not_le.mp (fun h=>Rat.not_le.mpr low (Rat.le_trans lc h))
  have bfund : 3+2*((Paint).bank.scale*(Offer).upper)≤(pathSamplerCost c:Rat) :=
    Rat.le_trans (by grind only) lc
  let sup := T.ink_supply A.Z.steps B.scale (A.X.scaffoldPalette.ground A.X.hub r)
  let other := A.S.pathOldObservedBounded A.X Offer D₀ D₀ A.frame.low A.incidence Ord M rfl few R.log_min
    A.frame.sc lcheap b0 e0 loss1 δ1 bfund readLinks seat ink sup G.joint_floor.1 amp0
    seatRate tags dep Cut Uncut (Crop).recrop (priorVarianceCap c) variance primary direct ticks.step qp gd ε0 R mark
  have pay := A.S.path_old_bounded_room A.X Offer D₀ D₀ A.frame.low A.incidence Ord M rfl few R.log_min
    A.frame.sc lcheap b0 e0 loss1 δ1 bfund readLinks seat ink sup G.joint_floor.1 amp0
    seatRate tags dep Cut Uncut (Crop).recrop (priorVarianceCap c) variance primary direct ticks.step qp gd ε0 R mark
      (Nat.le_trans (by decide) v6) (by omega)
  have q (y : Fin N) := A.prior_incoming_bound c0 B T prices M old occupied rare radius mζ ζ0 ε0 πζ δ δ0 incomingFee y
  have ideal y := (Offer).incoming_ideal_from_mass H (by grind only)
    (fun h _ y=>(A.J.pin.absolute h.site y).2) A.frame.hosts y
  have retention := A.frame.tape.incoming.retention
  have allRoom : (((other++also).map PinSample.Alarm.cost).sum)≤2/3 := by
    rw [List.map_append,List.sum_append]
    exact Rat.le_trans (rat_add_le pay alsoRoom) (by decide +kernel)
  obtain ⟨q,paid,slot,pin,gate,inc,rest,_⟩ := A.X.select_original_prior_pins_with_room A.R Cut Uncut (Crop).recrop
    Offer M rfl dep primary direct v6 R.log_min cal.width_pos ticks.step gateTime D₀ A.incidence Ord
    (fun _=>δ) (fun _=>A.Z.loss) (fun y=>3*δ+((Offer).incomingColumn D₀ A.incidence Ord y).cost Paint*A.Z.loss)
    (fun _=>H*(N:Rat)) H ε (by grind only) ε0 z0 (fun x z=>A.J.pin.absolute x z) A.prior_pin_cap
    incoming (fun _=>Rat.le_refl) ideal (fun y=>(q y).1) ((Offer).incomingTarget ε)
    (fun y=>(q y).2) ink r (seat).p (seat).law (seat).trials V k ε Γ R vw ε0 retention (other++also) allRoom
  have core : ∀ a∈other,a.signal q=false := fun a m=>rest a (List.mem_append_left _ m)
  have parts := A.S.path_old_bounded_main_paid A.X Offer D₀ D₀ A.frame.low A.incidence Ord M rfl few R.log_min
    A.frame.sc lcheap b0 e0 loss1 δ1 bfund readLinks seat ink sup G.joint_floor.1 amp0
    seatRate tags dep Cut Uncut (Crop).recrop (priorVarianceCap c) variance primary direct ticks.step qp gd ε0 R mark core
  have masked := A.S.path_old_bounded_masked_paid A.X Offer D₀ D₀ A.frame.low A.incidence Ord M rfl few R.log_min
    A.frame.sc lcheap b0 e0 loss1 δ1 bfund readLinks seat ink sup G.joint_floor.1 amp0
    seatRate tags dep Cut Uncut (Crop).recrop (priorVarianceCap c) variance primary direct ticks.step qp gd ε0 R mark paid core
  have charges := A.S.path_old_charge_paid A.X Offer D₀ A.frame.low D₀ A.incidence Ord M rfl few R.log_min
    A.frame.sc lcheap b0 e0 loss1 δ1 bfund readLinks parts.2.2
  refine ⟨q,paid,slot,pin,gate,inc,masked,parts.1,parts.2.1,?_,fun x m=>rest x (List.mem_append_right _ m)⟩
  exact A.S.path_initial_budget_from_paid A.X Bank paid
    (by have q := R.positive; exact q) vp A.frame.charges (pathSamplerCost c) charges

end BHPT.AtomPrep.Parity.PathOpening
