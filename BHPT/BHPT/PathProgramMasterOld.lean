module
public import BHPT.PathProgramMaster
public import BHPT.PathProgramOldSelect
public import BHPT.PathProgramNativeObservers
public import BHPT.PathProgramHostFees

@[expose] public section

/-! Once the common color selection has been fixed, take the old pin
word once. Keep its actual weighted and unweighted debits and every
measured family consumed by the upcoming rooted walk. -/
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
local notation "Cal" => (A.calibrate_prior c0 prices P₀ R.prior B T M Q.margin s)
local notation "Variance" => (A.prior_variance_basis s l0 c0 B T prices M A.Z.loss_pos e1 d1 Q.variance)

include Q in
theorem master_host_degree_reads :
    ∀ y∈A.priorHostDegreeColumns s c0 B T,y.Read Paint (M).d (M).k (M).ω (M).σ δ A.Z.loss :=
  fun y m=>Q.columns y ((A.prior_pair_portfolio_members s c0 stock cut fine B T prices l0 lv).2.2 m)

local notation "DegreeRead" => (A.master_host_degree_reads s c0 stock cut fine B T prices l0 lv allow excluded rates Q)
local notation "Degree" => (A.priorHostDegreeAlarms s c0 B T prices M d1 e1 DegreeRead lv)

variable (more : List (PinSample.Alarm (Q.m.namedStock (show (A.offer c0 B T).mask=
    A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl)).stock))

set_option maxHeartbeats 3200000 in
structure MasterOld where
  q : List (List (Bank).Copy)
  paid : PinSample.Joint (Bank).stock q
  slot : (Seed).Passed A.X Bank V N ε (pathScoreChart c a) paid
  pin : ∀ x∈A.X.originalPrimaryPinAlarms A.R Cut (Crop).recrop (Geom).2.2.2.1 lv Bank (Cal).width_pos,
    x.signal q=false
  gate : ∀ x∈A.X.plainGateAlarms Uncut (Crop).recrop Dep A.R Cut Bank (Geom).2.2.2.2 P₀.step
      (prior_cuts prices R.prior).2.2.2.2,x.signal q=false
  incoming : ∀ y,(Offer).incomingTarget ε y≤((Bank).allocation paid).incomingDegree y
  masked : ∀ i y z,A.X.Reviewed Bank paid N ε (pathScoreChart c a) ⟨i,((Seed).pathOrdinaryPair Mark i y z).raw⟩
  pairPin : ∀ x∈(Seat).pairPinMenu ground Paint Ink st (M).σ Cut (Crop).recrop supply G.joint_floor.1
    α0 rate A.X Bank Variance (Geom).2.2.2.1 P₀.step R.oldPair,x.signal q=false
  gatePin : ∀ x∈(Seat).oldGateMenu ground Paint Ink st (M).σ Cut Uncut (Crop).recrop supply G.joint_floor.1
    α0 rate tags Dep A.X Bank (Geom).2.2.2.2 P₀.step R.oldGate,x.signal q=false
  weighted : ∀ y,w*labelMultiplicity (A.X.initialCharges ((Bank).allocation paid)) y
    ≤(8+loadMultiple (pathSamplerCost c))*N
  degree : ∀ x∈Degree,x.signal q=false
  passed : ∀ x∈more,x.signal q=false

include Q R P₀ d1 e1 in
set_option maxHeartbeats 4600000 in
theorem master_old (ζ0 : 0<ζ) (ε0 : 0<ε) (ps : π≤ζ) (d0 : 0≤δ) (k2 : 2≤k)
    (inc : 3*δ+B.bank.scale*primaryMax c*A.Z.loss+ζ*(primaryMax c+1/2)≤ε)
    (cost : (more.map PinSample.Alarm.cost).sum≤1/32) :
    Nonempty (A.MasterOld s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 more) := by
  have v6 : 6≤N := Nat.le_trans (by decide) R.hosts
  have ww := (BulkSeed.empty_path_observer_width (R:=A.R) (k:=k) Mark (Nat.le_trans (by decide) v6) k2).1
  have room := A.prior_host_degree_alarms_room s c0 B T prices M d1 e1 DegreeRead lv
  have both : (((Degree)++more).map PinSample.Alarm.cost).sum≤10/64 := by
    rw [List.map_append,List.sum_append]
    exact Rat.le_trans (rat_add_le room cost) (by decide +kernel)
  obtain ⟨q,paid,slots,pin,gate,incoming,masked,pairs,turns,weighted,pass⟩ := A.select_old s l0 c0 B T prices M
    Seat Tests Mark Q.margin Q.old Q.occupied Q.exceptional Q.radius ζ0 ε0 ps d0 d1 e1 v6 R.wbound R.lcheap P₀
    R.prior inc R.priced ww rate R.oldPair R.oldGate Q.source Q.links Q.variance (Degree++more) both
  exact ⟨⟨q,paid,slots,pin,gate,incoming,masked,pairs,turns,weighted,
    fun x h=>pass x (List.mem_append_left _ h),fun x h=>pass x (List.mem_append_right _ h)⟩⟩
end BHPT.AtomPrep.Parity.PathOpening
