module
public import BHPT.PathProgramSettlementPressure
public import BHPT.PathProgramSettlementQuoteBudget
public import BHPT.PathProgramPressurePostMesh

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


local notation "rho" => (pathFloor c a)
local notation "Factor" => (windowFactor α rho μ)
local notation "Wmark" => ((H).withDegrees (A.rows.markWatches (RawThin.raw Q.outer.tape) ((H).tagged Ch)))
local notation "Wp" => (((K+1:Nat):Rat))
open CPanel

set_option maxHeartbeats 12000000 in
theorem MasterSettlement.pressure_with_mesh {σ : Rat}
    (pre : PathPressureMesh c a σ u τ) (post : PathPostTicks c K a μ τ ζ δ π εb)
    (eps : ε=u) (k0 : 0<K) (pair0 : 0<pair) (μ0 : 0<μ)
    (thin : thinFactor (τ/4) Factor τ≤L) (thinFit : L≤N)
    (width : pathPressureCut c a μ≤w)
    (bad : pathBadCutoff w K σ≤N)
    (pinCut : pathPinTollCutoff w K c a u≤N)
    (clipCut : pathClipCutoff w K c a≤N)
    (target : T.remainder=A.J.residual) (markTarget : T.ordinary=(Seat).pathIdealDensity Mark) :
    (∀ i y,(H).occupation Ch i y≤1) ∧ ∀ f,(H).wholeAt Ch f≤1 := by
  let J := H
  have e := A.frame.tape.loss
  have ds : δ≤τ := Rat.le_trans post.few (Rat.le_trans (by
    have p := post.run
    simp only [Rat.div_def]
    have u := Rat.mul_le_mul_of_nonneg_left (by decide +kernel : (8:Rat)⁻¹≤1) (Rat.le_of_lt p)
    simpa only [Rat.mul_one] using u) post.zodiac)
  have ps : π≤τ := Rat.le_trans post.finesse (Rat.le_trans (by
    have p := post.run
    simp only [Rat.div_def]
    have u := Rat.mul_le_mul_of_nonneg_left (by decide +kernel : (8:Rat)⁻¹≤1) (Rat.le_of_lt p)
    simpa only [Rat.mul_one] using u) post.zodiac)
  have d0 := Rat.le_of_lt post.paint
  have e0 := A.Z.loss_pos
  have h0 := Rat.le_trans (by decide : (0:Rat)≤1) (primary_floor_ranges c0).2.2.2.2.2.2
  have C0 : 0≤Chart := Rat.add_nonneg (by decide : (0:Rat)≤2)
    (Rat.le_of_lt (Rat.inv_pos.mpr PColorTargets.anchor_floor_pos))
  have b0 : 0≤Beta := Rat.mul_nonneg (Rat.le_of_lt τ0) (Rat.le_of_lt (Price.row_pos C0).1)
  have u0 := (prior_precision_pos u Chart (PColorTargets.anchorFloor G) (primaryMax c) (8*primaryMax c)
    pre.pin C0 PColorTargets.anchor_floor_pos h0 (Rat.mul_nonneg (by decide) h0)).1
  have chart : Chart=pathChart c a := by rw [prices.anchor];rfl
  have slope : pathArrivalSlope (primaryMax c) α Chart ρ (primaryMax c+primaryMin c/2)
        (pathFreshScale c a)*σ≤a*a/8 := by rw [chart,prices.floor];exact pre.total
  have lW : L≤w := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) R.taxRich
  have fac0 : 0≤Factor := by
    unfold windowFactor
    apply Rat.mul_nonneg _ (Rat.le_of_lt (Rat.inv_pos.mpr μ0))
    have r0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n:=36) (path_floor_pos c0 a0)))
    exact Rat.add_nonneg (Rat.mul_nonneg (Rat.pow_nonneg (n:=3) α0) r0) (by decide)
  have posζ : 0≤(M).ζ := by rw [Q.margin];exact G.ζ0
  have smζ : (M).ζ≤σ := by rw [Q.margin,prices.zeta];exact Rat.le_trans post.zodiac pre.tau
  have arr := A.prior_actual_arrival_budget (β:=Beta) (u:=u) s c0 stock cut fine B T prices l0 M posζ τ0 R.body fac0 thin lW bad
    pre.one pre.tau (by rw [chart];exact pre.beta) (Rat.le_trans ds pre.tau) (Rat.le_trans ps pre.tau)
    smζ (by rw [chart];exact pre.link) slope
  have paid := post.epsilon A.Z.loss e e0
  have tickEq : (Π)=pathPressureTick α rho (pathKappa c) a := by rw [prices.floor,prices.kappa,prices.slack]
  have t0 := path_pressure_tick_pos (amp c).1 G.joint_floor.1 G.κ0 (prices.slack.symm ▸ a0)
  have tick0 : 0<pathPressureTick α rho (pathKappa c) a := tickEq ▸ t0
  have hst := path_pressure_role_paid (c:=c) (a:=a) (μ:=μ) (d:=J.pathRoleError)
    (p:=BulkDemand.publicCap K J.amp J.floor J.δ J.error J.μ)
    tick0 τ0 fac0 thin thinFit pre.host
    (by change roleError K α ρ δ A.Z.loss εb μ≤_;rw [prices.floor];exact paid.2.2.1)
    (by change BulkDemand.publicCap K α ρ δ A.Z.loss μ≤_;rw [prices.floor];exact paid.2.2.2)
  have room : ε+6*u+(ε+6*(τ*quoteFactor Chart α))≤slotBankCap (20*Π) ρ := by
    rw [eps,chart,tickEq,prices.floor]
    exact pre.report
  have f := MasterSettlement.report_fee_budget A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀
    d1 e1 a0 τ0 ε0 moreOld moreFresh W ds ps room
  have int : 3*δ+4*(iCap*(ρ⁻¹*ρ⁻¹))*A.Z.loss≤a*a/8 := by
    have p0 := Rat.le_of_lt (Rat.inv_pos.mpr G.joint_floor.1)
    have Acoef : 0≤iCap := Rat.add_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) (Rat.pow_nonneg α0)) (by decide)
    have qe := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans e ps)
      (Rat.mul_nonneg (by decide : (0:Rat)≤4) (Rat.mul_nonneg Acoef (Rat.mul_nonneg p0 p0)))
    have qd := Rat.mul_le_mul_of_nonneg_left ds (by decide : (0:Rat)≤3)
    have qi := pre.interior
    rw [←prices.floor] at qi
    exact Rat.le_trans (rat_add_le qd qe) (Rat.le_trans (by grind only) qi)
  have mesh := path_mesh_spec c0 a0 pre.pin (Rat.le_trans pre.largest pre.one) ε0
  have fit : τ≤pathMesh c a u ε := by rw [eps];exact pre.pinMesh
  have phys := mesh.pins _ (Rat.le_trans ds fit) _ (Rat.le_trans post.zodiac fit) _ (Rat.le_trans ps fit)
  exact MasterSettlement.signed_pressure A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀
    d1 e1 a0 τ0 ε0 moreOld moreFresh W k0 pair0 d0 ds ps pre.rowRoom pinCut phys clipCut
    target markTarget b0 (Rat.le_of_lt u0) arr int
    (by rw [tickEq];exact hst.1) (by rw [tickEq];exact hst.2)
    (by change slotStructuralTariff α ρ μ ((20*Π)/2)≤w;rw [tickEq,prices.floor];exact width)
    (by change δ≤slotTolerance K α ρ μ ((20*Π)/2);rw [tickEq,prices.floor];exact post.toll)
    (by change A.Z.loss≤slotTolerance K α ρ μ ((20*Π)/2);rw [tickEq,prices.floor];exact paid.1)
    (by change εb≤slotTolerance K α ρ μ ((20*Π)/2);rw [tickEq,prices.floor];exact post.reserve) f

end BHPT.AtomPrep.Parity.PathOpening
