module
public import BHPT.PathProgramSourceLower
public import BHPT.PathProgramDegreeColor
public import BHPT.PathProgramDegreeSettlement
public import BHPT.PathProgramDegreeTicks
public import BHPT.PathProgramDegreeResources
public import BHPT.PathProgramScreenApplied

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


local notation "E₀" => (pathDegreeAmp c)
local notation "W₀" => (pathDegreeWeight a)
local notation "Φ" => (pathChart c a)
local notation "ρs" => (pathFloor c a)
local notation "Size" => ((D₀+1)^r+A.X.columnCap)
local notation "Λ" => (primaryMax c+primaryMin c/2)

set_option maxHeartbeats 13000000 in
theorem MasterSettlement.residual_certified
    {χ : Nat} {η fee outer tick : Rat}
    (Dg : PathDegreeTicks c a outer tick) (τt : τ≤tick)
    (pair0 : 0<pair) (d0 : 0≤δ) (dτ : δ≤τ) (pτ : π≤τ)
    (room : τ*Price.rowCap Φ≤1/2)
    (S₁ : A.WideRails L χ a τ)
    (screen : ScreenPackage N Win χ D₀ A.X.columnCap Charge τ)
    (large : pathScreenCutoff w K χ Charge τ≤N)
    (short : A.S.D.SmallCapture Win (captureCost N Win χ A.X.columnCap) W.run.Y.cur.label)
    (wide : ∀ J : List (Fin N),J.length≤longMenu N L→A.S.D.mass
      (onSet (A.S.D.tariff [Hop.both]) W.run.Y.cur.label J)≤wideCost N (longMenu N L) χ)
    {factor : Rat} (factor0 : 0≤factor) (Lcap : thinFactor (τ/4) factor τ≤L) (vL : L≤N)
    (uSmall : u≤a) (wBig : pathDegreeHostWidth c a≤w)
    (dead : pathDegreeSparseCutoff (2*prepCoeff w K) 10 (pathSourceRatio c+primaryMax c) (a/800)≤N)
    (eτ : A.Z.loss≤τ)
    (role0 : 0≤(H).pathRoleError)
    (role : (H).pathRoleError≤pathDegreeRoleTarget a)
    (plain : ∀ i y,(H).debit ((H).census i y _ (H).plain_coeffs) fee≤(a/160)*(N:Rat))
    (banked : ∀ i y,((H).pathReport Ch i (.degree y)).Banked fee)
    {tests : List (BulkWatch (H).job)}
    (measured : (H).Built Ch (M).k ((H).withDegrees tests) η)
    (lbig : natCeil (256*Λ/a)≤l)
    (orderCut : Program.p1GeometryCutoff w K (2*prepCoeff w K) 10 (primaryMin c) (primaryMax c) a≤N)
    (rawRoom : 16≤a*(N:Rat)) (εsmall : ε≤a/24)
    (ηsmall : η≤a/8) (s0 : ∀ i,0≤rates i ∧ rates i≤1) :
    let sc := MasterSettlement.scope A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0 moreOld moreFresh W
    let pay := A.R.pay (sc.paid measured.paid measured.purchased)
    ∀ y,((Crop).residual Inst pay).degree y≤(rawGraph (RawThin.raw Q.outer.tape)).degree y+natCeil (3*a*(N:Rat)) := by
  have chart : Chart=Φ := by rw [prices.anchor];rfl
  have chart1 : 1≤Φ := by
    have r₀ := Rat.le_of_lt (Rat.inv_pos.mpr (path_floor_pos c0 a0))
    change 1≤2+ρs⁻¹
    grind only
  have b0 : 0≤Beta := by
    have C0 := Rat.le_trans (by decide : (0:Rat)≤1) chart1
    rw [chart]
    unfold Price.rowSlope
    exact Rat.mul_nonneg (Rat.le_of_lt τ0) (Rat.add_nonneg (Rat.add_nonneg (by decide)
      (Rat.mul_nonneg (Rat.pow_nonneg C0) (by decide))) C0)
  have v0 : 0<N := Nat.succ_pos _
  have n0 := Rat.natCast_nonneg (a:=N)
  have ⟨src,drk,sp,sz,pe⟩ := Dg.budget τ τt
  have ⟨paint,ord⟩ := pe δ dτ A.Z.loss eτ
  have ⟨wp,wL,wD⟩ := Dg.host w wBig
  have fees : (24*(Charge:Rat)+48*Chart*Chart*(3*Chart+1))*Beta+
      (10*Chart^4/(16*(w:Rat)))+Chart^4*(14*τ)+2*τ≤a/400 := by
    rw [chart]
    unfold pathSourceSlope at src
    have h := rat_add_le src wD
    simp only [Rat.div_def] at h ⊢
    grind only
  have rad := path_degree_screen_radius screen.column
  have cap := path_thin_host_count τ0 factor0 Lcap vL
  have product := A.screen_product τ0 large
  rw [Rat.mul_comm (N:Rat) τ] at product
  have sw : (wideCost N (longMenu N L) χ:Rat)≤τ*((N:Rat)*(N:Rat)) := by have pw := S₁.expense;grind only
  have ss : (captureCost N Win χ A.X.columnCap:Rat)≤τ*((N:Rat)*(N:Rat)) := by have pp := screen.debt;grind only
  have stop := path_source_stop_bound cap product sw ss
  have rows : (Width:Rat)*Chart^4≤Beta*(N:Rat) :=
    (chart.symm ▸ path_degree_row_absorb v0 (Rat.le_of_lt τ0) chart1 R.body.rail)
  have dks : Chart*((Size:Nat):Rat)≤(a/800)*(N:Rat) := by
    rw [chart]
    have pp := Rat.mul_le_mul_of_nonneg_left rad (Rat.le_trans (by decide : (0:Rat)≤1) chart1)
    have dd := Rat.mul_le_mul_of_nonneg_right drk n0
    grind only
  have src := MasterSettlement.source_lower A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0 moreOld moreFresh W pair0 d0 dτ pτ room b0 S₁ short wide uSmall wL dead (chart.symm ▸ paint)
    dks rows stop fees
  have role' : (3*δ+(6*α/G.jointFloor)*A.Z.loss)+18*(H).pathRoleError≤a/80 := by
    rw [prices.floor]
    exact ord _ role
  have sp' : τ*BulkBoard.pathPaintSparseCap (G.jointFloor⁻¹*(G.jointFloor⁻¹*α)) G.jointFloor≤a/80 := by
    rw [prices.floor]
    exact sp
  have color := MasterSettlement.degree_color A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0 moreOld moreFresh W (show 0<W₀ by unfold pathDegreeWeight;omega) Dg.weight Dg.amp
    (path_degree_screen_size rad sz) short ss rad sp' role0 role' plain banked src
  have dt : δ≤a/8 := by
    have k := Rat.mul_le_mul_of_nonneg_right chart1 (Rat.le_of_lt τ0)
    rw [Rat.one_mul] at k
    simp only [Rat.div_def] at drk ⊢
    grind only
  exact MasterSettlement.residual_from_color A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0 moreOld moreFresh W measured lbig orderCut color rawRoom dt εsmall ηsmall s0

end BHPT.AtomPrep.Parity.PathOpening
