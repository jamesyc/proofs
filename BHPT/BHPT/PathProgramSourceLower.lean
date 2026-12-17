module
public import BHPT.PathProgramSourceFresh
public import BHPT.PathProgramDegreeGeometry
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
local notation "Λ" => (primaryMax c+primaryMin c/2)
local notation "F₀" => (Λ/(primaryMin c/2))
local notation "Mdark" => ((D₀+1)^r+A.X.columnCap)


open PinMerge.BulkBoard
set_option maxHeartbeats 14000000 in
theorem MasterSettlement.source_lower {χ : Nat}
    (pair0 : 0<pair) (d0 : 0≤δ) (dτ : δ≤τ) (pτ : π≤τ)
    (room : τ*Price.rowCap (pathChart c a)≤1/2) (beta0 : 0≤Beta)
    (S₁ : A.WideRails L χ a τ)
    (short : A.S.D.SmallCapture Win (captureCost N Win χ A.X.columnCap) W.run.Y.cur.label)
    (wide : ∀ J : List (Fin N),J.length≤longMenu N L→A.S.D.mass
      (onSet (A.S.D.tariff [Hop.both]) W.run.Y.cur.label J)≤wideCost N (longMenu N L) χ)
    (uSmall : u≤a)
    (wBig : 1600*F₀/a≤(w:Rat))
    (dead : pathDegreeSparseCutoff (2*prepCoeff w K) 10 (F₀+primaryMax c) (a/800)≤N)
    (colorSmall : 3*δ+2*Chart^2*A.Z.loss≤a/800)
    (darkSmall : Chart*((Mdark:Nat):Rat)≤(a/800)*(N:Rat))
    (rows : (Width:Rat)*Chart^4≤Beta*(N:Rat))
    (stops : (stopBudget N r D₀ Cap A.X.columnCap (wideCost N (longMenu N L) χ)
       (captureCost N Win χ A.X.columnCap):Rat)≤(14*τ)*(N:Rat)*(N:Rat))
    (fees : (24*(Charge:Rat)+48*Chart*Chart*(3*Chart+1))*Beta+
      (10*Chart^4/(16*(w:Rat)))+Chart^4*(14*τ)+2*τ≤a/400) :
    ∀ y,(H).sourcePlan (fun _=>1) y/(N:Rat)-(a/80)*(N:Rat)≤(H).primaryCount y := by
  intro y
  let J := H
  let P₁ := A.tiltBook c0 cut s stock fine
  have v0 : 0<N := Nat.succ_pos _
  have vpos : 0<(N:Rat) := Rat.natCast_pos.mpr v0
  obtain ⟨b0,b1,m1⟩ := (primary_floor_ranges c0).2.2.2.2
  have b02 : 0<primaryMin c/2 := Rat.mul_pos b0 (Rat.inv_pos.mpr (by decide))
  have b12 : primaryMin c/2≤1 := by simp only [Rat.div_def];grind only
  have M1 : 1≤Λ := by grind only
  have m0 : 0≤primaryMax c := by grind only
  have f0 : 0≤F₀ := Rat.mul_nonneg (by grind only)
    (Rat.le_of_lt (Rat.inv_pos.mpr b02))
  have g0 : 0≤Chart := (Snapshot).rate.C0
  have d : ∀ i x,x∈((Crop).body i).newOrder→x∉((Crop).body i).old := (Geom).1
  have order : ∀ i,((Crop).body i).newOrder=(A.S.D i).newOrder := fun _=>rfl
  have seed := A.prior_board_seed s c0 stock cut fine B T prices l0 M W.held.paid pair Cap Cap W.run.tape
    W.run.hit W.run.live W.window
  have colorLaw : ∀ i,(J.cell i).source=P₁.cutLaw (A.input c0 cut s stock).positive b02 b12 M1 (A.R.pinType A.X i) :=
    fun i=>congrFun (congrArg BulkSeed.law seed) i
  have capLaw : ∀ i,(J.cell i).source.first y≤F₀ := by
    intro i;rw [colorLaw]
    exact P₁.path_cutlaw_oriented_cap b02 b12 M1 _ true y
  have ideal := A.X.path_source_ideal_upper_capped A.R y Cut J A.J (A.input c0 cut s stock) P₁ F₀ b02 b12 M1
    colorLaw A.regular (fun _=>rfl) (fun _=>rfl) d R.wpos f0 m0 (A.deck.batch.orders s) capLaw
  have exc := Nat.le_trans (A.J.few_bad (fun x=>A.incidence (.inl x)))
    (Nat.mul_le_mul A.frame.guard.rare (Nat.le_trans (Nat.le_succ _) A.frame.guard.degree))
  rw [←Nat.pow_add,prepLevel,←Nat.add_mul,←Nat.two_mul] at exc
  have debt := path_source_debt_finite N g w A.J.badGuests.length (2*prepCoeff w K) 10 F₀ (primaryMax c) a
    s.upper R.wpos f0 m0 a0 wBig exc dead
  have dh := T.path_anchor_dark_loss A.Z.steps B.scale A.priorBase A.X y
  rw [A.frame.degree] at dh
  have ids := A.prior_board_ids s c0 stock cut fine B T prices l0 M W.held.paid pair Cap Cap W.run.tape
    W.run.hit W.run.live W.window
  have read := (A.prior_read s l0 lv c0 B T prices M δ Q.source).2.2.1
  let C₁ := J.pathRawSourceColumns Pnt (Snapshot) Cut d (A.deck.batch.orders s)
  have read' : ∀ Q₁∈C₁,Q₁.Read J.paint (M).d (M).k (M).ω J.tape δ A.Z.loss := by
    intro j h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    rw [ids.2.1]
    exact read z
  have paint := J.path_raw_source_same_p3 Pnt (Snapshot) Cut d (A.deck.batch.orders s)
    order s.upper (M).ω ids.1 C₁ (fun _ m=>m) A.Z.loss_pos read' y dh
  have paintCap : Expansion.primaryPaintFee N Mdark Chart δ A.Z.loss≤(a/400)*((N:Rat)*(N:Rat)) := by
    have eq := Rat.mul_le_mul_of_nonneg_left colorSmall (Rat.mul_nonneg (Rat.le_of_lt vpos) (Rat.le_of_lt vpos))
    have dm := Rat.mul_le_mul_of_nonneg_right darkSmall (Rat.le_of_lt vpos)
    unfold Expansion.primaryPaintFee
    rw [Rat.pow_succ,Rat.pow_one]
    simp only [Rat.div_def] at *
    grind only
  have prior := MasterSettlement.sources A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0 moreOld moreFresh W d0
  have fees0 := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right uSmall (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<400))))
    (Rat.mul_nonneg (Rat.le_of_lt vpos) (Rat.le_of_lt vpos))
  have pins := Rat.le_trans (prior.pins y) (rat_add_le Rat.le_refl fees0)
  have prev := Rat.le_trans (Rat.neg_le_neg fees0) (prior.predecessor y)
  have fresh := MasterSettlement.fresh_source_receipt A s c0 stock cut fine B T prices l0 lv allow excluded rates Q R P₀ d1 e1 a0 τ0 ε0 moreOld moreFresh W pair0 dτ pτ room beta0 S₁ short wide
  let stop := stopBudget N r D₀ Cap A.X.columnCap (wideCost N (longMenu N L) χ) (captureCost N Win χ A.X.columnCap)
  have smallFresh := path_active_fee_finite N Width w Charge stop Chart Beta τ a (14*τ) v0 g0 rows stops fees
  let budget := (a/400)*((N:Rat)*(N:Rat))
  have last := A.X.path_join_source_at J A.J Start Pnt y v0 rfl F₀
    (Expansion.primaryPaintFee N Mdark Chart δ A.Z.loss) budget budget
    (activeFee N Width w Charge stop Chart Beta τ) ideal paint pins prev (fresh y)
  have all := path_source_components_small v0 debt paintCap (Rat.le_refl (a:=budget)) (Rat.le_refl (a:=budget)) smallFresh
  grind only
end BHPT.AtomPrep.Parity.PathOpening
