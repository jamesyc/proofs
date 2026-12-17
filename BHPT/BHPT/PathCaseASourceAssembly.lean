module
public import BHPT.PathCaseADegreeFinitePaint
public import BHPT.PathCaseAPriorFee
public import BHPT.PathCaseAOrigSourceAt
public import BHPT.PathCaseAOrigPaintJoin

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble PinMerge PinColor FamilyAnchorState NativeAnchorRun BulkSnapshot
variable {v g K w n A₀ c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (X : U.Scaffold v) {R : D.Expansion} (G : BulkBoard R v c)
    {d H : Rat} {V : LoadProfile v} (J : RosterJointBook X.hub n A₀ d H V)
    {O : Fin g→List (Fin v)} {E : List (Edge v)} (start : NativeAnchorState U v O E)
    (P : NativeAnchorPaint v g c) (a : Rat)

/-- The two original prior bills after the single injection. The
output uses the exact original start and exact P3 tape read by G. -/
structure PathPriorReceipts : Prop where
  pins : ∀ y,X.primaryHubGoal R J.pin.O y ≤
    (v:Rat)*(start.cur.measuredWeight R.primaryWeight [y]:Rat)+(a/400)*((v:Rat)*(v:Rat))
  predecessor : ∀ y,-((a/400)*((v:Rat)*(v:Rat)))≤
    oldDirect start ((aux P).tags G.status G.tape) y (asFare R.primaryWeight)

/-- Actual later chronological source charge. The active-floor
builder supplies this on the same start, chosen terminal state and
P3 color tape, and the finite envelope then pays the whole charge. -/
def PathFreshReceipt (t c₀ u b : Nat) (C η τ : Rat) : Prop :=
  ∀ y,(v:Rat)*(start.cur.measuredWeight R.primaryWeight [y]:Rat)+
    banked start ((aux P).tags G.status G.tape) y (asFare R.primaryWeight)≤
      (v:Rat)*G.primaryCount y+activeFee v u t c₀ b C η τ

theorem path_source_price_actual (v0 : 0<v)
    {L : Fin g→Nat} (cost : D.Costed w v L) (w0 : 0<w)
    (few : g≤2*v) (fit : ∀ i,(F i).order≤v)
    (I : PathCase.PTilt.Input v) (Q : PathJointBook J I) (a0 : 0<a)
    (δ0 : 0<d/2) (δ1 : d/2≤1) (M1 : 1≤H+d/2) (H0 : 0≤H)
    (laws : ∀ t,(G.cell t).source=Q.cutLaw I.positive δ0 δ1 M1 (R.pinType X t))
    (regular : J.RegularSources) (sk : ∀ i,(D i).skeleton=(U i).skeleton)
    (old : ∀ i,(D i).old=(U i).old) (order : ∀ i,(D i).newOrder=(U i).newOrder)
    (disj : ∀ i x,x∈(D i).newOrder→x∉(D i).old)
    (base : P.base=(J.law none).first)
    {s C f δ e : Rat} {ink : Fin c} (S : BulkSnapshot G.paint P ink s C f)
    {roll : Nat} {keep : BulkKeep v g} (ω : PlanAddress (bulkPlanSize G.paint keep)→Bool)
    (status : G.status=BulkGauge.state G.paint roll keep ω)
    (Y : List (BulkColumn v g c)) (registered : G.pathRawSourceColumns P S cost disj fit⊆Y)
    (e0 : 0≤e) (read : ∀ A∈Y,A.Read G.paint roll keep ω G.tape δ e)
    (massC jC mC : Nat)
    (dark : ∀ y,(Expansion.dark P y).length≤mC)
    (polym : mC≤2^(massC*(v.log2.log2+1)^jC))
    (smallPaint : 3*δ+2*C^2*e≤a/800)
    (cutC : pathDegreeSparseCutoff massC jC C (a/800)≤v)
    (C₀ j₀ : Nat)
    (bad : J.badGuests.length≤2^(C₀*(v.log2.log2+1)^j₀))
    (wBig : 1600*((H+d/2)/(d/2))/a≤(w:Rat))
    (cut₀ : pathDegreeSparseCutoff C₀ j₀ ((H+d/2)/(d/2)+H) (a/800)≤v)
    (prior : X.PathPriorReceipts G J start P a)
    (t c₀ u b : Nat) (C' η τ stopRate : Rat) (C0' : 0≤C')
    (rows : (u:Rat)*C'^4≤η*(v:Rat)) (stops : (b:Rat)≤stopRate*(v:Rat)*(v:Rat))
    (charges : (24*(c₀:Rat)+48*C'*C'*(3*C'+1))*η+
      (10*C'^4/(16*(t:Rat)))+C'^4*stopRate+2*τ≤a/400)
    (fresh : PathFreshReceipt G start P t c₀ u b C' η τ) :
    ∀ y,G.sourcePlan (fun _=>1) y/(v:Rat)-(a/80)*(v:Rat)≤G.primaryCount y := by
  intro y
  let bnd := (H+d/2)/(d/2)
  have b0 : 0≤bnd := Rat.mul_nonneg (Rat.le_trans (by decide) M1)
    (Rat.le_of_lt (Rat.inv_pos.mpr δ0))
  have h : ∀ t,(G.cell t).source.first y≤bnd := by
    intro t
    rw [laws]
    exact Q.path_cutlaw_oriented_cap δ0 δ1 M1 _ true y
  have ideal := X.path_source_ideal_upper_capped R y cost G J I Q bnd δ0 δ1 M1
    laws regular sk old disj w0 b0 H0 fit h
  have debt := path_source_debt_finite v g w J.badGuests.length C₀ j₀ bnd H a
    few w0 b0 H0 a0 wBig bad cut₀
  have paint := G.path_raw_source_same_p3 P S cost disj fit order few ω status Y registered e0 read y (dark y)
  have paintSmall := path_source_primary_paint_finite v mC massC jC C δ e a
    a0 S.rate.C0 smallPaint polym cutC
  have freshSmall := path_active_fee_finite v u t c₀ b C' η τ a stopRate v0 C0' rows stops charges
  let cap := (a/400)*((v:Rat)*(v:Rat))
  have last := X.path_join_source_at G J start P y v0 base bnd (Expansion.primaryPaintFee v mC C δ e)
    cap cap (activeFee v u t c₀ b C' η τ) ideal paint (prior.pins y) (prior.predecessor y) (fresh y)
  have total := path_source_components_small v0 debt paintSmall
    (Rat.le_refl (a:=cap)) (Rat.le_refl (a:=cap)) freshSmall
  grind only

end BHPT.AtomPrep.AtomDecomposition.Scaffold
