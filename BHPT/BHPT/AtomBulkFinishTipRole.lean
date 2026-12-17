module
public import BHPT.AtomBulkFinishTipEdge

@[expose] public section

/-! # Two-cylinder use of the selected-tip law

These are the actual Markov coefficients in (D), including the
two-site variation for internal guest edges. The deleted part of
the host average is paid once at the *fixed* target's partner cap.
-/

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble Binary PinColor BulkPattern
variable {v g c r : Nat} {P : BulkPaint v g c} {h : HubPlacement v g}
    {home : Fin g→Fin v→Prop} {I : BulkInk c} {ρ : Rat}

def InkSupply.link {Q : BulkGround home r} (U : InkSupply P I Q ρ)
    (pos : 0<ρ) (cap : ρ≤1) (y : Fin v) : BulkLink P where
  target := y
  ink := I.ordinaryEdge
  ban := Q.banned (.inl y)
  loop := Q.inside _ _ (radius_self _ _ _)
  floor := ρ
  floor0 := pos
  floor1 := cap
  supply u m d := U.edge y u (fun p => m (Q.flip y u p)) d I.ordinaryEdge (.inl rfl)

namespace BulkLink
variable {H : List (HubPlacement v g)} (L : BulkLink P) (A : BulkHubOffer P H)
    (h : HubPlacement v g) (first : Bool) (f : Fin v→Rat)
    (C : Rat) (c0 : 0≤C) (limit : ∀ y,Box (f y) C)
    (F : Rat) (F0 : 0≤F) (profile : ∀ u,Box (A.profile h.site u) F)

/-- No average of an unnormalized conditional law is substituted
for a genuine unconditional probability. -/
def reference : Rat :=
  anchorSum fun u => (A.profile h.site u/(v:Rat))*f u

include F0 profile in
theorem omitted :
    Box ((L.test h first f C c0 limit).aim A-reference A h f)
      ((L.ban.length:Rat)*((v:Rat)⁻¹*C*F)) := by
  let lost := (List.finRange v).filter fun y => decide (y∈L.ban)
  let k := fun u => (A.profile h.site u/(v:Rat))*f u
  have small : lost.length≤L.ban.length := List.Nodup.length_le_of_subset
    ((List.nodup_finRange v).filter _) (fun _ p => of_decide_eq_true (List.mem_filter.mp p).2)
  have vp := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr A.order))
  have b : Box (v:Rat)⁻¹ (v:Rat)⁻¹ := ⟨by grind,Rat.le_refl⟩
  have hl := sum_box lost k (fun _ => (v:Rat)⁻¹*C*F) (fun y _ => by
    have q := ((b.mul (limit y)).mul (profile y))
    rw [show k y= (v:Rat)⁻¹*f y*A.profile h.site y by unfold k; rw [Rat.div_def]; grind]
    exact q)
  rw [rat_sum_const] at hl
  have chk := hl.neg.weaken (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr small)
    (Rat.mul_nonneg (Rat.mul_nonneg vp c0) F0))
  have a : (L.test h first f C c0 limit).aim A-reference A h f=-(lost.map k).sum := by
    rw [BulkTip.aim_sum]
    unfold reference anchorSum lost
    rw [sum_filter_as_ite,←rat_sum_map_sub]
    have point (y : Fin v) (_ : y∈List.finRange v) :
        (L.test h first f C c0 limit).fixed A y-A.profile h.site y/(v:Rat)*f y=
        (-1:Rat)*(if decide (y∈L.ban) then k y else 0) := by
      change L.cut f y*(v:Rat)⁻¹*A.profile h.site y-_ = _
      unfold cut k
      by_cases e : y∈L.ban <;> simp only [e,not_true_eq_false,decide_true,decide_false,
        ite_true,ite_false,Rat.div_def] <;> grind
    rw [List.map_congr_left point,rat_sum_map_scale]
    grind
  rw [a]
  exact chk

def toll (ζ e δ : Rat) (g₀ : Nat) : Rat :=
  let cap := C*L.floor⁻¹
  (((3*δ+cap*2*(P.bank.scale*A.upper)*e)+
    (v:Rat)*(((h.pins:Rat)⁻¹*cap)*(1/((2^P.rounds:Nat):Rat)))+ζ*(cap*F))+
    (g₀:Rat)*(cap*(v:Rat)⁻¹*F)) + (L.ban.length:Rat)*((v:Rat)⁻¹*C*F)

include F0 profile in
theorem normalized (m : h∈H) (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c)
    (p ζ : Rat) (keep : P.keepRate=fun _ => p) (p0 : 0<p) (p1 : p≤1)
    (z : 0≤1+ζ) (scale : P.bank.scale=inflation p ζ)
    (old : List (Edge v)) (sk : Fin g→List (Fin v)) (Z : List (Fin v)) (radius : Nat)
    (mask : A.mask=actualPinMask H old sk Z radius)
    (δ e : Rat) (e0 : 0≤e)
    (read : ((L.test h first f C c0 limit).column (A.active h m)).Read P d k ω σ δ e)
    (quota : let W := P.bank.selectedHubCount P.rounds d k (rosterHubTest h) ω
      h.pins≤W ∧ (h.pins:Rat)⁻¹*(W:Rat)≤1+2*ζ) :
    let W := (nativeHubSelectedCopies P.bank P.rounds d k ω h).length
    Box ((W:Rat)⁻¹*(anchorSum fun y =>
        (L.cut f y * L.multiplier (BulkGauge.state P d k ω) σ first y) *
          indicator ((nativeHubSelectedCopies P.bank P.rounds d k ω h).any fun j =>
            decide ((P.bank.fiberName (rosterHome H) A.named P.rounds k j).tip=y)))-
      reference A h f)
      (L.toll A h C F ζ e δ (guardTargets H old sk Z radius h).length) := by
  have b := (L.test h first f C c0 limit).normalize A m F F0 profile d k ω σ p ζ keep p0 p1 z
    scale old sk Z radius mask δ e e0 read quota
  dsimp only at b
  rw [L.exact_draw first f C c0 limit A] at b
  have a := b.add (L.omitted A h first f C c0 limit F F0 profile)
  rw [show ∀ x y z : Rat,x-y+(y-z)=x-z by intros; grind] at a
  exact a

end BulkLink

variable {p : Rat} {S : AtomTemplate v g} {E : EdgeLaw v}
    (R : RootedBulk S) (B : TrialBounds E p)

/-- Input to a genuine mixed column, fixed independently of the
realization of the sampled primary. -/
def unitPrice (X : BulkPattern v) (u : Fin v) : Rat :=
  (v:Rat)^(pins X).length * price (R.atAnchor B u) X

theorem unit_price_bound (pos : 0<S.free) (X : BulkPattern v) (size : X.length=S.free)
    (α : Rat) (rate : (v:Rat)*p≤α) (u : Fin v) :
    Box (unitPrice R B X u) (α^(pins X).length) := by
  let q := R.atAnchor B u
  have dim : X.length=q.length := size.trans (R.atAnchor_size B pos u).symm
  have eq : ((labelTuples v (holes X)).map (fun Z => BulkPrior.point q (plug X Z))).sum=
      price q X := by
    rw [sum_plug X,BulkPattern.price,dim]
  have hit := ideal_bound X q dim B.nonneg
  rw [eq] at hit
  have n : 0≤price q X := by
    rw [←eq]
    exact sum_nonneg _ _ (fun Z _ => (BulkPrior.point_interval B.nonneg q (plug X Z)).1)
  have up := Rat.mul_le_mul_of_nonneg_left hit
    (Rat.pow_nonneg (n := (pins X).length) (Rat.natCast_nonneg (a := v)))
  have cap : (v:Rat)^(pins X).length*p^(pins X).length≤α^(pins X).length := by
    have z := Rat.mul_nonneg (Rat.natCast_nonneg (a := v)) B.nonneg
    have α0 := Rat.le_trans z rate
    induction (pins X).length with
    | zero => simp only [Rat.pow_zero,Rat.mul_one,Rat.le_refl]
    | succ n ih =>
      rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_succ,
        show (v:Rat)^n*(v:Rat)*(p^n*p)=(v:Rat)^n*p^n*((v:Rat)*p) by grind]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih z)
        (Rat.mul_le_mul_of_nonneg_left rate (Rat.pow_nonneg α0))
  have b := Rat.le_trans up cap
  have a := Rat.mul_nonneg (Rat.pow_nonneg (n := (pins X).length)
    (Rat.natCast_nonneg (a := v))) n
  exact ⟨by change -(α^(pins X).length)≤(v:Rat)^(pins X).length*price q X; grind,b⟩

theorem unit_price_average {H : List (HubPlacement v g)} (A : BulkHubOffer P H)
    (h : HubPlacement v g) (eq : A.profile h.site=E.first) (X : BulkPattern v) :
    BulkLink.reference A h (unitPrice R B X)=
      (v:Rat)^(pins X).length * ((List.finRange v).map fun u =>
        E.onHost u * price (R.atAnchor B u) X).sum := by
  unfold BulkLink.reference anchorSum unitPrice EdgeLaw.onHost
  rw [eq,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  grind

theorem role_mean {H : List (HubPlacement v g)} (A : BulkHubOffer P H)
    (h : HubPlacement v g) (eq : A.profile h.site=E.first) (x : Fin S.free) (y : Fin v) :
    BulkLink.reference A h (unitPrice R B (single S.free x.val y))=
      (E.orient (R.polarity B x.val)).first y := by
  rw [unit_price_average R B A h eq,R.average_single B x y,(single_size _ _ y x.isLt).2]
  have inv := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr B.order_pos))
  change (v:Rat)^1*((E.orient (R.polarity B x.val)).first y/(v:Rat))=_
  rw [Rat.pow_one,Rat.div_def,Rat.mul_comm _ (v:Rat)⁻¹,←Rat.mul_assoc,inv,Rat.one_mul]

theorem inner_mean {H : List (HubPlacement v g)} (A : BulkHubOffer P H)
    (h : HubPlacement v g) (eq : A.profile h.site=E.first)
    (t : LocalEdge S) (m : t∈S.graph.edges) (inside : t.high.val<S.free) :
    ∃ b,∀ y z,BulkLink.reference A h (unitPrice R B (double S.free t.low.val t.high.val y z))=
      (E.orient b).joint (z,y) := by
  obtain ⟨b,mean⟩ := R.average_inner B t m inside
  refine ⟨b,fun y z => ?_⟩
  rw [unit_price_average R B A h eq,mean,(double_size S.free t.low.val t.high.val y z t.property inside).2]
  change (v:Rat)^2*((E.orient b).joint (z,y)/((v:Rat)*(v:Rat)))=_
  have q := Rat.natCast_pos.mpr B.order_pos
  have inv := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.mul_pos q q))
  rw [Rat.pow_succ,Rat.pow_one,Rat.div_def,Rat.mul_comm _ ((v:Rat)*(v:Rat))⁻¹,
    ←Rat.mul_assoc,inv,Rat.one_mul]

end BHPT.AtomPrep.PinMerge
