module
public import BHPT.PhysicalSpineCharge

@[expose] public section

/-! The gate correction on fixed skeleton predecessors. A blocked
physical edge is not set to its average: bill its full grouped weight
once per incident fixed skeleton image, using the chronology cap. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot PinColor
variable {v g K c w : Nat} {F : Family g} {U D : AtomDecomposition F K} (X : U.Scaffold v)
    (P : NativeAnchorPaint v g c) (z : Fin v)
    {B : BulkPaint v g c} {a C s : Rat} {ink : Fin c}
    (J : BulkSnapshot B P ink s C a)
    {L L' : Fin g→Nat} (base : U.Costed w v L) (dom : D.Recrop U)
    (R : D.Expansion) (cost : D.Costed w v L')
    (modest : U.Modest (U.tariff [.direct]) (24*v))


noncomputable def spineActual (st : BulkStatus v g) (σ : BulkTape v g c)
    (i : Fin U.nonhubSites.length) : Rat :=
  plainGate R ((aux P).tags st σ) z (ticket i).1 (ticket i).2 (X.skelPair i).2

theorem spine_factored (i : Fin g) (x : Fin (F i).order) (T : AnchorTags v g) :
    directFare D T z (asFare R.primaryWeight) i x =
    (T.base z*T.slot i z)*spineIdeal R i x := by
  unfold directFare spineIdeal
  rw [←Tariff.signed_factor (g:=fun _=>T.base z*T.slot i z)]
  rfl

def missed (i : Fin U.nonhubSites.length) : Bool :=
  !P.queryEdge z (X.skelPair i).2

theorem misses :
    ((List.finRange U.nonhubSites.length).filter (X.missed P z)).length≤
      X.gateWidth*anchorReject (P.queryEdge z) := by
  unfold anchorReject
  conv => rhs; rhs; rw [←List.length_map (f:=Sum.inl (β:=Fin g))]
  apply X.gate_coverage _ ((List.nodup_finRange _).filter _)
  intro i m
  exact .inr (List.mem_map.mpr ⟨_,List.mem_filter.mpr
    ⟨List.mem_finRange _,(List.mem_filter.mp m).2⟩,rfl⟩)

def spineUnit (v : Nat) (C : Rat) : Rat := ((24*v:Nat):Rat)*(C^3/((v*v:Nat):Rat))

private theorem gate_exact (r b l m t : Rat) :
    r*((b-1)*(l*m*t)) = r*(l*t)*(m*b) - r*(l*t)*m := by grind

include J cost dom base modest in
theorem spine_compare (st : BulkStatus v g) (σ : BulkTape v g c) (i : Fin U.nonhubSites.length) :
    X.spineWeight P z R i*BulkGauge.active B (X.spinePorts P z true i) st σ -
      X.spineWeight P z R i*BulkGauge.active B (X.spinePorts P z false i) st σ ≤
    X.spineActual P z R st σ i + spineUnit v C*indicator (X.missed P z i) := by
  classical
  have b := J.bounded st σ
  have n := (plain_gate_price base dom b R cost z).column (ticket i).1 (ticket i).2 (X.skelPair i).2
  by_cases h : X.spineOn P z i
  · have ne := X.spine_ne P z h
    rw [spineActual,plainGate,directFareRead,spine_factored]
    change _ ≤ (((v*v:Nat):Rat))⁻¹*((((aux P).tags st σ).direct (X.skelPair i).2 z-1)*
      (P.base z*((aux P).tags st σ).slot (X.skelPair i).1 z*
       spineIdeal R (ticket i).1 (ticket i).2)) + _
    rw [gate_edge_active P z J st σ _ ne h.2,gate_slot_active P z J st σ _ h.1]
    simp only [spineWeight,spinePorts,dite_eq_left h,ite_eq_left h,BulkGauge.active,List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil,Bool.false_eq_true,ite_false,ite_true,Rat.mul_one,
      missed,h.2,Bool.not_true,indicator,Rat.mul_zero,Rat.add_zero]
    rw [gate_exact]
    exact Rat.le_refl
  simp only [spineWeight,ite_eq_right h,Rat.zero_mul,show (0:Rat)-0=0 by grind]
  by_cases m : P.queryEdge z (X.skelPair i).2=true
  · have off : ¬P.staticSlot (X.skelPair i).1 z=true := fun u=>h ⟨u,m⟩
    rw [spineActual,plainGate,directFareRead,spine_factored]
    change _ ≤ (((v*v:Nat):Rat))⁻¹*((((aux P).tags st σ).direct (X.skelPair i).2 z-1)*
      (P.base z*((aux P).tags st σ).slot (X.skelPair i).1 z*
       spineIdeal R (ticket i).1 (ticket i).2)) + _
    rw [(aux P).slot_zero_fixed st σ _ _ (Bool.eq_false_iff.mpr off)]
    simp [missed,m,indicator,Rat.mul_zero,Rat.zero_mul,Rat.add_zero]
  have v0 := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
  have j := n.weaken (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
    (gate_bill_cap modest i)) (ratio_nonneg (Rat.pow_nonneg J.rate.C0) (Nat.mul_pos v0 v0)))
  change Box (X.spineActual P z R st σ i) (spineUnit v C) at j
  simp only [missed,Bool.eq_false_iff.mpr m,Bool.not_false,indicator,ite_true,Rat.mul_one]
  unfold Box at j
  grind only

local notation "Col" => spineColumn X P z J base dom R cost modest

def spineToll (v w m : Nat) (C δ e : Rat) : Rat :=
  6*δ+288*C^4*e+spineUnit v C*((w*m:Nat):Rat)

variable {d : Nat} {k : BulkKeep v g} {ω : PlanAddress (bulkPlanSize B k)→Bool}
  {σ : BulkTape v g c} {δ e : Rat}

include J cost dom base modest in
theorem spine_lower (price : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    (e0 : 0≤e) (read : ∀ b,(Col b).Read B d k ω σ δ e)
    {m : Nat} (edge : anchorReject (P.queryEdge z)≤m) :
    -spineToll v X.gateWidth m C δ e ≤
      X.skelScore (plainGate R ((aux P).tags (BulkGauge.state B d k ω) σ) z) := by
  let st := BulkGauge.state B d k ω
  have h := rat_sum_map_le (List.finRange U.nonhubSites.length) _ _
    (fun i _=>X.spine_compare P z J base dom R cost modest st σ i)
  unfold st at h
  rw [rat_sum_map_sub,rat_sum_map_add,rat_sum_map_scale,sum_indicators,
    ←X.spine_score P z J base dom R cost modest true d k ω σ,
    ←X.spine_score P z J base dom R cost modest false d k ω σ] at h
  have tol (b : Bool) : Box (scoreOf ((Col b).late B d k ω) σ -
      ((List.finRange U.nonhubSites.length).map (X.spineWeight P z R)).sum)
      (3*δ+144*C^4*e) := by
    rw [←X.spine_estimate P z J base dom R cost modest b]
    exact (read b).weaken (rat_add_le Rat.le_refl (Rat.mul_le_mul_of_nonneg_right
      (X.spine_cost P z J base dom R cost modest price b) e0))
  have x := (tol true).1
  have y := (tol false).2
  have u0 : 0≤spineUnit v C := Rat.mul_nonneg Rat.natCast_nonneg
    (ratio_nonneg (Rat.pow_nonneg J.rate.C0) price.unit_pos)
  have pay := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (Nat.le_trans
    (X.misses P z) (Nat.mul_le_mul_left _ edge))) u0
  unfold skelScore spineToll
  rw [←bulk_map_fin]
  change _ ≤ ((List.finRange U.nonhubSites.length).map (X.spineActual P z R (BulkGauge.state B d k ω) σ)).sum
  unfold count at h
  grind only


def predecessorToll (v width m : Nat) (C δ e ε τ : Rat) : Rat :=
  spineToll v width m C δ e + 48*(C*C*ε)+τ

variable (cap : a≤1) {A : BulkHubOffer B X.hub} (M : BulkSelection A)
    {r : Nat} {Z : List (Fin v)} (same : A.mask=X.actualPinPool Z r)
    {H ε : Rat} (H0 : 0≤H)
    (profile : ∀ h : X.HostHub,∀ y,Box (A.profile h.val.site y) H)
    (norm : ∀ h : X.HostHub,anchorSum (A.profile h.val.site)=(v:Rat))
    (ε0 : 0≤ε) (link : ∀ z,∀ h : X.HostHub,P.staticSlot h.val.guest z=true →
      J.tested cap z M h δ e ∧ J.fee cap z M h H δ e≤ε)
    (fit : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    {τ : Rat} (τ0 : 0<τ) (big : priceLimit 4 24 48 τ (C^3)≤v)
    {q : List (List (M.namedStock same).Copy)} (paid : PinSample.Joint (M.namedStock same).stock q)
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    (start : NativeAnchorState D v O E) (empty : ∀ i,(start.cur.A i).1=0)
    (prior : ∀ i,(D i).old=(U i).old) (stay : X.extendsOld ((M.namedStock same).allocation paid) start.cur.label)
    (pass : ∀ a∈X.plainGateAlarms base dom (J.bounded (BulkGauge.state B M.d M.k M.ω) M.σ)
      R cost (M.namedStock same) fit τ0 big,a.signal q=false)

include H0 profile norm ε0 link pass empty prior stay in
theorem old_direct_floor (e0 : 0≤e) (read : ∀ b,(Col b).Read B M.d M.k M.ω M.σ δ e)
    {m : Nat} (edge : anchorReject (P.queryEdge z)≤m) :
    let st := BulkGauge.state B M.d M.k M.ω;
    -((v:Rat)^2*predecessorToll v X.gateWidth m C δ e ε τ) ≤
      oldDirect start ((aux P).tags st M.σ) z (asFare R.primaryWeight) := by
  intro st
  have x := X.spine_lower P z J base dom R cost modest fit e0 read edge
  have y := (X.plain_gate_drift base dom R cost fit J cap M (J.bounded st M.σ)
    H0 profile norm e0 ε0 link same z).1
  have b := X.plain_gate_paid base dom (J.bounded st M.σ) R cost (M.namedStock same) fit τ0 big
    paid start empty prior stay pass z
  have a₀ : -predecessorToll v X.gateWidth m C δ e ε τ ≤
      (((v*v:Nat):Rat))⁻¹*oldDirect start ((aux P).tags st M.σ) z (asFare R.primaryWeight) := by
    unfold predecessorToll
    unfold st at *
    grind only
  have v2 := Rat.natCast_pos.mpr fit.unit_pos
  have h := Rat.mul_le_mul_of_nonneg_left a₀ (Rat.le_of_lt v2)
  rw [←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt v2),Rat.one_mul,Rat.natCast_mul] at h
  grind only

end BHPT.AtomPrep.AtomDecomposition.Scaffold
