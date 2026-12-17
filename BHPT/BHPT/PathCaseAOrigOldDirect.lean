module
public import BHPT.PhysicalSpineLower
public import BHPT.PathCaseAOrigActiveFloor

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot
variable {v g K w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {T : AnchorTags v g} {C τ : Rat}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {L L' : Fin g→Nat} (base : U.Costed w v L) (dom : D.Recrop U)
    (bound : T.Bounded C)
    (R : D.Expansion) (cost : D.Costed w v L')

variable (X : U.Scaffold v) {Z : List (Fin v)} {r : Nat}
    (B : FrozenHubCopies X.hub (X.actualPinPool Z r))
    (fit : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48) (τ0 : 0<τ)
    (big : priceLimit 4 24 48 τ (C^3)≤v)

include base dom bound cost fit τ0 big in
theorem plain_gate_paid_original {q : List (List B.Copy)} (paid : PinSample.Joint B.stock q)
    (A : NativeAnchorState U v O E) (empty : ∀ i,(A.cur.A i).1=0)
    (order : ∀ i,(D i).newOrder=(U i).newOrder) (stay : X.extendsOld (B.allocation paid) A.cur.label)
    (pass : ∀ a∈X.plainGateAlarms base dom bound R cost B fit τ0 big,a.signal q=false)
    (y : Fin v) :
    X.skelScore (plainGate R T y)+X.forecast B (plainGate R T y)-τ ≤
      (((v*v:Nat):Rat))⁻¹*oldDirect A T y (asFare R.primaryWeight) := by
  have event := pass _ (List.mem_map_of_mem
    (f:=X.plainGateWatch base dom bound R cost B fit τ0 big) (List.mem_finRange y))
  have price := plain_gate_price base dom bound R cost y
  have z := ratio_nonneg (gate_rate0 bound) fit.unit_pos
  have hit := (X.paid_error B (q:=dyadicScale v 4 τ τ0) price z paid event).1
  change -τ < X.paidScore (B.allocation paid) (plainGate R T y)-X.forecast B (plainGate R T y) at hit
  have eq : (((v*v:Nat):Rat))⁻¹*oldDirect A T y (asFare R.primaryWeight) =
      X.skelScore (plainGate R T y)+X.paidScore (B.allocation paid) (plainGate R T y) := by
    rw [←old_receipt X A.cur empty (fun _=>rfl) _ stay (price.hubs fit.off),oldDirect,←rat_sum_map_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    rw [AnchorTopology.placedIDs,empty i,List.take_zero,List.append_nil,←rat_sum_map_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    unfold plainGate directFareRead directFare
    rw [order i,dom.direct i]
  rw [eq]
  grind only

section OldFloor
variable {c : Nat} {P : NativeAnchorPaint v g c} (z : Fin v)
    {B' : BulkPaint v g c} {a C s : Rat} {ink : Fin c}
    (J : BulkSnapshot B' P ink s C a)
    (modest : U.Modest (U.tariff [.direct]) (24*v))
    (cap : a≤1) {A : BulkHubOffer B' X.hub} (M : BulkSelection A)
    {r : Nat} {Z : List (Fin v)} (same : A.mask=X.actualPinPool Z r)
    {H ε : Rat} (H0 : 0≤H)
    (profile : ∀ h : X.HostHub,∀ y,Box (A.profile h.val.site y) H)
    (norm : ∀ h : X.HostHub,anchorSum (A.profile h.val.site)=(v:Rat))
    (ε0 : 0≤ε) (link : ∀ z,∀ h : X.HostHub,P.staticSlot h.val.guest z=true →
      J.tested cap z M h δ e ∧ J.fee cap z M h H δ e≤ε)
    (rowPrice : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    {τ' : Rat} (τ0' : 0<τ') (big' : priceLimit 4 24 48 τ' (C^3)≤v)
    {q : List (List (M.namedStock same).Copy)} (paid : PinSample.Joint (M.namedStock same).stock q)
    (start : NativeAnchorState U v O E) (empty : ∀ i,(start.cur.A i).1=0)
    (order : ∀ i,(D i).newOrder=(U i).newOrder) (stay : X.extendsOld ((M.namedStock same).allocation paid) start.cur.label)
    (pass : ∀ a∈X.plainGateAlarms base dom (J.bounded (BulkGauge.state B' M.d M.k M.ω) M.σ)
      R cost (M.namedStock same) rowPrice τ0' big',a.signal q=false)

include H0 profile norm ε0 link pass empty order stay in
theorem original_old_direct_floor (e0 : 0≤e) (read : ∀ b,(X.spineColumn P z J base dom R cost modest b).Read B' M.d M.k M.ω M.σ δ e)
    {m : Nat} (edge : anchorReject (P.queryEdge z)≤m) :
    let st := BulkGauge.state B' M.d M.k M.ω;
    -((v:Rat)^2*predecessorToll v X.gateWidth m C δ e ε τ') ≤
      oldDirect start ((aux P).tags st M.σ) z (asFare R.primaryWeight) := by
  intro st
  have x := X.spine_lower P z J base dom R cost modest rowPrice e0 read edge
  have y := (X.plain_gate_drift base dom R cost rowPrice J cap M (J.bounded st M.σ)
    H0 profile norm e0 ε0 link same z).1
  have b := X.plain_gate_paid_original base dom (J.bounded st M.σ) R cost (M.namedStock same) rowPrice τ0' big'
    paid start empty order stay pass z
  have a₀ : -predecessorToll v X.gateWidth m C δ e ε τ' ≤
      (((v*v:Nat):Rat))⁻¹*oldDirect start ((aux P).tags st M.σ) z (asFare R.primaryWeight) := by
    unfold predecessorToll
    unfold st at *
    grind only
  have v2 := Rat.natCast_pos.mpr rowPrice.unit_pos
  have h := Rat.mul_le_mul_of_nonneg_left a₀ (Rat.le_of_lt v2)
  rw [←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt v2),Rat.one_mul,Rat.natCast_mul] at h
  grind only


end OldFloor

end BHPT.AtomPrep.AtomDecomposition.Scaffold
