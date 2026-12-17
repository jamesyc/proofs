module
public import BHPT.PhysicalPaidNewPrimary

@[expose] public section

/-! Single destination, no opposite slot. Before drawing the injection,
a signed pin register prices each old direct predecessor at its exact
ordered fibre position; the permitted drift is read from the true paint. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot
variable {v g K w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {T : AnchorTags v g} {C τ : Rat}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {L L' : Fin g→Nat} (base : U.Costed w v L) (dom : D.Recrop U)
    (bound : T.Bounded C)
    (R : D.Expansion) (cost : D.Costed w v L')

noncomputable def plainGate (R : D.Expansion) (T : AnchorTags v g) (y : Fin v) : Coefficient F v :=
  fun i x u => (((v*v:Nat):Rat))⁻¹*directFareRead D T y (asFare R.primaryWeight) i x u

include cost dom in
theorem plain_under (y : Fin v) : Under (asFare R.primaryWeight) (U.tariff []) 1 := by
  intro i x
  rw [Rat.one_mul]
  exact ⟨Rat.natCast_nonneg,Rat.natCast_le_natCast.mpr (primary_priced cost dom R y i x)⟩

include base dom bound cost in
theorem plain_gate_price (y : Fin v) :
    Dominated (plainGate R T y) (U.tariff [.direct]) (C^3/((v*v:Nat):Rat)) := by
  constructor
  intro i x u
  have pay := (direct_fare_price y base dom bound (plain_under dom R cost y) (by decide)).column i x u
  have v0 := Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt
  have inv := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.mul_pos v0 v0))
  have q := (show Box (((v*v:Nat):Rat))⁻¹ (((v*v:Nat):Rat))⁻¹ from ⟨by grind,Rat.le_refl⟩).mul pay
  rw [Rat.div_def,show (U.tariff [.direct] i x:Rat)*(C^3*(((v*v:Nat):Rat))⁻¹) =
      (((v*v:Nat):Rat))⁻¹*((U.tariff [.direct] i x:Rat)*(1*C^3)) by grind]
  exact q

variable (X : U.Scaffold v) {Z : List (Fin v)} {r : Nat}
    (B : FrozenHubCopies X.hub (X.actualPinPool Z r))
    (fit : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48) (τ0 : 0<τ)
    (big : priceLimit 4 24 48 τ (C^3)≤v)

include bound in
theorem gate_rate0 : 0≤C^3 :=
  Rat.pow_nonneg (Rat.le_trans (by decide) bound.one)

noncomputable def plainGateWatch (y : Fin v) : PinSample.Alarm B.stock :=
  B.signedWatch (X.pricedPins (plain_gate_price base dom bound R cost y)
    (ratio_nonneg (gate_rate0 bound) fit.unit_pos)) (dyadicScale v 4 τ τ0)
      (X.priced_safe fit (gate_rate0 bound) τ0 (plain_gate_price base dom bound R cost y) big)

noncomputable def plainGateAlarms : List (PinSample.Alarm B.stock) :=
  (List.finRange v).map (plainGateWatch base dom bound R cost X B fit τ0 big)

theorem plain_gate_cost (min : 16≤v.log2) (v4 : 4≤v) :
    ((X.plainGateAlarms base dom bound R cost B fit τ0 big).map PinSample.Alarm.cost).sum<1/128 := by
  have n : 32*v≤v^4 := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 32≤4^3) (Nat.pow_le_pow_left v4 3))
  have k := PinSample.Meter.poly_price min n τ0
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at k
  simp only [plainGateAlarms,plainGateWatch,FrozenHubCopies.signedWatch,List.map_map,
    Function.comp_def,rat_sum_const,List.length_finRange]
  grind

include base dom bound cost fit τ0 big in
theorem plain_gate_paid {q : List (List B.Copy)} (paid : PinSample.Joint B.stock q)
    (A : NativeAnchorState D v O E) (empty : ∀ i,(A.cur.A i).1=0)
    (same : ∀ i,(D i).old=(U i).old) (stay : X.extendsOld (B.allocation paid) A.cur.label)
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
    rw [←old_receipt X A.cur empty same _ stay (price.hubs fit.off),oldDirect,←rat_sum_map_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    rw [AnchorTopology.placedIDs,empty i,List.take_zero,List.append_nil,←rat_sum_map_scale]
    rfl
  rw [eq]
  grind only

variable {c : Nat} {P : NativeAnchorPaint v g c} {B' : BulkPaint v g c} {ink : Fin c}
    {a C' s M₀ δ e ε : Rat} (J : BulkSnapshot B' P ink s C' a)
    (cap : a≤1) {A : BulkHubOffer B' X.hub} (M : BulkSelection A)
    (strong : ((aux P).tags (BulkGauge.state B' M.d M.k M.ω) M.σ).Bounded C)
    (M0 : 0≤M₀) (profile : ∀ h : X.HostHub,∀ y,Box (A.profile h.val.site y) M₀)
    (norm : ∀ h : X.HostHub,anchorSum (A.profile h.val.site)=(v:Rat)) (e0 : 0≤e)
    (ε0 : 0≤ε) (read : ∀ z,∀ h : X.HostHub,P.staticSlot h.val.guest z=true →
      J.tested cap z M h δ e ∧ J.fee cap z M h M₀ δ e≤ε)

include base dom cost strong M0 profile norm e0 ε0 read fit in
theorem plain_gate_drift (same : A.mask=X.actualPinPool Z r) (y : Fin v) :
    Box (X.forecast (M.namedStock same)
      (plainGate R ((aux P).tags (BulkGauge.state B' M.d M.k M.ω) M.σ) y))
      ((48:Rat)*(C*C*ε)) := by
  have c0 := Rat.le_trans (by decide : (0:Rat)≤1) strong.one
  have pos := Rat.mul_nonneg (Rat.mul_nonneg c0 c0) ε0
  apply X.bank_bias_capped M same _ fit _ pos
  intro h j
  have p := mean_direct_pin base dom X J cap M h y strong (by decide) M0 profile norm e0 ε0 read
    (plain_under dom R cost y) j
  unfold plainGate
  rw [M.mean_scale]
  have z := Rat.inv_pos.mpr (Rat.natCast_pos.mpr fit.unit_pos)
  have q := (show Box (((v*v:Nat):Rat))⁻¹ (((v*v:Nat):Rat))⁻¹ from ⟨by grind,Rat.le_refl⟩).mul p
  rw [Rat.div_def]
  exact q.weaken (by grind)

end BHPT.AtomPrep.AtomDecomposition.Scaffold
