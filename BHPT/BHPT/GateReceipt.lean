module
public import BHPT.GateTag

@[expose] public section
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot PinColor
variable {v g K c r : Nat} {F : Family g} {U : AtomDecomposition F K} (X : U.Scaffold v)
    (Q : BulkGround (rosterHome X.hub) r) (I : BulkInk c) (P : NativeAnchorPaint v g c)
    (y z : Fin v)

variable {B : BulkPaint v g c} {a C s ρ : Rat} {ink : Fin c}
    (J : BulkSnapshot B P ink s C a)
    (supply : InkSupply B I Q ρ) (pos : 0<ρ)
variable {D : AtomDecomposition F K} {R : D.Expansion} (S : SeatPlan R v)
    {w t : Nat} {L L' : Fin g→Nat} (cost : D.Costed w v L) (base : U.Costed t v L')
    (dom : D.Recrop U) {α : Rat} (α0 : 0≤α) (rate : (v:Rat)*S.p≤α)


variable (modest : U.Modest (U.tariff [.direct]) (24*v))


local notation "Col" => gateColumn X Q I P y z J supply pos S cost base dom α0 rate modest

variable (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize B k)→Bool)
    (σ : BulkTape v g c) (price : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    {δ e : Rat} (e0 : 0≤e)

def gateToll (C α ρ δ e : Rat) := 6*δ+288*gateCost C α ρ*e

include price e0 in
theorem gate_upper (read : ∀ b,(Col b).Read B d k ω σ δ e) :
    ((List.finRange U.nonhubSites.length).map (X.gateOld Q I P y z S
      (BulkGauge.state B d k ω) σ B)).sum ≤ gateToll C α ρ δ e := by
  have m := rat_sum_map_le (List.finRange U.nonhubSites.length) _ _
    (fun i _=>X.gate_compare Q I P y z J supply pos S cost base dom α0 rate
      (BulkGauge.state B d k ω) σ i)
  rw [rat_sum_map_sub,
    ←X.gate_score Q I P y z J supply pos S cost base dom α0 rate modest true d k ω σ,
    ←X.gate_score Q I P y z J supply pos S cost base dom α0 rate modest false d k ω σ] at m
  have tol (b : Bool) : Box (scoreOf ((Col b).late B d k ω) σ -
      ((List.finRange U.nonhubSites.length).map (X.gateWeight Q P y z S)).sum)
      (3*δ+144*gateCost C α ρ*e) := by
    rw [←X.gate_estimate Q I P y z J supply pos S cost base dom α0 rate modest b]
    exact (read b).weaken (rat_add_le Rat.le_refl (Rat.mul_le_mul_of_nonneg_right
      (X.gate_cost Q I P y z J supply pos S cost base dom α0 rate modest price b) e0))
  have x := (tol true).2
  have y₀ := (tol false).1
  unfold gateToll
  grind

theorem gate_pair (st : BulkStatus v g) (B : BulkPaint v g c) (f : Edge v) :
    X.skelScore (S.gateProbe Q B I st σ ((aux P).tags st σ) f) =
    ((List.finRange U.nonhubSites.length).map (X.gateOld Q I P f.low f.high S st σ B)).sum+
    ((List.finRange U.nonhubSites.length).map (X.gateOld Q I P f.high f.low S st σ B)).sum := by
  unfold skelScore
  rw [←bulk_map_fin,←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  unfold SeatPlan.gateProbe pairRead
  rw [Rat.mul_add]
  rfl

def gateTests (f : Edge v) :=
  ∀ y z,(y=f.low ∧ z=f.high ∨ y=f.high ∧ z=f.low) →
  ∀ b,(X.gateColumn Q I P y z J supply pos S cost base dom α0 rate modest b).Read B d k ω σ δ e

include price e0 in
theorem gate_pair_upper (f : Edge v)
    (read : X.gateTests Q I P J supply pos S cost base dom α0 rate modest d k ω σ (δ:=δ) (e:=e) f) :
    X.skelScore (S.gateProbe Q B I (BulkGauge.state B d k ω) σ
      ((aux P).tags (BulkGauge.state B d k ω) σ) f) ≤ 2*gateToll C α ρ δ e := by
  rw [X.gate_pair]
  have t := X.gate_upper Q I P f.low f.high J supply pos S cost base dom α0 rate modest d k ω σ
    price e0 (read _ _ (.inl ⟨rfl,rfl⟩))
  have u := X.gate_upper Q I P f.high f.low J supply pos S cost base dom α0 rate modest d k ω σ
    price e0 (read _ _ (.inr ⟨rfl,rfl⟩))
  grind

variable (cap : a≤1) {A : BulkHubOffer B X.hub} (M : BulkSelection A)
    {r' : Nat} {Z : List (Fin v)} (same : A.mask=X.actualPinPool Z r')
    {E ε : Rat} (E0 : 0≤E)
    (profile : ∀ h : X.HostHub,∀ y,Box (A.profile h.val.site y) E)
    (norm : ∀ h : X.HostHub,anchorSum (A.profile h.val.site)=(v:Rat))
    (ε0 : 0≤ε) (link : ∀ z,∀ h : X.HostHub,P.staticSlot h.val.guest z=true →
      J.tested cap z M h δ e ∧ J.fee cap z M h E δ e≤ε)

def oldToll (C α ρ δ e ε : Rat) :=
  2*gateToll C α ρ δ e+48*(2*(ρ⁻¹*α*C*C*ε))

include price e0 E0 profile norm ε0 link in
theorem old_upper (f : Edge v)
    (read : X.gateTests Q I P J supply pos S cost base dom α0 rate modest
      M.d M.k M.ω M.σ (δ:=δ) (e:=e) f) :
    let st := BulkGauge.state B M.d M.k M.ω
    let b := S.gateProbe Q B I st M.σ ((aux P).tags st M.σ) f
    X.skelScore b+X.forecast (M.namedStock same) b ≤ oldToll C α ρ δ e ε := by
  intro st b
  have u0 := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pos)) α0
  have m := X.bank_direct base dom J cap M (J.bounded st M.σ) u0 E0 profile norm e0 ε0 link
    (S.pin_under Q B I st M.σ cost dom supply pos α0 rate f.low f.high)
    (S.pin_under Q B I st M.σ cost dom supply pos α0 rate f.high f.low)
    price same f
  exact rat_add_le (X.gate_pair_upper Q I P J supply pos S cost base dom α0 rate modest
    M.d M.k M.ω M.σ price e0 f read) m.2

end BHPT.AtomPrep.AtomDecomposition.Scaffold
