module
public import BHPT.GateIdeal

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

noncomputable def gateColumn (b : Bool) : BulkColumn v g c where
  count := U.nonhubSites.length
  arity := X.gateWidth
  key := fun i=>Sum.inr (X.skelPair i).1
  coverage := fun L nd Y all=>X.gate_coverage L nd Y (fun i m=>.inl (all i m))
  wires := fun i=>BulkGauge.wires (X.gatePorts Q I P y z b i)
  width := fun i=>by
    rw [BulkGauge.length]
    exact Nat.le_trans (X.gate_width Q I P y z b i) (Nat.le_add_left _ _)
  mixed := true
  reads := X.gate_hit Q I P y z b
  coeff := X.gateCoeff Q I P y z S B b
  cap := gateCap C α ρ v
  cap0 := gate_cap_nonneg (Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt) J.rate.one α0 pos
  small := X.gate_small Q I P y z J supply pos S cost base dom α0 rate modest b

local notation "Col" => gateColumn X Q I P y z J supply pos S cost base dom α0 rate modest

theorem column_far (d : Nat) (sk : d≤X.bound.radius) (reach : d≤r)
    (far : ¬Within (hubIncidence (rosterHome X.hub)) d (.inl z) (.inl y))
    (slot : ∀ i,P.staticSlot i z=true →
      ¬Within (hubIncidence (rosterHome X.hub)) d (.inr i) (.inl z)) (b : Bool) :
    (Col b).Far (rosterHome X.hub) d := X.gate_far Q I P y z d sk reach far slot b

theorem gate_estimate (b : Bool) : (Col b).Estimate B =
    ((List.finRange U.nonhubSites.length).map (X.gateWeight Q P y z S)).sum := by
  unfold BulkColumn.Estimate
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change X.gateWeight Q P y z S i*BulkGauge.gain B (X.gatePorts Q I P y z b i)*
      ((BulkGauge.wires (X.gatePorts Q I P y z b i)).map (BulkWire.prediction B)).prod=_
  rw [Rat.mul_assoc,BulkGauge.exact_mean B _ (fun t h=>
    (X.gate_density Q I P y z J supply pos b i t h).1),Rat.mul_one]

theorem gate_score (b : Bool) (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize B k)→Bool) (σ : BulkTape v g c) :
    scoreOf ((Col b).late B d k ω) σ =
      ((List.finRange U.nonhubSites.length).map fun i => X.gateWeight Q P y z S i*
        BulkGauge.active B (X.gatePorts Q I P y z b i) (BulkGauge.state B d k ω) σ).sum := by
  rw [BulkColumn.late,BulkColumn.score]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change X.gateWeight Q P y z S i*BulkGauge.gain B (X.gatePorts Q I P y z b i)*
    productValue ((BulkGauge.wires (X.gatePorts Q I P y z b i)).map (BulkWire.late B d k ω)) σ=_
  rw [Rat.mul_assoc,BulkGauge.exact_live]

include X in
private theorem gate_total (price : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48) :
    ((List.finRange U.nonhubSites.length).map (gateBill U)).sum≤48*(v*v) := by
  have h := price.sum
  rw [X.sources_split price.off] at h
  change ((List.finRange U.nonhubSites.length).map fun i =>
    sitePrice (U.tariff [.direct]) (U.nonhubSites.get i)).sum ≤ _
  rw [bulk_map_fin]
  omega

theorem gate_cost (price : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48) (b : Bool) :
    (Col b).cost B≤144*gateCost C α ρ := by
  let p := gateCost C α ρ/((v*v:Nat):Rat)
  have p0 : 0≤p := ratio_nonneg (gate_cost_nonneg J.rate.one α0 pos) price.unit_pos
  have loc (i : Fin U.nonhubSites.length) (_ : i∈List.finRange U.nonhubSites.length) :
      ((Col b).coeff i).abs*(((Col b).wires i).length:Rat)*
        (((Col b).wires i).map (BulkWire.allow B)).prod≤(p*3)*(gateBill U i:Rat) := by
    change (X.gateCoeff Q I P y z S B b i).abs*
      ((BulkGauge.wires (X.gatePorts Q I P y z b i)).length:Rat)*
      ((BulkGauge.wires (X.gatePorts Q I P y z b i)).map (BulkWire.allow B)).prod≤_
    rw [BulkGauge.cost,BulkGauge.length,Rat.mul_one]
    have a := X.gate_coeff_price Q I P y z J supply pos S cost base dom α0 rate b i
    let m := X.gateCoeff Q I P y z S B b i
    change Box m ((gateBill U i:Rat)*p) at a
    have ab : m.abs≤(gateBill U i:Rat)*p := by
      unfold Box at a
      by_cases z : 0≤m
      · rw [Rat.abs_of_nonneg z]
        exact a.2
      rw [Rat.abs_of_nonpos (by grind)]
      grind
    have len := Rat.natCast_le_natCast.mpr (X.gate_width Q I P y z b i)
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ab Rat.natCast_nonneg)
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left len (Rat.mul_nonneg Rat.natCast_nonneg p0))
    rw [Rat.natCast_ofNat]
    grind
  have h := rat_sum_map_le _ _ _ loc
  rw [rat_sum_map_scale,←Function.comp_def,←List.map_map,←cast_sum_nat] at h
  have b₀ := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (gate_total X price))
    (Rat.mul_nonneg p0 (show (0:Rat)≤3 by decide))
  refine Rat.le_trans h (Rat.le_trans b₀ ?_)
  rw [Rat.natCast_mul,Rat.natCast_ofNat]
  change gateCost C α ρ/((v*v:Nat):Rat)*3*(48*((v*v:Nat):Rat)) ≤ _
  rw [show gateCost C α ρ/((v*v:Nat):Rat)*3*(48*((v*v:Nat):Rat)) =
      144*(gateCost C α ρ/((v*v:Nat):Rat)*((v*v:Nat):Rat)) by grind,
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr price.unit_pos))]
  exact Rat.le_refl

theorem gate_calibrated (b : Bool) (M : Nat) (few : g≤2*v)
    (fits : ((2*X.gateWidth:Nat):Rat)*(24*gateCost C α ρ)≤(M:Rat)) :
    (Col b).Calibrated M := by
  have width3 : 3≤X.gateWidth := Nat.le_add_left _ _
  have room : ∀ m≤2*X.gateWidth*v,(m:Rat)*gateCap C α ρ v≤(M:Rat) := by
    intro m hm
    have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hm) (Col b).cap0
    rw [Rat.natCast_mul,Rat.mul_assoc] at h
    have nz := Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt))
    apply Rat.le_trans h
    change ((2*X.gateWidth:Nat):Rat)*((v:Rat)*(24*gateCost C α ρ/(v:Rat)))≤_
    rw [Rat.mul_comm (v:Rat),Rat.div_mul_cancel nz]
    exact fits
  refine ⟨show 0<X.gateWidth by omega,room v ?_,room U.nonhubSites.length ?_⟩
  · exact Nat.le_mul_of_pos_left v (by omega)
  · apply Nat.le_trans X.gate_count
    rw [Nat.mul_comm 2 X.gateWidth,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ few

end BHPT.AtomPrep.AtomDecomposition.Scaffold
