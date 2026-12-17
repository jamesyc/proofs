module
public import BHPT.PhysicalSpinePorts

@[expose] public section

/-! Price all skeleton columns by the unchanged, untrimmed one-hop
tariff. The calibration uses each exact site bill; the total charge
does not pay the skeleton multiplicity. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot PinColor
variable {v g K c w : Nat} {F : Family g} {U D : AtomDecomposition F K} (X : U.Scaffold v)
    (P : NativeAnchorPaint v g c) (z : Fin v)
    {B : BulkPaint v g c} {a C s : Rat} {ink : Fin c}
    (J : BulkSnapshot B P ink s C a)
    {L L' : Fin g→Nat} (base : U.Costed w v L) (dom : D.Recrop U)
    (R : D.Expansion) (cost : D.Costed w v L')
    (modest : U.Modest (U.tariff [.direct]) (24*v))

noncomputable def spineIdeal (R : D.Expansion) (i : Fin g) (x : Fin (F i).order) : Rat :=
  Tariff.signed (D i).newOrder (D i).direct (fun t _=>(R.primaryWeight i t:Rat)) x

include base dom cost z in
theorem spine_ideal_price (i : Fin g) (x : Fin (F i).order) :
    Box (spineIdeal R i x) (U.tariff [.direct] i x:Rat) := by
  unfold spineIdeal
  apply Box.weaken _ (Rat.natCast_le_natCast.mpr (direct_subissue base dom i x))
  have p := Tariff.signed_box (D i).newOrder (D i).direct (fun t _ => (R.primaryWeight i t:Rat))
    (U.fixedTest i []) 1 (fun j _ _ _ => by
    have m : (R.primaryWeight i j:Rat)≤(U.fixedTest i [] j:Rat) :=
      Rat.natCast_le_natCast.mpr (primary_priced cost dom R z i j)
    rw [Rat.mul_one]
    have h := Rat.natCast_nonneg (a:=R.primaryWeight i j)
    exact ⟨by grind,m⟩) x
  rw [Rat.mul_one] at p
  exact p

open scoped Classical in
noncomputable def spineWeight (i : Fin U.nonhubSites.length) : Rat :=
  if X.spineOn P z i then
    (((v*v:Nat):Rat))⁻¹*(P.base z*spineIdeal R (ticket i).1 (ticket i).2)
  else 0

noncomputable def spineCoeff (B : BulkPaint v g c) (b : Bool) (i : Fin U.nonhubSites.length) : Rat :=
  X.spineWeight P z R i * BulkGauge.gain B (X.spinePorts P z b i)

include J base dom cost in
theorem spine_coeff_price (b : Bool) (i : Fin U.nonhubSites.length) :
    Box (X.spineCoeff P z R B b i)
      ((gateBill U i:Rat)*(C^4/((v*v:Nat):Rat))) := by
  have vt := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
  have inv := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.mul_pos vt vt))
  have amt : Box (spineIdeal R (ticket i).1 (ticket i).2) (gateBill U i:Rat) :=
    spine_ideal_price z base dom R cost (ticket i).1 (ticket i).2
  have h := ((show Box (((v*v:Nat):Rat))⁻¹ (((v*v:Nat):Rat))⁻¹ from
    ⟨by grind,Rat.le_refl⟩).mul ((J.rate.base z).mul amt)).mul (X.spine_gain P z J b i)
  unfold spineCoeff spineWeight
  split
  · rw [Rat.div_def]
    exact h.weaken (by grind)
  rw [Rat.zero_mul]
  have q := Rat.mul_nonneg (Rat.natCast_nonneg (a:=gateBill U i))
    (ratio_nonneg (Rat.pow_nonneg (n:=4) J.rate.C0) (Nat.mul_pos vt vt))
  exact ⟨by grind,q⟩

include J base dom cost modest in
theorem spine_small (b : Bool) (i : Fin U.nonhubSites.length) :
    Box (X.spineCoeff P z R B b i) (24*C^4/(v:Rat)) := by
  have v0 := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
  have inv := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  apply (X.spine_coeff_price P z J base dom R cost b i).weaken
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (gate_bill_cap modest i))
    (ratio_nonneg (Rat.pow_nonneg J.rate.C0) (Nat.mul_pos v0 v0)))
  rw [Rat.natCast_mul,Rat.natCast_ofNat,Rat.div_def,Rat.natCast_mul,
    Rat.inv_mul_rev,Rat.div_def,show 24*(v:Rat)*(C^4*((v:Rat)⁻¹*(v:Rat)⁻¹)) =
      24*C^4*(v:Rat)⁻¹*((v:Rat)*(v:Rat)⁻¹) by grind,inv,Rat.mul_one]
  exact Rat.le_refl

noncomputable def spineColumn (b : Bool) : BulkColumn v g c where
  count := U.nonhubSites.length
  arity := X.gateWidth
  key := fun i=>Sum.inr (X.skelPair i).1
  coverage := fun L nd Y all=>X.gate_coverage L nd Y (fun i m=>.inl (all i m))
  wires := fun i=>BulkGauge.wires (X.spinePorts P z b i)
  width := fun i=>by
    rw [BulkGauge.length]
    exact Nat.le_trans (X.spine_width P z b i) (Nat.le_add_left _ _)
  mixed := true
  reads := X.spine_hit P z b
  coeff := X.spineCoeff P z R B b
  cap := (24*C^4/(v:Rat))
  cap0 := ratio_nonneg (Rat.mul_nonneg (by decide) (Rat.pow_nonneg J.rate.C0))
    (Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt)
  small := X.spine_small P z J base dom R cost modest b

local notation "Col" => spineColumn X P z J base dom R cost modest

theorem spine_column_far (d : Nat) (sk : d≤X.bound.radius)
    (slot : ∀ i,P.staticSlot i z=true →
      ¬Within (hubIncidence (rosterHome X.hub)) d (.inr i) (.inl z)) (b : Bool) :
    (Col b).Far (rosterHome X.hub) d := X.spine_far P z d sk slot b

theorem spine_estimate (b : Bool) : (Col b).Estimate B =
    ((List.finRange U.nonhubSites.length).map (X.spineWeight P z R)).sum := by
  unfold BulkColumn.Estimate
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change X.spineWeight P z R i*BulkGauge.gain B (X.spinePorts P z b i)*
      ((BulkGauge.wires (X.spinePorts P z b i)).map (BulkWire.prediction B)).prod=_
  rw [Rat.mul_assoc,BulkGauge.exact_mean B _ (fun t h=>
    (X.spine_density P z J b i t h).1),Rat.mul_one]

theorem spine_score (b : Bool) (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize B k)→Bool) (σ : BulkTape v g c) :
    scoreOf ((Col b).late B d k ω) σ =
      ((List.finRange U.nonhubSites.length).map fun i => X.spineWeight P z R i*
        BulkGauge.active B (X.spinePorts P z b i) (BulkGauge.state B d k ω) σ).sum := by
  rw [BulkColumn.late,BulkColumn.score]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change X.spineWeight P z R i*BulkGauge.gain B (X.spinePorts P z b i)*
    productValue ((BulkGauge.wires (X.spinePorts P z b i)).map (BulkWire.late B d k ω)) σ=_
  rw [Rat.mul_assoc,BulkGauge.exact_live]

include X in
private theorem spine_total (price : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48) :
    ((List.finRange U.nonhubSites.length).map (gateBill U)).sum≤48*(v*v) := by
  have h := price.sum
  rw [X.sources_split price.off] at h
  change ((List.finRange U.nonhubSites.length).map fun i =>
    sitePrice (U.tariff [.direct]) (U.nonhubSites.get i)).sum ≤ _
  rw [bulk_map_fin]
  omega

theorem spine_cost (price : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48) (b : Bool) :
    (Col b).cost B≤144*C^4 := by
  let p := C^4/((v*v:Nat):Rat)
  have p0 : 0≤p := ratio_nonneg (Rat.pow_nonneg J.rate.C0) price.unit_pos
  have loc (i : Fin U.nonhubSites.length) (_ : i∈List.finRange U.nonhubSites.length) :
      ((Col b).coeff i).abs*(((Col b).wires i).length:Rat)*
        (((Col b).wires i).map (BulkWire.allow B)).prod≤(p*3)*(gateBill U i:Rat) := by
    change (X.spineCoeff P z R B b i).abs*
      ((BulkGauge.wires (X.spinePorts P z b i)).length:Rat)*
      ((BulkGauge.wires (X.spinePorts P z b i)).map (BulkWire.allow B)).prod≤_
    rw [BulkGauge.cost,BulkGauge.length,Rat.mul_one]
    have a := X.spine_coeff_price P z J base dom R cost b i
    let m := X.spineCoeff P z R B b i
    change Box m ((gateBill U i:Rat)*p) at a
    have ab : m.abs≤(gateBill U i:Rat)*p := by
      unfold Box at a
      by_cases z : 0≤m
      · rw [Rat.abs_of_nonneg z]
        exact a.2
      rw [Rat.abs_of_nonpos (by grind)]
      grind
    have len := Rat.natCast_le_natCast.mpr (X.spine_width P z b i)
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ab Rat.natCast_nonneg)
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left len (Rat.mul_nonneg Rat.natCast_nonneg p0))
    rw [Rat.natCast_ofNat]
    grind
  have h := rat_sum_map_le _ _ _ loc
  rw [rat_sum_map_scale,←Function.comp_def,←List.map_map,←cast_sum_nat] at h
  have b₀ := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (spine_total X price))
    (Rat.mul_nonneg p0 (show (0:Rat)≤3 by decide))
  refine Rat.le_trans h (Rat.le_trans b₀ ?_)
  rw [Rat.natCast_mul,Rat.natCast_ofNat]
  change C^4/((v*v:Nat):Rat)*3*(48*((v*v:Nat):Rat)) ≤ _
  rw [show C^4/((v*v:Nat):Rat)*3*(48*((v*v:Nat):Rat)) =
      144*(C^4/((v*v:Nat):Rat)*((v*v:Nat):Rat)) by grind,
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr price.unit_pos))]
  exact Rat.le_refl

theorem spine_calibrated (b : Bool) (M : Nat) (few : g≤2*v)
    (fits : ((2*X.gateWidth:Nat):Rat)*(24*C^4)≤(M:Rat)) :
    (Col b).Calibrated M := by
  have width3 : 3≤X.gateWidth := Nat.le_add_left _ _
  have room : ∀ m≤2*X.gateWidth*v,(m:Rat)*(24*C^4/(v:Rat))≤(M:Rat) := by
    intro m hm
    have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hm) (Col b).cap0
    rw [Rat.natCast_mul,Rat.mul_assoc] at h
    have nz := Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt))
    apply Rat.le_trans h
    change ((2*X.gateWidth:Nat):Rat)*((v:Rat)*(24*C^4/(v:Rat)))≤_
    rw [Rat.mul_comm (v:Rat),Rat.div_mul_cancel nz]
    exact fits
  refine ⟨show 0<X.gateWidth by omega,room v ?_,room U.nonhubSites.length ?_⟩
  · exact Nat.le_mul_of_pos_left v (by omega)
  · apply Nat.le_trans X.gate_count
    rw [Nat.mul_comm 2 X.gateWidth,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ few

end BHPT.AtomPrep.AtomDecomposition.Scaffold
