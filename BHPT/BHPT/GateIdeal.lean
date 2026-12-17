module
public import BHPT.GateGain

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

noncomputable def gateIdeal (i : Fin g) (x : Fin (F i).order) : Rat :=
  Tariff.signed (D i).newOrder (D i).direct
    (fun t _=>BulkBoard.priceAt R (fun j=>(v:Rat)*(S.law j).forward z y) i t) x

include cost base dom α0 rate in
theorem gate_ideal_price (i : Fin g) (x : Fin (F i).order) :
    0≤gateIdeal y z S i x ∧ gateIdeal y z S i x≤(U.tariff [.direct] i x:Rat)*α := by
  have q := S.pre_anchor_source_bound cost dom α0 rate y z i
  unfold gateIdeal
  constructor
  · rw [Tariff.signed_at]
    apply sum_nonneg
    intro j _
    apply sum_nonneg
    intro t _
    split
    · exact (q j).1
    exact Rat.le_refl
  · refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (direct_subissue base dom i x)) α0)
    exact (Tariff.signed_box _ _ _ _ _ (fun j _ _ _ => by
      have p := (q j)
      change Box _ ((U.fixedTest i [] j:Rat)*α)
      exact ⟨by grind,p.2⟩) x).2

open scoped Classical in
noncomputable def gateWeight (i : Fin U.nonhubSites.length) : Rat :=
  if X.gateOn Q P y z i then
    (((v*v:Nat):Rat))⁻¹*(P.base z*gateIdeal y z S (ticket i).1 (ticket i).2)
  else 0

noncomputable def gateCoeff (B : BulkPaint v g c) (b : Bool) (i : Fin U.nonhubSites.length) : Rat :=
  X.gateWeight Q P y z S i * BulkGauge.gain B (X.gatePorts Q I P y z b i)

def gateCost (C α ρ : Rat) := C*α*(C+ρ⁻¹)^3

theorem gate_cost_nonneg (c1 : 1≤C) (α0 : 0≤α) (pos : 0<ρ) :
    0≤gateCost C α ρ := by
  have c0 : 0≤C := by grind
  exact Rat.mul_nonneg (Rat.mul_nonneg c0 α0)
    (Rat.pow_nonneg (Rat.add_nonneg c0 (Rat.le_of_lt (Rat.inv_pos.mpr pos))))

noncomputable def gateBill (U : AtomDecomposition F K) (i : Fin U.nonhubSites.length) :=
  sitePrice (U.tariff [.direct]) (ticket i)

include J supply pos cost base dom α0 rate in
theorem gate_coeff_price (b : Bool) (i : Fin U.nonhubSites.length) :
    Box (X.gateCoeff Q I P y z S B b i)
      ((gateBill U i:Rat)*(gateCost C α ρ/((v*v:Nat):Rat))) := by
  have vt := Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt
  have inv := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.mul_pos vt vt))
  have w := gate_ideal_price y z S cost base dom α0 rate (ticket i).1 (ticket i).2
  have amt : Box (gateIdeal y z S (ticket i).1 (ticket i).2) ((gateBill U i:Rat)*α) := by
    unfold gateBill sitePrice
    exact ⟨by grind,w.2⟩
  have h := ((show Box (((v*v:Nat):Rat))⁻¹ (((v*v:Nat):Rat))⁻¹ from
    ⟨by grind,Rat.le_refl⟩).mul ((J.rate.base z).mul amt)).mul
        (X.gate_gain Q I P y z J supply pos b i)
  unfold gateCoeff gateWeight
  split
  · rw [Rat.div_def,gateCost]
    exact h.weaken (by grind)
  rw [Rat.zero_mul]
  have q := Rat.mul_nonneg (Rat.natCast_nonneg (a:=gateBill U i))
    (ratio_nonneg (gate_cost_nonneg J.rate.one α0 pos) (Nat.mul_pos vt vt))
  exact ⟨by grind,q⟩

private theorem summand_le (L : List Nat) (i : Nat) (m : i∈L) : i≤L.sum := by
  induction L with
  | nil => simp at m
  | cons x L ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp m with h|h
    · subst i; exact Nat.le_add_right _ _
    exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem gate_bill_cap (modest : U.Modest (U.tariff [.direct]) (24*v))
    (i : Fin U.nonhubSites.length) : gateBill U i≤24*v := by
  have m := (List.mem_filter.mp (ticket_in i)).1
  have a := List.mem_append_left ((U (ticket i).1).newOrder)
    (List.mem_append_left ((U (ticket i).1).hubs.flatMap (U (ticket i).1).pins) m)
  exact Nat.le_trans (summand_le _ _ (List.mem_map.mpr ⟨_,a,rfl⟩)) (modest.row _)

def gateCap (C α ρ : Rat) (v : Nat) := (24*gateCost C α ρ)/(v:Rat)

theorem gate_cap_nonneg (v0 : 0<v) (c1 : 1≤C) (α0 : 0≤α) (pos : 0<ρ) :
    0≤gateCap C α ρ v :=
  ratio_nonneg (Rat.mul_nonneg (by decide) (gate_cost_nonneg c1 α0 pos)) v0

include J supply pos cost base dom α0 rate in
theorem gate_small (modest : U.Modest (U.tariff [.direct]) (24*v))
    (b : Bool) (i : Fin U.nonhubSites.length) :
    Box (X.gateCoeff Q I P y z S B b i) (gateCap C α ρ v) := by
  have v0 := Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt
  have inv := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  apply (X.gate_coeff_price Q I P y z J supply pos S cost base dom α0 rate b i).weaken
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (gate_bill_cap modest i))
    (ratio_nonneg (gate_cost_nonneg J.rate.one α0 pos) (Nat.mul_pos v0 v0)))
  rw [gateCap,Rat.natCast_mul,Rat.natCast_ofNat,Rat.div_def,Rat.natCast_mul,
    Rat.inv_mul_rev,Rat.div_def,
    show 24*(v:Rat)*(gateCost C α ρ*((v:Rat)⁻¹*(v:Rat)⁻¹)) =
      24*gateCost C α ρ*(v:Rat)⁻¹*((v:Rat)*(v:Rat)⁻¹) by grind,inv,Rat.mul_one]
  exact Rat.le_refl

end BHPT.AtomPrep.AtomDecomposition.Scaffold
