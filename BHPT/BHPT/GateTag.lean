module
public import BHPT.GateColumn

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


variable (st : BulkStatus v g) (σ : BulkTape v g c)

theorem fare_factored (i : Fin g) (x : Fin (F i).order) (T : AnchorTags v g) :
    directFare D T z (BulkBoard.preAnchorArrivalFare Q B I st σ S y z) i x =
    (T.base z*T.slot i z*postedSlot B I.ordinarySlot Q st σ i y)*gateIdeal y z S i x := by
  unfold directFare gateIdeal
  rw [←Tariff.signed_factor (g:=fun _=>T.base z*T.slot i z*postedSlot B I.ordinarySlot Q st σ i y)]
  simp only [baseFare,BulkBoard.preAnchorArrivalFare,Rat.mul_assoc]

include J in
theorem gate_edge_active (p : Fin v) (ne : z≠p) (on : P.queryEdge z p=true) :
    ((aux P).tags st σ).direct p z =
      rawFactor B st σ (physicalPort (Edge.ofDistinct z p ne)) P.directColor := by
  rw [NativeAnchorPaint.queryEdge,dite_eq_left ne] at on
  rw [(aux P).direct_symmetric _ _ p z]
  simp only [NativeAnchorPaint.tags,dite_eq_left ne]
  rw [ite_eq_left (show (aux P).staticEdge (Edge.ofDistinct z p ne)=true from on)]
  simp only [aux,NativeAnchorPaint.withInverseDensities,rawFactor,J.density,BulkSlice.BulkPaintRead,J.stocks,Rat.div_def]
  rw [Rat.mul_comm]

theorem gate_edge_off (p : Fin v) (off : ¬P.queryEdge z p=true) :
    ((aux P).tags st σ).direct p z=0 := by
  rw [(aux P).direct_symmetric _ _ p z]
  by_cases e : z≠p
  · rw [NativeAnchorPaint.queryEdge,dite_eq_left e] at off
    simp only [NativeAnchorPaint.tags,dite_eq_left e]
    rw [ite_eq_right (show ¬(aux P).staticEdge (Edge.ofDistinct z p e)=true from off)]
  simp [NativeAnchorPaint.tags,e]

include J in
theorem gate_slot_active (i : Fin g) (on : P.staticSlot i z=true) :
    ((aux P).tags st σ).slot i z =
      rawFactor B st σ (guestSlotPort i z) P.slotColor := by
  simp only [NativeAnchorPaint.tags]
  rw [ite_eq_left (show (aux P).staticSlot i z=true from on)]
  simp only [aux,NativeAnchorPaint.withInverseDensities,rawFactor,J.density,BulkSlice.BulkPaintRead,J.stocks,Rat.div_def]
  rw [Rat.mul_comm]

noncomputable def gateOld (B : BulkPaint v g c) (i : Fin U.nonhubSites.length) :=
  (((v*v:Nat):Rat))⁻¹*directFareRead D ((aux P).tags st σ) z
    (BulkBoard.preAnchorArrivalFare Q B I st σ S y z)
    (ticket i).1 (ticket i).2 (X.skelPair i).2

private theorem gate_factor_calc (r b l m n t : Rat) :
    r*((b-1)*(l*m*n*t)) ≤ r*(l*t)*(m*(n*b)) - r*(l*t)*(m*n) := by
  grind

include J supply pos cost base dom α0 rate in
theorem gate_compare (i : Fin U.nonhubSites.length) :
    X.gateOld Q I P y z S st σ B i ≤
      X.gateWeight Q P y z S i*BulkGauge.active B (X.gatePorts Q I P y z true i) st σ -
      X.gateWeight Q P y z S i*BulkGauge.active B (X.gatePorts Q I P y z false i) st σ := by
  classical
  rw [gateOld,directFareRead,X.fare_factored]
  change (((v*v:Nat):Rat))⁻¹*((((aux P).tags st σ).direct (X.skelPair i).2 z-1)*
    (P.base z*((aux P).tags st σ).slot (X.skelPair i).1 z*
    postedSlot B I.ordinarySlot Q st σ (X.skelPair i).1 y*gateIdeal y z S (ticket i).1 (ticket i).2)) ≤ _
  by_cases h : X.gateOn Q P y z i
  · have ne := X.gate_ne Q P y z h
    rw [gate_edge_active P z J st σ _ ne h.2.2,gate_slot_active P z J st σ _ h.1]
    simp only [gateWeight,gatePorts,dite_eq_left h,ite_eq_left h,postedSlot,ite_eq_left h.2.1,
      slotFactor,BulkGauge.active,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      Bool.false_eq_true,ite_false,ite_true,Rat.mul_one]
    exact gate_factor_calc _ _ _ _ _ _
  simp only [gateWeight,ite_eq_right h,Rat.zero_mul,show (0:Rat)-0=0 by grind]
  by_cases off : P.staticSlot (X.skelPair i).1 z=true
  · by_cases openY : Q.common (X.skelPair i).1 [y]
    · have ed : ¬P.queryEdge z (X.skelPair i).2=true := fun edge => h ⟨off,openY,edge⟩
      rw [gate_edge_off P z st σ _ ed]
      have v0 := Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt
      have bd := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr
        (Rat.natCast_pos.mpr (Nat.mul_pos v0 v0)))) (Rat.mul_nonneg
          (Rat.mul_nonneg (Rat.mul_nonneg (J.base z)
            ((J.bounded st σ).slot (X.skelPair i).1 z).1)
            (SeatPlan.posted_slot_bound Q B I st σ supply pos (X.skelPair i).1 y).1)
          (gate_ideal_price y z S cost base dom α0 rate (ticket i).1 (ticket i).2).1)
      grind
    simp [postedSlot,openY,Rat.mul_zero,Rat.zero_mul]
  rw [(aux P).slot_zero_fixed st σ _ _ (Bool.eq_false_iff.mpr off)]
  simp only [Rat.mul_zero,Rat.zero_mul]
  exact Rat.le_refl

end BHPT.AtomPrep.AtomDecomposition.Scaffold
