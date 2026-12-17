module
public import BHPT.PathCaseAPairPinPaint

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge PinColor Coins Nibble Decomp PathCase.PTilt
variable {g K v n w E c d r : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (X : U.Scaffold v) {limit : Fin g→Nat}
    (cost : D.Costed w v limit) (within : ∀ i,(F i).order≤v) (S : SeatPlan R v)
    (dom : D.Recrop U)
    {δ M : Rat} {V : LoadProfile v} (J : RosterJointBook X.hub n E δ M V)
    {I₀ : Input v} (C₀ : PathJointBook J I₀)
    (δ0 : 0<δ/2) (δ1 : δ/2≤1) (M1 : 1≤M+δ/2)
    (regular : J.RegularSources)
    (law : ∀ a,S.law a=C₀.cutLaw I₀.positive δ0 δ1 M1 (R.pinType X a))
    {P : BulkPaint v g c} {A : BulkHubOffer P X.hub} (M₀ : BulkSelection A)
    {home : List (HubPlacement v g)} (Q : BulkGround (rosterHome home) d) (I : BulkInk c)
    {Z : List (Fin v)} (same : A.mask=X.actualPinPool Z r)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (cap : Rat) (cap0 : 0≤cap)
    (small : ∀ y z,∀ h∈X.hub,Box (X.oppositeCoeff (P:=P) Q I S y z h) cap)
    {α ρ : Rat} (supply : InkSupply P I Q ρ) (pos : 0<ρ) (α0 : 0≤α) (rate : (v:Rat)*S.p≤α)
    (profile : A.profile=J.pin.O)

include cost within dom law regular supply pos α0 rate profile in
theorem path_native_pin_projection (f : Edge v) (η e : Rat) (M0 : 0≤M) (ζ0 : 0≤M₀.ζ)
    (reads : ∀ y z,(y=f.low ∧ z=f.high ∨ y=f.high ∧ z=f.low) →
      (X.physicalPinColumn (A:=A) Q I S D₀ degree cap cap0 small y z).Read P M₀.d M₀.k M₀.ω M₀.σ η e) :
    (v:Rat)^2*X.forecast (M₀.namedStock same)
      (S.pairProbe Q P I (BulkGauge.state P M₀.d M₀.k M₀.ω) M₀.σ f) -
      (X.pinSlice S f.low f.high+X.pinSlice S f.high f.low) ≤
    M₀.ζ*S.pairTarget f+(1+M₀.ζ)*(2*(J.badGuests.length:Rat)*(v:Rat)*(M*α))+
      (v:Rat)^2*(X.pinPaintToll (A:=A) Q I S D₀ degree cap cap0 small η e f.low f.high+
        X.pinPaintToll (A:=A) Q I S D₀ degree cap cap0 small η e f.high f.low) := by
  classical
  let Δ : X.HostHub→Fin v→Rat := fun h _=>if h.val.guest∈J.badGuests then M else 0
  have Δ0 (h : X.HostHub) (z : Fin v) : 0≤Δ h z := by
    unfold Δ
    split
    · exact M0
    · exact Rat.le_refl
  have law' (h : X.HostHub) (a : Fin D.jobs.length) (z : Fin v) (held : R.Held X a h) :
      A.profile h.val.site z≤(S.law a).first z+Δ h z := by
    rw [profile]
    exact X.path_pin_first S J C₀ δ0 δ1 M1 regular law h a z held
  have pay := X.physical_pin_slice_of_receipts M₀ Q S same I D₀ degree cap cap0 small f η e Δ law' Δ0
    (fun y z i x=>(S.pin_under Q P I (BulkGauge.state P M₀.d M₀.k M₀.ω) M₀.σ cost dom
      supply pos α0 rate y z i x).1)
    (fun y h _ clear=>Rat.ne_of_gt (Rat.not_le.mp (fun a=>Rat.not_le.mpr pos
      (Rat.le_trans (supply.fresh h.guest y (clear.1 _ (List.mem_cons_self ..)) _ (.inl rfl)) a))))
    (X.pin_center_weight_nonneg (A:=A) Q S)
    (reads _ _ (.inl ⟨rfl,rfl⟩)) (reads _ _ (.inr ⟨rfl,rfl⟩))
  have lead := Rat.mul_le_mul_of_nonneg_left (X.pin_slice_le_target S f) ζ0
  have clip := Rat.mul_le_mul_of_nonneg_left (rat_add_le
    (X.path_pin_drift_cap cost within S J.badGuests M M0 f.low f.high α α0 rate)
    (X.path_pin_drift_cap cost within S J.badGuests M M0 f.high f.low α α0 rate)) M₀.z
  change (1+M₀.ζ)*(X.pinDriftBill Δ S f.low f.high+X.pinDriftBill Δ S f.high f.low)≤_ at clip
  grind

end BHPT.AtomPrep.AtomDecomposition.Scaffold
