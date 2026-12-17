module
public import BHPT.PhysicalPinMass

@[expose] public section
/-! Charge the suppressed base using the allowance of the *winning*
pin wire. Its intensity cancels the potentially small fibre. The
least fibre q survives only in the dyadic discretization term. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot PinColor
variable {v g K c r n w t : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (X : U.Scaffold v) (J : TipBook R X n)
    (Q : BulkGround (rosterHome X.hub) r) (I : BulkInk c) (P : NativeAnchorPaint v g c)
    {B : BulkPaint v g c} {a C s ρ : Rat} {ink : Fin c}
    (H : BulkSnapshot B P ink s C a)
    (supply : InkSupply B I Q ρ) (pos : 0<ρ)
    {L L' : Fin g→Nat} (cost : D.Costed w v L) (base : U.Costed t v L')
    (dom : D.Recrop U) {α : Rat} (α0 : 0≤α) (rate : (v:Rat)*J.seat.p≤α)
    {A : BulkHubOffer B X.hub} (M : BulkSelection A)
    {r' : Nat} {Z : List (Fin v)} (same : A.mask=X.actualPinPool Z r')
    (q : Nat) (low : ∀ h∈X.hub,v≤q*h.pins)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (cap : Rat) (cap0 : 0≤cap)
    (small : ∀ y z,∀ h∈X.hub,Box (X.oppositeCoeff (P:=B) Q I J.seat y z h) cap)
    (y z : Fin v)
local notation "PinCol" => X.physicalPinColumn (A:=A) Q I J.seat D₀ degree cap cap0 small y z

private theorem pin_cost_scalar {u l m n p t b : Rat}
    (u0 : 0≤u) (l0 : 0≤l) (m0 : 0≤m) (n0 : 0≤n) (t0 : 0≤t)
    (ratio : n≤b) (bound : m*t≤p) :
    (u*(l*m)*n).abs*2*t≤(2*b*u*p)*l := by
  rw [Rat.abs_of_nonneg (Rat.mul_nonneg (Rat.mul_nonneg u0 (Rat.mul_nonneg l0 m0)) n0)]
  have a := Rat.mul_le_mul_of_nonneg_left ratio
    (Rat.mul_nonneg (Rat.mul_nonneg u0 (Rat.mul_nonneg l0 m0)) t0)
  have b0 := Rat.le_trans n0 ratio
  have h := Rat.mul_le_mul_of_nonneg_left bound
    (Rat.mul_nonneg (Rat.mul_nonneg b0 u0) l0)
  grind

include supply pos in
theorem pin_cost_term (i : Fin X.hub.length) :
    let col := PinCol
    (col.coeff i).abs*((col.wires i).length:Rat)*
      ((col.wires i).map (BulkWire.allow B)).prod ≤
    (2*ρ⁻¹*(v:Rat)⁻¹*A.price)*X.plainPinMass J.seat ⟨X.hub.get i,List.get_mem X.hub i⟩ z y := by
  classical
  intro col
  let h := X.hub.get i
  have m := List.get_mem X.hub i
  let d := X.oppositeCoeff (P:=B) Q I J.seat y z h
  have n := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0))
  have am := X.pinJobs_nonneg J z y ⟨h,m⟩
  have u := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
    (show (0:Rat)≤2 by decide) (Rat.le_of_lt (Rat.inv_pos.mpr pos))) n) A.price0
  by_cases eq : d=0
  · change d.abs*_ * _ ≤ _
    rw [eq,Rat.abs_zero,Rat.zero_mul,Rat.zero_mul]
    exact Rat.mul_nonneg u am
  · have live : Q.common h.guest [y] := by
      apply Classical.byContradiction
      intro no
      apply eq
      simp [d,oppositeCoeff,no]
    have path : col.wires i=[BulkWinner.wire h z I.ordinarySlot,oppositeSlotWire I.ordinarySlot h y] :=
      ite_eq_right eq
    rw [path]
    simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,Rat.mul_one]
    change d.abs*2*(BulkWire.allow B (BulkWinner.wire h z I.ordinarySlot)*1) ≤ _
    rw [Rat.mul_one]
    unfold d
    rw [oppositeCoeff,dite_eq_left m,ite_eq_left live]
    have q := X.pin_live_slot Q I supply pos h.guest y live
    exact pin_cost_scalar n am
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (A.active h m))))
      (Rat.le_of_lt q.1) (BulkWire.allow_nonneg _ _) q.2 (A.one h m z I.ordinarySlot)

include supply pos cost α0 rate in
theorem pin_actual_cost : (PinCol).cost B≤
    (2*ρ⁻¹*(v:Rat)⁻¹*A.price)*((g:Rat)*(v:Rat)*α) := by
  classical
  have u := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (show (0:Rat)≤2 by decide)
    (Rat.le_of_lt (Rat.inv_pos.mpr pos)))
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0)))) A.price0
  refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_left (X.pinJobs_all J cost α0 rate z y) u)
  let f (h : HubPlacement v g) : Rat := if m : h∈X.hub then
    X.plainPinMass J.seat ⟨h,m⟩ z y else 0
  have eq : (X.hub.attach.map fun h=>X.plainPinMass J.seat h z y) = X.hub.map f := by
    rw [←List.attach_map_val (l:=X.hub) (f:=f)]
    apply List.map_congr_left
    intro h _
    simp [f,h.property]
  rw [eq,←bulk_map_fin,←rat_sum_map_scale]
  unfold BulkColumn.cost
  apply rat_sum_map_le
  intro i _
  have b := X.pin_cost_term J Q I supply pos (A:=A) D₀ degree cap cap0 small y z i
  have eq : f (X.hub.get i)=X.plainPinMass J.seat ⟨X.hub.get i,List.get_mem _ _⟩ z y := by
    unfold f
    exact dite_eq_left (List.get_mem _ _)
  rw [eq]
  exact b

include low in
theorem nominal_bound (offer : BulkHubOffer B X.hub) (h : X.HostHub) :
    X.pinCenterWeight Q J.seat y z h ≤
      ((v:Rat)⁻¹*((q:Rat)/(v:Rat)))*X.plainPinMass J.seat h z y := by
  have l := Rat.natCast_le_natCast.mpr (low h.val h.property)
  rw [Rat.natCast_mul] at l
  have hp := Rat.natCast_pos.mpr (offer.active _ h.property)
  have vp := Rat.natCast_pos.mpr J.v0
  have cap : (h.val.pins:Rat)⁻¹≤(q:Rat)/(v:Rat) := by
    have u := Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt (Rat.inv_pos.mpr hp))
    rw [Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt hp),Rat.mul_one,Rat.mul_comm] at u
    apply Rat.le_of_mul_le_mul_right _ vp
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt vp)]
  have k := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr vp)) (X.pinJobs_nonneg J z y h)
  have u := Rat.mul_le_mul_of_nonneg_left cap k
  have b := Rat.mul_nonneg k (Rat.le_of_lt (Rat.inv_pos.mpr hp))
  unfold pinCenterWeight
  split <;> grind

include low cost α0 rate in
theorem pin_dyadic (offer : BulkHubOffer B X.hub) :
    (X.hub.attach.map fun h => X.pinCenterWeight Q J.seat y z h *
      (1/((2^B.rounds:Nat):Rat))).sum ≤
       (1/((2^B.rounds:Nat):Rat))*(((v:Rat)⁻¹*((q:Rat)/(v:Rat)))*((g:Rat)*(v:Rat)*α)) := by
  have u := ratio_nonneg (show (0:Rat)≤1 by decide) (Nat.pow_pos (n:=B.rounds) (by decide : 0<2))
  have a := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0)))
    (ratio_nonneg (Rat.natCast_nonneg (a:=q)) J.v0)
  refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left
    (X.pinJobs_all J cost α0 rate z y) a) u)
  rw [←rat_sum_map_scale,←rat_sum_map_scale]
  apply rat_sum_map_le
  intro h _
  rw [Rat.mul_comm]
  exact Rat.mul_le_mul_of_nonneg_left (X.nominal_bound J Q q low y z offer h) u

def hubToll (B : BulkPaint v g c) (A : BulkHubOffer B X.hub) (q : Nat)
    (ρ α δ e : Rat) : Rat :=
  3*δ+(2*ρ⁻¹*(B.bank.scale*A.upper)*((g:Rat)/(v:Rat))*α)*e +
    (1/((2^B.rounds:Nat):Rat))*((q:Rat)*((g:Rat)/(v:Rat))*α)

private theorem normalize_fee {b g v k a : Rat} (v0 : 0<v) :
    b*v⁻¹*(k/v)*(g*v*a) = b*k*(g/v)*a := by
  simp only [Rat.div_def]
  calc
    _ = (b*k*(g*v⁻¹)*a)*(v*v⁻¹) := by grind
    _ = _ := by rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt v0),Rat.mul_one]

include supply pos cost α0 rate low in
theorem pin_paint_toll {δ e : Rat} (e0 : 0≤e) :
    X.pinPaintToll (A:=A) Q I J.seat D₀ degree cap cap0 small δ e y z ≤
      X.hubToll B A q ρ α δ e := by
  have u := X.pin_actual_cost J Q I supply pos cost α0 rate
    (A:=A) D₀ degree cap cap0 small y z
  have h := X.pin_dyadic J Q cost α0 rate q low y z A
  have vp := Rat.natCast_pos.mpr J.v0
  rw [BulkHubOffer.price,normalize_fee vp] at u
  have eq := normalize_fee (b:=1) (g:=(g:Rat)) (k:=(q:Rat)) (a:=α) vp
  rw [Rat.one_mul,Rat.one_mul] at eq
  rw [eq] at h
  exact rat_add_le (rat_add_le Rat.le_refl (Rat.mul_le_mul_of_nonneg_right u e0)) h

end BHPT.AtomPrep.AtomDecomposition.Scaffold
