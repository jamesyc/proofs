module
public import BHPT.AtomBulkFinishShorePin

@[expose] public section

/-! # Nonnegative fixed-host pressure with unequal protections

Only a pointwise upper bound is needed for this pressure. We do not
replace the true quota by its nominal value in a signed estimate.
-/
namespace BHPT.AtomPrep.PinMerge.BulkHubPrice
open Coins Nibble PinColor Binary
variable {v g c : Nat} {H : List (HubPlacement v g)} {P : BulkPaint v g c}

private theorem inverse_pair_order (a b : Nat) (pos : 0<a) (u : a≤b) :
    (b:Rat)⁻¹≤(a:Rat)⁻¹ := by
  have x := Rat.natCast_pos.mpr pos
  have z := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le pos u)
  have q := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr u)
    (Rat.le_of_lt (Rat.inv_pos.mpr z))
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt z)] at q
  have r := Rat.mul_le_mul_of_nonneg_left q (Rat.le_of_lt (Rat.inv_pos.mpr x))
  rw [←Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt x),Rat.one_mul,Rat.mul_one] at r
  exact r

variable (W : BulkHubPrice H) (A : BulkHubOffer P H)
    (D : Nat) (degree : ∀ x,(rosterIncidence H x).length≤D) (tag : Fin c) (y : Fin v)
    (nn : ∀ h∈H,0≤W.weight h)

include nn in
theorem estimate_shore (p q : Rat) (keep : P.keepRate=shoreKeep p q) (p1 : p≤1) (q0 : 0≤q) (q1 : q≤1) :
    let C := W.column A.order A.unique D degree tag y
    C.Estimate P≤C.cost P := by
  intro C
  unfold BulkColumn.Estimate BulkColumn.cost
  apply rat_sum_map_le
  intro i _
  have co : 0≤C.coeff i := W.nonnegative A D degree tag y nn i
  have b := Rat.mul_le_mul_of_nonneg_left
    (BulkWinner.mean_le_shore P (H.get i) y tag p q keep p1 q0 q1) co
  have path : C.wires i=[BulkWinner.wire (H.get i) y tag] := rfl
  rw [path,Rat.abs_of_nonneg co]
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,Rat.mul_one]
  change C.coeff i * _ ≤ C.coeff i * (1:Rat) * _
  rw [Rat.mul_one]
  exact b

include nn in
theorem pressure_shore (p q : Rat) (keep : P.keepRate=shoreKeep p q) (p1 : p≤1) (q0 : 0≤q) (q1 : q≤1)
    (δ e : Rat) (e0 : 0≤e)
    (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c)
    (quota : ∀ h∈H,h.pins≤P.bank.selectedHubCount P.rounds d k (rosterHubTest h) ω)
    (receipt : let C := W.column A.order A.unique D degree tag y
      Box (scoreOf (C.late P d k ω) σ-C.Estimate P) (3*δ+C.cost P*e)) :
    (H.map fun h =>
      W.weight h * indicator ((nativeHubSelectedCopies P.bank P.rounds d k ω h).any fun j =>
        decide ((P.bank.fiberName (rosterHome H) A.named P.rounds k j).tip=y)) *
      ((nativeHubSelectedCopies P.bank P.rounds d k ω h).length:Rat)⁻¹).sum≤
      (v:Rat)*(3*δ)+(1+e)*(A.price*(H.map W.weight).sum) := by
  let C := W.column A.order A.unique D degree tag y
  let R := A.price*(H.map W.weight).sum
  have b : C.Estimate P≤C.cost P := W.estimate_shore A D degree tag y nn p q keep p1 q0 q1
  have f : C.cost P≤(v:Rat)⁻¹*R := W.cost A D degree tag y nn
  have t : scoreOf (C.late P d k ω) σ-C.Estimate P≤3*δ+C.cost P*e := receipt.2
  have upper : scoreOf (C.late P d k ω) σ≤3*δ+(v:Rat)⁻¹*((1+e)*R) := by
    have val := Rat.mul_le_mul_of_nonneg_right f e0
    grind
  have vPos := Rat.natCast_pos.mpr A.order
  have final := Rat.mul_le_mul_of_nonneg_left upper (Rat.le_of_lt vPos)
  unfold C at final
  rw [W.score,Rat.mul_add,←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt vPos),
    Rat.one_mul,←Rat.mul_assoc (v:Rat) (v:Rat)⁻¹,Rat.mul_inv_cancel _ (Rat.ne_of_gt vPos),
    Rat.one_mul] at final
  apply Rat.le_trans _ final
  apply rat_sum_map_le
  intro h m
  let w := (nativeHubSelectedCopies P.bank P.rounds d k ω h).length
  have q : h.pins≤w := by
    unfold w
    rw [native_hub_selected_copies_length]
    exact quota h m
  have z := Rat.mul_le_mul_of_nonneg_left (inverse_pair_order _ _ (A.active h m) q)
    (Rat.mul_nonneg (nn h m) (BulkWinner.nonnegative P d k ω h y))
  rw [←BulkWinner.at_tip P d k ω (rosterHome H) A.named]
  rw [Rat.mul_assoc (W.weight h) (h.pins:Rat)⁻¹,
    Rat.mul_comm (h.pins:Rat)⁻¹,←Rat.mul_assoc (W.weight h) (BulkWinner.occupied P d k ω h y) (h.pins:Rat)⁻¹]
  exact z

end BHPT.AtomPrep.PinMerge.BulkHubPrice
