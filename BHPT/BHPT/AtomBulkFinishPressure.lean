module
public import BHPT.AtomBulkFinishRoster

@[expose] public section

/-! # Nonnegative post-merge source pressure

The pressure budget is deterministic before sampling. It includes
permitted profile, genuine root weights and quota. The final bound
prices the true without-replacement mean on the entire selected
fibre. A column receipt is obtained in `bulk_exposure_at_cutoff`.
-/

namespace BHPT.AtomPrep.PinMerge.BulkHubPrice
open Coins Nibble PinColor Binary
variable {v g c : Nat} {H : List (HubPlacement v g)} {P : BulkPaint v g c}

private theorem inverse_order (a b : Nat) (pos : 0<a) (u : a≤b) :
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
theorem nonnegative (i : Fin H.length) :
    0≤(W.column A.order A.unique D degree tag y).coeff i :=
  Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr A.order)))
    (Rat.mul_nonneg (nn _ (List.get_mem H i))
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (A.active _ (List.get_mem H i))))))

include nn in
theorem estimate (p : Rat) (keep : P.keepRate=fun _ => p) (p0 : 0≤p) (p1 : p≤1) :
    let C := W.column A.order A.unique D degree tag y
    C.Estimate P≤C.cost P := by
  intro C
  unfold BulkColumn.Estimate BulkColumn.cost
  apply rat_sum_map_le
  intro i _
  have co : 0≤C.coeff i := W.nonnegative A D degree tag y nn i
  have b := Rat.mul_le_mul_of_nonneg_left
    (BulkWinner.mean_le P (H.get i) y tag p keep p0 p1) co
  have path : C.wires i=[BulkWinner.wire (H.get i) y tag] := rfl
  rw [path,Rat.abs_of_nonneg co]
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,Rat.mul_one]
  change C.coeff i * _ ≤ C.coeff i * (1:Rat) * _
  rw [Rat.mul_one]
  exact b

include nn in
theorem cost :
    (W.column A.order A.unique D degree tag y).cost P≤
      (v:Rat)⁻¹*(A.price*(H.map W.weight).sum) := by
  let C := W.column A.order A.unique D degree tag y
  unfold BulkColumn.cost
  rw [←rat_sum_map_scale,←rat_sum_map_scale]
  conv => rhs; rw [←bulk_map_fin]
  apply rat_sum_map_le
  intro i _
  let h := H.get i
  have m := List.get_mem H i
  have b := Rat.mul_le_mul_of_nonneg_left (A.one h m y tag)
    (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr A.order))) (nn _ m))
  have co := W.nonnegative A D degree tag y nn i
  have path : C.wires i=[BulkWinner.wire h y tag] := rfl
  rw [path,Rat.abs_of_nonneg co]
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,Rat.mul_one]
  change (v:Rat)⁻¹*(W.weight h*(h.pins:Rat)⁻¹)*(1:Rat)*
    BulkWire.allow P (BulkWinner.wire h y tag)≤(v:Rat)⁻¹*(A.price*W.weight h)
  grind

include nn in
theorem pressure (p : Rat) (keep : P.keepRate=fun _ => p) (p0 : 0≤p) (p1 : p≤1)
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
  have b : C.Estimate P≤C.cost P := W.estimate A D degree tag y nn p keep p0 p1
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
  have z := Rat.mul_le_mul_of_nonneg_left (inverse_order _ _ (A.active h m) q)
    (Rat.mul_nonneg (nn h m) (BulkWinner.nonnegative P d k ω h y))
  rw [←BulkWinner.at_tip P d k ω (rosterHome H) A.named]
  rw [Rat.mul_assoc (W.weight h) (h.pins:Rat)⁻¹,
    Rat.mul_comm (h.pins:Rat)⁻¹,←Rat.mul_assoc (W.weight h) (BulkWinner.occupied P d k ω h y) (h.pins:Rat)⁻¹]
  exact z

end BHPT.AtomPrep.PinMerge.BulkHubPrice
