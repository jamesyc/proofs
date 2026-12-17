module
public import BHPT.PathCaseAPairActualUpper
public import BHPT.PathCaseAPairScalar

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern PinColor Decomp AtomDecomposition
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g→Nat} (B : BulkBoard R v c) (M : B.Changes)

theorem path_pair_leaf_cap (i : Fin g) (y z : Fin v) :
    leafPrice B.paint B.ink B.ground B.status B.tape i y z≤B.floor⁻¹*B.floor⁻¹ := by
  unfold leafPrice
  split
  · rename_i h
    have yz : y≠z := by
      rintro rfl
      exact (List.pairwise_cons.mp h.2).1 y (by simp)
        (B.ground.inside _ _ (radius_self _ _ _))
    have slot := B.supply.fresh i y (h.1 y (by simp)) B.ink.ordinarySlot (.inl rfl)
    have edge := B.supply.edge y z ((List.pairwise_cons.mp h.2).1 z (by simp)) yz
      B.ink.ordinaryEdge (.inl rfl)
    rw [edgeFactor_of_ne _ _ _ _ _ _ yz,slotFactor]
    have a := rawFactor_price (st:=B.status) (σ:=B.tape) _ _ B.bank.positive edge
    have b := rawFactor_price (st:=B.status) (σ:=B.tape) _ _ B.bank.positive slot
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a.2 b.1)
      (Rat.mul_le_mul_of_nonneg_left b.2 (Rat.le_of_lt (Rat.inv_pos.mpr B.bank.positive)))
  · have n := Rat.le_of_lt (Rat.inv_pos.mpr B.bank.positive)
    exact Rat.mul_nonneg n n

theorem path_aggregate_paired_fee (cost : D.Costed w v limit) (within : ∀ i,(F i).order≤v)
    (rows : g≤2*v) {e d h s : Rat} (e0 : 0≤e) (d0 : 0≤d)
    (plain : ∀ i y,B.debit (B.census i y _ B.plain_coeffs) e≤(v:Rat)*d)
    (spur : ∀ i y,B.debit (B.census i y (B.spurParents M) (B.spur_parents_coeffs M)) e≤(v:Rat)*d)
    (host : ∀ y,B.hostDebt y≤(v:Rat)*h)
    (room : 4*((doubleFactor B.amp B.floor+B.floor⁻¹*B.floor⁻¹)*d+6*B.pathEdgeRoleFee)+2*h≤s/2)
    (f : Edge v) : B.pathReportError M e f≤(v:Rat)^2*(s/2) := by
  let P := B.pathEdgeRoleFee
  let q := doubleFactor B.amp B.floor
  let k := B.floor⁻¹*B.floor⁻¹
  have v0 : 0≤(v:Rat) := Rat.natCast_nonneg
  have z := Rat.le_of_lt (Rat.inv_pos.mpr B.bank.positive)
  have q0 := Rat.le_of_lt (doubleFactor_pos B.window.constant B.bank.positive)
  have k0 := Rat.mul_nonneg z z
  have r0 : 0≤P := by
    unfold P pathEdgeRoleFee
    exact Rat.add_nonneg B.window.err0 (Rat.mul_nonneg (Rat.add_nonneg (by decide) k0) B.window.err0)
  have charge := Rat.add_nonneg (Rat.mul_nonneg (Rat.add_nonneg q0 k0) d0)
    (Rat.mul_nonneg (by decide : (0:Rat)≤6) r0)
  have a (i : Fin g) (y z : Fin v) :
      B.ordinaryPathFee M i y z e≤(v:Rat)*((q+k)*d+6*P) := by
    have n := Rat.le_trans (B.double_debit_of_single e0 i y z).2
      (Rat.mul_le_mul_of_nonneg_left (plain i y) q0)
    have t := Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_left (spur i z) (B.path_leaf_price_nonneg i y z))
      (Rat.mul_le_mul_of_nonneg_right (B.path_pair_leaf_cap i y z) (Rat.mul_nonneg v0 d0))
    have w := Rat.le_trans (B.path_inside_width_le i)
      (Rat.mul_le_mul_of_nonneg_left (B.path_width_le cost i (within i)) (by decide : (0:Rat)≤2))
    have p := Rat.mul_le_mul_of_nonneg_left w r0
    unfold ordinaryPathFee
    change _≤q*((v:Rat)*d) at n
    change _≤k*((v:Rat)*d) at t
    change _≤P*(2*(3*(v:Rat))) at p
    grind
  let bill := fun i=>B.ordinaryPathFee M i f.low f.high e+B.ordinaryPathFee M i f.high f.low e
  have sum := rat_sum_map_le (List.finRange g) bill (fun _=>2*((v:Rat)*((q+k)*d+6*P)))
    (fun i _=>by
      have l := rat_add_le (a i f.low f.high) (a i f.high f.low)
      change bill i≤_
      exact Rat.le_trans l (by grind))
  rw [rat_sum_const,List.length_finRange] at sum
  have lin : (g:Rat)≤2*(v:Rat) := by
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr rows
  have Q := Rat.le_trans sum (Rat.mul_le_mul_of_nonneg_right lin
    (Rat.mul_nonneg (by decide : (0:Rat)≤2) (Rat.mul_nonneg v0 charge)))
  have arrival := Rat.mul_le_mul_of_nonneg_left (rat_add_le (host f.high) (host f.low)) v0
  have pay := Rat.mul_le_mul_of_nonneg_left room (Rat.pow_nonneg (n:=2) v0)
  change ((List.finRange g).map bill).sum+(v:Rat)*(B.hostDebt f.high+B.hostDebt f.low)≤_
  change (v:Rat)^2*(4*((q+k)*d+6*P)+2*h)≤_ at pay
  rw [Rat.pow_succ,Rat.pow_one] at pay ⊢
  grind

end BHPT.AtomPrep.PinMerge.BulkBoard
