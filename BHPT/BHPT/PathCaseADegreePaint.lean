module
public import BHPT.PathCaseADegreePlan
public import BHPT.TerminalOrdinarySlot

@[expose] public section

/-! A single genuine weighted ordinary-slot tape read carries both
unchanged conditional roles and uniform marked tips. The source and
known graph guard determine its coefficients, not the paint result. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition PinColor
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g → Nat}
variable (B : BulkBoard R v c) (M : B.Changes)

open scoped Classical in
noncomputable def pathDegreeMass (z : Fin v) (i : Fin g) :=
  (if B.degreeKeep z i then B.ideal i z (B.plainPathDegree M) else 0)+B.markedNominal M i

noncomputable def pathDegreeCoeff (z : Fin v) (i : Fin g) :=
  B.pathDegreeMass M z i/((v:Rat)*(v:Rat)*B.paint.density (guestSlotPort i z,B.ink.ordinarySlot))

noncomputable def pathDegreeObserver (z : Fin v) (p : Rat) (p0 : 0≤p)
    (cap : ∀ i,Box (B.pathDegreeCoeff M z i) p) :=
  weightedGuestSlot z B.ink.ordinarySlot (B.pathDegreeCoeff M z) p p0 cap

open scoped Classical in
noncomputable def pathDegreeErase (z : Fin v) :=
  ((List.finRange g).map fun i => if B.degreeKeep z i then 0 else B.ideal i z (B.plainPathDegree M)).sum

noncomputable def pathOrdinaryNominal (z : Fin v) :=
  ((List.finRange g).map fun i => B.ideal i z (B.plainPathDegree M)+B.markedNominal M i).sum

theorem path_state_value (z : Fin v) :
    ((List.finRange g).map fun i => B.spurSlotPrice i z*B.pathDegreeMass M z i).sum =
      B.pathTwoPartPlan M z := by
  unfold pathTwoPartPlan
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  classical
  by_cases h : B.degreeKeep z i
  · have h' : (B.sparse.ground B.bank.roster B.reach).common i [z] := h
    simp [pathDegreeMass,h,slotPrice,h',spurSlotPrice,Rat.mul_add]
  · have h' : ¬(B.sparse.ground B.bank.roster B.reach).common i [z] := h
    simp [pathDegreeMass,h,slotPrice,h',spurSlotPrice,Rat.zero_mul,Rat.zero_add]

theorem path_degree_mass_total (z : Fin v) :
    ((List.finRange g).map fun i => B.pathDegreeMass M z i).sum =
      B.pathOrdinaryNominal M z-B.pathDegreeErase M z := by
  rw [pathOrdinaryNominal,pathDegreeErase,←rat_sum_map_sub]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  classical
  by_cases h : B.degreeKeep z i <;> simp [pathDegreeMass,h,Rat.sub_eq_add_neg,Rat.add_zero] <;> grind

theorem path_degree_slot_mean (z : Fin v) (p : Rat) (p0 : 0≤p)
    (cap : ∀ i,Box (B.pathDegreeCoeff M z i) p)
    (stock : ∀ i,0<B.paint.density (guestSlotPort i z,B.ink.ordinarySlot)) :
    ((v:Rat)*(v:Rat))*(B.pathDegreeObserver M z p p0 cap).Estimate B.paint =
      B.pathOrdinaryNominal M z-B.pathDegreeErase M z := by
  rw [pathDegreeObserver,BulkColumn.weighted_slot_expected,←rat_sum_map_scale,←B.path_degree_mass_total]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  let t := B.paint.density (guestSlotPort i z,B.ink.ordinarySlot)
  let V := (v:Rat)*(v:Rat)
  have hV : 0<V := Rat.mul_pos (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt z.isLt))
    (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt z.isLt))
  have ht : 0<t := stock i
  have nz := Rat.ne_of_gt (Rat.mul_pos hV ht)
  have b := Rat.mul_inv_cancel (V*t) nz
  change V*((B.pathDegreeMass M z i/(V*t))*t)=_
  rw [Rat.div_def]
  grind

theorem path_degree_slot_on_tape (z : Fin v) (p : Rat) (p0 : 0≤p)
    (cap : ∀ i,Box (B.pathDegreeCoeff M z i) p)
    (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize B.paint k)→Bool)
    (status : B.status=(fun a => B.paint.bank.portState B.paint.rounds d k a ω))
    (stock : ∀ i,0<B.paint.density (guestSlotPort i z,B.ink.ordinarySlot)) :
    ((v:Rat)*(v:Rat))*scoreOf ((B.pathDegreeObserver M z p p0 cap).late B.paint d k ω) B.tape =
      B.pathTwoPartPlan M z := by
  rw [pathDegreeObserver,BulkColumn.weighted_slot_observed,←status,←rat_sum_map_scale,←B.path_state_value]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  unfold pathDegreeCoeff spurSlotPrice slotFactor rawFactor
  let t := B.paint.density (guestSlotPort i z,B.ink.ordinarySlot)
  let V := (v:Rat)*(v:Rat)
  let g := BulkSlice.BulkPaintRead B.status B.tape B.paint (guestSlotPort i z,B.ink.ordinarySlot)
  have hV : 0<V := Rat.mul_pos (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt z.isLt))
    (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt z.isLt))
  have ht : 0<t := stock i
  have tr := Rat.inv_mul_rev V t
  have bv := Rat.mul_inv_cancel V (Rat.ne_of_gt hV)
  change V*(B.pathDegreeMass M z i/(V*t)*g)=g/t*B.pathDegreeMass M z i
  simp only [Rat.div_def,tr]
  grind

theorem path_degree_slot_error (z : Fin v) (p : Rat) (p0 : 0≤p)
    (cap : ∀ i,Box (B.pathDegreeCoeff M z i) p)
    (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize B.paint k)→Bool)
    (status : B.status=(fun a => B.paint.bank.portState B.paint.rounds d k a ω))
    (stock : ∀ i,0<B.paint.density (guestSlotPort i z,B.ink.ordinarySlot))
    (e : Rat)
    (read : let X := B.pathDegreeObserver M z p p0 cap
      Box (scoreOf (X.late B.paint d k ω) B.tape-X.Estimate B.paint) e) :
    Box (B.pathTwoPartPlan M z-(B.pathOrdinaryNominal M z-B.pathDegreeErase M z))
      (((v:Rat)*(v:Rat))*e) := by
  let V := (v:Rat)*(v:Rat)
  have V0 : 0≤V := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
  have box : Box V V := ⟨by grind,Rat.le_refl⟩
  have h := box.mul read
  rw [show ∀ a b c : Rat,a*(b-c)=a*b-a*c by intros; grind] at h
  dsimp only [V] at h
  rw [B.path_degree_slot_mean M z p p0 cap stock,B.path_degree_slot_on_tape M z p p0 cap d k ω status stock] at h
  exact h

end BHPT.AtomPrep.PinMerge.BulkBoard
