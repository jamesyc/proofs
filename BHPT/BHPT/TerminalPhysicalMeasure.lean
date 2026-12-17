module
public import BHPT.AtomBulkFinishDoorPlain

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard

open Coins Nibble Binary BulkPattern Decomp
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {R : D.Expansion} (B : BulkBoard R v c)

open Classical in
noncomputable def interiorMeasure (i : Fin g) (y z : Fin v) : Rat :=
  if B.ground.common i [y,z] then
    (slotFactor B.paint B.status B.tape B.ink.ordinarySlot i y*
      slotFactor B.paint B.status B.tape B.ink.ordinarySlot i z)*B.wanted i y z
  else 0

open Classical in
noncomputable def arrivalMeasure (y z : Fin v) : Rat :=
  if y∉B.ground.banned (.inl z) then B.arrivals y z else 0

/-- The sampled leading mass before multiplying by the single
physical paint read. Both orientations have the identical factor. -/
noncomputable def physicalMeasure (f : Edge v) : Rat :=
  ((List.finRange g).map fun i => B.interiorMeasure i f.low f.high).sum+
    (v:Rat)*(B.arrivalMeasure f.low f.high+B.arrivalMeasure f.high f.low)

noncomputable def physicalDebit (e : Rat) (f : Edge v) : Rat :=
  ((List.finRange g).map fun i => B.debit (B.inner i f.low f.high) e+
    B.debit (B.inner i f.high f.low) e).sum+
    (v:Rat)*(B.hostDebt f.high+B.hostDebt f.low)

private theorem paired_extract (e : Rat) (f : Edge v) (i : Fin g) :
    B.paired e f i = edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge f.low f.high*
      B.interiorMeasure i f.low f.high+
      (B.debit (B.inner i f.low f.high) e+B.debit (B.inner i f.high f.low) e) := by
  classical
  unfold paired edgePrice interiorMeasure
  by_cases h : B.ground.common i [f.low,f.high]
  · rw [ite_eq_left h,ite_eq_left h,Rat.mul_assoc]
  · rw [ite_eq_right h,ite_eq_right h,Rat.zero_mul,Rat.mul_zero]

private theorem door_extract (y z : Fin v) :
    B.door y z=edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge y z*
      B.arrivalMeasure y z+B.hostDebt z := by
  classical
  unfold door spread postedEdge arrivalMeasure
  split <;> simp only [Rat.mul_zero,Rat.zero_mul]

/-- Exact measured-source identity on the same actual board.
The error cannot be replaced by the slot invoice or an average
over physical edges; the rebate is checked at a literal edge. -/
theorem physical_measure_exact (e : Rat) (f : Edge v) :
    B.balance f (B.paired e f)=
      edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge f.low f.high*
        B.physicalMeasure f+B.physicalDebit e f := by
  let A := edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge f.low f.high
  have rev : edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge f.high f.low=A := by
    dsimp [A]
    rw [edgeFactor_of_ne _ _ _ _ _ _ f.low_ne_high.symm,
      edgeFactor_of_ne _ _ _ _ _ _ f.low_ne_high,f.canonical_low_high,f.canonical_high_low]
  unfold balance physicalMeasure physicalDebit
  rw [List.map_congr_left (fun i _ => B.paired_extract e f i),rat_sum_map_add,rat_sum_map_scale,
    B.door_extract f.low f.high,B.door_extract f.high f.low,rev]
  change A*((List.finRange g).map fun i => B.interiorMeasure i f.low f.high).sum+_+_ =
    A*(_+(v:Rat)*(B.arrivalMeasure f.low f.high+B.arrivalMeasure f.high f.low))+_
  grind

end BHPT.AtomPrep.PinMerge.BulkBoard
