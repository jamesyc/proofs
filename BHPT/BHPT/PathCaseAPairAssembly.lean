module
public import BHPT.PathCaseAPairColumns
public import BHPT.TerminalPhysicalComparison

@[expose] public section

/-! Reassemble the actual two-shore report with the original primary
arrivals. It leaves exactly one signed compensated scalar on the
literal edge, which can be compared with equation (P1). -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern PinColor Decomp AtomDecomposition
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g→Nat} (B : BulkBoard R v c) (M : B.Changes)

local notation "mark" => (fun a x=>SpurChain.marked (M a) x)

open scoped Classical in
noncomputable def pathReportInterior (i : Fin g) (y z : Fin v) :=
  if B.ground.common i [y,z] then
    (slotFactor B.paint B.status B.tape B.ink.ordinarySlot i y*
      slotFactor B.paint B.status B.tape B.ink.ordinarySlot i z)*
        B.readSeat.pathPairInterior mark i y z
  else 0

noncomputable def pathReportMeasure (f : Edge v) :=
  ((List.finRange g).map fun i=>B.pathReportInterior M i f.low f.high).sum+
    (v:Rat)*(B.arrivalMeasure f.low f.high+B.arrivalMeasure f.high f.low)

noncomputable def pathReportError (e : Rat) (f : Edge v) :=
  ((List.finRange g).map fun i=>B.ordinaryPathFee M i f.low f.high e+B.ordinaryPathFee M i f.high f.low e).sum+
    (v:Rat)*(B.hostDebt f.high+B.hostDebt f.low)

theorem path_row_present (y z : Fin v) (i : Fin g) :
    PathInteriorProbe.weight B.ground B.readSeat mark y z i*
      BulkGauge.active B.paint (InteriorProbe.ports B.ground B.ink y z i) B.status B.tape=
      B.pathReportInterior M i y z/((v:Rat)^2) := by
  classical
  unfold PathInteriorProbe.weight InteriorProbe.ports pathReportInterior
  by_cases h : B.ground.common i [y,z]
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    change (B.readSeat.pathPairInterior mark i y z/(v:Rat)^2)*
      (slotFactor B.paint B.status B.tape B.ink.ordinarySlot i y*
        (slotFactor B.paint B.status B.tape B.ink.ordinarySlot i z*1))=_
    simp only [Rat.mul_one,Rat.div_def]
    grind
  · simp only [h,ite_false,Rat.zero_mul,Rat.div_def]

theorem path_report_balance (f : Edge v) (e : Rat) :
    B.balance f (fun i=>B.edgePrice i f.low f.high*
      (B.pathInteriorPredicted M i f.low f.high+B.pathInteriorPredicted M i f.high f.low)+
      (B.ordinaryPathFee M i f.low f.high e+B.ordinaryPathFee M i f.high f.low e))=
      edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge f.low f.high*
        B.pathReportMeasure M f+B.pathReportError M e f := by
  let X := edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge f.low f.high
  have rev : edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge f.high f.low=X := by
    unfold X
    rw [edgeFactor_of_ne _ _ _ _ _ _ f.low_ne_high.symm,edgeFactor_of_ne _ _ _ _ _ _ f.low_ne_high,
      f.canonical_low_high,f.canonical_high_low]
  have door (y z : Fin v) :
      B.door y z=edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge y z*
        B.arrivalMeasure y z+B.hostDebt z := by
    unfold door spread postedEdge arrivalMeasure
    split <;> simp only [Rat.mul_zero,Rat.zero_mul]
  have row (i : Fin g) :
      B.edgePrice i f.low f.high*(B.pathInteriorPredicted M i f.low f.high+
        B.pathInteriorPredicted M i f.high f.low)=X*B.pathReportInterior M i f.low f.high := by
    rw [B.path_full_interior_ideal]
    classical
    unfold edgePrice pathReportInterior
    change ((if B.ground.common i [f.low,f.high] then _ else _) * _)=
      X*(if B.ground.common i [f.low,f.high] then _ else _)
    split
    · exact Rat.mul_assoc _ _ _
    · rw [Rat.zero_mul,Rat.mul_zero]
  unfold balance pathReportMeasure pathReportError
  rw [rat_sum_map_add,List.map_congr_left (fun i _=>row i),rat_sum_map_scale,
    door f.low f.high,door f.high f.low,rev]
  unfold X
  grind

theorem path_physical_from_reports (live : B.Current M) (loose : ∀ a,(B.cell a).Loose (M a))
    (early : B.Earlier) (cost : D.Costed w v limit) (within : ∀ i,(F i).order≤v)
    (f : Edge v) (err : Rat)
    (ordinary : ∀ i y z,(B.ordinaryInner M i y z).Banked err)
    (parents : ∀ i z,(B.census i z (B.spurParents M) (B.spur_parents_coeffs M)).Banked err) :
    (v:Rat)^2*B.wholeAt M f ≤
      edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge f.low f.high*B.pathReportMeasure M f+
      B.pathReportError M err f := by
  have h := B.path_both_reports M live loose early cost within f err ordinary parents
  rwa [B.path_report_balance M f err] at h

end BHPT.AtomPrep.PinMerge.BulkBoard
