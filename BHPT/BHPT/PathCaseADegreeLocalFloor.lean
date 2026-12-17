module
public import BHPT.PathCaseADegreePreDraw
public import BHPT.PathCaseASpurFlux

@[expose] public section

/-! Read the complete ordinary physical role floor from the actual
board's unpainted spurred laws and genuine primary contacts. Any
remaining gap to the global P1 ideal is an explicit exceptional
source/edge/census price, not an unidentified local source law. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern AtomDecomposition
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c) (M : B.Changes)

theorem path_nominal_source_mass
    (markLeaf : ∀ a x,B.tagged M a x=true→localDegree (B.job a) x=1)
    (z : Fin v) :
    B.pathOrdinaryNominal M z =
      ((List.finRange D.jobs.length).map fun a => (M a).degreeMass (B.cell a).trials z).sum := by
  unfold pathOrdinaryNominal ideal total plainPathDegree markedNominal
  simp only [total,←rat_sum_map_add]
  rw [all_guests]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  unfold SpurChain.degreeMass
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [(M a).scaled_marginal (B.cell a).trials x z]
  cases h : B.tagged M a x
  · change (if false=true then 0 else (localDegree (B.job a) x:Rat))*
      ((B.cell a).source.orient ((B.cell a).root.polarity (B.cell a).trials x.val)).first z+
      indicator false = (localDegree (B.job a) x:Rat)*
        (if (M a).marked x.val then 1 else ((B.cell a).source.orient
          ((B.cell a).root.polarity (B.cell a).trials x.val)).first z)
    have hh : (M a).marked x.val=false := h
    simp [hh,indicator,Rat.add_zero]
  · have dd := markLeaf a x h
    change _ = (localDegree (B.job a) x:Rat)*
      (if (M a).marked x.val then 1 else ((B.cell a).source.orient
        ((B.cell a).root.polarity (B.cell a).trials x.val)).first z)
    have hh : (M a).marked x.val=true := h
    simp [hh,indicator,dd,Rat.zero_mul,Rat.zero_add,Rat.mul_one]

/-- Every ordinary interior physical edge contributes its corrected
two-endpoint flux, plus one primary edge per attached job. Secondary
edges remain debitable as in the standard exterior ledger. -/
theorem unpainted_path_floor
    (markLeaf : ∀ a x,B.tagged M a x=true→localDegree (B.job a) x=1)
    (z : Fin v) :
    ((List.finRange D.jobs.length).map fun a =>
      (((B.job a).inside).map ((M a).p1InsideFlux (B.cell a).trials z)).sum +
      (if 0<(B.job a).fixed then (B.cell a).source.first z+(B.cell a).source.second z else 0)).sum ≤
    B.pathOrdinaryNominal M z+B.sourcePlan (fun _ => 1) z := by
  rw [B.path_nominal_source_mass M markLeaf,sourcePlan,←rat_sum_map_add]
  apply rat_sum_map_le
  intro a _
  have h := (M a).p1_ordinary_flux_floor (B.cell a).trials z (B.cell a).incident
  simpa only [Rat.mul_one] using h

end BHPT.AtomPrep.PinMerge.BulkBoard
