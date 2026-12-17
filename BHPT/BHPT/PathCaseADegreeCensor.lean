module
public import BHPT.PathCaseADegreeLocalFloor
public import BHPT.PathCaseAPinStock
public import BHPT.TerminalOrdinaryFullBill

@[expose] public section

/-! Charge the old scaffold in the P degree read using its real
column cap. The marked contribution is on its own raw-slot read and
is not discarded a second time by this ordinary guard. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern AtomDecomposition Decomp
variable {v g c K w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g → Nat} (B : BulkBoard R v c) (M : B.Changes)

theorem plain_path_degree_le (y : Fin v) (i : Fin g) :
    B.ideal i y (B.plainPathDegree M)≤B.ideal i y B.degreeField := by
  unfold ideal total plainPathDegree degreeField
  apply rat_sum_map_le
  intro a _
  apply rat_sum_map_le
  intro x _
  apply Rat.mul_le_mul_of_nonneg_right _
    (Rat.le_of_lt ((B.cell a).source.orient _ |>.first_pos y))
  split
  · exact Rat.natCast_nonneg
  · exact Rat.le_refl

theorem path_erase_le (y : Fin v) : B.pathDegreeErase M y≤B.degreeErase y := by
  classical
  unfold pathDegreeErase degreeErase
  apply rat_sum_map_le
  intro i _
  by_cases h : B.degreeKeep y i
  · simp only [h,ite_true,Rat.le_refl]
  · simp only [h,ite_false]
    exact B.plain_path_degree_le M y i

theorem path_erase_scaled (A : U.Scaffold v)
    (palette : B.sparse=A.scaffoldPalette) (roster : B.bank.roster=A.hub)
    (cost : D.Costed w v limit) (within : ∀ i,(F i).order≤v) (y : Fin v)
    (W E : Nat) (W0 : 0<W) (amp : B.amp≤(E:Rat))
    (size : 3*W*E*((A.bound.fixedDegree+1)^B.reach+A.columnCap)≤v) :
    B.pathDegreeErase M y/(v:Rat)≤(v:Rat)/(W:Rat) := by
  apply Rat.le_trans _ (B.scaffold_erase_scaled A palette roster cost within y W E W0 amp size)
  exact Rat.mul_le_mul_of_nonneg_right (B.path_erase_le M y)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt))))

/-- The actual marked-tip addition equals new marginal one minus the
old marked marginal, evaluated on the same tilted source. -/
noncomputable def pathDegreeCorrection (y : Fin v) :=
  ((List.finRange D.jobs.length).map fun a =>
    ((List.finRange (B.job a).free).map fun x =>
      if B.tagged M a x then 1-(B.cell a).root.firstMass (B.cell a).trials y x else 0).sum).sum

theorem path_degree_correction_exact
    (markLeaf : ∀ a x,B.tagged M a x=true→localDegree (B.job a) x=1)
    (y : Fin v) :
    B.pathOrdinaryNominal M y=B.uncoloredDegree y+B.pathDegreeCorrection M y := by
  rw [B.path_nominal_source_mass M markLeaf,B.uncolored_jobs]
  unfold pathDegreeCorrection
  rw [←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  unfold SpurChain.degreeMass
  rw [←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [(M a).scaled_marginal (B.cell a).trials x y]
  change (localDegree (B.job a) x:Rat)*
      (if (M a).marked x.val then 1 else (B.cell a).root.firstMass (B.cell a).trials y x) =
    (localDegree (B.job a) x:Rat)*(B.cell a).root.firstMass (B.cell a).trials y x+
      if B.tagged M a x then 1-(B.cell a).root.firstMass (B.cell a).trials y x else 0
  cases h : B.tagged M a x
  · have h' : (M a).marked x.val=false := h
    simp [h',Rat.add_zero]
  · have h' : (M a).marked x.val=true := h
    simp [h',markLeaf a x h,Rat.one_mul]
    grind

end BHPT.AtomPrep.PinMerge.BulkBoard
