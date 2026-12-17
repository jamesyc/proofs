module
public import BHPT.PathCaseADegreePrice

@[expose] public section

/-! The changed degree prediction is the homogeneous quote plus
an exact signed correction on the original marked sites.  This is
a deterministic identity on the same guard and paint addresses;
there is no joint independence claim for marks with a common parent. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition PinColor
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion}
variable (B : BulkBoard R v c) (M : B.Changes)

noncomputable def pathOldAsk (a : Fin D.jobs.length) (x : Fin (B.job a).free) (z : Fin v) :=
  let L := B.cell a
  let X := single (B.job a).free x.val z
  L.ask B.status B.tape X (unitPrice L.root L.trials X (L.root.start L.trials.order_pos))

noncomputable def pathMarkGate (a : Fin D.jobs.length) (z : Fin v) :=
  if ((B.cell a).ground.exclusions (B.job a)).pass [z] then
    slotFactor B.paint B.status B.tape B.ink.ordinarySlot (B.job a).guest z
  else 0

theorem quote_unmarked (a : Fin D.jobs.length) (x : Fin (B.job a).free) (z : Fin v)
    (no : (M a).marked x.val=false) :
    B.pathAsk M a x z=B.pathOldAsk a x z := by
  dsimp only [pathAsk,pathOldAsk]
  rw [(M a).unit_single (B.cell a).trials x z,no]
  rfl

theorem quote_marked (loose : ∀ a,(B.cell a).Loose (M a))
    (a : Fin D.jobs.length) (x : Fin (B.job a).free) (z : Fin v)
    (mark : (M a).marked x.val=true) :
    B.pathAsk M a x z=B.pathMarkGate a z := by
  dsimp only [pathAsk,pathMarkGate]
  rw [(M a).unit_single (B.cell a).trials x z,mark]
  unfold BulkLocal.ask
  obtain ⟨_,e⟩ := single_size (B.job a).free _ z x.isLt
  rw [e,(B.cell a).marked_toll (M a) (loose a) x z mark]
  simp

noncomputable def pathOldQuote (z : Fin v) :=
  ((List.finRange D.jobs.length).map fun a =>
    ((List.finRange (B.job a).free).map fun x => (localDegree (B.job a) x:Rat)*B.pathOldAsk a x z).sum).sum

noncomputable def pathSignedSpurs (z : Fin v) :=
  ((List.finRange D.jobs.length).map fun a =>
    ((List.finRange (B.job a).free).map fun x => if (M a).marked x.val then
      (localDegree (B.job a) x:Rat)*(B.pathMarkGate a z-B.pathOldAsk a x z) else 0).sum).sum

theorem quote_signed_sum (loose : ∀ a,(B.cell a).Loose (M a)) (z : Fin v) :
    B.pathAskDegree M z=B.pathOldQuote z+B.pathSignedSpurs M z := by
  unfold pathAskDegree pathOldQuote pathSignedSpurs
  rw [←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  cases m : (M a).marked x.val
  · rw [B.quote_unmarked M a x z m]
    simp only [Rat.add_zero,Bool.false_eq_true,ite_false]
  · rw [B.quote_marked M loose a x z m]
    simp only [ite_true]
    simp only [Rat.sub_eq_add_neg,Rat.mul_add,Rat.mul_neg]
    grind

end BHPT.AtomPrep.PinMerge.BulkBoard
