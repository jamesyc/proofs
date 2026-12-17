module
public import BHPT.TerminalOrdinarySlot

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary

/-- Row sparsity alone does not bound any host column of an arbitrary
palette. An additional real column bound is necessary for (G), even
when the geometry contributed by the roster is empty. -/
theorem sparse_mask_can_erase_column {v g : Nat} (y : Fin v) :
    ∃ A : SparsePalette v g,
      (∀ u,(A.forbidden u).length≤1) ∧
      ∀ H : List (HubPlacement v g),∀ r i,¬(A.ground H r).common i [y] := by
  let f : Name v g → List (Fin v)
    | .inl _ => []
    | .inr _ => [y]
  let A : SparsePalette v g := ⟨f,by intro x z m; cases m⟩
  refine ⟨A,?_,?_⟩
  · intro u
    cases u <;> simp [A,f]
  intro H r i h
  exact h.1 y (by simp) (List.mem_append_right _ (by simp [A,f]))

end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble PinColor Binary AtomDecomposition
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {L : Fin g→Nat} (B : BulkBoard R v c)

open scoped Classical in
noncomputable def blockedDegreeGuests (y : Fin v) :=
  (List.finRange g).filter fun i => decide (¬B.degreeKeep y i)

theorem blocked_degree_bill (cost : D.Costed w v L) (y : Fin v)
    (within : ∀ i,(F i).order≤v) :
    B.degreeErase y≤(B.blockedDegreeGuests y).length*(3*(v:Rat)*B.amp) := by
  classical
  have h :=
    rat_sum_map_le (B.blockedDegreeGuests y) (fun i => B.ideal i y B.degreeField)
      (fun _ => 3*(v:Rat)*B.amp) (fun i _ => (B.degree_ideal_cap cost y i (within i)).2)
  rw [rat_sum_const] at h
  unfold blockedDegreeGuests at h
  rw [sum_filter_as_ite] at h
  apply Rat.le_trans _ h
  apply (show ∀ {a b : Rat},a=b→a≤b from by intro a b e;rw [e];exact Rat.le_refl)
  unfold degreeErase
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases e : B.degreeKeep y i <;> simp [e]
end BHPT.AtomPrep.PinMerge.BulkBoard
