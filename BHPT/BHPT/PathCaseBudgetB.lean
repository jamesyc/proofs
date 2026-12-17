module
public import BHPT.PathCaseOddActual
public import BHPT.PathCaseStageB

@[expose] public section

/-! The integer inventory paid by Stage B is tied to the actual untouched
crop addresses, and not to an arbitrary sequence of purported endpoints. -/
namespace BHPT.PathCase.OddActual

open BHPT.SmallCore
variable {b m : Nat} {Fam : Family m} {BP : (i : Fin m)→BarePacking (Fam i)}
  {C : Plans BP} (A : Exterior C b)

def originalAddresses (C : Plans BP) : List (CropAddress C) :=
  (List.finRange m).flatMap fun i => (List.finRange (C i).count).map (Sigma.mk i)

theorem all_ends_eq :
    allEnds A = (originalAddresses C).map (fun a =>
      (CPrecharge.leftEnd A a,CPrecharge.rightEnd A a)) := by
  unfold allEnds originalAddresses
  rw [List.map_flatMap]
  congr 1
  funext i
  simp only [List.map_map,Function.comp_def]
  rfl

theorem crop_demand :
    ((originalAddresses C).map CPrecharge.originalLength).sum=
      Series (fun i => (C i).removed.length) := by
  unfold originalAddresses
  have sums {α β : Type} (L : List α) (f : α→List β) (u : β→Nat) :
      ((L.flatMap f).map u).sum=(L.map fun a => ((f a).map u).sum).sum := by
    induction L with
    | nil => rfl
    | cons a L ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,
        List.map_cons,List.sum_cons]
  rw [sums]
  rw [←SmallCore.mass_finRange]
  unfold SmallCore.mass
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [(C i).removed_length]
  simp only [List.finRange,List.map_ofFn,Function.comp_def,
    CPrecharge.originalLength,Series]

theorem transfer_ends (A' : Exterior C b) (image : A'.image=A.image) : allEnds A'=allEnds A := by
  unfold allEnds ends OddActual.image
  rw [image]

/-- A genuine real-leaf payment with the unmodified crop-endpoint list
gives both of the original-inventory equations expected by C and G. -/
theorem stageB_budget {L : LeafRoster (hostOrder b) m} {PC q : Nat}
    (R : LeafRoster.BReceipt (L:=L) (H:=A.residual) (allEnds A) PC q)
    (A' : Exterior C b) (graph : A'.residual=R.residual) (image : A'.image=A.image)
    (length : A.residual.edges.length =
      Series (fun i => (C i).removed.length) + L.count) :
    (A'.residual.edges.length=((originalAddresses C).map CPrecharge.originalLength).sum) ∧
      LedgerParity A'.residual ((originalAddresses C).map (fun a =>
        (CPrecharge.leftEnd A' a,CPrecharge.rightEnd A' a))) := by
  constructor
  · rw [graph,crop_demand]
    have e := R.length
    rw [length] at e
    exact Nat.add_right_cancel e
  · rw [←all_ends_eq,transfer_ends A A' image,graph]
    exact R.parity

end BHPT.PathCase.OddActual
