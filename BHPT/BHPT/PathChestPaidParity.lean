module
public import BHPT.PathChestOpeningPacking
public import BHPT.PathCaseBookDebits
public import BHPT.PathCaseCOriginalReceipt

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {v g n : Nat} {H : Graph v}


theorem ends_concat (x : Fin v) (A B : List (Fin v × Fin v)) :
    endIncidence x (A++B) = endIncidence x A + endIncidence x B := by
  simp only [endIncidence,List.map_append,List.sum_append]

theorem ends_permute (x : Fin v) {A B : List (Fin v × Fin v)} (r : A.Perm B) :
    endIncidence x A = endIncidence x B := by
  induction r with
  | nil => rfl
  | cons a _ ih => unfold endIncidence at ih ⊢; simp [ih]
  | swap a b L => unfold endIncidence;simp only [List.map_cons,List.sum_cons];omega
  | trans _ _ ih kh => exact ih.trans kh

/-- Modulo two a chosen path pays just its original endpoints.
This local statement does not require any hypothesized distribution
of its internal labels. -/
theorem flat_debit {ι : Type} (x : Fin v) (A : List ι)
    (e : ι → List (Edge v)) (p : ι → Fin v × Fin v)
    (a : ∀ i∈A, edgeIncidence x (e i)%2 =
      (point x (p i).1 + point x (p i).2)%2) :
    edgeIncidence x (A.flatMap e)%2 = endIncidence x (A.map p)%2 := by
  induction A with
  | nil => rfl
  | cons i A ih =>
    have u := a i (by simp)
    have w := ih (fun j h => a j (List.mem_cons_of_mem _ h))
    rw [List.flatMap_cons,edgeIncidence_append]
    unfold endIncidence at w ⊢
    simp only [List.map_cons,List.sum_cons]
    omega

end BHPT.PathCase.StageG
