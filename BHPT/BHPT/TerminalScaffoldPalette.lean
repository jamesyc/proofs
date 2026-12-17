module
public import BHPT.AtomBulkFinishSector
public import BHPT.TerminalPinSourceBounds

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold

open PinMerge Coins Nibble
variable {v g K : Nat} {F : Family g} {U : AtomDecomposition F K}
variable (A : U.Scaffold v)

/-- Physical exclusions are the actual co-skeleton pairs; the
guest side erases that guest's occupied old skeleton sites only.
The unavailable chosen pin copies are already enforced by the
vacancy/color tape, not charged a second time to this sparse mask. -/
def scaffoldPalette : SparsePalette v g where
  forbidden
    | .inl y => (A.occupiedBy y).flatMap A.occupied
    | .inr i => A.occupied i
  symmetric := by
    intro x y m
    obtain ⟨i,mi,h⟩ := List.mem_flatMap.mp m
    have iy : y∈A.occupied i := of_decide_eq_true (List.mem_filter.mp mi).2
    exact List.mem_flatMap.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true h⟩,iy⟩

theorem scaffold_palette_guest_row (i : Fin g) :
    (A.scaffoldPalette.forbidden (.inr i)).length≤A.bound.fixedDegree+A.bound.perGuest := by
  rw [show (A.scaffoldPalette.forbidden (.inr i))=A.occupied i from rfl,occupied,List.length_map]
  exact A.skeleton_rows_from_schedule i

theorem scaffold_palette_physical_row (y : Fin v) :
    (A.scaffoldPalette.forbidden (.inl y)).length≤
      A.columnCap*(A.bound.fixedDegree+A.bound.perGuest) := by
  change ((A.occupiedBy y).flatMap A.occupied).length≤_
  have h := flatMap_length_bound (A.occupiedBy y) A.occupied (A.bound.fixedDegree+A.bound.perGuest)
    (fun i _ => A.scaffold_palette_guest_row i)
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (A.occupied_at y))

theorem scaffold_palette_row (a : Name v g) :
    (A.scaffoldPalette.forbidden a).length≤
      (A.columnCap+1)*(A.bound.fixedDegree+A.bound.perGuest) := by
  cases a with
  | inl y =>
    exact Nat.le_trans (A.scaffold_palette_physical_row y) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  | inr i =>
    have p := Nat.mul_le_mul_right (A.bound.fixedDegree+A.bound.perGuest)
      (show 1≤A.columnCap+1 by omega)
    rw [Nat.one_mul] at p
    exact Nat.le_trans (A.scaffold_palette_guest_row i) p

theorem scaffold_palette_guest_column (y : Fin v) :
    ((List.finRange g).filter fun i => decide (y∈A.scaffoldPalette.forbidden (.inr i))).length≤A.columnCap :=
  A.occupied_at y

open Classical in
/-- This is the literal exclusion used by the ordinary-degree
receiver at a singleton target. The guest column is paid by
reverse ball incidence plus the *actual* skeleton column, not by
the row bound for an arbitrary SparsePalette. -/
theorem scaffold_common_column (r : Nat) (y : Fin v) :
    ((List.finRange g).filter fun i => decide (¬(A.scaffoldPalette.ground A.hub r).common i [y])).length≤
      (A.bound.fixedDegree+1)^r+A.columnCap := by
  let Q := A.scaffoldPalette.ground A.hub r
  let L := (List.finRange g).filter fun i => decide (¬Q.common i [y])
  have sub : L⊆nearGuests A.hub r (.inl y) ++ A.occupiedBy y := by
    intro i m
    have h : ¬Q.common i [y] := of_decide_eq_true (List.mem_filter.mp m).2
    have hit : y∈Q.banned (.inr i) := by
      by_cases yes : y∈Q.banned (.inr i)
      · exact yes
      · exact False.elim (h ⟨(fun z mz => by simpa only [List.mem_singleton.mp mz] using yes),by simp⟩)
    rcases List.mem_append.mp hit with h|h
    · exact List.mem_append_left _ (near_guests_mem A.hub r _ i
        (radius_reverse (hub_incidence_symm _) (in_bulk_ball.mp h)))
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true h⟩)
  have n : L.Nodup := (List.nodup_finRange g).filter _
  have sz := n.length_le_of_subset sub
  rw [List.length_append] at sz
  exact Nat.le_trans sz (Nat.add_le_add (near_guests_cap A.hub r _ _ A.bound.fixedRoom) (A.occupied_at y))

end BHPT.AtomPrep.AtomDecomposition.Scaffold
