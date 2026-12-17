module
public import BHPT.SmallCoreExceptionalActualMenu

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.AuxMenu
open DiffuseOwner
variable {n b K q p J w : Nat} {F : Fin w→Tree} {U : List (Fin w)}
    (M : AuxMenu F U n b K q p J)

/-- The below-p source for assisted guests is the menu's immutable
eligible class, not an existentially chosen substitute. -/
theorem assisted_source_original (x : Fin w) (hx : x∈M.assisted) :
    ∀ u∈(M.original x (M.assisted_inside hx)).roster,tipCount (F x) u<p := by
  have xz := M.assisted_inside hx
  have notSingle : M.kind x≠.single := by
    unfold assisted at hx
    rcases List.mem_append.mp hx with cy|sp
    · split at cy
      · exact fun h => AuxKind.noConfusion (h.symm.trans ((M.in_group x .cyclic).mp cy).2)
      · exact False.elim (List.not_mem_nil cy)
    · split at sp
      · exact fun h => AuxKind.noConfusion (h.symm.trans ((M.in_group x .spread).mp sp).2)
      · exact False.elim (List.not_mem_nil sp)
  rw [M.kind_at x xz] at notSingle
  cases h : M.selection x xz with
  | single u mem cap => exact False.elim (notSingle (h.symm ▸ rfl))
  | cyclic l a b c d sm => exact sm
  | spread sm rare => exact sm

end BHPT.SmallCore.ExceptionalSelected.AuxMenu
