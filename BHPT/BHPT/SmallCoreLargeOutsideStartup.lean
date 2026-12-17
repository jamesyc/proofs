module
public import BHPT.SmallCoreExceptionalActualTape

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (A : Z.NativeAuxTape)

/-- Before the first spread donor choice, all W-to-U incidences are
exactly the guarded assisted outside contacts. The unassisted cross
is fresh and pays no hidden charge; this identifies the literal
measured donor-side ledger rather than bounding it in a local copy. -/
theorem native_aux_actual_contacts (free : A.DonorStock Z) (y : Fin (m+1+p)) (yw : y∈Z.restLabels) :
    targetsInto (Z.internalDebits++A.last) A.U y=
      targetsInto (Z.internalDebits++A.last) A.M.assisted y := by
  unfold targetsInto
  apply List.filter_congr
  intro x xm
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  refine ⟨fun inU => ?_,fun h => A.M.assisted_inside h⟩
  apply Classical.byContradiction
  intro hC
  have obvious := List.nodup_append.mp Z.exception_separate
  have xBase := A.peel.remain inU
  have xp := (List.nodup_append.mp obvious.1).2.2 x xBase x
  have xw : x∉Z.restLabels := fun hw => obvious.2.2 x (List.mem_append_left _ xBase) x hw rfl
  have all : x∉Z.exceptionPassive++A.M.assisted++Z.restLabels := by
    simp only [List.mem_append]
    exact fun h => h.elim (fun h => h.elim (fun hp => xp hp rfl) hC) xw
  obtain ⟨e,em,head⟩ := List.mem_map.mp xm
  obtain ⟨past,hitY⟩ := List.mem_filter.mp em
  have yy : y=e.low ∨ y=e.high := of_decide_eq_true hitY
  have xx : endpoint e x := head ▸ other_is_endpoint y e
  have fresh := free e x inU all xx ⟨y,yw,yy⟩
  exact (mem_debitForest.mp fresh).2 past

end BHPT.SmallCore.Regular.Layout
