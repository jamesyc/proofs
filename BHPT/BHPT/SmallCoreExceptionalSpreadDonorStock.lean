module
public import BHPT.SmallCoreExceptionalSpreadProgram
public import BHPT.SmallCoreExceptionalActualTape

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (A : Z.NativeAuxTape)

theorem native_spread_stock (real : A.DonorStock Z) (active : p≤20*(spreadLabels Z A).length) :
    ∀ y∈Z.restLabels,
      targetsInto (Z.internalDebits++A.last) (spreadLabels Z A) y=[] := by
  intro y yw
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x blocked
  obtain ⟨found,group⟩ := List.mem_filter.mp blocked
  have xm : x∈spreadLabels Z A := of_decide_eq_true group
  have xu := label_sub Z A.M .spread xm
  have off : x∉Z.exceptionPassive++A.M.assisted++Z.restLabels := by
    intro h
    have original : x∈Z.exceptionalLabels := List.mem_append_left _ (A.peel.remain xu)
    have nd := List.nodup_append.mp Z.exception_separate
    rcases List.mem_append.mp h with inner|outside
    · rcases List.mem_append.mp inner with passive|assisted
      · have h := List.nodup_append.mp nd.1
        exact h.2.2 x (A.peel.remain xu) x passive rfl
      · unfold AuxMenu.assisted at assisted
        rw [ite_eq_right (Nat.not_lt.mpr active),List.append_nil] at assisted
        split at assisted
        · exact label_separate Z A.M .spread .cyclic (by decide) x xm assisted
        · exact List.not_mem_nil assisted
    · exact nd.2.2 x original x outside rfl
  obtain ⟨e,prior,identified⟩ := List.mem_map.mp found
  obtain ⟨em,contact⟩ := List.mem_filter.mp prior
  have ey : endpoint e y := (of_decide_eq_true contact : y=e.low ∨ y=e.high)
  have ex : endpoint e x := identified ▸ other_is_endpoint y e
  exact (mem_debitForest.mp (real e x xu off ex ⟨y,yw,ey⟩)).2 em

end BHPT.SmallCore.Regular.Layout
