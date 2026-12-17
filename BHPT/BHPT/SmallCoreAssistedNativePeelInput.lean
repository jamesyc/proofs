module
public import BHPT.SmallCoreAssistedPeelReplay
public import BHPT.SmallCoreAssistedDonorStock
public import BHPT.SmallCoreNativeOrdinaryZone

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

/-- Original exceptional guests are the regular-layout G x at the
debris addresses. The otherwise arbitrary placeholder on passive
addresses is never queried by the peel. -/
abbrev exceptionalFamily (_layout : Layout G F D n R δ β p qual) : Fin (m+1+p)→Tree := Fin.addCases G (fun _ => G 0)

theorem native_peel_input_largest :
    ∃ U : List (Fin (m+1+p)),∃ pay E : List (Edge (m+1+p)),
    ∃ peel : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive U pay,peel.Largest ∧
    Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits E) ∧
    E.Perm pay ∧
    ∀ e∈Z.internalDebits++E,¬onPanel (U++Z.exceptionPassive) e := by
  have nd : (Z.exceptionActive++Z.exceptionPassive).Nodup :=
    (List.nodup_append.mp Z.exception_separate).1
  have outer : (Z.exceptionActive++Z.exceptionPassive)⊆Z.outerLabels :=
    fun _ h => List.mem_append_left _ h
  have prior : ∀ e∈Z.internalDebits++[],¬onPanel (Z.exceptionActive++Z.exceptionPassive) e := by
    intro e h he
    have hit : Orientation.name (e.low,e.high)∈Z.internalDebits.map Subtype.val := by
      have le : e.low.val≤e.high.val := Nat.le_of_lt e.property
      rw [Orientation.name,ite_eq_left le]
      exact List.mem_map.mpr ⟨e,by simpa only [List.append_nil] using h,rfl⟩
    exact Z.exceptional_no_internal (show e.high∈Z.exceptionalLabels from he.2) (Z.hit_internal_name hit)
  obtain ⟨U,pay,peel,maxSites⟩ := build_peel_largest Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive nd
  obtain ⟨E,run,eq,clear⟩ := EarlyRun.replay_peel Z (.nil _) peel nd outer prior
  exact ⟨U,pay,E,peel,maxSites,run,by simpa using eq,clear⟩

theorem native_peel_input :
    ∃ U : List (Fin (m+1+p)),∃ pay E : List (Edge (m+1+p)),
    Nonempty (PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive U pay) ∧
    Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits E) ∧
    E.Perm pay ∧
    ∀ e∈Z.internalDebits++E,¬onPanel (U++Z.exceptionPassive) e := by
  obtain ⟨U,pay,E,peel,_,run,eq,clear⟩ := Z.native_peel_input_largest
  exact ⟨U,pay,E,⟨peel⟩,run,eq,clear⟩

end BHPT.SmallCore.Regular.Layout
