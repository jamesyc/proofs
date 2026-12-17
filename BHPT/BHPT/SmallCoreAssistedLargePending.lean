module
public import BHPT.SmallCoreAssistedLargePrefix

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.LargeAssistedSource
open Assisted
variable {T : Tree} {n b K q p m : Nat} {U : EligibleSource T n b K q}
  (X : LargeAssistedSource U p m)

noncomputable def remainingCore :=
  orderedForest T X.main.root (Hall.without T.coreLabels (X.fixed++X.prefixOrder))

theorem prefix_depth (u v : Fin T.order) (um : u∈X.prefixOrder)
    (vm : v∈X.remainingCore) : T.graph.depth X.main.root u≤T.graph.depth X.main.root v := by
  have ux := (orderedForest_perm T X.main.root _).mem_iff.mp um
  have vx := Hall.mem_without.mp ((orderedForest_perm T X.main.root _).mem_iff.mp vm)
  have uc := (Bool.and_eq_true_iff.mp (List.mem_filter.mp ux).2).2
  obtain ⟨c,cm,dep⟩ := List.any_eq_true.mp uc
  have ud : T.graph.depth X.main.root u≤T.graph.depth X.main.root c := of_decide_eq_true dep
  by_cases selected : v∈X.selected
  · exact Nat.le_trans ud ((List.pairwise_append.mp X.order).2.2 c cm v selected)
  · have notFixed : v∉X.fixed := fun h => vx.2 (List.mem_append_left _ h)
    have notPrefix : v∉X.sourcePrefix := fun h => vx.2 (List.mem_append_right _
      ((orderedForest_perm T X.main.root _).mem_iff.mpr h))
    have decideV : X.withinCenters v≠true := by
      intro h
      apply notPrefix
      exact List.mem_filter.mpr ⟨vx.1,by simp [h,notFixed,selected]⟩
    by_cases compared : T.graph.depth X.main.root v≤T.graph.depth X.main.root c
    · exact False.elim (decideV (List.any_eq_true.mpr ⟨c,cm,decide_eq_true compared⟩))
    · exact Nat.le_trans ud (Nat.le_of_lt (Nat.lt_of_not_ge compared))

theorem remaining_covers_selected (u : Fin T.order) (um : u∈X.selected) :
    u∈X.remainingCore := by
  have nd : (X.fixed++(X.main.centers++X.selected)).Nodup := X.distinct
  have uf : u∉X.fixed := fun h => (List.nodup_append.mp nd).2.2 u h u (List.mem_append_right _ um) rfl
  have ucore := U.core (X.source (List.mem_append_right X.fixed (List.mem_append_right _ um)))
  apply (orderedForest_perm T X.main.root _).mem_iff.mpr
  refine Hall.mem_without.mpr ⟨ucore,?_⟩
  intro joined
  rcases List.mem_append.mp joined with h|h
  · exact uf h
  · have v := (orderedForest_perm T X.main.root _).mem_iff.mp h
    have prop := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp v).2).1).2
    simp [um] at prop

end BHPT.SmallCore.ExceptionalSelected.LargeAssistedSource
