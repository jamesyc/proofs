module
public import BHPT.SmallCoreSelectedNativeWeights
public import BHPT.SmallCoreExceptionalActualTape
public import BHPT.SmallCoreAssistedLargePrefix

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted DiffuseOwner

/-- If the old noncore placements were paid at a disjoint set of original
parent sites, every selected parent retains every one of its original
tips. Merely using a different host label would not establish this. -/
theorem all_selected_tips_unspent (T : Tree) (V paid live : List (Fin T.order))
    (separate : ∀ u∈V,u∉paid)
    (oldDomain : ∀ x∈live,x∈T.coreLabels ∨ ∃ v∈paid,x∈withheldLeaves T.graph v) :
    ∀ u∈V,∀ t∈withheldLeaves T.graph u,t∉live := by
  intro u us t tip picked
  rcases oldDomain t picked with hc|⟨v,vm,oth⟩
  · have d := (withheld_degree _ _ _ tip).1
    have c := (T.mem_coreLabels t).mp hc
    omega
  · have same := withheld_only_parent T.graph u t v tip (T.graph.adj_symm (withheld_degree _ _ _ oth).2)
    exact separate u us (same ▸ vm)

theorem LargeAssistedSource.selected_remain_unplaced {T : Tree} {n b K q p m : Nat}
    {U : EligibleSource T n b K q} (X : LargeAssistedSource U p m) :
    ∀ u∈X.selected,u∉finalLive X.fixed X.steps := by
  intro u us placed
  change u∈X.steps.reverse.map Prod.fst++X.fixed at placed
  rw [List.map_reverse,X.steps_sites] at placed
  rcases (List.mem_append.mp placed).elim Or.inr Or.inl with hf|hp
  · have both : (X.fixed++(X.main.centers++X.selected)).Nodup := X.distinct
    exact (List.nodup_append.mp both).2.2 u hf u (List.mem_append_right _ us) rfl
  · have on := (orderedForest_perm T X.main.root X.sourcePrefix).mem_iff.mp (List.mem_reverse.mp hp)
    have flag := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp on).2).1).2
    simp [us] at flag

theorem LargeAssistedSource.prior_only_core {T : Tree} {n b K q p m : Nat}
    {U : EligibleSource T n b K q} (X : LargeAssistedSource U p m) :
    finalLive X.fixed X.steps ⊆ T.coreLabels := by
  intro u h
  change u∈X.steps.reverse.map Prod.fst++X.fixed at h
  rw [List.map_reverse,X.steps_sites] at h
  rcases (List.mem_append.mp h).elim Or.inr Or.inl with hf|ho
  · exact U.core (X.source (List.mem_append_left _ hf))
  · exact (List.mem_filter.mp ((orderedForest_perm T X.main.root X.sourcePrefix).mem_iff.mp (List.mem_reverse.mp ho))).1

/-- The concrete ordering of the donor suffix always uses original tree
depth, and excludes only previously placed core vertices. Selected sites
are still present and are never silently removed from this program. -/
theorem LargeAssistedSource.selected_suffix {T : Tree} {n b K q p m : Nat}
    {U : EligibleSource T n b K q} (X : LargeAssistedSource U p m) :
    let P := orderedForest T X.main.root (Hall.without T.coreLabels (finalLive X.fixed X.steps))
    X.selected⊆P ∧ P.Pairwise (fun a b=>T.graph.depth X.main.root a≤T.graph.depth X.main.root b) := by
  dsimp only
  refine ⟨?_,orderedForest_ordered _ _ _⟩
  intro u mem
  apply (orderedForest_perm T X.main.root _).mem_iff.mpr
  exact Hall.mem_without.mpr ⟨U.core (X.source (show u∈X.fixed++(X.main.centers++X.selected) from List.mem_append_right _ (List.mem_append_right _ mem))),
    X.selected_remain_unplaced u mem⟩

namespace SelectedFront
variable {T : Tree} {w : Nat} (S : SelectedFront T w)

theorem selected_tip_stock
    (live : List (Fin T.order))
    (nativeExisting : ∀ x∈live,x∈T.coreLabels ∨ ∃ v∈S.fixed,x∈withheldLeaves T.graph v) :
    ∀ u∈S.selected,∀ t∈withheldLeaves T.graph u,t∉live :=
  all_selected_tips_unspent T S.selected S.fixed live
    (fun _ um vf=>(List.nodup_append.mp S.nd).2.2 _ vf _ um rfl) nativeExisting

end SelectedFront
end BHPT.SmallCore.ExceptionalSelected
