module
public import BHPT.SmallCoreSelectedHeavyDate

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted DiffuseOwner
variable {w : Nat} {T : Tree} {H : Graph w} {old : List (Fin T.order)}

/-- Canonical original remaining sorted core. Split the old physical
domain into already-known fixed auxiliary names and actual donor
ancestors; all image values are inherited from the given embedding. -/
noncomputable def HeavyOriginalDate.from_original_prefix
    (f : PartialEmbedding T.graph H old)
    (root : Fin T.order) (aux selected : List (Fin T.order))
    (oldND : old.Nodup) (only : old⊆T.coreLabels)
    (auxOld : aux⊆old) (selCore : selected⊆T.coreLabels)
    (selNew : ∀ u∈selected,u∉old) (both : (selected++aux).Nodup)
    (ind : ∀ u∈selected++aux,∀ v∈selected++aux,¬T.graph.Adj u v)
    (prior : ∀ u∈old,u∉aux→∀ v∈T.coreLabels,v∉old→
      T.graph.depth root u≤T.graph.depth root v) :
    HeavyOriginalDate T H old f := by
  let donors := Hall.without old aux
  let later := orderedForest T root (Hall.without T.coreLabels old)
  have dND : donors.Nodup := oldND.filter _
  have aND := (List.nodup_append.mp both).2.1
  have oldNames : (donors++aux).Perm old := by
    apply (List.perm_ext_iff_of_nodup
      (List.nodup_append.mpr ⟨dND,aND,fun _ h _ am eq=>(Hall.mem_without.mp h).2 (eq.symm ▸ am)⟩) oldND).mpr
    intro u
    rw [List.mem_append,show u∈donors↔u∈old ∧ u∉aux from Hall.mem_without]
    constructor
    · exact fun h=>h.elim And.left (fun k=>auxOld k)
    · intro h
      by_cases hm : u∈aux
      · exact .inr hm
      · exact .inl ⟨h,hm⟩
  have coreND : T.coreLabels.Nodup := (List.nodup_finRange _).filter _
  have laterND : later.Nodup := (orderedForest_perm T root _).nodup_iff.mpr (coreND.filter _)
  have onlyLater (u : Fin T.order) : u∈later ↔ u∈T.coreLabels ∧ u∉old :=
    (orderedForest_perm T root _).mem_iff.trans Hall.mem_without
  have all : (old++later).Perm T.coreLabels := by
    apply (List.perm_ext_iff_of_nodup
      (List.nodup_append.mpr ⟨oldND,laterND,fun _ um _ vm eq=>(onlyLater _ |>.mp vm).2 (eq ▸ um)⟩) coreND).mpr
    intro u
    rw [List.mem_append,onlyLater]
    constructor
    · exact fun h=>h.elim (fun k=>only k) And.left
    · intro h
      by_cases hm : u∈old
      · exact .inl hm
      · exact .inr ⟨h,hm⟩
  exact ⟨root,aux,donors,later,selected,oldNames,(oldNames.append_right _).trans all,
    fun _ h=>onlyLater _ |>.mpr ⟨selCore h,selNew _ h⟩,both,ind,orderedForest_ordered _ _ _,
    fun u um v vm=>prior u (Hall.mem_without.mp um).1 (Hall.mem_without.mp um).2
      v (onlyLater v |>.mp vm).1 (onlyLater v |>.mp vm).2⟩

namespace LargeAssistedSource
variable {n b K q p m : Nat} {U : EligibleSource T n b K q} (X : LargeAssistedSource U p m)
variable (f : PartialEmbedding T.graph H (finalLive X.fixed X.steps))

/-- The guaranteed prefix centers, together with the originally seeded
outside site and guards, become fixed auxiliary sites for the selected
phase. They are not charged again on the selected palette. -/
def allAux := X.fixed++X.main.centers

theorem all_aux_live : X.allAux⊆finalLive X.fixed X.steps := by
  intro u um
  change u∈X.steps.reverse.map Prod.fst++X.fixed
  rw [List.map_reverse,List.mem_append,List.mem_reverse,X.steps_sites]
  rcases List.mem_append.mp um with a|c
  · exact .inr a
  · exact .inl ((orderedForest_perm T X.main.root _).mem_iff.mpr (X.center_in_prefix c))

theorem prefix_nd : (finalLive X.fixed X.steps).Nodup := by
  unfold finalLive
  rw [List.map_reverse,X.steps_sites]
  have ra := List.nodup_append.mp
    (show (X.fixed++(X.main.centers++X.selected)).Nodup from X.distinct)
  have pn : X.prefixOrder.Nodup := (orderedForest_perm T X.main.root _).nodup_iff.mpr
    ((List.nodup_finRange _).filter _ |>.filter _)
  refine List.nodup_append.mpr ⟨(List.reverse_perm _).nodup_iff.mpr pn,ra.1,?_⟩
  intro u up v vf e
  have g := (orderedForest_perm _ _ _).mem_iff.mp (List.mem_reverse.mp up)
  have bar := ((Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp (List.mem_filter.mp g).2).1)).1)
  simp [e ▸ vf] at bar

theorem prefix_prior :
    ∀ u∈finalLive X.fixed X.steps,u∉X.allAux→
      ∀ v∈T.coreLabels,v∉finalLive X.fixed X.steps→
      T.graph.depth X.main.root u≤T.graph.depth X.main.root v := by
  intro u um ua v vc vo
  unfold finalLive at um vo
  rw [List.map_reverse,X.steps_sites,List.mem_append,List.mem_reverse] at um vo
  have inside := um.resolve_right (fun h=>ua (List.mem_append_left _ h))
  have prec := (orderedForest_perm _ _ _).mem_iff.mp inside
  have up := (List.mem_filter.mp prec).2
  have atC := (Bool.and_eq_true_iff.mp up).2
  obtain ⟨c,cm,lim⟩ := List.any_eq_true.mp atC
  have lo : T.graph.depth X.main.root u≤T.graph.depth X.main.root c := of_decide_eq_true lim
  apply Nat.le_trans lo
  by_cases sel : v∈X.selected
  · exact (List.pairwise_append.mp X.order).2.2 c cm v sel
  · apply Nat.le_of_not_ge
    intro hi
    have w : X.withinCenters v=true :=
      List.any_eq_true.mpr ⟨c,cm,decide_eq_true hi⟩
    have g : v∈X.sourcePrefix := List.mem_filter.mpr
      ⟨vc,by simp [show v∉X.fixed from fun h=>vo (.inr h),sel,w]⟩
    exact vo (.inl ((orderedForest_perm _ _ _).mem_iff.mpr g))

/-- True guarded prefix: use the actual embedded original addresses
and the unchanged selected source. Its old donors are now already
placed ancestors, not fresh independent support. -/
noncomputable def heavy_date : HeavyOriginalDate T H (finalLive X.fixed X.steps) f := by
  refine HeavyOriginalDate.from_original_prefix f X.main.root X.allAux X.selected
    X.prefix_nd X.prior_only_core X.all_aux_live ?_ X.selected_remain_unplaced ?_ ?_ X.prefix_prior
  · intro u um
    exact U.core (X.source (show u∈X.fixed++(X.main.centers++X.selected) from
      List.mem_append_right _ (List.mem_append_right _ um)))
  · have h : (X.allAux++X.selected).Nodup := by
      simpa only [allAux,List.append_assoc] using (show (X.fixed++(X.main.centers++X.selected)).Nodup from X.distinct)
    exact List.perm_append_comm.nodup_iff.mpr h
  · intro u um v vm
    have before (x : Fin T.order) (hm : x∈X.selected++X.allAux) :
        x∈X.fixed++(X.main.centers++X.selected) :=
      by simpa only [allAux,List.append_assoc] using (List.perm_append_comm.mem_iff.mp hm :
        x∈X.allAux++X.selected)
    exact U.independent _ (X.source (before _ um)) _ (X.source (before _ vm))

end LargeAssistedSource
end BHPT.SmallCore.ExceptionalSelected
