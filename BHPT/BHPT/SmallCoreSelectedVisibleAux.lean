module
public import BHPT.SmallCoreSelectedHeavyRoutes
public import BHPT.SmallCoreAssistedRooted

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted DiffuseOwner
variable {T : Tree} {w : Nat} {H : Graph w}

namespace HeavyOriginalDate
variable {old : List (Fin T.order)} {f : PartialEmbedding T.graph H old}
  (S : HeavyOriginalDate T H old f)

def VisibleAux (cap : Nat) : Prop :=
  ∀ x∈S.later,(visibleNeighbors (T:=T) (old:=S.aux) x).length≤cap

theorem visible_aux_of_small (cap : Nat) (small : S.aux.length≤cap) : S.VisibleAux cap :=
  fun _ _ => Nat.le_trans (List.length_filter_le _ _) small

theorem visible_aux_mono {k z : Nat} (S0 : S.VisibleAux k) (le : k≤z) : S.VisibleAux z :=
  fun x h=>Nat.le_trans (S0 x h) le

end HeavyOriginalDate

namespace LargeAssistedSource
variable {n b K q p m : Nat} {U : EligibleSource T n b K q} (X : LargeAssistedSource U p m)
variable (f : PartialEmbedding T.graph H (finalLive X.fixed X.steps))

/-- All already placed prefix centers are no deeper than a genuinely
new rooted core name. Initial guards/outside alone are exempt. -/
theorem center_prior (c : Fin T.order) (cm : c∈X.main.centers)
    (v : Fin T.order) (vc : v∈T.coreLabels) (vo : v∉finalLive X.fixed X.steps) :
    T.graph.depth X.main.root c≤T.graph.depth X.main.root v := by
  by_cases sel : v∈X.selected
  · exact (List.pairwise_append.mp X.order).2.2 c cm v sel
  · apply Nat.le_of_not_ge
    intro hi
    have test : X.withinCenters v=true := List.any_eq_true.mpr ⟨c,cm,decide_eq_true hi⟩
    have notFixed : v∉X.fixed := fun h=>vo (List.mem_append_right _ h)
    have inside : v∈X.sourcePrefix := List.mem_filter.mpr ⟨vc,by simp [notFixed,sel,test]⟩
    exact vo (List.mem_append_left _ (by
      rw [List.map_reverse,X.steps_sites,List.mem_reverse]
      exact (orderedForest_perm _ _ _).mem_iff.mpr inside))

theorem heavy_date_visible : (X.heavy_date f).VisibleAux 4 := by
  intro v vm
  change v∈orderedForest T X.main.root (Hall.without T.coreLabels (finalLive X.fixed X.steps)) at vm
  have h := Hall.mem_without.mp ((orderedForest_perm _ _ _).mem_iff.mp vm)
  have nd : (X.fixed++(X.main.centers++X.selected)).Nodup := X.distinct
  have cn := (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1
  have count := prev_nbr_single T X.main.root v X.main.centers cn (fun c hc=>X.center_prior c hc v h.1 h.2)
  change (visibleNeighbors (T:=T) (old:=X.fixed++X.main.centers) v).length≤4
  rw [visible_neighbors_append,List.length_append]
  have guard : (visibleNeighbors (T:=T) (old:=X.fixed) v).length≤3 :=
    List.length_filter_le _ _
  omega

end LargeAssistedSource
end BHPT.SmallCore.ExceptionalSelected

namespace BHPT.SmallCore.ExceptionalSpread
open Assisted ExceptionalSelected
variable {T : Tree} {w : Nat} {root : Fin T.order} {sample extra sel : List (Fin T.order)}
    (S : SpreadTimeline T root sample extra sel) {H : Graph w}

theorem SpreadTimeline.heavy_date_visible
    (f : PartialEmbedding T.graph H
      (finalLive (finalLive [] (spreadMoves S.lead (fun u=>decide (u∈sample++extra))))
        (spreadMoves S.middle (fun u=>decide (u∈sample++extra)))))
    (selectedND : (sample++extra++sel).Nodup)
    (independent : ∀ u∈sample++extra++sel,∀ v∈sample++extra++sel,¬T.graph.Adj u v) :
    (S.heavy_date f selectedND independent).VisibleAux 1 := by
  intro v vm
  change v∈S.rest at vm
  have early : ∀ u∈sample++extra,u∈S.lead++S.middle := by
    intro u um
    rcases List.mem_append.mp um with a|b
    · exact List.mem_append_left _ (List.mem_filter.mp (S.sampleExact.mem_iff.mpr a)).1
    · exact List.mem_append_right _ (List.mem_filter.mp (S.auxExact.mem_iff.mpr b)).1
  exact prev_nbr_single T root v _ (List.nodup_append.mp selectedND).1
    (fun u um=>(List.pairwise_append.mp S.order).2.2 u (early u um) v vm)

end BHPT.SmallCore.ExceptionalSpread
