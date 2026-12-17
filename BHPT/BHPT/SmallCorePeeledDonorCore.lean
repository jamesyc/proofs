module
public import BHPT.SmallCoreAssistedPeelStar
public import BHPT.SmallCoreOriginalPaidRehost
public import BHPT.SmallCoreAssistedDebitUpdate
public import BHPT.SmallCoreForestPalette

@[expose] public section

namespace BHPT.SmallCore.Assisted
open DiffuseOwner

noncomputable def peelCoreList (T : Tree) (r : Fin T.order) :=
  orderedForest T r (T.coreLabels.erase r)++[r]

theorem peel_core_covers (T : Tree) (r : Fin T.order) : T.coreLabels⊆peelCoreList T r := by
  intro u hu
  by_cases eq : u=r
  · exact List.mem_append_right _ (List.mem_singleton.mpr eq)
  · exact List.mem_append_left _ ((orderedForest_perm T r _).mem_iff.mpr
      ((List.mem_erase_of_ne eq).mpr hu))

/-- Complete a genuine peeled star's original core from the entire
current native donor palette. The earlier paid original tips are left
alone. There is no external existence hypothesis for the new map. -/
theorem place_peeled_core {T : Tree} {w : Nat} {x : Fin w} {heads : List (Fin w)}
    (S : PeelStar T x heads) (E : List (Edge w)) (W B : List (Fin w)) (cap loss : Nat)
    (nd : W.Nodup) (size : T.coreLabels.length≤cap) (owner : x∉W)
    (free : ∀ y∈W,(debitForest (Edge.graphComplete w) E).Adj x y)
    (degree : ∀ y∈W,(targetsInto E W y).length≤loss)
    (margin : 1+cap+B.length+loss≤W.length) :
    ∃ f : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) (peelCoreList T S.root),
      f.image S.root=x ∧
      (∀ u∈orderedForest T S.root (T.coreLabels.erase S.root),f.image u∈W ∧ f.image u∉B) := by
  let H := debitForest (Edge.graphComplete w) E
  let pending := orderedForest T S.root (T.coreLabels.erase S.root)
  let start := peelAnchor T S.root x
  let seed := start.rehostPaid (J:=H) (by
    intro e h
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
    have a := PartialEmbedding.mem_ownedSource.mp s.property
    exact False.elim (s.val.low_ne_high
      ((List.mem_singleton.mp a.2.1).trans (List.mem_singleton.mp a.2.2.1).symm)))
  have cn : T.coreLabels.Nodup := (List.nodup_finRange _).filter _
  have pendND : pending.Nodup := (orderedForest_perm T S.root _).nodup_iff.mpr (cn.erase _)
  have noRoot : S.root∉pending := fun h => cn.not_mem_erase ((orderedForest_perm T S.root _).mem_iff.mp h)
  have allND : (pending++[S.root]).Nodup := List.nodup_append.mpr ⟨pendND,by simp,
    fun a am y hy eq => noRoot ((eq.trans (List.mem_singleton.mp hy)) ▸ am)⟩
  have ps : pending.length≤cap :=
    Nat.le_trans (pendND.length_le_of_subset (fun _ h =>
      List.erase_subset ((orderedForest_perm T S.root _).mem_iff.mp h))) size
  have pair (y : Fin w) (yw : y∈W) :
      pending.length+B.length+(targetsInto E W y).length≤
        (forestNeighbors (Edge.graphComplete w) W y).length := by
    have full := maskForest_length (banned:=[y]) nd
    have sub : maskForest W [y]⊆forestNeighbors (Edge.graphComplete w) W y := fun a ah =>
      let z := mem_maskForest.mp ah
      mem_forestNeighbors.mpr ⟨z.1,Graph.adj_complete.mpr
        (fun h => z.2 (List.mem_singleton.mpr h.symm))⟩
    have count := (maskForest_nodup (banned:=[y]) nd).length_le_of_subset sub
    have maxDeg := degree y yw
    simp only [List.length_singleton] at full
    omega
  obtain ⟨f,rooted,placed⟩ := completeForestFromReserve T (Edge.graphComplete w) H S.root
    W B (targetsInto E W) (fun y => y∈W) [S.root] [] pending seed nd
    (fun _ h => (mem_maskForest.mp h).1) (by simpa using allND)
    (by simpa using orderedForest_ordered T S.root (T.coreLabels.erase S.root))
    (by simp only [List.nil_append]; omega) (by simp)
    (by simpa only [List.nil_append] using pair)
    (fun u _ v vm off original => by
      apply debit_adj_of_fresh_name E ((Graph.adj_complete.mp original))
      exact fun h => off (old_target_into h vm))
    (fun y hy u ur eq => by
      have um : u=S.root := List.mem_singleton.mp ur
      have h : y=x := eq
      exact owner (h ▸ (mem_maskForest.mp hy).1))
    (fun _ _ u hm _ y hy => by
      change H.Adj y x
      exact H.adj_symm (free y (mem_maskForest.mp hy).1))
  exact ⟨f,rooted S.root (List.mem_singleton.mpr rfl),placed⟩

end BHPT.SmallCore.Assisted
