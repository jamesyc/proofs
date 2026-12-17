module
public import BHPT.SmallCoreExceptionalSpreadSampleDebit
public import BHPT.SmallCoreForestOwnResume

@[expose] public section

namespace BHPT.SmallCore
namespace PartialEmbedding

/-- Turn a genuine partial map into a map into the complete graph
without changing its original labels. -/
def overComplete {G : Graph v} {H : Graph w} {live : List (Fin v)}
    (f : PartialEmbedding G H live) : PartialEmbedding G (Edge.graphComplete w) live where
  image := f.image
  injectiveOn := f.injectiveOn
  adjacent := fun _ _ e => Graph.adj_complete.mpr
    (fun h => G.adj_ne e (f.injectiveOn ‹_› ‹_› h))

end PartialEmbedding

namespace ExceptionalSpread
open Assisted

def spreadDone {T : Tree} (L : List (Fin T.order)) (tag : Fin T.order→Bool) := (spreadMoves L tag).reverse

theorem spread_done_map {T : Tree} (L : List (Fin T.order)) (tag : Fin T.order→Bool) :
    (spreadDone L tag).map Prod.fst=L.reverse := by
  simp [spreadDone,List.map_reverse,spread_move_sites]

theorem spread_done_sample {T : Tree} (L : List (Fin T.order)) (tag : Fin T.order→Bool) :
    sampled (spreadDone L tag)=(L.filter tag).reverse := by
  unfold spreadDone sampled
  rw [List.filter_reverse,List.map_reverse]
  exact congrArg List.reverse (spread_sample_sites L tag)

theorem spread_done_donor {T : Tree} (L : List (Fin T.order)) (tag : Fin T.order→Bool) :
    donorSites (spreadDone L tag)=(donorSites (spreadMoves L tag)).reverse := by
  simp [spreadDone,donorSites,List.filter_reverse,List.map_reverse]

def outsideOld (D : List (Edge w)) {T : Tree} {E : List (Edge w)} {lead : List (Fin T.order)}
    {tag : Fin T.order→Bool}
    (f : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) (finalLive [] (spreadMoves lead tag))) :=
  D.filter (fun e => !decide (e∈f.overComplete.payment (fun _ => true)))

variable {T : Tree} {E D : List (Edge w)} {Q W qBan wBan : List (Fin w)}
    {lead later : List (Fin T.order)} {tag : Fin T.order→Bool}
    {floor oc core cLoss dLoss : Nat} {root : Fin T.order}

/-- Resume from the actual sample embedding after other guests have
used additional real edges. Retain its donor parents and original
addresses. Only the guest's own old-prefix edges are reopened for
its partial map; new edge payments must go through the freshness
theorem `resume_replays_fresh`. -/
theorem resume_spread_core
    (f : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E)
      (finalLive [] (spreadMoves lead tag)))
    (nd : (lead++later).Nodup)
    (ordered : (lead++later).Pairwise (fun u v => T.graph.depth root u≤T.graph.depth root v))
    (cImage : ∀ u∈lead.filter tag,f.image u∈Q)
    (dImage : ∀ u∈donorSites (spreadMoves lead tag),f.image u∈W)
    (room : Room Q W qBan wBan floor oc core 0 cLoss dLoss 0)
    (size : lead.length+later.length≤core)
    (count : (lead.filter tag).length+(later.filter tag).length≤oc)
    (floor0 : 0<floor)
    (ind : ∀ x,tag x=true→∀ y,tag y=true→¬T.graph.Adj x y)
    (qRate : ∀ y∈W,(targetsInto (outsideOld D f) Q y).length≤cLoss)
    (dRate : ∀ y∈W,(targetsInto (outsideOld D f) W y).length≤dLoss)
    (cRate : ∀ y∈Q,(targetsInto (outsideOld D f) W y).length≤dLoss) :
    ∃ R : CoreRun T (f.overComplete.ownResidual D)
        (finalLive [] (spreadMoves lead tag)) (f.overComplete.reopenOwn D) (spreadMoves later tag),
      R.localStock Q floor ∧ R.addresses Q W qBan wBan ∧ R.exactCenters Q qBan := by
  let old := spreadDone lead tag
  let P := f.overComplete.reopenOwn D
  let seed := empty_spread_start T (f.overComplete.ownResidual D) (f.image root)
  have st : ChronologyPrefix (oc:=oc) (core:=core) (Q:=Q) (W:=W)
      tag root seed old (spreadMoves later tag) P := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,by simp⟩
    · change (old.map Prod.fst++[]++(spreadMoves later tag).map Prod.fst).Nodup
      rw [List.append_nil,spread_done_map,spread_move_sites]
      exact ((List.reverse_perm lead).append_right later).nodup_iff.mpr nd
    · simpa [old,spreadDone,spreadMoves] using size
    · simpa [old,spread_done_sample,spread_sample_sites] using count
    · rw [spread_move_sites]
      exact (List.pairwise_append.mp ordered).2.1
    · intro u um z zm
      rw [spread_done_map,List.mem_reverse] at um
      rw [spread_move_sites] at zm
      exact (List.pairwise_append.mp ordered).2.2 u um z zm
    · intro a am
      have : a∈spreadMoves lead tag := List.mem_reverse.mp am
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp this
      rfl
    · intro a am
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp am
      rfl
    · intro u um
      rw [spread_done_sample,List.mem_reverse] at um
      exact cImage u um
    · intro u um
      rw [spread_done_donor,List.mem_reverse] at um
      exact dImage u um
  exact resume_actual_run room tag root seed old (spreadMoves later tag) P st
    floor0 (by simp) ind qRate dRate cRate (by simp)

end ExceptionalSpread
end BHPT.SmallCore
