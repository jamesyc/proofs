module
public import BHPT.SmallCoreExceptionalSpreadExactContinuation
public import BHPT.SmallCoreForestResumeNative

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSpread RegularGreedy
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {T : Tree} {E before : List (Edge (m+1+p))} {Q W qBan wBan : List (Fin (m+1+p))}
    {lead later : List (Fin T.order)} {tag : Fin T.order→Bool}
    {floor oc core cLoss dLoss : Nat} {root : Fin T.order}

/-- Apply the actual physical greedy continuation and append its
distinct newly paid original edges to the true Layout history.
The old sample maps are read in place, not reinstalled. -/
theorem EarlyRun.resume_spread_greedy
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits before)
    (f : PartialEmbedding T.graph (debitForest Z.hostGraph E)
      (finalLive [] (spreadMoves lead tag)))
    (nd : (lead++later).Nodup)
    (ordered : (lead++later).Pairwise (fun u v => T.graph.depth root u≤T.graph.depth root v))
    (cImage : ∀ u∈lead.filter tag,f.image u∈Q)
    (dImage : ∀ u∈donorSites (spreadMoves lead tag),f.image u∈W)
    (room : Assisted.Room Q W qBan wBan floor oc core 0 cLoss dLoss 0)
    (size : lead.length+later.length≤core)
    (count : (lead.filter tag).length+(later.filter tag).length≤oc)
    (floor0 : 0<floor)
    (ind : ∀ x,tag x=true→∀ y,tag y=true→¬T.graph.Adj x y)
    (qRate : ∀ y∈W,(targetsInto (outsideOld (Z.internalDebits++before) f) Q y).length≤cLoss)
    (dRate : ∀ y∈W,(targetsInto (outsideOld (Z.internalDebits++before) f) W y).length≤dLoss)
    (cRate : ∀ y∈Q,(targetsInto (outsideOld (Z.internalDebits++before) f) W y).length≤dLoss)
    (palette : (Q++W)⊆Z.outerLabels)
    (label : Fin d→Fin (m+1+p)) (inj : ∀ x y,label x=label y→x=y)
    (same : Q=(List.finRange d).map label)
    (weight : Fin T.order→Nat) (start : Fin d→Nat) :
    ∃ g : PartialEmbedding T.graph (f.overComplete.ownResidual (Z.internalDebits++before))
      (finalLive (finalLive [] (spreadMoves lead tag)) (spreadMoves later tag)),
    ∃ tape : List (Move d),∃ after : List (Edge (m+1+p)),
      Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits after) ∧
      after.Perm (before++g.payment (PartialEmbedding.resumeOwner (finalLive [] (spreadMoves lead tag)))) ∧
      (∀ u∈finalLive [] (spreadMoves lead tag),g.image u=f.image u) ∧
      (sampled (spreadMoves later tag)).map g.image=tape.map (fun m => label m.host) ∧
      tape.map Move.weight=(sampled (spreadMoves later tag)).map weight ∧
      Legal start tape ∧ (∀ e∈tape,floor≤e.allowed.length ∧ e.allowed.Nodup) ∧
      (∀ u∈sampled (spreadMoves later tag),g.image u∈Q ∧ g.image u∉qBan) ∧
      (∀ u∈donorSites (spreadMoves later tag),g.image u∈W ∧ g.image u∉wBan) := by
  obtain ⟨g,tape,keep,placed,weights,legal,room',centers,donors,ok⟩ :=
    resume_spread_exact_greedy f nd ordered cImage dImage room size count floor0 ind qRate dRate cRate
      (run.disjoint Z Z.internal_debits_nodup) label inj same weight start
  have safe (u : Fin T.order)
      (um : u∈finalLive (finalLive [] (spreadMoves lead tag)) (spreadMoves later tag)) :
      g.image u∈Z.outerLabels := by
    apply palette
    rw [finalLive,List.map_reverse,List.mem_append,List.mem_reverse] at um
    rcases um with laterMem|old
    · exact ((roster_split (spreadMoves later tag) u).mp laterMem).elim
        (fun h => List.mem_append_left _ (centers u h).1) (fun h => List.mem_append_right _ (donors u h).1)
    · rw [keep u old]
      rw [finalLive,List.map_reverse,List.append_nil,List.mem_reverse] at old
      exact ((roster_split (spreadMoves lead tag) u).mp old).elim
        (fun h => List.mem_append_left _ (cImage u (spread_sample_sites lead tag ▸ h)))
        (fun h => List.mem_append_right _ (dImage u h))
  obtain ⟨after,hist,pay⟩ := run.append_native_resume Z f.overComplete g keep
    (resumed_contains_prefix (lead:=lead) (later:=later) (tag:=tag)) safe
  exact ⟨g,tape,after,hist,pay,keep,placed,weights,legal,room',centers,donors⟩

end BHPT.SmallCore.Regular.Layout
