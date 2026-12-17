module
public import BHPT.SmallCoreAssistedExactGreedy

@[expose] public section

namespace BHPT.SmallCore
namespace ExceptionalSpread
open Assisted RegularGreedy

variable {T : Tree} {E D : List (Edge w)} {Q W qBan wBan : List (Fin w)}
    {lead later : List (Fin T.order)} {tag : Fin T.order→Bool}
    {floor oc core cLoss dLoss : Nat} {root : Fin T.order}

theorem resumed_contains_prefix :
    finalLive ([] : List (Fin T.order)) (spreadMoves lead tag)⊆
      finalLive (finalLive [] (spreadMoves lead tag)) (spreadMoves later tag) := by
  intro x hx
  change x∈((spreadMoves later tag).reverse.map Prod.fst)++_ 
  exact List.mem_append_right _ hx

/-- The deterministic spread continuation realizes the minimum of
every literal current palette and retains every sample/donor address
from the previous real tape. The resulting numeric move list cannot
describe some other placement. Its new source edges alone are paid
and do not collide with any earlier global host edge. -/
theorem resume_spread_exact_greedy
    (f : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E)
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
    (qRate : ∀ y∈W,(targetsInto (outsideOld D f) Q y).length≤cLoss)
    (dRate : ∀ y∈W,(targetsInto (outsideOld D f) W y).length≤dLoss)
    (cRate : ∀ y∈Q,(targetsInto (outsideOld D f) W y).length≤dLoss)
    (global : D.Nodup)
    (labels : Fin d→Fin w) (inj : ∀ x y,labels x=labels y→x=y)
    (same : Q=(List.finRange d).map labels)
    (weight : Fin T.order→Nat) (start : Fin d→Nat) :
    ∃ g : PartialEmbedding T.graph (f.overComplete.ownResidual D)
      (finalLive (finalLive [] (spreadMoves lead tag)) (spreadMoves later tag)),
    ∃ tape : List (Move d),
      (∀ u∈finalLive [] (spreadMoves lead tag),g.image u=f.image u) ∧
      (sampled (spreadMoves later tag)).map g.image=tape.map (fun m => labels m.host) ∧
      tape.map Move.weight=(sampled (spreadMoves later tag)).map weight ∧
      Legal start tape ∧ (∀ e∈tape,floor≤e.allowed.length ∧ e.allowed.Nodup) ∧
      (∀ u∈sampled (spreadMoves later tag),g.image u∈Q ∧ g.image u∉qBan) ∧
      (∀ u∈donorSites (spreadMoves later tag),g.image u∈W ∧ g.image u∉wBan) ∧
      (D++g.payment (PartialEmbedding.resumeOwner (finalLive [] (spreadMoves lead tag)))).Nodup := by
  obtain ⟨R,room',addresses,exactC⟩ :=
    resume_spread_core f nd ordered cImage dImage room size count floor0 ind qRate dRate cRate
  obtain ⟨tape,P,split⟩ := R.choose_exact_greedy labels inj weight Q qBan same floor room' exactC start
  obtain ⟨path,greedy,mass⟩ := P.readout
  obtain ⟨g,kept,read,center,donor⟩ := R.place_addresses _ path Q W qBan wBan addresses
  have available := f.overComplete.resume_replays_fresh D g kept
    (resumed_contains_prefix (lead:=lead) (later:=later) (tag:=tag)) global
  exact ⟨g,tape,kept,read,mass,greedy,split,center,donor,available⟩

end ExceptionalSpread
end BHPT.SmallCore
