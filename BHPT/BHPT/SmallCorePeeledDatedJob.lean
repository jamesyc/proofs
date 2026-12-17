module
public import BHPT.SmallCorePeeledRestore
public import BHPT.SmallCorePeeledLargestBound
public import BHPT.SmallCoreExceptionalTipCharge

@[expose] public section

namespace BHPT.SmallCore.Assisted
open MultiLeaf DiffuseOwner

private theorem peel_core_invoice {T : Tree} {H : Graph w} {root : Fin T.order}
    (f : PartialEmbedding T.graph H (peelCoreList T root)) :
    (f.payment (fun _ => true)).length≤T.coreGraph.edges.length+1 := by
  have cover (u) (hm : u∈peelCoreList T root) : u∈T.coreLabels ∨ u=root := by
    rcases List.mem_append.mp hm with inside|outside
    · exact .inl (List.erase_subset ((orderedForest_perm T root _).mem_iff.mp inside))
    · exact .inr (List.mem_singleton.mp outside)
  rw [PartialEmbedding.payment_length]
  let edges := PartialEmbedding.ownedSource T.graph (peelCoreList T root) (fun _ => true)
  have nd : edges.Nodup := ((T.graph.induce _).nodup.filter _)
  by_cases rootCore : root∈T.coreLabels
  · apply Nat.le_trans (nd.length_le_of_subset ?_) (Nat.le_add_right _ 1)
    intro e em
    have data := PartialEmbedding.mem_ownedSource.mp em
    exact (T.graph.mem_induce _ _).mpr ⟨data.1,(cover _ data.2.1).elim id (fun h => h.symm ▸ rootCore),
      (cover _ data.2.2.1).elim id (fun h => h.symm ▸ rootCore)⟩
  · let spokes := T.graph.edges.filter (Graph.incident root)
    have sLen : spokes.length≤1 := by
      change T.graph.degree root≤1
      rw [Tree.mem_coreLabels] at rootCore
      omega
    have sub : edges⊆T.coreGraph.edges++spokes := by
      intro e em
      have d := PartialEmbedding.mem_ownedSource.mp em
      rcases cover _ d.2.1 with lo|lo <;> rcases cover _ d.2.2.1 with hi|hi
      · exact List.mem_append_left _ ((T.graph.mem_induce _ _).mpr ⟨d.1,lo,hi⟩)
      · apply List.mem_append_right
        exact List.mem_filter.mpr ⟨d.1,decide_eq_true (Or.inr hi.symm : root=e.low ∨ root=e.high)⟩
      · apply List.mem_append_right
        exact List.mem_filter.mpr ⟨d.1,decide_eq_true (Or.inl lo.symm : root=e.low ∨ root=e.high)⟩
      · exact False.elim (e.low_ne_high (lo.trans hi.symm))
    have enough := nd.length_le_of_subset sub
    rw [List.length_append] at enough
    change edges.length≤T.coreGraph.edges.length+1
    omega

structure PeeledDatedJob {w : Nat} (T : Tree) (x : Fin w) (heads : List (Fin w))
    (S : PeelStar T x heads) (E : List (Edge w)) (W B : List (Fin w)) where
  core : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) (peelCoreList T S.root)
  root : core.image S.root=x
  placed : ∀ u∈orderedForest T S.root (T.coreLabels.erase S.root),core.image u∈W ∧ core.image u∉B
  complete : Frame T (Edge.graphComplete w)
  stable : ∀ u∈peelCoreList T S.root,complete.placed.image u=core.image u
  exactOld : ∀ u∈S.tips,complete.placed.image u=S.embed.image u
  liveExact : ∀ u,u∈complete.live↔u∈peelCoreList T S.root ∨ u∈S.tips
  bills : (core.payment (fun _ => true)++S.paid).Perm (complete.placed.payment (fun _ => true))
  coreCount : (core.payment (fun _ => true)).length≤T.coreGraph.edges.length+1
  coreSupport : ∀ e∈core.payment (fun _ => true),onPanel (x::W) e ∧ (e.low∈W ∨ e.high∈W)

/-- One native peeled debtor pays only its new core. All earlier tips
are the same literal physical edges, and the two bills are disjoint
through freshness in the real host. -/
theorem pay_peeled_dated {T : Tree} {w : Nat} {x : Fin w} {heads : List (Fin w)}
    (S : PeelStar T x heads) (E : List (Edge w)) (W B : List (Fin w)) (cap loss : Nat)
    (nd : W.Nodup) (hn : heads.Nodup) (size : T.coreLabels.length≤cap)
    (owner : x∉W) (noOwner : x∉heads) (noDonor : ∀ y∈W,y∉heads)
    (free : ∀ y∈W,(debitForest (Edge.graphComplete w) E).Adj x y)
    (degree : ∀ y∈W,(targetsInto E W y).length≤loss)
    (margin : 1+cap+B.length+loss≤W.length) :
    Nonempty (PeeledDatedJob T x heads S E W B) := by
  obtain ⟨f,root,other⟩ := place_peeled_core S E W B cap loss nd size owner free degree margin
  have images (u) (h : u∈peelCoreList T S.root) : f.image u∈x::W := by
    rcases List.mem_append.mp h with ahead|main
    · exact List.mem_cons_of_mem _ (other u ahead).1
    · rw [List.mem_singleton.mp main,root]
      exact List.mem_cons_self
  have noOld (u) (h : u∈peelCoreList T S.root) : f.image u∉heads := fun hit =>
    (List.mem_cons.mp (images u h)).elim (fun eq => noOwner (eq ▸ hit)) (fun m => noDonor _ m hit)
  obtain ⟨Q,stable,old,live,bills⟩ := S.restore_peeled f root hn noOwner noOld
  have badge (e) (em : e∈f.payment (fun _ => true)) : onPanel (x::W) e ∧ (e.low∈W ∨ e.high∈W) := by
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp em
    have h := PartialEmbedding.mem_ownedSource.mp s.property
    have a := images _ h.2.1
    have b := images _ h.2.2.1
    rcases f.transport_ends s with ⟨c,d⟩|⟨c,d⟩
    · refine ⟨⟨c ▸ a,d ▸ b⟩,?_⟩
      rcases List.mem_cons.mp a with lo|lo
      · exact (List.mem_cons.mp b).elim
          (fun hi => False.elim ((f.transport s).low_ne_high (c.trans (lo.trans (hi.symm.trans d.symm)))))
          (fun hi => .inr (d ▸ hi))
      · exact .inl (c ▸ lo)
    · refine ⟨⟨d ▸ b,c ▸ a⟩,?_⟩
      rcases List.mem_cons.mp a with lo|lo
      · exact (List.mem_cons.mp b).elim
          (fun hi => False.elim ((f.transport s).low_ne_high (d.trans (hi.trans (lo.symm.trans c.symm)))))
          (fun hi => .inl (d ▸ hi))
      · exact .inr (c ▸ lo)
  exact ⟨⟨f,root,other,Q,stable,old,live,bills,peel_core_invoice f,badge⟩⟩

end BHPT.SmallCore.Assisted
