module
public import BHPT.AtomVertexRejoin
public import BHPT.LeafPacking

@[expose] public section

namespace BHPT.AtomPrep

open Binary Nibble
variable {v g j : Nat} {F : Family g} {S : Fin j→AtomTemplate v g}

/-- Prior payment describes the real image of an original edge
whose two endpoints belonged to the old placed skeleton. -/
structure AtomPriorReceipt (L : OrdinaryVertexLayout F S) where
  source : Leaf.Occurrence F
  paid : Edge v
  oldLow : L.phase source.1 source.2.low=.old
  oldHigh : L.phase source.1 source.2.high=.old
  exactPair : paid.val=Orientation.name
    (L.before source.1 source.2.low,L.before source.1 source.2.high)

structure OrdinaryEdgeLayout (L : OrdinaryVertexLayout F S) where
  sourceEmbedding : (a : Fin j)→Edge.Embedding ((S a).free+(S a).fixed) (F (S a).guest).order
  freeRole : ∀ (a : Fin j) (t : Fin (S a).free),
    L.phase (S a).guest ((sourceEmbedding a).toFun (Fin.castAdd (S a).fixed t))=.ordinary a t
  anchorRole : ∀ (a : Fin j) (t : Fin (S a).fixed),
    L.phase (S a).guest ((sourceEmbedding a).toFun (Fin.natAdd (S a).free t))=.old
  anchorMatches : ∀ (a : Fin j) (t : Fin (S a).fixed),
    L.before (S a).guest ((sourceEmbedding a).toFun (Fin.natAdd (S a).free t))=(S a).anchor t
  prior : List (AtomPriorReceipt L)
  oldDistinct : (prior.map AtomPriorReceipt.paid).Nodup
  oldProtected : ∀ p∈prior,∀ a,(S a).edgeOK p.paid=false
  sourceCovered : ∀ o∈Leaf.occurrences F,
    (L.phase o.1 o.2.low).active=true→(L.phase o.1 o.2.high).active=true→
      (∃ p∈prior,p.source=o) ∨
      (∃ a,∃ e∈(S a).graph.edges,(⟨(S a).guest,Edge.map (sourceEmbedding a) e⟩ : Leaf.Occurrence F)=o)
  terminalParent : ∀ i x y, L.phase i x=.terminal→(F i).graph.Adj x y→y=L.parent i x

def OrdinaryEdgeLayout.source {L : OrdinaryVertexLayout F S} (E : OrdinaryEdgeLayout L)
    (a : Fin j) (e : Edge ((S a).free+(S a).fixed)) : Leaf.Occurrence F :=
  ⟨(S a).guest,Edge.map (E.sourceEmbedding a) e⟩

theorem OrdinaryEdgeLayout.agrees_at_local {L : OrdinaryVertexLayout F S}
    (E : OrdinaryEdgeLayout L) (P : PaidOrdinaryAtoms S) (a : Fin j)
    (x : Fin ((S a).free+(S a).fixed)) :
    L.placed P (S a).guest ((E.sourceEmbedding a).toFun x)=(P.pick a).embedding.toFun x := by
  refine Fin.addCases ?_ ?_ x
  · intro t
    exact L.placed_ordinary P (E.freeRole a t)
  · intro t
    rw [L.placed_old P (E.anchorRole a t),E.anchorMatches,(P.pick a).attends]

theorem OrdinaryEdgeLayout.paid_name {L : OrdinaryVertexLayout F S}
    (E : OrdinaryEdgeLayout L) (P : PaidOrdinaryAtoms S) (a : Fin j)
    (e : Edge ((S a).free+(S a).fixed)) :
    Leaf.oldName (L.frame P) (E.source a e)=(Edge.map (P.pick a).embedding e).val := by
  have R : (Edge.map (P.pick a).embedding e).val=
    Orientation.name ((P.pick a).embedding.toFun e.low,(P.pick a).embedding.toFun e.high) :=
    Leaf.name_ofDistinct (fun q => e.low_ne_high ((P.pick a).embedding.injective q))
  rw [R]
  unfold Leaf.oldName OrdinaryEdgeLayout.source
  change Orientation.name
    (L.placed P (S a).guest (Edge.map (E.sourceEmbedding a) e).low,
      L.placed P (S a).guest (Edge.map (E.sourceEmbedding a) e).high)=_
  unfold Edge.map Edge.ofDistinct
  split
  · simp only [Edge.low,Edge.high,E.agrees_at_local]
  · simp only [Edge.low,Edge.high,E.agrees_at_local]
    exact Orientation.name_swap ((P.pick a).embedding.toFun e.low,(P.pick a).embedding.toFun e.high)

theorem AtomPriorReceipt.paid_name {L : OrdinaryVertexLayout F S}
    (p : AtomPriorReceipt L) (P : PaidOrdinaryAtoms S) :
    Leaf.oldName (L.frame P) p.source=p.paid.val := by
  unfold Leaf.oldName
  change Orientation.name (L.placed P p.source.1 p.source.2.low,
    L.placed P p.source.1 p.source.2.high)=p.paid.val
  rw [L.placed_old P p.oldLow,L.placed_old P p.oldHigh,p.exactPair]

theorem OrdinaryEdgeLayout.name_injective {L : OrdinaryVertexLayout F S}
    (E : OrdinaryEdgeLayout L) (P : PaidOrdinaryAtoms S)
    {o p : Leaf.Occurrence F} (ho : o∈(Leaf.occurrences F).filter (Leaf.internal (L.frame P)))
    (hp : p∈(Leaf.occurrences F).filter (Leaf.internal (L.frame P)))
    (eq : Leaf.oldName (L.frame P) o=Leaf.oldName (L.frame P) p) : o=p := by
  have X := List.mem_filter.mp ho
  have Y := List.mem_filter.mp hp
  have x := Bool.and_eq_true_iff.mp X.2
  have y := Bool.and_eq_true_iff.mp Y.2
  rcases E.sourceCovered o X.1 x.1 x.2 with ⟨q,hq,rfl⟩|⟨a,e,he,rfl⟩ <;>
    rcases E.sourceCovered p Y.1 y.1 y.2 with ⟨r,hr,rfl⟩|⟨b,f,hf,rfl⟩
  · rw [q.paid_name P,r.paid_name P] at eq
    have Q := Binary.eq_of_nodup_key E.prior AtomPriorReceipt.paid E.oldDistinct hq hr (Subtype.ext eq)
    exact congrArg AtomPriorReceipt.source Q
  · change Leaf.oldName (L.frame P) q.source=Leaf.oldName (L.frame P) (E.source b f) at eq
    rw [q.paid_name P,E.paid_name P] at eq
    have l := E.oldProtected q hq b
    have k := (P.pick b).edgesAllowed f hf
    have a : q.paid=Edge.map (P.pick b).embedding f := Subtype.ext eq
    rw [a,k] at l
    cases l
  · change Leaf.oldName (L.frame P) (E.source a e)=Leaf.oldName (L.frame P) r.source at eq
    rw [E.paid_name P,r.paid_name P] at eq
    have l := E.oldProtected r hr a
    have k := (P.pick a).edgesAllowed e he
    have a : r.paid=Edge.map (P.pick a).embedding e := Subtype.ext eq.symm
    rw [a,k] at l
    cases l
  · change Leaf.oldName (L.frame P) (E.source a e)=Leaf.oldName (L.frame P) (E.source b f) at eq
    rw [E.paid_name P,E.paid_name P] at eq
    have p : Edge.map (P.pick a).embedding e=Edge.map (P.pick b).embedding f := Subtype.ext eq
    by_cases same : a=b
    · subst b
      exact congrArg (E.source a) (Leaf.map_edge_inj (P.pick a).embedding p)
    · have h1 : Edge.map (P.pick a).embedding e∈(P.pick a).edges := List.mem_map.mpr ⟨e,he,rfl⟩
      have h2 : Edge.map (P.pick b).embedding f∈(P.pick b).edges := List.mem_map.mpr ⟨f,hf,rfl⟩
      exact False.elim (P.no_shared_edge same h1 (p.symm ▸ h2))

theorem OrdinaryEdgeLayout.frame_edges_distinct {L : OrdinaryVertexLayout F S}
    (E : OrdinaryEdgeLayout L) (P : PaidOrdinaryAtoms S) :
    (Leaf.oldNames (L.frame P)).Nodup := by
  unfold Leaf.oldNames
  exact Binary.nodup_key_of_injective_on _ _ ((Leaf.occurrences_unique F).filter _)
    (fun h₁ h₂ eq => E.name_injective P h₁ h₂ eq)

theorem OrdinaryEdgeLayout.frame_leaf_edges {L : OrdinaryVertexLayout F S}
    (E : OrdinaryEdgeLayout L) (P : PaidOrdinaryAtoms S) : Leaf.LeafEdges (L.frame P) := by
  intro i x y hx rel
  exact E.terminalParent i x y (AtomVertexPhase.inactive.mp hx) rel

/-- Conditional graph rejoin: if all frozen templates were paid and
the residual terminal payment is disjoint from their exact physical
images and the older receipts, the original unmodified family is packed. -/
theorem OrdinaryEdgeLayout.finish {n : Nat} {S : Fin j→AtomTemplate (hostOrder n) g}
    {L : OrdinaryVertexLayout F S} (E : OrdinaryEdgeLayout L) (P : PaidOrdinaryAtoms S)
    {A : List (Directed (hostOrder n))} {allow : Fin g×Fin (hostOrder n)→Bool}
    (B : CompletePayment (Leaf.requests (L.frame P)) A allow)
    (ok : Leaf.Compatible (L.frame P) allow)
    (restDistinct : (A.map Orientation.name).Nodup)
    (disjoint : ∀ e∈Leaf.oldNames (L.frame P),e∉A.map Orientation.name) :
    Nonempty (Packing n F) :=
  Leaf.finish_packing (L.frame P) B ok (E.frame_leaf_edges P) (E.frame_edges_distinct P) restDistinct disjoint

end BHPT.AtomPrep
