module
public import BHPT.SmallCoreProtectedRow

@[expose] public section

/-! The actual protected roster attached to an original anchor, and the
two deterministic jump/total budgets for ordinary forest exposure. -/
namespace BHPT.SmallCore
namespace SlotJoin

theorem vertices_nodup (T : Tree) {K : Nat} {L : List (Edge T.order)}
    (slots : InducedSlots T K L) : (vertices L).Nodup := by
  unfold vertices
  apply List.pairwise_flatMap.mpr
  refine ⟨fun e _ => by simp [e.low_ne_high],?_⟩
  refine slots.distinct.imp_of_mem (fun {g h} he hf ne x hx y hy eq => ?_)
  have hx' : endpoint g x := by simpa [endpoint] using hx
  have hy' : endpoint h y := by simpa [endpoint] using hy
  exact slots.separated g he h hf ne ⟨x,y,hx',hy',.inl eq⟩

theorem slot_contact_stock (T : Tree) {K : Nat} {L : List (Edge T.order)}
    (slots : InducedSlots T K L) (forest : List (Fin T.order)) (fn : forest.Nodup) :
    mass forest (contactCount T (vertices L))≤2*K*L.length :=
  endpoint_contact_mass T K slots (vertices L) forest (vertices_nodup T slots) fn
    (fun _ h => mem_vertices.mp h)

noncomputable def anchorSlots (T : Tree) (L : List (Edge T.order)) (anchor : Fin T.order) :
    List (Edge T.order) := by
  classical
  exact L.filter (fun e => decide (T.graph.Adj anchor e.low ∨ T.graph.Adj anchor e.high))

theorem mem_anchorSlots {T : Tree} {L : List (Edge T.order)} {anchor : Fin T.order}
    {e : Edge T.order} :
    e∈anchorSlots T L anchor ↔ e∈L ∧ (T.graph.Adj anchor e.low ∨ T.graph.Adj anchor e.high) := by
  classical
  simp [anchorSlots]

theorem anchorSlots_induced (T : Tree) {K : Nat} {L : List (Edge T.order)}
    (slots : InducedSlots T K L) (anchor : Fin T.order) :
    InducedSlots T K (anchorSlots T L anchor) :=
  induced_subroster slots (slots.distinct.filter _) (fun _ h => (mem_anchorSlots.mp h).1)

/-- A real original slot cannot touch the same outside anchor at both
ends: these two single-edge paths would have equal depth yet adjacent
endpoints, contradicting acyclicity. -/
theorem anchor_one_per_slot (T : Tree) (anchor : Fin T.order) {e : Edge T.order}
    (original : e∈T.graph.edges) (left : T.graph.Adj anchor e.low)
    (right : T.graph.Adj anchor e.high) : False := by
  let a := Graph.Path.single left
  let b := Graph.Path.single right
  have d0 := Graph.depth_eq T.acyclic a
  have d1 := Graph.depth_eq T.acyclic b
  change T.graph.depth anchor e.low=1 at d0
  change T.graph.depth anchor e.high=1 at d1
  have step := adjacent_depth_direction T anchor
    (show T.graph.Adj e.low e.high from ⟨e,original,.inl ⟨rfl,rfl⟩⟩)
  omega

/-- The protected roster has exactly h₀ slots, not up to a factor of
two: an original slot can contribute only one anchor adjacency. -/
theorem anchorSlots_count (T : Tree) (L : List (Edge T.order)) (anchor : Fin T.order)
    (original : L⊆T.graph.edges) :
    (anchorSlots T L anchor).length=contactCount T (vertices L) anchor := by
  classical
  induction L with
  | nil => rfl
  | cons e L ih =>
    have h := ih (fun x hx => original (List.mem_cons_of_mem _ hx))
    have split : ([e.low,e.high]++vertices L) = vertices (e::L) := by rfl
    have shift : (anchorSlots T (e::L) anchor).length =
        (if T.graph.Adj anchor e.low ∨ T.graph.Adj anchor e.high then 1 else 0)+
          (anchorSlots T L anchor).length := by
      unfold anchorSlots
      rw [List.filter_cons]
      by_cases yes : T.graph.Adj anchor e.low ∨ T.graph.Adj anchor e.high <;> simp [yes,Nat.add_comm]
    rw [shift,←split]
    unfold contactCount
    rw [List.filter_append,List.length_append,←show contactCount T (vertices L) anchor =
      ((vertices L).filter (fun y => decide (T.graph.Adj anchor y))).length from rfl,←h]
    by_cases low : T.graph.Adj anchor e.low
    · have hi : ¬T.graph.Adj anchor e.high :=
        fun hi => anchor_one_per_slot T anchor (original List.mem_cons_self) low hi
      simp [low,hi]
    · by_cases high : T.graph.Adj anchor e.high <;> simp [low,high]

/-- Outside the actual protected anchor, each true low vertex contributes
at most one to the protected contact test. -/
theorem protected_weight_one (T : Tree) {K : Nat} {L : List (Edge T.order)}
    (slots : InducedSlots T K L) (anchor x : Fin T.order)
    (outsideAnchor : OutsideSlots T L anchor) (outsideX : OutsideSlots T L x) (ne : x≠anchor) :
    contactCount T (vertices (anchorSlots T L anchor)) x≤1 := by
  classical
  let L' := anchorSlots T L anchor
  let S := contacts T L' x
  have sn : S.Nodup := (vertices_nodup T (anchorSlots_induced T slots anchor)).filter _
  have transfer : S⊆protectedContacts T L anchor x := by
    intro y hy
    obtain ⟨whereIn,e⟩ := mem_contacts.mp hy
    obtain ⟨g,hg,yEdge⟩ := mem_vertices.mp whereIn
    obtain ⟨original,touching⟩ := mem_anchorSlots.mp hg
    have p : ProtectedEndpoint T L anchor y := by
      refine ⟨g,original,yEdge,?_⟩
      rcases touching with low | high
      · exact ⟨g.low,.inl rfl,low⟩
      · exact ⟨g.high,.inr rfl,high⟩
    unfold protectedContacts
    exact List.mem_filter.mpr ⟨List.mem_finRange y,decide_eq_true ⟨p,e⟩⟩
  have orig : L⊆T.graph.edges := fun e h => (slot_edges_orig T slots h).1
  exact Nat.le_trans (sn.length_le_of_subset transfer)
    (protectedContacts_le_one T L orig outsideAnchor outsideX ne)

end SlotJoin
end BHPT.SmallCore
