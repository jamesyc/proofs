module
public import BHPT.SmallCoreHigh
public import BHPT.Traversal

@[expose] public section

/-! The protected-anchor geometry is a fact about original tree
paths, independent of the random embedding’s probabilities. An order
by original root distance also works after arbitrary vertex deletions;
no new parent assignment is needed within each component. -/
namespace BHPT.SmallCore

theorem adjacent_depth_direction (T : Tree) (root : Fin T.order)
    {x y : Fin T.order} (edge : T.graph.Adj x y) :
    T.graph.depth root x < T.graph.depth root y ∨
      T.graph.depth root y < T.graph.depth root x := by
  let px := Classical.choice (T.connected root x)
  let py := Classical.choice (T.connected root y)
  have link := Graph.adjacent_root_paths T.acyclic px py edge
  rw [Graph.depth_eq T.acyclic px,Graph.depth_eq T.acyclic py]
  rcases link with h | h
  · exact .inl (by simp [h])
  · exact .inr (by simp [h])

/-- In the order of increasing distance from its original root, an
original tree vertex has at most one already placed tree neighbor.
This remains true after deleting any high-site, pivot or slot set. -/
theorem earlier_neighbor_unique (T : Tree) (root : Fin T.order)
    {x y z : Fin T.order} (xy : T.graph.Adj x y) (xz : T.graph.Adj x z)
    (hy : T.graph.depth root y≤T.graph.depth root x)
    (hz : T.graph.depth root z≤T.graph.depth root x) : y=z := by
  have yLt := (adjacent_depth_direction T root xy).resolve_left (by omega)
  have zLt := (adjacent_depth_direction T root xz).resolve_left (by omega)
  have ny : y≠x := T.graph.adj_ne (T.graph.adj_symm xy)
  have nz : z≠x := T.graph.adj_ne (T.graph.adj_symm xz)
  let ey := Edge.ofDistinct y x ny
  let ez := Edge.ofDistinct z x nz
  have inY : ey∈T.graph.edges := Graph.mem_edge_of_adj ny (T.graph.adj_symm xy)
  have inZ : ez∈T.graph.edges := Graph.mem_edge_of_adj nz (T.graph.adj_symm xz)
  have dirY : T.graph.directedPair root ey = (y,x) :=
    T.graph.directedPair_of_lt root ny yLt
  have dirZ : T.graph.directedPair root ez = (z,x) :=
    T.graph.directedPair_of_lt root nz zLt
  have heads : (T.graph.directedPair root ey).2=(T.graph.directedPair root ez).2 := by
    rw [dirY,dirZ]
  have eq := rooted_head_injective T root inY inZ heads
  rw [eq,dirZ] at dirY
  exact (Prod.mk.inj dirY).1.symm

private theorem adjoining_endpoints (G : Graph v) {e : Edge v} (he : e∈G.edges)
    {u w : Fin v} (hu : endpoint e u) (hw : endpoint e w) (ne : u≠w) : G.Adj u w := by
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
  · exact False.elim (ne rfl)
  · exact ⟨e,he,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨e,he,.inr ⟨rfl,rfl⟩⟩
  · exact False.elim (ne rfl)

private theorem contact_path (T : Tree) {e : Edge T.order} (he : e∈T.graph.edges)
    {a x u w : Fin T.order} (aOut : ¬endpoint e a) (xOut : ¬endpoint e x)
    (ne : x≠a) (ue : endpoint e u) (we : endpoint e w)
    (xu : T.graph.Adj x u) (aw : T.graph.Adj a w) :
    ∃ p : T.graph.Path x a, p.tail.head?=some u := by
  let tail := Graph.Path.single (T.graph.adj_symm aw)
  have xneU : x≠u := fun e => xOut (e.symm ▸ ue)
  have xneW : x≠w := fun e => xOut (e.symm ▸ we)
  by_cases same : u=w
  · subst w
    have fresh : x∉u::tail.tail := by simp [tail,Graph.Path.single,xneU,ne]
    exact ⟨tail.prepend xu fresh,rfl⟩
  · have edge := adjoining_endpoints T.graph he ue we same
    have uNeA : u≠a := fun e => aOut (e ▸ ue)
    have fresh : u∉w::tail.tail := by simp [tail,Graph.Path.single,same,uNeA]
    let q := tail.prepend edge fresh
    have next : x∉u::q.tail := by simp [q,tail,Graph.Path.prepend,Graph.Path.single,xneU,xneW,ne]
    exact ⟨q.prepend xu next,rfl⟩

/-- A protected endpoint belongs to an actual slot whose other or
same endpoint touches the anchor. -/
def ProtectedEndpoint (T : Tree) (L : List (Edge T.order)) (anchor u : Fin T.order) : Prop :=
  ∃ e∈L, endpoint e u ∧ ∃ w, endpoint e w ∧ T.graph.Adj anchor w

def OutsideSlots (T : Tree) (L : List (Edge T.order)) (x : Fin T.order) : Prop :=
  ∀ e∈L, ¬endpoint e x

/-- Every other original forest vertex can touch at most one endpoint
among the protected anchor slots. Any two different contacts give
two simple paths to the anchor with different first vertices. -/
theorem protected_contact_unique (T : Tree) (L : List (Edge T.order))
    (original : L⊆T.graph.edges) {anchor x u v : Fin T.order}
    (outsideAnchor : OutsideSlots T L anchor) (outsideX : OutsideSlots T L x)
    (ne : x≠anchor) (uSlot : ProtectedEndpoint T L anchor u)
    (vSlot : ProtectedEndpoint T L anchor v) (xu : T.graph.Adj x u) (xv : T.graph.Adj x v) :
    u=v := by
  obtain ⟨eu,heu,hu,w,hw,aw⟩ := uSlot
  obtain ⟨ev,hev,hv,t,ht,at'⟩ := vSlot
  obtain ⟨p,hp⟩ := contact_path T (original heu) (outsideAnchor _ heu)
    (outsideX _ heu) ne hu hw xu aw
  obtain ⟨q,hq⟩ := contact_path T (original hev) (outsideAnchor _ hev)
    (outsideX _ hev) ne hv ht xv at'
  exact Option.some.inj (hp.symm.trans ((congrArg List.head? (T.acyclic p q)).trans hq))

noncomputable def protectedContacts (T : Tree) (L : List (Edge T.order))
    (anchor x : Fin T.order) : List (Fin T.order) := by
  classical
  exact (List.finRange T.order).filter (fun u =>
    decide (ProtectedEndpoint T L anchor u ∧ T.graph.Adj x u))

theorem protectedContacts_le_one (T : Tree) (L : List (Edge T.order))
    (original : L⊆T.graph.edges) {anchor x : Fin T.order}
    (outsideAnchor : OutsideSlots T L anchor) (outsideX : OutsideSlots T L x)
    (ne : x≠anchor) : (protectedContacts T L anchor x).length≤1 := by
  classical
  let C := protectedContacts T L anchor x
  have nd : C.Nodup := (List.nodup_finRange _).filter _
  have get (u : Fin T.order) (h : u∈C) : ProtectedEndpoint T L anchor u ∧ T.graph.Adj x u := by
    have p := List.mem_filter.mp h
    exact of_decide_eq_true p.2
  by_cases nil : C=[]
  · change C.length≤1
    simp [nil]
  · obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil C nil
    have σ : C⊆[u] := by
      intro v hv
      have a := get v hv
      have b := get u hu
      simp only [List.mem_singleton]
      exact protected_contact_unique T L original outsideAnchor outsideX ne a.1 b.1 a.2 b.2
    simpa only [List.length_singleton] using nd.length_le_of_subset σ

end BHPT.SmallCore
