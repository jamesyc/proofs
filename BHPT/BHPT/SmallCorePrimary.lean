module
public import BHPT.SmallCoreGiantLeaves
public import BHPT.SmallCoreRowHall

@[expose] public section

/-! Exact primary-bin payment: each secondary site charges its own
parent edge, whether or not the parent is the primary. The residual
giant masks also satisfy Hall by literal pairwise disjointness. -/
namespace BHPT.SmallCore

theorem root_parent_edge (T : Tree) (root : Fin T.order) {x : Fin T.order}
    (ne : x≠root) :
    ∃ e∈T.graph.edges, (T.graph.directedPair root e).2=x := by
  let p := Classical.choice (T.connected root x)
  have split : ∃ L, p.tail=L++[x] := by
    cases h : p.tail with
    | nil =>
      have same : root=x := by simpa [h] using p.endpoint
      exact False.elim (ne same.symm)
    | cons y L =>
      have last : (y::L).getLast?=some x := by simpa [h] using p.endpoint
      exact List.getLast?_eq_some_iff.mp last
  obtain ⟨L,hL⟩ := split
  let a := Graph.endFrom root L
  let q := p.initial L [x] hL (Graph.getLast?_eq_endFrom root L)
  have edge : T.graph.Adj a x := by
    have w := p.isWalk
    rw [hL,Graph.walk_append] at w
    exact w.2.1
  have depth : T.graph.depth root a<T.graph.depth root x := by
    rw [Graph.depth_eq T.acyclic q,Graph.depth_eq T.acyclic p,hL]
    change L.length<(L++[x]).length
    simp
  let e := Edge.ofDistinct a x (T.graph.adj_ne edge)
  refine ⟨e,Graph.mem_edge_of_adj _ edge,?_⟩
  exact congrArg Prod.snd (T.graph.directedPair_of_lt root (T.graph.adj_ne edge) depth)

def primaryUncharged (G : Graph v) (root : Fin v) (Q : List (Fin v)) : List (Edge v) :=
  (spokes G root).filter fun e => decide (other root e∉Q)

/-- Primary incident edges not ending at a selected secondary site
and the selected sites' own parent edges fit in the same original
edge budget. Parent edges are charged even if not primary incidences. -/
theorem primary_charge (T : Tree) (root : Fin T.order) (Q : List (Fin T.order))
    (qnd : Q.Nodup) (away : root∉Q) :
    (primaryUncharged T.graph root Q).length+Q.length≤T.size := by
  let A := primaryUncharged T.graph root Q
  have pickable (x : {x // x∈Q}) :=
    root_parent_edge T root (fun eq => away (eq ▸ x.property))
  let parent (x : {x // x∈Q}) : Edge T.order := Classical.choose (pickable x)
  have used (x : {x // x∈Q}) :
      parent x ∈ T.graph.edges ∧ (T.graph.directedPair root (parent x)).2=x.val :=
    Classical.choose_spec (pickable x)
  have one {x y : {x // x∈Q}} (eq : parent x=parent y) : x=y := by
    apply Subtype.ext
    rw [← (used x).2,eq,(used y).2]
  let E := Q.attach.map parent
  have valNd : (Q.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
  have attNd := List.Pairwise.of_map Subtype.val
    (fun _ _ ne eq => ne (congrArg Subtype.val eq)) valNd
  have eNd : E.Nodup := List.pairwise_map.mpr (attNd.imp (fun ne eq => ne (one eq)))
  have aNd : A.Nodup := (T.graph.nodup.filter _).filter _
  have no (e : Edge T.order) (he : e∈A) : e∉E := by
    intro hi
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp hi
    subst e
    have eSlot := List.mem_filter.mp he
    have rootIn := ((mem_spokes T.graph root _).mp eSlot.1).2
    have xEnd : endpoint (parent x) x.val := by
      rw [← (used x).2]
      unfold Graph.directedPair
      split
      · exact .inr rfl
      · exact .inl rfl
    have ne : x.val≠root := fun eq => away (eq ▸ x.property)
    have whereX := ((endpoint_left_or_other rootIn).mp xEnd).resolve_left ne
    exact (of_decide_eq_true eSlot.2) (whereX ▸ x.property)
  have join : (A++E).Nodup := List.nodup_append.mpr ⟨aNd,eNd,
    fun a ha b hb eq => no a ha (eq.symm ▸ hb)⟩
  have extent : A++E⊆T.graph.edges := by
    intro e he
    rcases List.mem_append.mp he with ha | hb
    · exact ((mem_spokes T.graph root _).mp (List.mem_filter.mp ha).1).1
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
      exact (used x).1
  have h := join.length_le_of_subset extent
  simpa only [A,E,Tree.size,List.length_append,List.length_map,List.length_attach] using h

theorem combined_primary_charge (F : Family m)
    (root : (i : Fin m) → Fin (F i).order) (sites : (i : Fin m) → List (Fin (F i).order))
    (nd : ∀ i, (sites i).Nodup) (away : ∀ i, root i∉sites i) :
    Series (fun i => (primaryUncharged (F i).graph (root i) (sites i)).length) +
      Series (fun i => (sites i).length) ≤ totalEdges F := by
  rw [← series_add]
  exact series_le _ _ (fun i => primary_charge (F i) (root i) (sites i) (nd i) (away i))

/-- Scalar ledger after outgoing special heads have already been paid.
Here the skipped secondary heads were precharged exactly once. -/
theorem primary_residual_bound (n L s R k indeg todo paid : Nat)
    (host : s+R=2*n+1) (load : L≤2*n) (cap : indeg≤2*n-L)
    (skip : todo≤L-k) (support : k≤L)
    (deficit : s-1=k+indeg+paid) :
    todo-paid≤R := by
  omega

theorem disjoint_masks_hall [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (requests : List α) (palette : List β) (group : α→γ) (mask : γ→List β)
    (rn : requests.Nodup) (pn : palette.Nodup)
    (total : requests.length≤palette.length)
    (one : ∀ g, (bucket requests group g).length≤(Hall.without palette (mask g)).length)
    (disjoint : ∀ {g h y}, y∈mask g → y∈mask h → g=h) :
    Nonempty (Hall.Selection (fun (request : α) (y : β) => y∉mask (group request))
      requests palette) := by
  let rel : α→β→Prop := fun req y => y∉mask (group req)
  haveI : DecidableRel rel := fun req y => inferInstanceAs (Decidable (y∉mask (group req)))
  refine Hall.solve rel rn pn ?_
  intro S sn ss
  by_cases empty : S=[]
  · simp [empty]
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil S empty
  by_cases oneGroup : ∀ b∈S, group b=group a
  · have sub : S⊆bucket requests group (group a) := fun b hb =>
      (mem_bucket ..).mpr ⟨ss hb,oneGroup b hb⟩
    have primary := sn.length_le_of_subset sub
    have q := one (group a)
    have allowed : Hall.without palette (mask (group a)) ⊆ Hall.neighbors rel S palette := by
      intro y hy
      have h := Hall.mem_without.mp hy
      exact (Hall.mem_neighbors rel).mpr ⟨h.1,a,ha,h.2⟩
    have nd : (Hall.without palette (mask (group a))).Nodup := Hall.without_nodup pn
    exact Nat.le_trans primary (Nat.le_trans q (nd.length_le_of_subset allowed))
  · have absent : ∃ b∈S, group b≠group a := by
      classical
      exact Classical.byContradiction (fun non => oneGroup (fun b hb =>
        Classical.byContradiction (fun neq => non ⟨b,hb,neq⟩)))
    obtain ⟨b,hb,split⟩ := absent
    have allowed : palette⊆Hall.neighbors rel S palette := by
      intro y hy
      apply (Hall.mem_neighbors rel).mpr
      refine ⟨hy,?_⟩
      by_cases ban : y∈mask (group a)
      · exact ⟨b,hb,fun no => split (disjoint no ban)⟩
      · exact ⟨a,ha,ban⟩
    exact Nat.le_trans (sn.length_le_of_subset ss)
      (Nat.le_trans total (pn.length_le_of_subset allowed))

end BHPT.SmallCore
