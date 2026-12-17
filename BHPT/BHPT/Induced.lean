module
public import BHPT.Rooting
public import BHPT.Stock

@[expose] public section

namespace BHPT

namespace Graph

variable {v : Nat} {G : Graph v}

/-- Retain precisely the internal edges of the active vertex list. -/
def induce (G : Graph v) (L : List (Fin v)) : Graph v :=
  ⟨G.edges.filter (fun e => decide (e.low ∈ L ∧ e.high ∈ L)), G.nodup.filter _⟩

theorem mem_induce (G : Graph v) (L : List (Fin v)) (e : Edge v) :
    e ∈ (G.induce L).edges ↔ e ∈ G.edges ∧ e.low ∈ L ∧ e.high ∈ L := by
  simp [induce]

theorem adj_induce (G : Graph v) (L : List (Fin v)) {x y : Fin v} :
    (G.induce L).Adj x y ↔ G.Adj x y ∧ x ∈ L ∧ y ∈ L := by
  constructor
  · rintro ⟨e,he,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · have h := (G.mem_induce L e).mp he
      exact ⟨⟨e,h.1,.inl ⟨rfl,rfl⟩⟩,h.2⟩
    · have h := (G.mem_induce L e).mp he
      exact ⟨⟨e,h.1,.inr ⟨rfl,rfl⟩⟩,h.2.2,h.2.1⟩
  · rintro ⟨ha,hx,hy⟩
    obtain ⟨e,he,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := ha
    · exact ⟨e,(G.mem_induce L e).mpr ⟨he,hx,hy⟩,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨e,(G.mem_induce L e).mpr ⟨he,hy,hx⟩,.inr ⟨rfl,rfl⟩⟩

theorem lift_walk (G : Graph v) (L : List (Fin v))
    {x : Fin v} {ys : List (Fin v)} (walk : (G.induce L).walk x ys) : G.walk x ys := by
  induction ys generalizing x with
  | nil => trivial
  | cons y ys ih => exact ⟨(G.adj_induce L).mp walk.1 |>.1, ih walk.2⟩

def Path.liftInduced {L : List (Fin v)} {x y : Fin v} (p : (G.induce L).Path x y) :
    G.Path x y := ⟨p.tail,G.lift_walk L p.isWalk,p.endpoint,p.distinct⟩

theorem induce_acyclic (h : G.acyclic) (L : List (Fin v)) : (G.induce L).acyclic :=
  fun p q => h p.liftInduced q.liftInduced

theorem edge_hits (G : Graph v) {x y : Fin v} (h : G.Adj x y) :
    ∃ e ∈ G.edges, (x = e.low ∨ x = e.high) ∧ (y = e.low ∨ y = e.high) := by
  obtain ⟨e,he,⟨h₁,h₂⟩ | ⟨h₁,h₂⟩⟩ := h
  · exact ⟨e,he,.inl h₁,.inr h₂⟩
  · exact ⟨e,he,.inr h₁,.inl h₂⟩

theorem degree_pos_of_adj (G : Graph v) {x y : Fin v} (h : G.Adj x y) : 0 < G.degree x := by
  obtain ⟨e,he,hx,_⟩ := G.edge_hits h
  unfold degree
  exact List.length_pos_of_mem (a := e) (by simp [he,hx])

theorem degree_two_of_distinct_neighbors (G : Graph v) {x y z : Fin v}
    (h₁ : G.Adj x y) (h₂ : G.Adj x z) (diff : y ≠ z) : 2 ≤ G.degree x := by
  obtain ⟨e,he,ey⟩ := h₁
  obtain ⟨f,hf,fz⟩ := h₂
  have hne : e ≠ f := by
    intro ef
    subst f
    rcases ey with ey | ey <;> rcases fz with fz | fz
    · exact diff (ey.2.trans fz.2.symm)
    · exact e.low_ne_high (ey.1.symm.trans fz.1)
    · exact e.low_ne_high (fz.1.symm.trans ey.1)
    · exact diff (ey.2.trans fz.2.symm)
  have ein : e ∈ G.edges.filter (fun a => decide (x = a.low ∨ x = a.high)) :=
    List.mem_filter.mpr ⟨he,decide_eq_true (ey.elim (fun h => .inl h.1) (fun h => .inr h.1))⟩
  have fin : f ∈ G.edges.filter (fun a => decide (x = a.low ∨ x = a.high)) :=
    List.mem_filter.mpr ⟨hf,decide_eq_true (fz.elim (fun h => .inl h.1) (fun h => .inr h.1))⟩
  have hn : [e,f].Nodup := by simp [hne]
  have hl := hn.length_le_of_subset
    (l₂ := G.edges.filter (fun a => decide (x = a.low ∨ x = a.high)))
    (fun {a} hm => by
      simp at hm
      rcases hm with rfl | rfl
      · exact ein
      · exact fin)
  exact hl

end Graph

namespace Tree

def coreLabels (T : Tree) : List (Fin T.order) :=
  (List.finRange T.order).filter (fun x => decide (2 ≤ T.graph.degree x))

theorem mem_coreLabels (T : Tree) (x : Fin T.order) :
    x ∈ T.coreLabels ↔ 2 ≤ T.graph.degree x := by simp [coreLabels]

def coreGraph (T : Tree) : Graph T.order := T.graph.induce T.coreLabels

theorem core_acyclic (T : Tree) : T.coreGraph.acyclic :=
  T.graph.induce_acyclic T.acyclic T.coreLabels

private theorem walk_on_core (T : Tree) {x : Fin T.order} {L : List (Fin T.order)}
    (start : x ∈ T.coreLabels) (finish : Graph.endFrom x L ∈ T.coreLabels)
    (walk : T.graph.walk x L) (nodup : (x::L).Nodup) :
    T.coreGraph.walk x L := by
  induction L generalizing x with
  | nil => trivial
  | cons y L ih =>
    have hy : y ∈ T.coreLabels := by
      cases L with
      | nil => exact finish
      | cons z L =>
        have ne : x ≠ z := by
          intro h
          exact (List.nodup_cons.mp nodup).1 (h ▸ (by simp : z ∈ y :: z :: L))
        exact (T.mem_coreLabels y).mpr
          (T.graph.degree_two_of_distinct_neighbors (T.graph.adj_symm walk.1) walk.2.1 ne)
    exact ⟨(T.graph.adj_induce T.coreLabels).mpr ⟨walk.1,start,hy⟩,
      ih hy finish walk.2 (List.nodup_cons.mp nodup).2⟩

theorem core_connected (T : Tree) {x y : Fin T.order}
    (hx : x ∈ T.coreLabels) (hy : y ∈ T.coreLabels) : Nonempty (T.coreGraph.Path x y) := by
  obtain ⟨p⟩ := T.connected x y
  have he : Graph.endFrom x p.tail = y :=
    Option.some.inj ((Graph.getLast?_eq_endFrom x p.tail).symm.trans p.endpoint)
  exact ⟨⟨p.tail,T.walk_on_core hx (he.symm ▸ hy) p.isWalk p.distinct,p.endpoint,p.distinct⟩⟩

theorem core_edge_count (T : Tree) {r : Fin T.order} (hr : r ∈ T.coreLabels) :
    T.coreGraph.edges.length + 1 = T.coreCount :=
  T.coreGraph.rooted_count T.coreLabels r T.core_acyclic
    (List.Pairwise.filter _ (List.nodup_finRange _)) hr
    (fun e he => ((T.graph.mem_induce T.coreLabels e).mp he).2)
    (fun _ hx => T.core_connected hr hx)

end Tree

end BHPT
