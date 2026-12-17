module
public import BHPT.GraphPruning
public import BHPT.Traversal

@[expose] public section

namespace BHPT.AtomPrep

open ForestRoutes
variable {v : Nat}

private theorem ofDistinct_incident_left {x y : Fin v} (h : x≠y) :
    decide (x=(Edge.ofDistinct x y h).low ∨ x=(Edge.ofDistinct x y h).high)=true := by
  unfold Edge.ofDistinct
  split <;> simp [Edge.low,Edge.high]

theorem degree_two_of_neighbors (G : Graph v) {x y z : Fin v}
    (a : G.Adj x y) (b : G.Adj x z) (ne : y≠z) : 2≤G.degree x := by
  let e := Edge.ofDistinct x y (Graph.adj_ne a)
  let f := Edge.ofDistinct x z (Graph.adj_ne b)
  have en : e≠f := Edge.distinct_from_one_endpoint _ _ ne
  have nd : ([e,f] : List (Edge v)).Nodup := by simp [en]
  change 2≤(G.edges.filter (fun t => decide (x=t.low ∨ x=t.high))).length
  apply List.Nodup.length_le_of_subset nd
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact List.mem_filter.mpr ⟨G.mem_edge_of_adj _ a,ofDistinct_incident_left _⟩
  · exact List.mem_filter.mpr ⟨G.mem_edge_of_adj _ b,ofDistinct_incident_left _⟩

theorem route_child_adj (G : Graph v) (r : Fin v) (a : G.acyclic) {x y : Fin v}
    (p : G.Path r x) (q : G.Path r y)
    (child : graphRoute G r y=graphRoute G r x++[y]) : G.Adj x y := by
  rw [graph_route_eq G r x a p,graph_route_eq G r y a q] at child
  have e := (List.cons.inj child).2
  have w := q.isWalk
  rw [e] at w
  change G.walk r (p.tail++[y]) at w
  rw [Graph.walk_append] at w
  have endp : Graph.endFrom r p.tail=x :=
    Option.some.inj ((Graph.getLast?_eq_endFrom r p.tail).symm.trans p.endpoint)
  rw [endp] at w
  exact w.2.1

theorem route_parent (G : Graph v) (r : Fin v) {x : Fin v}
    (p : G.Path r x) (notroot : x≠r) :
    ∃ u∈r::p.tail,G.Adj x u := by
  have ex : ∃ A,p.tail=A++[x] := by
    cases h : p.tail with
    | nil => exact False.elim (notroot (by simpa [h] using p.endpoint.symm))
    | cons y A =>
      have h' : (y::A).getLast?=some x := by simpa only [h,List.getLast?_cons_cons] using p.endpoint
      exact List.getLast?_eq_some_iff.mp h'
  obtain ⟨A,e⟩ := ex
  let u := Graph.endFrom r A
  have w := p.isWalk
  rw [e,Graph.walk_append] at w
  have m : u∈r::A := List.mem_of_getLast? (Graph.getLast?_eq_endFrom r A)
  exact ⟨u,by rw [e]; exact List.mem_append_left _ m,G.adj_symm w.2.1⟩

/-- No non-root leaf of the active component is selected as a
separator. In particular the size pruning does not consume the
degree-one tips reserved for the S terminal stage. -/
theorem pruning_skips_leaf (G : Graph v) (r : Fin v) (a : G.acyclic)
    (U : List (Fin v)) (K : Nat) (P : (graphRoutes G r a).Pruning U K)
    (reach : ∀ x∈U,Nonempty (G.Path r x)) (cl : (graphRoutes G r a).Closed U)
    (nd : U.Nodup) (K1 : 1≤K) {x : Fin v} (xu : x∈U) (nr : x≠r) (leaf : G.degree x≤1) :
    x∉P.marks := by
  let R := graphRoutes G r a
  have none (y : Fin v) (yu : y∈U) (e : R.route y=R.route x++[y]) : False := by
    let p := Classical.choice (reach x xu)
    let q := Classical.choice (reach y yu)
    obtain ⟨z,hz,k⟩ := route_parent G r p nr
    have w := route_child_adj G r a p q e
    have ym : y∉R.route x := R.cut_not_in_child e
    have zn : z≠y := by
      intro eq
      apply ym
      change y∈graphRoute G r x
      rw [graph_route_eq G r x a p]
      exact eq ▸ hz
    have two := degree_two_of_neighbors G k w zn
    omega
  exact R.unmarked_childless P nd cl K1 x none

end BHPT.AtomPrep
