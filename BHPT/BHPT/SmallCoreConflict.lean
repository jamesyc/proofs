module
public import BHPT.SmallCorePruning

@[expose] public section

/-! Structural bound for strong edge coloring of the retained forest.
The order used here is original rooted depth, even if pruning
disconnects the tree. -/

namespace BHPT.SmallCore

variable {v : Nat}

def endpoint (e : Edge v) (x : Fin v) : Prop := x = e.low ∨ x = e.high

def closeEdges (G : Graph v) (e f : Edge v) : Prop :=
  ∃ x y, endpoint e x ∧ endpoint f y ∧ (x = y ∨ G.Adj x y)

theorem closeEdges_symm {G : Graph v} {e f : Edge v} (h : closeEdges G e f) :
    closeEdges G f e := by
  obtain ⟨x,y,hx,hy,eq | adjacent⟩ := h
  · exact ⟨y,x,hy,hx,.inl eq.symm⟩
  · exact ⟨y,x,hy,hx,.inr (G.adj_symm adjacent)⟩

private theorem oriented_endpoint (G : Graph v) (r x : Fin v) (e : Edge v) :
    endpoint e x ↔ x = (G.directedPair r e).1 ∨ x = (G.directedPair r e).2 := by
  unfold endpoint Graph.directedPair
  split
  · rfl
  · exact or_comm

private theorem oriented_depth (T : Tree) (r : Fin T.order) {e : Edge T.order}
    (he : e ∈ T.graph.edges) :
    T.graph.depth r (T.graph.directedPair r e).2 =
      T.graph.depth r (T.graph.directedPair r e).1 + 1 := by
  obtain ⟨b,c,hc⟩ := T.graph.oriented_path T.acyclic he
    (Classical.choice (T.connected r e.low)) (Classical.choice (T.connected r e.high))
  rw [Graph.depth_eq T.acyclic b, Graph.depth_eq T.acyclic c, hc]
  simp

private theorem oriented_adj_edge (G : Graph v) (r : Fin v) {x y : Fin v}
    (h : G.Adj x y) :
    ∃ e ∈ G.edges, G.directedPair r e = (x,y) ∨ G.directedPair r e = (y,x) := by
  obtain ⟨e,he,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
  · refine ⟨e,he,?_⟩
    unfold Graph.directedPair
    split <;> simp
  · refine ⟨e,he,?_⟩
    unfold Graph.directedPair
    split <;> simp

/-- Every earlier edge that conflicts with `e` touches either the tail
of `e` or the parent of that tail. The latter need not survive pruning. -/
theorem earlier_conflict (T : Tree) (r : Fin T.order) {e f : Edge T.order}
    (he : e ∈ T.graph.edges) (hf : f ∈ T.graph.edges) (ne : f ≠ e)
    (order : T.graph.depth r (T.graph.directedPair r f).1 ≤
      T.graph.depth r (T.graph.directedPair r e).1)
    (close : closeEdges T.graph e f) :
    endpoint f (T.graph.directedPair r e).1 ∨
      ∃ g ∈ T.graph.edges, (T.graph.directedPair r g).2 = (T.graph.directedPair r e).1 ∧
        endpoint f (T.graph.directedPair r g).1 := by
  let x := (T.graph.directedPair r e).1
  let y := (T.graph.directedPair r e).2
  let a := (T.graph.directedPair r f).1
  let b := (T.graph.directedPair r f).2
  let depth := T.graph.depth r
  change depth a ≤ depth x at order
  have hy : depth y = depth x + 1 := oriented_depth T r he
  have hb : depth b = depth a + 1 := oriented_depth T r hf
  apply Classical.or_iff_not_imp_left.mpr
  intro noX
  obtain ⟨u,v,hu,hv,touch⟩ := close
  have hu' : u = x ∨ u = y := (oriented_endpoint _ r _ _).mp hu
  have hv' : v = a ∨ v = b := (oriented_endpoint _ r _ _).mp hv
  have v_le : depth v ≤ depth x + 1 := by
    rcases hv' with h | h <;> rw [h] <;> omega
  have deep_head (h : depth v = depth x + 1) : v = b := by
    rcases hv' with h' | h'
    · rw [h'] at h
      omega
    · exact h'
  have v_ne_x : v ≠ x := by
    intro eq
    apply noX
    change endpoint f x
    rw [← eq]
    exact hv
  rcases touch with eq | adj
  · subst u
    rcases hu' with eq | eq
    · exact False.elim (v_ne_x eq)
    have db : depth v = depth x + 1 := eq.symm ▸ hy
    exact False.elim (ne (rooted_head_injective T r hf he ((deep_head db).symm.trans eq)))
  · rcases hu' with hx | hy'
    · subst u
      obtain ⟨g,hg,pg | pg⟩ := oriented_adj_edge T.graph r adj
      · have dv := oriented_depth T r hg
        rw [pg] at dv
        have head : v = b := deep_head dv
        have eg := rooted_head_injective T r hf hg
          (head.symm.trans (congrArg Prod.snd pg).symm)
        refine False.elim (noX ((oriented_endpoint T.graph r x f).mpr (.inl ?_)))
        change x = a
        dsimp [a]
        rw [eg,pg]
      · refine ⟨g,hg,congrArg Prod.snd pg,?_⟩
        simpa only [pg] using hv
    · subst u
      obtain ⟨g,hg,pg | pg⟩ := oriented_adj_edge T.graph r adj
      · have dv := oriented_depth T r hg
        rw [pg] at dv
        change depth v = depth y + 1 at dv
        omega
      · have tail_eq : (T.graph.directedPair r g).2 = y := by rw [pg]
        have eg := rooted_head_injective T r hg he tail_eq
        have fst_eq : (T.graph.directedPair r g).1 = v := by rw [pg]
        have eq : v = x := by
          rw [eg] at fst_eq
          exact fst_eq.symm
        exact False.elim (v_ne_x eq)

/-- At most two retained endpoint degrees' worth of earlier conflicts.
This weaker than `2D−2` bound avoids unnecessary endpoint-case rounding
while yielding the same reciprocal-square matching supply. -/
theorem earlier_conflict_count (T : Tree) (D : Nat) (r : Fin T.order)
    {e : Edge T.order} {L : List (Edge T.order)} (he : e ∈ T.graph.edges)
    (nodup : L.Nodup) (sub : L ⊆ (retained T.graph D).edges) (outside : e ∉ L)
    (ordered : ∀ f ∈ L, T.graph.depth r (T.graph.directedPair r f).1 ≤
      T.graph.depth r (T.graph.directedPair r e).1)
    (closed : ∀ f ∈ L, closeEdges T.graph e f) :
    L.length ≤ 2*D := by
  let R := retained T.graph D
  let x := (T.graph.directedPair r e).1
  have get (f : Edge T.order) (hf : f ∈ L) :
      endpoint f x ∨ ∃ g ∈ T.graph.edges, (T.graph.directedPair r g).2 = x ∧
        endpoint f (T.graph.directedPair r g).1 :=
    earlier_conflict T r he ((T.graph.mem_induce _ _).mp (sub hf)).1
      (fun eq => outside (eq ▸ hf)) (ordered f hf) (closed f hf)
  have deg (z : Fin T.order) : (R.edges.filter (Graph.incident z)).length ≤ D :=
    retained_degree T.graph D z
  have memIncident {f : Edge T.order} {z : Fin T.order} (hf : f ∈ L)
      (hit : endpoint f z) : f ∈ R.edges.filter (Graph.incident z) :=
    List.mem_filter.mpr ⟨sub hf,decide_eq_true hit⟩
  by_cases parent : ∃ g ∈ T.graph.edges, (T.graph.directedPair r g).2 = x
  · obtain ⟨g,hg,gx⟩ := parent
    let z := (T.graph.directedPair r g).1
    have ls : L ⊆ R.edges.filter (Graph.incident x) ++ R.edges.filter (Graph.incident z) := by
      intro f hf
      rw [List.mem_append]
      rcases get f hf with hit | ⟨g',hg',g'x,hit⟩
      · exact .inl (memIncident hf hit)
      · have eq := rooted_head_injective T r hg' hg (g'x.trans gx.symm)
        have at_z : endpoint f z := by
          rw [eq] at hit
          exact hit
        exact .inr (memIncident hf at_z)
    have len := nodup.length_le_of_subset ls
    rw [List.length_append] at len
    have d₁ := deg x
    have d₂ := deg z
    omega
  · have ls : L ⊆ R.edges.filter (Graph.incident x) := by
      intro f hf
      rcases get f hf with hit | ⟨g,hg,gx,_⟩
      · exact memIncident hf hit
      · exact False.elim (parent ⟨g,hg,gx⟩)
    have len := nodup.length_le_of_subset ls
    have d := deg x
    omega

end BHPT.SmallCore
