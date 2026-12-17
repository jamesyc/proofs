module
public import BHPT.SmallCoreWedgeLabels

@[expose] public section

/-! Merge any two original trees by identifying their chosen roots.
Both embeddings preserve literal edge IDs and no edge can be in both
images, even if the original trees were identical. -/
namespace BHPT.SmallCore

variable {v w : Nat}

private theorem graph_eq_edges {A B : Graph v} (h : A.edges=B.edges) : A=B := by
  cases A
  cases B
  cases h
  rfl

theorem wedge_disjoint (G : Graph v) (H : Graph w) (a : Fin v) (b : Fin w)
    {e : Edge (v+(w-1))} (l : e∈(relabel (wedgeLeft v w) G).edges)
    (r : e∈(relabel (wedgeRight a b) H).edges) : False := by
  have x := relabel_image (wedgeLeft v w) G e l
  have y := relabel_image (wedgeRight a b) H e r
  exact e.low_ne_high ((wedge_common a b x.1 y.1).trans (wedge_common a b x.2 y.2).symm)

def wedgeGraph (G : Graph v) (H : Graph w) (a : Fin v) (b : Fin w) :
    Graph (v+(w-1)) where
  edges := (relabel (wedgeLeft v w) G).edges ++ (relabel (wedgeRight a b) H).edges
  nodup := List.nodup_append.mpr
    ⟨(relabel _ G).nodup,(relabel _ H).nodup,
      fun _ l _ r eq => wedge_disjoint G H a b l (eq.symm ▸ r)⟩

theorem wedge_left_mem (G : Graph v) (H : Graph w) (a : Fin v) (b : Fin w)
    (e : Edge v) (h : e∈G.edges) :
    Edge.map (wedgeLeft v w) e ∈ (wedgeGraph G H a b).edges :=
  List.mem_append_left _ (List.mem_map.mpr ⟨e,h,rfl⟩)

theorem wedge_right_mem (G : Graph v) (H : Graph w) (a : Fin v) (b : Fin w)
    (e : Edge w) (h : e∈H.edges) :
    Edge.map (wedgeRight a b) e ∈ (wedgeGraph G H a b).edges :=
  List.mem_append_right _ (List.mem_map.mpr ⟨e,h,rfl⟩)

theorem wedge_adj (G : Graph v) (H : Graph w) (a : Fin v) (b : Fin w)
    (x y : Fin (v+(w-1))) :
    (wedgeGraph G H a b).Adj x y ↔
      (relabel (wedgeLeft v w) G).Adj x y ∨ (relabel (wedgeRight a b) H).Adj x y := by
  constructor
  · rintro ⟨e,he,hxy⟩
    rcases List.mem_append.mp he with hl | hr
    · exact .inl ⟨e,hl,hxy⟩
    · exact .inr ⟨e,hr,hxy⟩
  · rintro (⟨e,he,hxy⟩ | ⟨e,he,hxy⟩)
    · exact ⟨e,List.mem_append_left _ he,hxy⟩
    · exact ⟨e,List.mem_append_right _ he,hxy⟩

theorem wedge_single (G : Graph v) (H : Graph w) (a : Fin v) (b : Fin w) :
    SingleJoin (wedgeGraph G H a b) ((wedgeLeft v w).toFun a)
      (labels (wedgeLeft v w)) (labels (wedgeRight a b)) := by
  refine ⟨wedge_covers a b,(mem_labels _ _).mpr ⟨a,rfl⟩,
    (mem_labels _ _).mpr ⟨b,wedge_right_anchor a b⟩,wedge_common a b,?_⟩
  intro x y adj
  rcases (wedge_adj G H a b x y).mp adj with ha | hb
  · obtain ⟨u,v,hx,hy,_⟩ := (relabel_adj _ G _ _).mp ha
    exact .inl ⟨(mem_labels _ _).mpr ⟨u,hx⟩,(mem_labels _ _).mpr ⟨v,hy⟩⟩
  · obtain ⟨u,v,hx,hy,_⟩ := (relabel_adj _ H _ _).mp hb
    exact .inr ⟨(mem_labels _ _).mpr ⟨u,hx⟩,(mem_labels _ _).mpr ⟨v,hy⟩⟩

private theorem keep_own (f : Edge.Embedding v w) (G : Graph v) :
    ((relabel f G).edges.filter fun e => decide (e.low∈labels f ∧ e.high∈labels f)) =
      (relabel f G).edges :=
  List.filter_eq_self.mpr (fun e he => decide_eq_true (relabel_image f G e he))

private theorem lose_other {u : Nat} (f : Edge.Embedding v u) (g : Edge.Embedding w u)
    (G : Graph v) (c : Fin u) (common : ∀ {x}, x∈labels f → x∈labels g → x=c) :
    ((relabel f G).edges.filter fun e => decide (e.low∈labels g ∧ e.high∈labels g)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨orig,ok⟩ := List.mem_filter.mp he
  have q : e.low∈labels g ∧ e.high∈labels g := of_decide_eq_true ok
  have l := relabel_image f G e orig
  exact e.low_ne_high ((common l.1 q.1).trans (common l.2 q.2).symm)

theorem wedge_induce_left (G : Graph v) (H : Graph w) (a : Fin v) (b : Fin w) :
    (wedgeGraph G H a b).induce (labels (wedgeLeft v w)) = relabel (wedgeLeft v w) G := by
  apply graph_eq_edges
  simp only [Graph.induce,wedgeGraph,List.filter_append]
  rw [keep_own,lose_other _ _ H ((wedgeLeft v w).toFun a)
    (fun inside outside => wedge_common a b outside inside),List.append_nil]

theorem wedge_induce_right (G : Graph v) (H : Graph w) (a : Fin v) (b : Fin w) :
    (wedgeGraph G H a b).induce (labels (wedgeRight a b)) = relabel (wedgeRight a b) H := by
  apply graph_eq_edges
  simp only [Graph.induce,wedgeGraph,List.filter_append]
  rw [keep_own,lose_other _ _ G ((wedgeLeft v w).toFun a) (wedge_common a b),List.nil_append]

def wedgeTree (T U : Tree) (a : Fin T.order) (b : Fin U.order) : Tree where
  order := T.order+(U.order-1)
  nonempty := by have ht := T.nonempty; omega
  graph := wedgeGraph T.graph U.graph a b
  connected := by
    apply (wedge_single T.graph U.graph a b).connected
    · rw [wedge_induce_left]
      intro x hx y hy
      exact relabel_connected (wedgeLeft T.order U.order) T.graph T.connected x y hx hy
    · rw [wedge_induce_right]
      intro x hx y hy
      exact relabel_connected (wedgeRight a b) U.graph U.connected x y hx hy
  acyclic := by
    apply (wedge_single T.graph U.graph a b).acyclic
    · rw [wedge_induce_left]
      exact relabel_acyclic (wedgeLeft ..) T.graph a T.acyclic
    · rw [wedge_induce_right]
      exact relabel_acyclic (wedgeRight a b) U.graph b U.acyclic

theorem wedge_size (T U : Tree) (a : Fin T.order) (b : Fin U.order) :
    (wedgeTree T U a b).size=T.size+U.size := by
  simp [Tree.size,wedgeTree,wedgeGraph,relabel]

/-- The normalized one-guest family covers both original guests by
their two disjoint edge images, usable by Refinement.restore. -/
def wedge_refinement (T U : Tree) (a : Fin T.order) (b : Fin U.order) :
    Refinement (Fin.cases T (fun _ : Fin 1 => U)) (fun _ : Fin 1 => wedgeTree T U a b) := by
  let F : Family 2 := Fin.cases T (fun _ : Fin 1 => U)
  let N : Family 1 := fun _ => wedgeTree T U a b
  let embed : (i : Fin 2) → Edge.Embedding (F i).order (N 0).order :=
    Fin.cases (wedgeLeft ..) (fun _ => wedgeRight a b)
  have inside (i : Fin 2) (e : Edge (F i).order) (he : e∈(F i).graph.edges) :
      Edge.map (embed i) e∈(N 0).graph.edges := by
    refine Fin.cases ?_ (fun j => ?_) i e he
    · exact wedge_left_mem _ _ _ _
    · exact wedge_right_mem _ _ _ _
  have aux (i j : Fin 2) : ∀ (e : Edge (F i).order) (f : Edge (F j).order),
      e∈(F i).graph.edges → f∈(F j).graph.edges →
      Edge.map (embed i) e = Edge.map (embed j) f →
      (Sigma.mk i e : Leaf.Occurrence F) = Sigma.mk j f := by
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · intro e f _ _ raw
      have eq := Leaf.map_edge_inj (wedgeLeft ..) raw
      exact congrArg (fun e => (Sigma.mk (0 : Fin 2) e : Leaf.Occurrence F)) eq
    · intro e f he hf raw
      have l : Edge.map (wedgeLeft T.order U.order) e ∈ (relabel (wedgeLeft ..) T.graph).edges :=
        List.mem_map.mpr ⟨e,he,rfl⟩
      have r : Edge.map (wedgeRight a b) f ∈ (relabel (wedgeRight a b) U.graph).edges :=
        List.mem_map.mpr ⟨f,hf,rfl⟩
      exact False.elim (wedge_disjoint T.graph U.graph a b l (raw.symm ▸ r))
    · intro e f he hf raw
      have l : Edge.map (wedgeLeft T.order U.order) f ∈ (relabel (wedgeLeft ..) T.graph).edges :=
        List.mem_map.mpr ⟨f,hf,rfl⟩
      have r : Edge.map (wedgeRight a b) e ∈ (relabel (wedgeRight a b) U.graph).edges :=
        List.mem_map.mpr ⟨e,he,rfl⟩
      exact False.elim (wedge_disjoint T.graph U.graph a b l (raw ▸ r))
    · intro e f _ _ raw
      have eq : i'=j' := Fin.ext (by have hi := i'.isLt; have hj := j'.isLt; omega)
      subst j'
      have same := Leaf.map_edge_inj (wedgeRight a b) raw
      exact congrArg (fun e => (Sigma.mk i'.succ e : Leaf.Occurrence F)) same
  refine ⟨fun _ => 0,embed,inside,?_⟩
  rintro ⟨i,e⟩ ⟨j,f⟩ hi hj eq
  have raw : Edge.map (embed i) e = Edge.map (embed j) f := by
    change (Sigma.mk (0 : Fin 1) (Edge.map (embed i) e) : Leaf.Occurrence N) =
      Sigma.mk (0 : Fin 1) (Edge.map (embed j) f) at eq
    exact eq_of_heq (Sigma.mk.inj eq).2
  exact aux i j e f (Leaf.occurs_iff.mp hi) (Leaf.occurs_iff.mp hj) raw

end BHPT.SmallCore
