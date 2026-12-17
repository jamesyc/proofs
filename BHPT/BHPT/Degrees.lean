module
public import BHPT.Induced

@[expose] public section

namespace BHPT

namespace Graph

variable {v : Nat} {G : Graph v}

def incident (x : Fin v) (e : Edge v) : Bool := decide (x = e.low ∨ x = e.high)

private theorem length_filter_cons (p : α → Bool) (x : α) (L : List α) :
    ((x::L).filter p).length = (if p x then 1 else 0) + (L.filter p).length := by
  by_cases h : p x <;> simp [h] <;> omega

theorem sum_map_add (L : List α) (a b : α → Nat) :
    (L.map (fun x => a x+b x)).sum = (L.map a).sum + (L.map b).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

private theorem length_filter_eq_sum (L : List α) (f : α → Bool) :
    (L.filter f).length = (L.map (fun x => if f x then 1 else 0)).sum := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [length_filter_cons, List.map_cons, List.sum_cons, ih]

private theorem switch_degree_sums (L : List (Fin v)) (E : List (Edge v)) :
    (L.map (fun x => (E.filter (incident x)).length)).sum =
      (E.map (fun e => (L.filter (fun x => incident x e)).length)).sum := by
  induction E with
  | nil =>
    induction L with
    | nil => rfl
    | cons x L h => simp at h ⊢; exact h
  | cons e E ih =>
    simp only [length_filter_cons, List.map_cons, List.sum_cons]
    rw [sum_map_add, ih, length_filter_eq_sum]

private theorem endpoints_count (L : List (Fin v)) (hL : L.Nodup) (e : Edge v)
    (hl : e.low ∈ L) (hh : e.high ∈ L) :
    (L.filter (fun x => incident x e)).length = 2 := by
  have perm : (L.filter (fun x => incident x e)).Perm [e.low,e.high] :=
    (List.perm_ext_iff_of_nodup (hL.filter _) (by simp [e.low_ne_high])).mpr (by
      intro x
      simp only [List.mem_filter, incident, decide_eq_true_eq, List.mem_cons,
        List.not_mem_nil, or_false]
      exact ⟨And.right, fun hx => ⟨hx.elim (fun h => h.symm ▸ hl) (fun h => h.symm ▸ hh),hx⟩⟩)
  exact perm.length_eq

/-- Finite handshake on an active domain containing all endpoints. -/
theorem degree_sum (G : Graph v) (L : List (Fin v)) (hL : L.Nodup)
    (inside : ∀ e ∈ G.edges, e.low∈L ∧ e.high∈L) :
    (L.map G.degree).sum = 2*G.edges.length := by
  change (L.map (fun x => (G.edges.filter (incident x)).length)).sum = _
  rw [switch_degree_sums]
  rw [List.map_congr_left (g := fun _ => 2) (fun e he =>
    endpoints_count L hL e (inside e he).1 (inside e he).2)]
  induction G.edges with
  | nil => rfl
  | cons e E ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem degree_induce_le (G : Graph v) (L : List (Fin v)) (x : Fin v) :
    (G.induce L).degree x ≤ G.degree x := by
  unfold degree induce
  exact (List.Sublist.filter _ List.filter_sublist).length_le

theorem induce_degree_eq_of_closed_neighborhood (G : Graph v) (L : List (Fin v))
    {x : Fin v} (hx : x ∈ L) (closed : ∀ y, G.Adj x y → y ∈ L) :
    (G.induce L).degree x = G.degree x := by
  unfold degree induce
  rw [List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro e he
  by_cases h : x = e.low ∨ x = e.high
  · have hinside : e.low ∈ L ∧ e.high ∈ L := by
      rcases h with rfl | rfl
      · exact ⟨hx,closed _ ⟨e,he,.inl ⟨rfl,rfl⟩⟩⟩
      · exact ⟨closed _ ⟨e,he,.inr ⟨rfl,rfl⟩⟩,hx⟩
    simp [h,hinside]
  · simp [h]

theorem leafParent_iff (G : Graph v) (x : Fin v) :
    G.leafParent x = true ↔ ∃ y, G.Adj x y ∧ G.degree y = 1 := by
  unfold leafParent
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e,he,h⟩
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨eq,d⟩ | ⟨eq,d⟩
    · exact ⟨e.high,⟨e,he,.inl ⟨eq,rfl⟩⟩,d⟩
    · exact ⟨e.low,⟨e,he,.inr ⟨eq,rfl⟩⟩,d⟩
  · rintro ⟨y,⟨e,he,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩,d⟩
    · exact ⟨e,he,decide_eq_true (.inl ⟨rfl,d⟩)⟩
    · exact ⟨e,he,decide_eq_true (.inr ⟨rfl,d⟩)⟩

end Graph

namespace Tree

theorem original_degree_of_unmarked_core (T : Tree) {x : Fin T.order}
    (hx : x ∈ T.coreLabels) (unmarked : T.graph.leafParent x = false) :
    T.coreGraph.degree x = T.graph.degree x := by
  apply T.graph.induce_degree_eq_of_closed_neighborhood T.coreLabels hx
  intro y h
  apply (T.mem_coreLabels y).mpr
  have hp := T.graph.degree_pos_of_adj (T.graph.adj_symm h)
  by_cases h' : 2 ≤ T.graph.degree y
  · exact h'
  have hy : T.graph.degree y = 1 := by omega
  have impossible := (T.graph.leafParent_iff x).mpr ⟨y,h,hy⟩
  rw [unmarked] at impossible
  cases impossible

/-- A leaf *of the core* is incident to an original leaf; this need
not be true of every branching vertex. -/
theorem core_leaf_marked (T : Tree) {x : Fin T.order}
    (hx : x ∈ T.coreLabels) (hd : T.coreGraph.degree x = 1) :
    T.graph.leafParent x = true := by
  cases h : T.graph.leafParent x
  · have he := T.original_degree_of_unmarked_core hx h
    have htwo := (T.mem_coreLabels x).mp hx
    omega
  · rfl

end Tree
end BHPT
