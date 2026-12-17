module
public import BHPT.PathCaseCrop
public import BHPT.ChainPartition

@[expose] public section

/-! Actual finite crop choices; no repeated marked original path,
and a lost choice is charged injectively to a forbidden vertex. -/

namespace BHPT.PathCase

structure CropPlan {T : Tree} (P : BarePacking T) where
  count : Nat
  source : Fin count → Fin P.count
  unique : ∀ {a b}, source a = source b → a = b
  kind : Fin count → CropKind

namespace CropPlan

variable {T : Tree} {P : BarePacking T}

def request (C : CropPlan P) (a : Fin C.count) :
    Run T.graph (C.kind a).length := crop (P.paths (C.source a)) (C.kind a)

theorem request_disjoint (C : CropPlan P) {a b : Fin C.count} (h : a ≠ b)
    (u : Fin ((C.kind a).length+1)) (w : Fin ((C.kind b).length+1)) :
    (C.request a).site u ≠ (C.request b).site w :=
  crop_disjoint_of_stock P (fun ne => h (C.unique ne)) (C.kind a) (C.kind b) u w

theorem edges_disjoint (C : CropPlan P) {a b : Fin C.count} (h : a ≠ b)
    {e : Edge T.order} (p : e ∈ (C.request a).edges)
    (q : e ∈ (C.request b).edges) : False := by
  obtain ⟨i, _, ie⟩ := List.mem_map.mp p
  obtain ⟨j, _, je⟩ := List.mem_map.mp q
  have l := (C.request a).edge_ends i
  have r := (C.request b).edge_ends j
  rw [ie] at l
  rw [je] at r
  rcases l with l | l <;> rcases r with r | r
  · exact C.request_disjoint h i.castSucc j.castSucc (l.1.symm.trans r.1)
  · exact C.request_disjoint h i.castSucc j.succ (l.1.symm.trans r.1)
  · exact C.request_disjoint h i.succ j.castSucc (l.1.symm.trans r.1)
  · exact C.request_disjoint h i.succ j.succ (l.1.symm.trans r.1)

def removed (C : CropPlan P) : List (Edge T.order) :=
  ((List.finRange C.count).map fun a => (C.request a).edges).flatten

theorem mem_removed (C : CropPlan P) (e : Edge T.order) :
    e ∈ C.removed ↔ ∃ a : Fin C.count, e ∈ (C.request a).edges := by
  unfold removed
  constructor
  · intro h
    obtain ⟨r, hr, rr⟩ := List.mem_flatten.mp h
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨a, rr⟩
  · rintro ⟨a, h⟩
    exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩, h⟩

theorem removed_distinct (C : CropPlan P) : C.removed.Nodup := by
  unfold removed List.Nodup
  apply List.pairwise_flatten.mpr
  constructor
  · intro r hr
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
    exact (C.request a).edges_distinct
  · apply List.pairwise_map.mpr
    exact (List.nodup_finRange C.count).imp fun h _ p _ q eq => C.edges_disjoint h p (eq ▸ q)

theorem removed_sub (C : CropPlan P) : C.removed ⊆ T.graph.edges := by
  intro e h
  obtain ⟨a, ha⟩ := (C.mem_removed e).mp h
  exact (C.request a).edges_sub ha

def cutInterior (C : CropPlan P) (x : Fin T.order) : Prop :=
  ∃ a : Fin C.count, (C.request a).interior x

def keptGraph (C : CropPlan P) : Graph T.order where
  edges := T.graph.edges.filter fun e => decide (e ∉ C.removed)
  nodup := T.graph.nodup.filter _

theorem mem_keptGraph (C : CropPlan P) (e : Edge T.order) :
    e ∈ C.keptGraph.edges ↔
      e ∈ T.graph.edges ∧ ¬C.cutInterior e.low ∧ ¬C.cutInterior e.high := by
  change e ∈ T.graph.edges.filter (fun e => decide (e ∉ C.removed)) ↔ _
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨he, hn⟩
    refine ⟨he, ?_, ?_⟩
    · rintro ⟨a, h⟩
      apply hn ((C.mem_removed e).mpr ⟨a, ?_⟩)
      exact (C.request a).mem_edges_of_interior
        (fun _ => crop_interior_degree_two _ _) he (.inl h)
    · rintro ⟨a, h⟩
      apply hn ((C.mem_removed e).mpr ⟨a, ?_⟩)
      exact (C.request a).mem_edges_of_interior
        (fun _ => crop_interior_degree_two _ _) he (.inr h)
  · rintro ⟨he, hn, hm⟩
    refine ⟨he, fun h => ?_⟩
    obtain ⟨a, ha⟩ := (C.mem_removed e).mp h
    rcases (C.request a).mem_edges_touches_interior (C.kind a).length_ge_two ha with l | r
    · exact hn ⟨a,l⟩
    · exact hm ⟨a,r⟩

theorem keeps_endpoints (C : CropPlan P) (a : Fin C.count) :
    ¬C.cutInterior ((C.request a).site 0) ∧
    ¬C.cutInterior ((C.request a).site (Fin.last (C.kind a).length)) := by
  constructor
  · rintro ⟨b, h⟩
    by_cases eq : a=b
    · subst b
      exact (C.request a).no_first_interior h
    · obtain ⟨i, _, _, e⟩ := h
      exact C.request_disjoint eq 0 i e.symm
  · rintro ⟨b, h⟩
    by_cases eq : a=b
    · subst b
      exact (C.request a).no_last_interior h
    · obtain ⟨i, _, _, e⟩ := h
      exact C.request_disjoint eq (Fin.last (C.kind a).length) i e.symm

theorem exact_partition (C : CropPlan P) :
    (C.keptGraph.edges ++ C.removed).Perm T.graph.edges := by
  have nd : (C.keptGraph.edges ++ C.removed).Nodup := by
    refine List.nodup_append.mpr ⟨C.keptGraph.nodup, C.removed_distinct, ?_⟩
    intro x hx y hy eq
    subst y
    exact (of_decide_eq_true (List.mem_filter.mp hx).2) hy
  apply (List.perm_ext_iff_of_nodup nd T.graph.nodup).mpr
  intro e
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact (List.mem_filter.mp h).1
    · exact C.removed_sub h
  · intro h
    by_cases p : e ∈ C.removed
    · exact List.mem_append_right _ p
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨h, decide_eq_true p⟩)

theorem removed_length (C : CropPlan P) :
    C.removed.length = Series fun a => (C.kind a).length := by
  unfold removed Series
  simp only [List.length_flatten, Function.comp_def, Run.edges_length,
    List.finRange, List.map_ofFn]

theorem exact_debit (C : CropPlan P) :
    C.keptGraph.edges.length + (Series fun a => (C.kind a).length) = T.size := by
  have len := C.exact_partition.length_eq
  simpa only [List.length_append, C.removed_length, Tree.size] using len

end CropPlan

def hitsBuffer {T : Tree} (P : Bare17 T) (avoid : List (Fin T.order)) : Bool :=
  (List.finRange 18).any fun i => decide (2 ≤ i.val ∧ i.val ≤ 15 ∧ P.label i ∈ avoid)

theorem hitsBuffer_iff {T : Tree} (P : Bare17 T) (avoid : List (Fin T.order)) :
    hitsBuffer P avoid = true ↔
      ∃ i : Fin 18, 2 ≤ i.val ∧ i.val ≤ 15 ∧ P.label i ∈ avoid := by
  simp [hitsBuffer, List.any_eq_true, decide_eq_true_eq]

def usableIds {T : Tree} (P : BarePacking T) (avoid : List (Fin T.order)) : List (Fin P.count) :=
  (List.finRange P.count).filter fun a => !hitsBuffer (P.paths a) avoid

private noncomputable def badIndex {T : Tree} (P : Bare17 T) (avoid : List (Fin T.order)) :
    Fin 18 := if h : hitsBuffer P avoid = true then Classical.choose ((hitsBuffer_iff P avoid).mp h) else 0

private theorem badIndex_mem {T : Tree} (P : Bare17 T) (avoid : List (Fin T.order))
    (h : hitsBuffer P avoid = true) : P.label (badIndex P avoid) ∈ avoid := by
  unfold badIndex
  simp only [dite_eq_left h]
  exact (Classical.choose_spec ((hitsBuffer_iff P avoid).mp h)).2.2

/-- Every rejected crop has an original, distinct buffer vertex in
the forbidden list; no size or probabilistic hypothesis is needed. -/
theorem usable_count {T : Tree} (P : BarePacking T) (avoid : List (Fin T.order)) :
    P.count ≤ (usableIds P avoid).length + avoid.length := by
  let denied := (List.finRange P.count).filter fun a => hitsBuffer (P.paths a) avoid
  let hit := fun a : Fin P.count => (P.paths a).label (badIndex (P.paths a) avoid)
  have nd : (denied.map hit).Nodup := by
    apply List.pairwise_map.mpr
    exact ((List.nodup_finRange P.count).filter _).imp fun h =>
      P.vertexDisjoint h _ _
  have sub : denied.map hit ⊆ avoid := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact badIndex_mem _ _ (List.mem_filter.mp ha).2
  have le := nd.length_le_of_subset sub
  rw [List.length_map] at le
  have part := Graph.length_filter_split (List.finRange P.count)
    (fun a => hitsBuffer (P.paths a) avoid)
  change denied.length + (usableIds P avoid).length = (List.finRange P.count).length at part
  rw [List.length_finRange] at part
  omega

def usablePlan {T : Tree} (P : BarePacking T) (avoid : List (Fin T.order))
    (r : Nat) (kind : Fin r → CropKind) (h : r ≤ (usableIds P avoid).length) :
    CropPlan P where
  count := r
  source := fun a => (usableIds P avoid)[a.val]'(Nat.lt_of_lt_of_le a.isLt h)
  unique := fun eq => Fin.ext ((List.Nodup.getElem_inj ((List.nodup_finRange _).filter _)).mp eq)
  kind := kind

theorem usablePlan_buffer {T : Tree} (P : BarePacking T) (avoid : List (Fin T.order))
    (r : Nat) (kind : Fin r → CropKind) (h : r ≤ (usableIds P avoid).length)
    (a : Fin r) :
    hitsBuffer (P.paths ((usablePlan P avoid r kind h).source a)) avoid = false := by
  have hh := List.getElem_mem (Nat.lt_of_lt_of_le a.isLt h)
      (l := usableIds P avoid)
  have hp := (List.mem_filter.mp hh).2
  simpa [usablePlan] using hp

end BHPT.PathCase
