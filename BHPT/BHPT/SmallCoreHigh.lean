module
public import BHPT.SmallCoreStars

@[expose] public section

/-! Original unrestricted guests: joint degree cap, unique giant pivot,
and literal aggregate high-vertex stock. Degree thresholds are always
on the original graph, even when later stages prune or reserve slots. -/
namespace BHPT.SmallCore

variable {v : Nat}

private theorem joint_incident {x y : Fin v} (ne : x≠y) {e : Edge v}
    (hx : endpoint e x) (hy : endpoint e y) : e=Edge.ofDistinct x y ne := by
  rcases hx with rfl | rfl <;> rcases hy with h | h
  · exact False.elim (ne h.symm)
  · subst y
    exact (Edge.canonical_low_high e).symm
  · subst y
    exact (Edge.canonical_high_low e).symm
  · exact False.elim (ne h.symm)

/-- In a simple graph the two degree rosters can share only the edge
joining their labels. -/
theorem pair_degrees (G : Graph v) {x y : Fin v} (ne : x≠y) :
    G.degree x + G.degree y ≤ G.edges.length+1 := by
  let A := G.edges.filter (Graph.incident x)
  let B := G.edges.filter (Graph.incident y)
  let both := B.filter (Graph.incident x)
  let only := B.filter fun e => !Graph.incident x e
  have bn : B.Nodup := G.nodup.filter _
  have an : A.Nodup := G.nodup.filter _
  have split : both.length+only.length=B.length := Graph.length_filter_split _ _
  have ls : both ⊆ [Edge.ofDistinct x y ne] := by
    intro e he
    have h := List.mem_filter.mp he
    have h' := List.mem_filter.mp h.1
    have hitX : endpoint e x := by simpa [Graph.incident,endpoint] using h.2
    have hitY : endpoint e y := by simpa [Graph.incident,endpoint] using h'.2
    have eq := joint_incident ne hitX hitY
    simp [eq]
  have shared := List.Nodup.length_le_of_subset (bn.filter _) ls
  simp only [List.length_singleton] at shared
  change both.length ≤ 1 at shared
  have joined : (A++only).Nodup := by
    refine List.nodup_append.mpr ⟨an,bn.filter _,?_⟩
    intro a ha b hb ne
    subst b
    have yes : Graph.incident x a=true := (List.mem_filter.mp ha).2
    have no : (!Graph.incident x a)=true := (List.mem_filter.mp hb).2
    simp [yes] at no
  have paid : A++only ⊆ G.edges := by
    intro e he
    rcases List.mem_append.mp he with ha | hb
    · exact (List.mem_filter.mp ha).1
    · exact (List.mem_filter.mp (List.mem_filter.mp hb).1).1
  have room := joined.length_le_of_subset paid
  rw [List.length_append] at room
  change A.length+B.length≤G.edges.length+1
  omega

def GiantPivot (T : Tree) (n spare : Nat) (r : Fin T.order) : Prop :=
  n-spare<T.graph.degree r

/-- A true giant consumes all but the explicit spare degree at any
other original vertex; no coefficient is charged to the same edge
twice except for its one possible common edge. -/
theorem giant_other_degree (T : Tree) (n spare : Nat) (fit : T.size≤n)
    (ss : spare≤n) {r x : Fin T.order} (large : GiantPivot T n spare r)
    (ne : x≠r) : T.graph.degree x≤spare := by
  have pair := pair_degrees T.graph ne
  change T.graph.degree x+T.graph.degree r≤T.size+1 at pair
  unfold GiantPivot at large
  omega

theorem giant_unique (T : Tree) (n spare : Nat) (fit : T.size≤n)
    (sep : 2*spare≤n) {r x : Fin T.order} (a : GiantPivot T n spare r)
    (b : GiantPivot T n spare x) : r=x := by
  by_cases eq : r=x
  · exact eq
  · have low := giant_other_degree T n spare fit (by omega) a (fun h => eq h.symm)
    unfold GiantPivot at b
    omega

theorem giant_size (T : Tree) (n spare : Nat) (sep : 2*spare≤n)
    {r : Fin T.order} (a : GiantPivot T n spare r) : n/2 < T.size := by
  have h : T.graph.degree r ≤ T.size := List.filter_sublist.length_le
  unfold GiantPivot at a
  omega

abbrev Site (F : Family m) := (i : Fin m) × Fin (F i).order

def highSites (F : Family m) (D : Nat)
    (keep : (i : Fin m) → Fin (F i).order → Bool) : List (Site F) :=
  (List.finRange m).flatMap fun i =>
    ((highLabels (F i).graph D).filter (keep i)).map (fun x => (⟨i,x⟩ : Site F))

/-- Default exception for a pivot that already has its original bin
label. It need not be a high vertex at this threshold. -/
def keepNonpivot (F : Family m) (pivot : (i : Fin m) → Option (Fin (F i).order))
    (i : Fin m) (x : Fin (F i).order) : Bool := decide (some x≠pivot i)

theorem mem_highSites (F : Family m) (D : Nat)
    (keep : (i : Fin m) → Fin (F i).order → Bool) (s : Site F) :
    s ∈ highSites F D keep ↔ D < (F s.1).graph.degree s.2 ∧ keep s.1 s.2 = true := by
  obtain ⟨i,x⟩ := s
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hj
    have ij : j=i := congrArg Sigma.fst eq
    subst j
    have equal : y=x := eq_of_heq (Sigma.mk.inj eq).2
    subst y
    have hh := List.mem_filter.mp hy
    exact ⟨(mem_highLabels _ _ _).mp hh.1,hh.2⟩
  · intro h
    refine List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨x,?_,rfl⟩⟩
    exact List.mem_filter.mpr ⟨(mem_highLabels _ _ _).mpr h.1,h.2⟩

theorem highSites_nodup (F : Family m) (D : Nat)
    (keep : (i : Fin m) → Fin (F i).order → Bool) :
    (highSites F D keep).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    have nodup : ((highLabels (F i).graph D).filter (keep i)).Nodup :=
      ((List.nodup_finRange _).filter _).filter _
    exact List.pairwise_map.mpr
      (nodup.imp (fun {a b} ne (eq : (⟨i,a⟩ : Site F)=⟨i,b⟩) =>
        ne (eq_of_heq (Sigma.mk.inj eq).2)))
  · exact (List.nodup_finRange _).imp (fun {i j} ne x hx y hy eq => by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Sigma.fst eq))

/-- Original vertex IDs, not degree-threshold labels with multiplicity
in several demand rosters, pay the high-vertex inventory once. -/
theorem highSites_mass (F : Family m) (D : Nat)
    (keep : (i : Fin m) → Fin (F i).order → Bool) :
    (D+1)*(highSites F D keep).length ≤ 2*totalEdges F := by
  let count (i : Fin m) := ((highLabels (F i).graph D).filter (keep i)).length
  have edges : (highSites F D keep).length = Series count := by
    simp [Series,highSites,count,List.length_flatMap,List.finRange,List.map_ofFn,Function.comp_def]
  rw [edges,← series_mul]
  unfold totalEdges
  rw [← series_mul]
  apply series_le
  intro i
  have bound := high_count (F i).graph D
  have le : count i ≤ (highLabels (F i).graph D).length :=
    List.filter_sublist.length_le
  exact Nat.le_trans (Nat.mul_le_mul_left (D+1) le) bound

/-- Rooted bipartition of original guest labels. -/
noncomputable def side (T : Tree) (root x : Fin T.order) : Bool :=
  decide (T.graph.depth root x % 2=0)

theorem original_edge_opposite_sides (T : Tree) (root : Fin T.order)
    (e : Edge T.order) (he : e∈T.graph.edges) :
    side T root e.low ≠ side T root e.high := by
  obtain ⟨a,b,step⟩ := T.graph.oriented_path T.acyclic he
    (Classical.choice (T.connected root e.low)) (Classical.choice (T.connected root e.high))
  have delta : T.graph.depth root (T.graph.directedPair root e).2 =
      T.graph.depth root (T.graph.directedPair root e).1+1 := by
    rw [Graph.depth_eq T.acyclic a,Graph.depth_eq T.acyclic b,step]
    simp
  unfold Graph.directedPair at delta
  split at delta
  · change T.graph.depth root e.high=T.graph.depth root e.low+1 at delta
    rw [side,side,delta]
    by_cases h : T.graph.depth root e.low % 2=0
    · have no : (T.graph.depth root e.low+1)%2≠0 := by omega
      simp [h,no]
    · have even : (T.graph.depth root e.low+1)%2=0 := by omega
      simp [h,even]
  · change T.graph.depth root e.low=T.graph.depth root e.high+1 at delta
    rw [side,side,delta]
    by_cases h : T.graph.depth root e.high % 2=0
    · have no : (T.graph.depth root e.high+1)%2≠0 := by omega
      simp [h,no]
    · have even : (T.graph.depth root e.high+1)%2=0 := by omega
      simp [h,even]

end BHPT.SmallCore
