module
public import BHPT.OriginalStock

@[expose] public section

/-! Low-degree supply for the unrestricted guests in Aggregate-core §1.
High vertices and original nonleaves they isolate are counted separately;
an isolated low nonleaf charges a distinct high child, not all its
incident edges. The retained graph keeps physical labels unchanged. -/

namespace BHPT.SmallCore

variable {v : Nat}

def lowLabels (G : Graph v) (D : Nat) : List (Fin v) :=
  (List.finRange v).filter fun x => decide (G.degree x ≤ D)

def highLabels (G : Graph v) (D : Nat) : List (Fin v) :=
  (List.finRange v).filter fun x => decide (D < G.degree x)

def retained (G : Graph v) (D : Nat) : Graph v :=
  G.induce (lowLabels G D)

@[simp] theorem mem_lowLabels (G : Graph v) (D : Nat) (x : Fin v) :
    x ∈ lowLabels G D ↔ G.degree x ≤ D := by simp [lowLabels]

@[simp] theorem mem_highLabels (G : Graph v) (D : Nat) (x : Fin v) :
    x ∈ highLabels G D ↔ D < G.degree x := by simp [highLabels]

theorem high_count (G : Graph v) (D : Nat) :
    (D+1) * (highLabels G D).length ≤ 2 * G.edges.length := by
  have selected := DegreeLedger.sum_map_le (highLabels G D)
    (fun _ => D+1) G.degree (by
      intro x hx
      exact Nat.succ_le_of_lt ((mem_highLabels G D x).mp hx))
  rw [DegreeLedger.sum_map_const] at selected
  have h₁ : ((highLabels G D).map G.degree).sum ≤
      ((List.finRange v).map G.degree).sum := by
    rw [highLabels, DegreeLedger.sum_filter_as_weight]
    exact DegreeLedger.sum_map_le _ _ _ (fun x _ => by split <;> omega)
  have h₂ := G.degree_sum (List.finRange v) (List.nodup_finRange v)
    (fun e _ => ⟨List.mem_finRange e.low, List.mem_finRange e.high⟩)
  rw [h₂] at h₁
  exact Nat.le_trans selected h₁

theorem retained_degree (G : Graph v) (D : Nat) (x : Fin v) :
    (retained G D).degree x ≤ D := by
  by_cases h : G.degree x ≤ D
  · exact Nat.le_trans (G.degree_induce_le _ x) h
  · have hzero : (retained G D).degree x = 0 := by
      apply List.length_eq_zero_iff.mpr
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e hm
      obtain ⟨he,hits⟩ := List.mem_filter.mp hm
      have hh : x = e.low ∨ x = e.high := by simpa using hits
      have hL := (G.mem_induce (lowLabels G D) e).mp he
      rcases hh with rfl | rfl
      · exact h ((mem_lowLabels G D _).mp hL.2.1)
      · exact h ((mem_lowLabels G D _).mp hL.2.2)
    omega

theorem retained_acyclic (T : Tree) (D : Nat) :
    (retained T.graph D).acyclic :=
  T.graph.induce_acyclic T.acyclic _

private theorem same_root_tails (T : Tree) {r x y : Fin T.order}
    (b : T.graph.Path r x) (c : T.graph.Path r y) (h : x = y) : b.tail = c.tail := by
  subst y
  exact T.acyclic b c

/-- Distinct original edges have distinct rooted heads. -/
theorem rooted_head_injective (T : Tree) (r : Fin T.order) {e f : Edge T.order}
    (he : e ∈ T.graph.edges) (hf : f ∈ T.graph.edges)
    (h : (T.graph.directedPair r e).2 = (T.graph.directedPair r f).2) : e = f := by
  obtain ⟨b,c,hc⟩ := T.graph.oriented_path T.acyclic he
    (Classical.choice (T.connected r e.low)) (Classical.choice (T.connected r e.high))
  obtain ⟨d,k,hk⟩ := T.graph.oriented_path T.acyclic hf
    (Classical.choice (T.connected r f.low)) (Classical.choice (T.connected r f.high))
  have eq := same_root_tails T c k h
  rw [hc,hk] at eq
  have ht := (List.append_singleton_inj.mp eq).1
  have ha : (T.graph.directedPair r e).1 = (T.graph.directedPair r f).1 := by
    apply Option.some.inj
    rw [← b.endpoint, ← d.endpoint, ht]
  have hp := Prod.ext ha h
  calc
    e = Edge.ofDistinct _ _ (T.graph.directedPair_ne r e) :=
      (T.graph.directedPair_recover r e).symm
    _ = Edge.ofDistinct _ _ (T.graph.directedPair_ne r f) := by
      congr 1 <;> simp [hp]
    _ = f := T.graph.directedPair_recover r f

private theorem directed_adj (T : Tree) (r : Fin T.order) (e : Edge T.order)
    (he : e ∈ T.graph.edges) :
    T.graph.Adj (T.graph.directedPair r e).1 (T.graph.directedPair r e).2 := by
  unfold Graph.directedPair
  split
  · exact ⟨e,he,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨e,he,.inr ⟨rfl,rfl⟩⟩

private theorem directed_endpoint (G : Graph v) (r x : Fin v) (e : Edge v)
    (h : x = e.low ∨ x = e.high) :
    x = (G.directedPair r e).1 ∨ x = (G.directedPair r e).2 := by
  unfold Graph.directedPair
  split <;> exact (by first | exact h | exact h.symm)

private theorem exists_child_edge (T : Tree) (r x : Fin T.order)
    (hd : 2 ≤ T.graph.degree x) :
    ∃ e ∈ T.graph.edges, (T.graph.directedPair r e).1 = x := by
  classical
  let L := T.graph.edges.filter (Graph.incident x)
  change 2 ≤ L.length at hd
  apply Classical.byContradiction
  intro h
  have none (e : Edge T.order) (he : e ∈ T.graph.edges) :
      (T.graph.directedPair r e).1 ≠ x := fun eq => h ⟨e,he,eq⟩
  have he : ∃ e, e ∈ L := List.exists_mem_of_ne_nil L (by
    intro hn; simp [hn] at hd)
  obtain ⟨e,he⟩ := he
  have hm := List.mem_filter.mp he
  have hx : x = e.low ∨ x = e.high := by simpa [Graph.incident] using hm.2
  have hxe := (directed_endpoint T.graph r x e hx).resolve_left
    (fun h' => none e hm.1 h'.symm)
  have single : L ⊆ [e] := by
    intro f hf
    have hf' := List.mem_filter.mp hf
    have hfx : x = f.low ∨ x = f.high := by simpa [Graph.incident] using hf'.2
    have hxf := (directed_endpoint T.graph r x f hfx).resolve_left
      (fun h' => none f hf'.1 h'.symm)
    have eq := rooted_head_injective T r hf'.1 hm.1 (hxf.symm.trans hxe)
    simp [eq]
  have bound := List.Nodup.length_le_of_subset (T.graph.nodup.filter (Graph.incident x)) single
  simp only [List.length_singleton] at bound
  change L.length ≤ 1 at bound
  omega

def isolatedNonleaves (T : Tree) (D : Nat) : List (Fin T.order) :=
  T.coreLabels.filter fun x =>
    decide (T.graph.degree x ≤ D ∧ (retained T.graph D).degree x = 0)

/-- Every isolated low nonleaf can be charged to a distinct deleted
child in the original rooted tree. -/
theorem isolated_count (T : Tree) (D : Nat) :
    (isolatedNonleaves T D).length ≤ (highLabels T.graph D).length := by
  classical
  let r : Fin T.order := ⟨0,T.nonempty⟩
  let L := isolatedNonleaves T D
  have child (x : {a // a ∈ L}) :
      ∃ e ∈ T.graph.edges, (T.graph.directedPair r e).1 = x.val :=
    exists_child_edge T r x.val ((T.mem_coreLabels x.val).mp
      (List.mem_filter.mp x.property).1)
  let edge (x : {a // a ∈ L}) : Edge T.order := Classical.choose (child x)
  let target (x : {a // a ∈ L}) : Fin T.order := (T.graph.directedPair r (edge x)).2
  have chosen (x : {a // a ∈ L}) :
      edge x ∈ T.graph.edges ∧ (T.graph.directedPair r (edge x)).1 = x.val :=
    Classical.choose_spec (child x)
  have inj {x y : {a // a ∈ L}} (h : target x = target y) : x = y := by
    have eq := rooted_head_injective T r (chosen x).1 (chosen y).1 h
    apply Subtype.ext
    rw [← (chosen x).2, eq, (chosen y).2]
  have inside (x : {a // a ∈ L}) : target x ∈ highLabels T.graph D := by
    have old : T.graph.Adj x.val (target x) := by
      rw [← (chosen x).2]
      exact directed_adj T r (edge x) (chosen x).1
    have hl : T.graph.degree x.val ≤ D ∧ (retained T.graph D).degree x.val = 0 :=
      of_decide_eq_true (List.mem_filter.mp x.property).2
    apply (mem_highLabels _ _ _).mpr
    apply Classical.byContradiction
    intro no
    have low : T.graph.degree (target x) ≤ D := Nat.le_of_not_gt no
    have live := ((T.graph.adj_induce (lowLabels T.graph D)).mpr
      ⟨old,(mem_lowLabels _ _ _).mpr hl.1,(mem_lowLabels _ _ _).mpr low⟩)
    exact (Nat.ne_of_gt ((retained T.graph D).degree_pos_of_adj live)) hl.2
  have nodup : L.Nodup := (List.nodup_finRange _ |>.filter _).filter _
  have attached : L.attach.Nodup := by
    have eq : (L.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
    exact List.Pairwise.of_map Subtype.val
      (fun _ _ ne h => ne (congrArg Subtype.val h)) eq
  have map_nodup : (L.attach.map target).Nodup :=
    List.pairwise_map.mpr (attached.imp fun ne eq => ne (inj eq))
  have le := map_nodup.length_le_of_subset (l₂ := highLabels T.graph D) (by
    intro a h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact inside x)
  simpa [L] using le

/-- A simultaneous exact cost of deleted vertices and their newly
isolated nonleaves. In particular this is a statement about the
original degree threshold, not the degree after pruning. -/
theorem retained_supply (T : Tree) (D : Nat) :
    T.coreCount ≤ 2 * (highLabels T.graph D).length +
      2 * (retained T.graph D).edges.length := by
  let E := (retained T.graph D).edges
  have sub : T.coreLabels ⊆ highLabels T.graph D ++ isolatedNonleaves T D ++
      E.map Edge.low ++ E.map Edge.high := by
    intro x hx
    simp only [List.mem_append,List.mem_map]
    by_cases hi : D < T.graph.degree x
    · exact .inl (.inl (.inl ((mem_highLabels _ _ _).mpr hi)))
    have hlo : T.graph.degree x ≤ D := by omega
    by_cases hz : (retained T.graph D).degree x = 0
    · exact .inl (.inl (.inr (List.mem_filter.mpr ⟨hx,decide_eq_true ⟨hlo,hz⟩⟩)))
    have hp : 0 < (E.filter (Graph.incident x)).length := Nat.pos_of_ne_zero hz
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil (E.filter (Graph.incident x)) (by
      intro eq; simp [eq] at hp)
    have hf := List.mem_filter.mp he
    have hit : x = e.low ∨ x = e.high := by simpa [Graph.incident] using hf.2
    rcases hit with h | h
    · exact .inl (.inr ⟨e,hf.1,h.symm⟩)
    · exact .inr ⟨e,hf.1,h.symm⟩
  have unique : T.coreLabels.Nodup := (List.nodup_finRange T.order).filter _
  have le := unique.length_le_of_subset sub
  simp only [List.length_append,List.length_map] at le
  have hI := isolated_count T D
  change T.coreCount ≤ _ at le
  change T.coreCount ≤ 2 * (highLabels T.graph D).length + 2 * E.length
  omega

end BHPT.SmallCore
