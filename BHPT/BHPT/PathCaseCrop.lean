module
public import BHPT.Stock
public import BHPT.Traversal

@[expose] public section

/-! Cropping retains the original vertex names and debits the whole
path (not just the number of interiors). This file has no packing,
density, or black-box path extension assumption. -/

namespace BHPT.PathCase

structure Run (G : Graph v) (k : Nat) where
  site : Fin (k+1) → Fin v
  inj : ∀ {p q}, site p = site q → p = q
  walk : ∀ a : Fin k, G.Adj (site a.castSucc) (site a.succ)

namespace Run

variable {v k : Nat} {G : Graph v}

def edge (L : Run G k) (a : Fin k) : Edge v :=
  Edge.ofDistinct (L.site a.castSucc) (L.site a.succ) (Graph.adj_ne (L.walk a))

def edges (L : Run G k) : List (Edge v) :=
  (List.finRange k).map L.edge

theorem edge_ends (L : Run G k) (a : Fin k) :
    ((L.edge a).low = L.site a.castSucc ∧ (L.edge a).high = L.site a.succ) ∨
    ((L.edge a).low = L.site a.succ ∧ (L.edge a).high = L.site a.castSucc) := by
  unfold edge Edge.ofDistinct
  split <;> simp [Edge.low, Edge.high]

theorem edge_inj (L : Run G k) {a b : Fin k} (h : L.edge a = L.edge b) : a = b := by
  have X := L.edge_ends a
  rw [h] at X
  rcases X with X | X <;> rcases L.edge_ends b with Y | Y
  · apply Fin.ext
    have p := congrArg (fun x : Fin (k+1) => x.val) (L.inj (X.1.symm.trans Y.1))
    exact p
  · have p := congrArg Fin.val (L.inj (X.1.symm.trans Y.1))
    have q := congrArg Fin.val (L.inj (X.2.symm.trans Y.2))
    change a.val = b.val+1 at p
    change a.val+1 = b.val at q
    omega
  · have p := congrArg Fin.val (L.inj (X.1.symm.trans Y.1))
    have q := congrArg Fin.val (L.inj (X.2.symm.trans Y.2))
    change a.val+1 = b.val at p
    change a.val = b.val+1 at q
    omega
  · apply Fin.ext
    have p := congrArg (fun x : Fin (k+1) => x.val) (L.inj (X.1.symm.trans Y.1))
    change a.val+1 = b.val+1 at p
    omega

theorem edges_distinct (L : Run G k) : L.edges.Nodup :=
  List.pairwise_map.mpr ((List.nodup_finRange k).imp (fun ne eq => ne (L.edge_inj eq)))

@[simp] theorem edges_length (L : Run G k) : L.edges.length = k := by
  simp [edges]

theorem edge_mem_graph (L : Run G k) (a : Fin k) : L.edge a ∈ G.edges := by
  unfold edge
  exact G.mem_edge_of_adj _ (L.walk a)

theorem edges_sub (L : Run G k) : L.edges ⊆ G.edges := by
  intro e h
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
  exact L.edge_mem_graph a

def interior (L : Run G k) (x : Fin v) : Prop :=
  ∃ a : Fin (k+1), 0 < a.val ∧ a.val < k ∧ L.site a = x

theorem no_first_interior (L : Run G k) : ¬L.interior (L.site 0) := by
  rintro ⟨a, hp, _, h⟩
  have eq := congrArg Fin.val (L.inj h)
  change a.val = 0 at eq
  omega

theorem no_last_interior (L : Run G k) : ¬L.interior (L.site (Fin.last k)) := by
  rintro ⟨a, _, hk, h⟩
  have eq := congrArg Fin.val (L.inj h)
  change a.val = k at eq
  omega

theorem predecessor_successor (_L : Run G k) (a : Fin (k+1))
    (hp : 0 < a.val) (hq : a.val < k) :
    ∃ p q : Fin k, p.succ = a ∧ q.castSucc = a ∧ p.castSucc ≠ q.succ := by
  let p : Fin k := ⟨a.val-1, by omega⟩
  let q : Fin k := ⟨a.val, hq⟩
  refine ⟨p, q, Fin.ext ?_, Fin.ext rfl, ?_⟩
  · change a.val-1+1 = a.val
    omega
  · intro e
    have h := congrArg Fin.val e
    change a.val-1 = a.val+1 at h
    omega

theorem adj_internal (L : Run G k) {x y : Fin v} (hx : L.interior x)
    (hdeg : G.degree x = 2) (hy : G.Adj x y) :
    ∃ a : Fin k, (L.site a.castSucc = x ∧ L.site a.succ = y) ∨
                 (L.site a.castSucc = y ∧ L.site a.succ = x) := by
  obtain ⟨i, hp, hq, rfl⟩ := hx
  obtain ⟨p,q,pEnd,qStart,ne⟩ := L.predecessor_successor i hp hq
  have hp' : G.Adj (L.site i) (L.site p.castSucc) := by
    simpa only [pEnd] using G.adj_symm (L.walk p)
  have hq' : G.Adj (L.site i) (L.site q.succ) := by
    simpa only [qStart] using L.walk q
  by_cases yp : L.site p.castSucc = y
  · exact ⟨p, .inr ⟨yp, congrArg L.site pEnd⟩⟩
  by_cases yq : L.site q.succ = y
  · exact ⟨q, .inl ⟨congrArg L.site qStart, yq⟩⟩
  exact False.elim (by
    have three := G.degree_three_of_distinct_neighbors hp' hq' hy
      (fun h => ne (L.inj h)) yp yq
    omega)

private theorem eq_of_unordered_ends {e f : Edge v}
    (h : (e.low = f.low ∧ e.high = f.high) ∨ (e.low = f.high ∧ e.high = f.low)) :
    e = f := by
  rcases h with h | h
  · exact Subtype.ext (Prod.ext h.1 h.2)
  · have eLt := e.property
    have fLt := f.property
    change e.low.val < e.high.val at eLt
    change f.low.val < f.high.val at fLt
    rw [h.1, h.2] at eLt
    omega

theorem mem_edges_of_interior (L : Run G k)
    (hdeg : ∀ x, L.interior x → G.degree x = 2) {e : Edge v} (he : e ∈ G.edges)
    (hx : L.interior e.low ∨ L.interior e.high) : e ∈ L.edges := by
  have rel : G.Adj e.low e.high := ⟨e, he, .inl ⟨rfl, rfl⟩⟩
  rcases hx with hx | hx
  · obtain ⟨i, q⟩ := L.adj_internal hx (hdeg _ hx) rel
    refine List.mem_map.mpr ⟨i, List.mem_finRange i, eq_of_unordered_ends ?_⟩
    rcases q with q | q <;> rcases L.edge_ends i with f | f
    · exact .inl ⟨f.1.trans q.1, f.2.trans q.2⟩
    · exact .inr ⟨f.1.trans q.2, f.2.trans q.1⟩
    · exact .inr ⟨f.1.trans q.1, f.2.trans q.2⟩
    · exact .inl ⟨f.1.trans q.2, f.2.trans q.1⟩
  · obtain ⟨i, q⟩ := L.adj_internal hx (hdeg _ hx) (G.adj_symm rel)
    refine List.mem_map.mpr ⟨i, List.mem_finRange i, eq_of_unordered_ends ?_⟩
    rcases q with q | q <;> rcases L.edge_ends i with f | f
    · exact .inr ⟨f.1.trans q.1, f.2.trans q.2⟩
    · exact .inl ⟨f.1.trans q.2, f.2.trans q.1⟩
    · exact .inl ⟨f.1.trans q.1, f.2.trans q.2⟩
    · exact .inr ⟨f.1.trans q.2, f.2.trans q.1⟩

theorem mem_edges_touches_interior (L : Run G k) (hk : 2 ≤ k)
    {e : Edge v} (he : e ∈ L.edges) : L.interior e.low ∨ L.interior e.high := by
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
  have h := a.isLt
  by_cases z : a.val = 0
  · have hI : L.interior (L.site a.succ) := ⟨a.succ, by simp, by
      change a.val+1 < k
      omega, rfl⟩
    rcases L.edge_ends a with X | X
    · exact .inr (X.2 ▸ hI)
    · exact .inl (X.1 ▸ hI)
  · have hI : L.interior (L.site a.castSucc) := ⟨a.castSucc, by
      change 0 < a.val
      omega, h, rfl⟩
    rcases L.edge_ends a with X | X
    · exact .inl (X.1 ▸ hI)
    · exact .inr (X.2 ▸ hI)

def kept (L : Run G k) : Graph v where
  edges := G.edges.filter fun e => decide (e ∉ L.edges)
  nodup := G.nodup.filter _

theorem mem_kept_iff (L : Run G k) (hk : 2 ≤ k)
    (hdeg : ∀ x, L.interior x → G.degree x = 2) (e : Edge v) :
    e ∈ L.kept.edges ↔ e ∈ G.edges ∧ ¬L.interior e.low ∧ ¬L.interior e.high := by
  change e ∈ G.edges.filter (fun e => decide (e ∉ L.edges)) ↔ _
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨he, hn⟩
    exact ⟨he, fun h => hn (L.mem_edges_of_interior hdeg he (.inl h)),
      fun h => hn (L.mem_edges_of_interior hdeg he (.inr h))⟩
  · rintro ⟨he, h₁, h₂⟩
    refine ⟨he, fun h => ?_⟩
    rcases L.mem_edges_touches_interior hk h with Q | Q
    · exact h₁ Q
    · exact h₂ Q

theorem exact_partition (L : Run G k) : (L.kept.edges ++ L.edges).Perm G.edges := by
  have nd : (L.kept.edges ++ L.edges).Nodup := by
    refine List.nodup_append.mpr ⟨L.kept.nodup, L.edges_distinct, ?_⟩
    intro x hx y hy eq
    subst y
    have hx' := (List.mem_filter.mp hx).2
    exact (of_decide_eq_true hx') hy
  apply (List.perm_ext_iff_of_nodup nd G.nodup).mpr
  intro e
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact (List.mem_filter.mp h).1
    · exact L.edges_sub h
  · intro h
    by_cases p : e ∈ L.edges
    · exact List.mem_append_right _ p
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨h, decide_eq_true p⟩)

theorem exact_removed_edges (L : Run G k) : L.kept.edges.length + k = G.edges.length := by
  have len := L.exact_partition.length_eq
  simpa only [List.length_append, edges_length] using len

end Run

inductive CropKind
  | seven | eleven
  deriving DecidableEq

def CropKind.length : CropKind → Nat
  | .seven => 7
  | .eleven => 11

def CropKind.offset : CropKind → Nat
  | .seven => 5
  | .eleven => 3

def CropKind.embed (c : CropKind) (i : Fin (c.length+1)) : Fin 18 :=
  ⟨c.offset+i.val, by
    have h := i.isLt
    cases c <;> simp only [offset, length] at h ⊢ <;> omega⟩

def CropKind.embedEdge (c : CropKind) (i : Fin c.length) : Fin 17 :=
  ⟨c.offset+i.val, by
    have h := i.isLt
    cases c <;> simp only [offset, length] at h ⊢ <;> omega⟩

theorem CropKind.embed_buffered (c : CropKind) (j : Fin (c.length+1)) :
    3 ≤ (c.embed j).val ∧ (c.embed j).val ≤ 14 := by
  have h := j.isLt
  change 3 ≤ c.offset+j.val ∧ c.offset+j.val ≤ 14
  cases c <;> simp only [offset, length] at h ⊢ <;> omega

theorem CropKind.length_ge_two (c : CropKind) : 2 ≤ c.length := by
  cases c <;> decide

def crop {T : Tree} (P : Bare17 T) (c : CropKind) : Run T.graph c.length where
  site := fun a => P.label (c.embed a)
  inj := fun eq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val (P.distinct eq)))
  walk := fun a => by
    have h := P.adjacent (c.embedEdge a)
    have lo : (c.embedEdge a).castSucc = c.embed a.castSucc := Fin.ext rfl
    have hi : (c.embedEdge a).succ = c.embed a.succ := Fin.ext (Nat.add_assoc _ _ _)
    rw [lo, hi] at h
    exact h

theorem crop_degree_two {T : Tree} (P : Bare17 T) (c : CropKind) (x : Fin (c.length+1)) :
    T.graph.degree ((crop P c).site x) = 2 :=
  P.degreeTwo (c.embed x)

theorem crop_interior_degree_two {T : Tree} (P : Bare17 T) (c : CropKind) {x : Fin T.order}
    (h : (crop P c).interior x) : T.graph.degree x = 2 := by
  obtain ⟨a, _, _, rfl⟩ := h
  exact crop_degree_two P c a

theorem crop_disjoint_of_stock {T : Tree} (P : BarePacking T) {a b : Fin P.count}
    (ne : a ≠ b) (c d : CropKind) (x : Fin (c.length+1)) (y : Fin (d.length+1)) :
    (crop (P.paths a) c).site x ≠ (crop (P.paths b) d).site y :=
  P.vertexDisjoint ne (c.embed x) (d.embed y)

theorem crop_exact_debit {T : Tree} (P : Bare17 T) (c : CropKind) :
    (crop P c).kept.edges.length + c.length = T.size :=
  (crop P c).exact_removed_edges

/-- The exterior neighbor incident with each end is still inside the
central 13-edge buffer (original positions 2--15). -/
theorem crop_collar {T : Tree} (P : Bare17 T) (c : CropKind) :
    ∃ a b : Fin 18, 2 ≤ a.val ∧ a.val ≤ 15 ∧ 2 ≤ b.val ∧ b.val ≤ 15 ∧
      a.val+1 = c.offset ∧ c.offset+c.length+1 = b.val ∧
      T.graph.Adj (P.label a) ((crop P c).site 0) ∧
      T.graph.Adj ((crop P c).site (Fin.last c.length)) (P.label b) := by
  cases c with
  | seven => exact ⟨4, 13, by decide, by decide, by decide, by decide, rfl, rfl,
      P.adjacent (4 : Fin 17), P.adjacent (12 : Fin 17)⟩
  | eleven => exact ⟨2, 15, by decide, by decide, by decide, by decide, rfl, rfl,
      P.adjacent (2 : Fin 17), P.adjacent (14 : Fin 17)⟩

end BHPT.PathCase
