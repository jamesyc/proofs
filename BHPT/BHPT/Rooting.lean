module
public import BHPT.PathLemmas

@[expose] public section

namespace BHPT

namespace Edge

theorem canonical_low_high (e : Edge v) :
    ofDistinct e.low e.high e.low_ne_high = e := by
  have h : e.low.val < e.high.val := e.property
  simp only [ofDistinct, dite_eq_left h]
  apply Subtype.ext
  cases e
  rfl

theorem canonical_high_low (e : Edge v) :
    ofDistinct e.high e.low (Ne.symm e.low_ne_high) = e := by
  have h : e.low.val < e.high.val := e.property
  simp only [ofDistinct, dite_eq_right (Nat.not_lt_of_gt h)]
  apply Subtype.ext
  cases e
  rfl

end Edge

namespace Graph

variable {v : Nat} {G : Graph v}

theorem mem_edge_of_adj {x y : Fin v} (ne : x ≠ y) (h : G.Adj x y) :
    Edge.ofDistinct x y ne ∈ G.edges := by
  obtain ⟨e,he,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
  · simpa only [Edge.canonical_low_high] using he
  · simpa only [Edge.canonical_high_low] using he

noncomputable def depth (G : Graph v) (r x : Fin v) : Nat := by
  classical
  exact if h : Nonempty (G.Path r x) then (Classical.choice h).tail.length else 0

theorem depth_eq (tree : G.acyclic) {r x : Fin v} (p : G.Path r x) :
    G.depth r x = p.tail.length := by
  unfold depth
  have h : Nonempty (G.Path r x) := ⟨p⟩
  rw [dite_eq_left h, tree (Classical.choice h) p]

noncomputable def directedPair (G : Graph v) (r : Fin v) (e : Edge v) : Fin v × Fin v :=
  if G.depth r e.low < G.depth r e.high then (e.low,e.high) else (e.high,e.low)

theorem directedPair_ne (G : Graph v) (r : Fin v) (e : Edge v) :
    (G.directedPair r e).1 ≠ (G.directedPair r e).2 := by
  unfold directedPair
  split
  · exact e.low_ne_high
  · exact e.low_ne_high.symm

theorem directedPair_recover (G : Graph v) (r : Fin v) (e : Edge v) :
    Edge.ofDistinct (G.directedPair r e).1 (G.directedPair r e).2
      (G.directedPair_ne r e) = e := by
  unfold directedPair
  split
  · exact e.canonical_low_high
  · exact e.canonical_high_low

theorem directedPair_of_lt (G : Graph v) (r : Fin v) {x y : Fin v}
    (ne : x ≠ y) (hd : G.depth r x < G.depth r y) :
    G.directedPair r (Edge.ofDistinct x y ne) = (x,y) := by
  unfold Edge.ofDistinct
  split
  · simp [directedPair, Edge.low, Edge.high, hd]
  · simp [directedPair, Edge.low, Edge.high, Nat.not_lt_of_gt hd]

theorem pair_in {L : List (Fin v)} {r : Fin v} {e : Edge v}
    (hl : e.low ∈ L) (hh : e.high ∈ L) :
    (G.directedPair r e).1 ∈ L ∧ (G.directedPair r e).2 ∈ L := by
  unfold directedPair
  split
  · exact ⟨hl,hh⟩
  · exact ⟨hh,hl⟩

theorem oriented_path (tree : G.acyclic) {r : Fin v} {e : Edge v}
    (he : e ∈ G.edges) (p : G.Path r e.low) (q : G.Path r e.high) :
    ∃ b : G.Path r (G.directedPair r e).1, ∃ c : G.Path r (G.directedPair r e).2,
      c.tail = b.tail ++ [(G.directedPair r e).2] := by
  rcases adjacent_root_paths tree p q ⟨e,he,.inl ⟨rfl,rfl⟩⟩ with h | h
  · have depthLt : G.depth r e.low < G.depth r e.high := by
      rw [depth_eq tree p, depth_eq tree q, h]
      simp
    have hp : G.directedPair r e = (e.low,e.high) := ite_eq_left depthLt
    rw [hp]
    exact ⟨p,q,h⟩
  · have depthLt : G.depth r e.high < G.depth r e.low := by
      rw [depth_eq tree p, depth_eq tree q, h]
      simp
    have hp : G.directedPair r e = (e.high,e.low) := ite_eq_right (Nat.not_lt_of_gt depthLt)
    rw [hp]
    exact ⟨q,p,h⟩

private theorem eq_tails_of_endpoints (tree : G.acyclic) {r a b : Fin v}
    (p : G.Path r a) (q : G.Path r b) (h : a = b) : p.tail = q.tail := by
  subst b
  exact tree p q

private theorem eq_endpoints_of_tails {r a b : Fin v}
    (p : G.Path r a) (q : G.Path r b) (h : p.tail = q.tail) : a = b := by
  apply Option.some.inj
  rw [← p.endpoint, ← q.endpoint, h]

variable {L : List (Fin v)} {r : Fin v}

private theorem directed_head_injective (tree : G.acyclic)
    (inside : ∀ e ∈ G.edges, e.low ∈ L ∧ e.high ∈ L)
    (reach : ∀ x ∈ L, Nonempty (G.Path r x))
    {e f : Edge v} (he : e ∈ G.edges) (hf : f ∈ G.edges)
    (h : (G.directedPair r e).2 = (G.directedPair r f).2) : e = f := by
  have he' := inside e he
  have hf' := inside f hf
  obtain ⟨b,c,hc⟩ := oriented_path tree he
    (Classical.choice (reach _ he'.1)) (Classical.choice (reach _ he'.2))
  obtain ⟨d,k,hk⟩ := oriented_path tree hf
    (Classical.choice (reach _ hf'.1)) (Classical.choice (reach _ hf'.2))
  have eq := eq_tails_of_endpoints tree c k h
  rw [hc,hk] at eq
  have ht := eq_endpoints_of_tails b d (List.append_singleton_inj.mp eq).1
  have hp : G.directedPair r e = G.directedPair r f := Prod.ext ht h
  exact (G.directedPair_recover r e).symm.trans
    ((show Edge.ofDistinct _ _ (G.directedPair_ne r e) =
          Edge.ofDistinct _ _ (G.directedPair_ne r f) by
          congr 1 <;> simp [hp]).trans (G.directedPair_recover r f))

private theorem tail_split {x : Fin v} (p : G.Path r x) (ne : x ≠ r) :
    ∃ A, p.tail = A++[x] := by
  cases eq : p.tail with
  | nil =>
    have h : r = x := by simpa [eq] using p.endpoint
    exact False.elim (ne h.symm)
  | cons y B =>
    have h : (y::B).getLast? = some x := by simpa [eq] using p.endpoint
    exact List.getLast?_eq_some_iff.mp h

/-- The edge-count identity of a rooted finite tree, also on any induced
active vertex list. No edge count is an input of the tree definition. -/
theorem rooted_count (G : Graph v) (L : List (Fin v)) (r : Fin v)
    (tree : G.acyclic) (nodup : L.Nodup) (hr : r ∈ L)
    (inside : ∀ e ∈ G.edges, e.low ∈ L ∧ e.high ∈ L)
    (reach : ∀ x ∈ L, Nonempty (G.Path r x)) :
    G.edges.length+1 = L.length := by
  classical
  let pick : Edge v → Fin v := fun e => (G.directedPair r e).2
  let l := G.edges.map pick
  have hL : l.Nodup := List.pairwise_map.mpr
    (G.nodup.imp_of_mem fun he hf ne eq =>
      ne (directed_head_injective tree inside reach he hf eq))
  have hM (x : Fin v) : x ∈ l ↔ x ∈ L.erase r := by
    constructor
    · intro hx
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
      have ei := inside _ he
      have xin := (pair_in (G := G) (r := r) ei.1 ei.2).2
      refine (List.mem_erase_of_ne ?_).mpr xin
      intro eq
      obtain ⟨b,c,hc⟩ := oriented_path tree he
        (Classical.choice (reach _ ei.1)) (Classical.choice (reach _ ei.2))
      have nil := eq_tails_of_endpoints tree c (Path.nil (G := G) r) eq
      rw [hc] at nil
      simp [Path.nil] at nil
    · intro hx
      have hx' := List.mem_of_mem_erase hx
      have ne : x ≠ r := fun eq => nodup.not_mem_erase (eq ▸ hx)
      let p := Classical.choice (reach x hx')
      obtain ⟨A,hA⟩ := tail_split p ne
      let z := endFrom r A
      let q := p.initial A [x] hA (getLast?_eq_endFrom r A)
      have ha : G.Adj z x := by
        have hw := p.isWalk
        rw [hA, walk_append] at hw
        exact hw.2.1
      have hne : z ≠ x := fun eq => G.adj_irrefl x (eq ▸ ha)
      have hd : G.depth r z < G.depth r x := by
        rw [depth_eq tree q, depth_eq tree p, hA]
        change A.length < (A++[x]).length
        simp
      refine List.mem_map.mpr ⟨Edge.ofDistinct z x hne, mem_edge_of_adj hne ha, ?_⟩
      exact congrArg Prod.snd (directedPair_of_lt G r hne hd)
  have hP := (List.perm_ext_iff_of_nodup hL (nodup.erase r)).mpr hM
  have len := hP.length_eq
  simp only [l,List.length_map,List.length_erase_of_mem hr] at len
  have pos := List.length_pos_of_mem hr
  omega

end Graph

theorem Tree.order_eq_size_add_one (T : Tree) : T.order = T.size+1 := by
  let r : Fin T.order := ⟨0,T.nonempty⟩
  simpa only [List.length_finRange, Tree.size] using
    (T.graph.rooted_count (List.finRange T.order) r T.acyclic (List.nodup_finRange _)
      (List.mem_finRange _) (fun e _ => ⟨List.mem_finRange e.low,List.mem_finRange e.high⟩)
      (fun x _ => T.connected r x)).symm

end BHPT
