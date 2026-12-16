module
public import Spiro.PairSums

/-!
# Oriented branches of a tree

The branch `branch h u v` is the side *containing v* after deleting uv.
All sets stay on the original vertex type; there are no reindexing maps.
-/
@[expose] public section
namespace Spiro
open SimpleGraph Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree)
  {u v w i j k : Fin n}

noncomputable def branch (u v : Fin n) : Finset (Fin n) :=
  univ.filter fun x => v ∈ (route h u x).support

theorem mem_branch : i ∈ branch h u v ↔ v ∈ (route h u i).support := by simp [branch]

@[simp] theorem branch_tip (u v : Fin n) : v ∈ branch h u v :=
  (mem_branch h).mpr (Walk.end_mem_support _)

theorem branch_base (ha : G.Adj u v) : u ∉ branch h u v := by
  simp [mem_branch, ha.ne.symm]

theorem branch_flip (ha : G.Adj u v) :
    i ∈ branch h u v ↔ i ∉ branch h v u := by
  rw [mem_branch, mem_branch, route_sym h u i, route_sym h v i]
  simp only [Walk.support_reverse, List.mem_reverse]
  exact ⟨h.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath
      (route_path h i u) (route_path h i v) ha,
    h.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
      (route_path h i u) (route_path h i v) ha⟩

theorem branch_disj (ha : G.Adj u v) : Disjoint (branch h u v) (branch h v u) :=
  Finset.disjoint_left.mpr fun _ hi => (branch_flip h ha).mp hi

theorem branch_cover (ha : G.Adj u v) : branch h u v ∪ branch h v u = univ := by
  ext i
  simp only [mem_union, branch_flip h ha, mem_univ, iff_true]
  exact or_iff_not_imp_left.mpr not_not.mp

theorem different (ha : G.Adj u v) (hb : G.Adj u w) (hne : v ≠ w) :
    Disjoint (branch h u v) (branch h u w) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hv := h.isAcyclic.eq_snd_of_adj_start (route_path h _ _) ha ((mem_branch h).mp hx)
  have hw := h.isAcyclic.eq_snd_of_adj_start (route_path h _ _) hb ((mem_branch h).mp hy)
  exact hne (hv.trans hw.symm)

theorem branch_exists (hne : u ≠ i) : ∃ v, G.Adj u v ∧ i ∈ branch h u v := by
  obtain ⟨v, ha, q, he⟩ := (route h u i).exists_eq_cons_of_ne hne
  refine ⟨v, ha, (mem_branch h).mpr ?_⟩
  rw [he]
  simp

/-- The unique edge leaving a branch must go from its tip back to its base. -/
theorem exits_at (ha : G.Adj u v) (hi : i ∈ branch h u v)
    (hj : j ∉ branch h u v) (he : G.Adj i j) : i = v ∧ j = u := by
  replace hi := (mem_branch h).mp hi
  replace hj := mt (mem_branch h).mpr hj
  have hni : i ∉ (route h u j).support := by
    intro hc
    rw [route_via h hc, Walk.support_append] at hj
    exact hj (List.mem_append_left _ hi)
  have hy := h.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
    (route_path h u i) (route_path h u j) he hni
  have heq := h.isAcyclic.path_concat (route_path h u j) (route_path h u i) he.symm hy
  rw [heq, Walk.support_concat, List.mem_append, List.mem_singleton] at hi
  have hv : v = i := hi.resolve_left hj
  subst i
  have hr : route h u v = Walk.cons ha Walk.nil :=
    route_eq h (Walk.IsPath.nil.cons (by simpa using ha.ne))
  rw [hr] at hy
  simp [he.ne.symm] at hy
  exact ⟨rfl, hy⟩

theorem crosses (ha : G.Adj u v) (hi : i ∈ branch h u v)
    (hj : j ∉ branch h u v) (p : G.Walk i j) : s(u,v) ∈ p.edges := by
  induction p with
  | nil => exact (hj hi).elim
  | @cons i k j he p ih =>
    rw [Walk.edges_cons]
    by_cases hk : k ∈ branch h u v
    · exact List.mem_cons_of_mem _ (ih hk hj)
    · obtain ⟨rfl,rfl⟩ := exits_at h ha hi hk he
      exact List.mem_cons.mpr (Or.inl Sym2.eq_swap)

theorem branch_via (ha : G.Adj u v) (hi : i ∈ branch h u v)
    (hj : j ∉ branch h u v) : u ∈ (route h i j).support :=
  Walk.mem_support_of_mem_edges (crosses h ha hi hj (route h i j)) (Sym2.mem_mk_left _ _)

theorem branch_closed (ha : G.Adj u v) (hi : i ∈ branch h u v)
    (hj : j ∈ branch h u v) (hk : k ∈ (route h i j).support) : k ∈ branch h u v := by
  by_contra hn
  have hd := (route_path h i j).isTrail.edges_nodup
  rw [route_via h hk, Walk.edges_append, List.nodup_append] at hd
  have h₁ := crosses h ha hi hn (route h i k)
  have h₂ := crosses h ha hj hn (route h k j).reverse
  rw [Walk.edges_reverse, List.mem_reverse] at h₂
  exact hd.2.2 _ h₁ _ h₂ rfl

theorem branch_sum (σ : Sym2 (Fin n) → Bool) (ha : G.Adj u v) (hi : i ∈ branch h u v)
    (hj : j ∈ branch h v u) :
    pathSum h σ i j = pathSum h σ v i + sign (σ s(u,v)) + pathSum h σ u j := by
  have hu := branch_via h ha hi (Finset.disjoint_left.mp (branch_disj h ha).symm hj)
  rw [pathSum_via h σ hu, pathSum_sym h σ i u, pathSum_via h σ ((mem_branch h).mp hi),
      pathSum_edge h σ ha, add_comm (sign _)]

theorem branch_nest (ha : G.Adj u v) (hb : G.Adj v w) (hne : u ≠ w) :
    branch h v w ⊆ branch h u v := by
  intro x hx
  exact (branch_flip h ha).mpr (Finset.disjoint_left.mp (different h hb ha.symm hne.symm) hx)


/-- A fan consists of any subset of the neighbors at a hub. -/
def Fan (G : SimpleGraph (Fin n)) (u : Fin n) (I : Finset (Fin n)) : Prop :=
  ∀ v ∈ I, G.Adj u v

noncomputable def neighbors (G : SimpleGraph (Fin n)) (u : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (G.Adj u)

@[simp] theorem mem_neighbors : v ∈ neighbors G u ↔ G.Adj u v := by
  classical
  simp [neighbors]

theorem all_fan (u : Fin n) : Fan G u (neighbors G u) :=
  fun _ hv => mem_neighbors.mp hv

theorem below_fan (u v : Fin n) : Fan G u ((neighbors G u).erase v) :=
  fun _ hv => mem_neighbors.mp (mem_erase.mp hv).2

variable {I J : Finset (Fin n)}

theorem Fan.sub (hf : Fan G u I) (hs : J ⊆ I) : Fan G u J :=
  fun _ hv => hf _ (hs hv)

noncomputable def forest (u : Fin n) (I : Finset (Fin n)) : Finset (Fin n) :=
  I.biUnion (branch h u)

theorem mem_forest : i ∈ forest h u I ↔ ∃ v ∈ I, i ∈ branch h u v := mem_biUnion

@[simp] theorem forest_empty (u : Fin n) : forest h u ∅ = ∅ := by simp [forest]

theorem forest_insert (u v : Fin n) (I : Finset (Fin n)) :
    forest h u (insert v I) = branch h u v ∪ forest h u I := biUnion_insert

theorem forest_join (u : Fin n) (I J : Finset (Fin n)) :
    forest h u (I ∪ J) = forest h u I ∪ forest h u J := by
  ext x
  simp only [mem_forest, mem_union]
  grind

theorem forest_base (hf : Fan G u I) : u ∉ forest h u I := by
  intro hu
  obtain ⟨v, hv, hx⟩ := (mem_forest h).mp hu
  exact branch_base h (hf v hv) hx

theorem forest_separate (ha : G.Adj u v) (hf : Fan G u I) (hv : v ∉ I) :
    Disjoint (branch h u v) (forest h u I) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨w, hw, hz⟩ := (mem_forest h).mp hy
  have hne : v ≠ w := by intro hm; subst w; contradiction
  exact Finset.disjoint_left.mp (different h ha (hf _ hw) hne) hx hz

theorem forest_disj (hf : Fan G u I) (hg : Fan G u J) (hd : Disjoint I J) :
    Disjoint (forest h u I) (forest h u J) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨v, hv, hz⟩ := (mem_forest h).mp hx
  exact Finset.disjoint_left.mp
    (forest_separate h (hf v hv) hg (Finset.disjoint_left.mp hd hv)) hz hy

theorem forest_all (u : Fin n) : {u} ∪ forest h u (neighbors G u) = univ := by
  ext i
  simp only [mem_union, mem_singleton, mem_forest, mem_neighbors, mem_univ, iff_true]
  by_cases hi : i = u
  · exact Or.inl hi
  · exact Or.inr (branch_exists h (Ne.symm hi))

theorem branch_decomp (ha : G.Adj u v) :
    branch h u v = {v} ∪ forest h v ((neighbors G v).erase u) := by
  ext i
  simp only [mem_union, mem_singleton, mem_forest, mem_erase, mem_neighbors]
  constructor
  · intro hi
    by_cases he : i = v
    · exact Or.inl he
    obtain ⟨w, hw, hg⟩ := branch_exists h (Ne.symm he)
    have hwu : w ≠ u := by
      intro hu
      subst w
      exact (branch_flip h ha).mp hi hg
    exact Or.inr ⟨w, ⟨hwu, hw⟩, hg⟩
  · rintro (rfl | ⟨w, ⟨hw, hw'⟩, hp⟩)
    · exact branch_tip _ _ _
    · exact branch_nest h ha hw' hw.symm hp

theorem branch_smaller (hf : Fan G u I) (hv : v ∈ I) :
    (branch h u v).card < ({u} ∪ forest h u I).card := by
  apply card_lt_card
  constructor
  · intro i hi
    exact mem_union_right _ ((mem_forest h).mpr ⟨v,hv,hi⟩)
  · intro hs
    exact branch_base h (hf _ hv) (hs (by simp))

theorem forest_sum (σ : Sym2 (Fin n) → Bool) (hf : Fan G u I) (hg : Fan G u J)
    (hd : Disjoint I J) (hi : i ∈ forest h u I) (hj : j ∈ forest h u J) :
    pathSum h σ i j = pathSum h σ u i + pathSum h σ u j := by
  obtain ⟨v,hv,hx⟩ := (mem_forest h).mp hi
  have ha := hf v hv
  have hy : j ∉ branch h u v :=
    Finset.disjoint_left.mp (forest_separate h ha hg (Finset.disjoint_left.mp hd hv)).symm hj
  rw [pathSum_via h σ (branch_via h ha hx hy), pathSum_sym h σ i u]

end Spiro
