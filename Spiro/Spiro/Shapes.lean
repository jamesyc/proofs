module
public import Spiro.EdgeComparison
public import Spiro.Attainment

/-!
# Recovering the centers from the edge estimate

A side with no even vertices beyond its root contains only the root and its
neighbors. Conversely, any covering edge in a tree gives a frame, so its
exact signing cost applies without a choice of vertex labels.
-/
@[expose] public section
namespace Spiro
open SimpleGraph Finset

variable {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree) {u v : Fin n}

def Covers (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  ∀ i j, G.Adj i j → i = u ∨ i = v ∨ j = u ∨ j = v

theorem Covers.swap (hc : Covers G u v) : Covers G v u := by
  intro i j hij
  have := hc i j hij
  tauto

theorem side_center (ha : G.Adj u v) (hz : remain h u v = 0)
    {i : Fin n} (hi : i ∈ branch h v u) (hc : hue h i = hue h u) : i = u := by
  rw [branch_decomp h ha.symm] at hi
  rcases mem_union.mp hi with hi|hi
  · exact mem_singleton.mp hi
  · have hp := pop_pos h hi hc
    unfold remain at hz
    omega

theorem zero_covers (ha : G.Adj u v) (hu : remain h u v = 0) (hv : remain h v u = 0) :
    Covers G u v := by
  intro i j hij
  have hc := hue_adj h hij
  by_cases hi : i ∈ branch h v u
  · by_cases hj : j ∈ branch h v u
    · by_cases he : hue h i = hue h u
      · exact Or.inl (side_center h ha hu hi he)
      · exact Or.inr (Or.inr (Or.inl (side_center h ha hu hj (by
          rw [hc, Bool.eq_not_of_ne he, Bool.not_not]))))
    · exact Or.inl (exits_at h ha.symm hi hj hij).1
  · have hi' := (branch_flip h ha).mpr hi
    by_cases hj : j ∈ branch h u v
    · by_cases he : hue h i = hue h v
      · exact Or.inr (Or.inl (side_center h ha.symm hv hi' he))
      · exact Or.inr (Or.inr (Or.inr (side_center h ha.symm hv hj (by
          rw [hc, Bool.eq_not_of_ne he, Bool.not_not]))))
    · exact Or.inr (Or.inl (exits_at h ha hi' hj hij).1)

theorem cover_neighbor (ha : G.Adj u v) (hc : Covers G u v)
    {i : Fin n} (hi : hue h i = hue h v) : G.Adj u i := by
  have hd := hue_adj h ha
  have hn : i ≠ u := by
    rintro rfl
    rw [hd] at hi
    simp at hi
  obtain ⟨j,hj,_⟩ := branch_exists h hn
  have he := hue_adj h hj
  rcases hc i j hj with heq|heq|heq|heq
  · exact (hn heq).elim
  · exact heq.symm ▸ ha
  · exact heq ▸ hj.symm
  · rw [heq,hi] at he
    simp at he

theorem cover_degree (ha : G.Adj u v) (hc : Covers G u v) :
    (Nat.card {i // G.Adj u i} : ℤ) = groupSize h v := by
  have ht : {i | G.Adj u i} = (↑(tint h (hue h v) univ) : Set (Fin n)) := by
    ext i
    simp only [Set.mem_ofPred_eq, mem_coe, mem_tint, mem_univ, true_and]
    exact ⟨fun hi => (hue_adj h hi).trans (hue_adj h ha).symm, cover_neighbor h ha hc⟩
  change (Nat.card ↥{i | G.Adj u i} : ℤ) = _
  rw [ht, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rfl

include h in
theorem cover_frame (ha : G.Adj u v) (hc : Covers G u v) :
    ∃ d : Frame n, d.graph = G ∧ d.u = u ∧ d.v = v := by
  let s := (neighbors G u).erase v
  let t := (neighbors G v).erase u
  have hs : ∀ i ∈ s, G.Adj u i := below_fan _ _
  have ht : ∀ i ∈ t, G.Adj v i := below_fan _ _
  have hd : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have he := hue_adj h (ht i hj)
    rw [hue_adj h (hs i hi), hue_adj h ha, Bool.not_not] at he
    simp at he
  have hf : ({u} ∪ s) ∪ ({v} ∪ t) = univ := by
    ext i
    simp only [mem_union, mem_singleton, mem_univ, iff_true]
    by_cases hu : i = u
    · exact Or.inl (Or.inl hu)
    by_cases hv : i = v
    · exact Or.inr (Or.inl hv)
    by_cases he : hue h i = hue h v
    · exact Or.inl (Or.inr (mem_erase.mpr ⟨hv,mem_neighbors.mpr (cover_neighbor h ha hc he)⟩))
    · have hi : hue h i = hue h u := by rw [Bool.eq_not_of_ne he, hue_adj h ha, Bool.not_not]
      exact Or.inr (Or.inr (mem_erase.mpr ⟨hu,mem_neighbors.mpr (cover_neighbor h ha.symm hc.swap hi)⟩))
  let d : Frame n := ⟨u,v,s,t,ha.ne,fun hu => (hs _ hu).ne rfl,notMem_erase _ _,
    notMem_erase _ _,fun hv => (ht _ hv).ne rfl,hd,hf⟩
  have hle : d.graph ≤ G := by
    intro i j hij
    rcases hij with ⟨rfl,hj⟩|⟨rfl,hi⟩|⟨rfl,hj⟩|⟨rfl,hi⟩
    · rcases mem_insert.mp hj with rfl|hj
      · exact ha
      · exact hs _ hj
    · rcases mem_insert.mp hi with rfl|hi
      · exact ha.symm
      · exact (hs _ hi).symm
    · exact ht _ hj
    · exact (ht _ hi).symm
  exact ⟨d,le_antisymm hle ((isTree_iff_maximal_isAcyclic.mp d.tree).2.2 h.isAcyclic hle),rfl,rfl⟩

theorem balanced_forces (hn : 5 ≤ n) (hb : BalancedDoubleStar G) (σ : Sym2 (Fin n) → Bool) :
    2*target n ≤ score h σ := by
  obtain ⟨u,v,ha,hc,hg⟩ := hb
  obtain ⟨d,rfl,rfl,rfl⟩ := cover_frame h ha hc
  rw [d.degrees.1,d.degrees.2] at hg
  exact d.lower σ hn (by unfold mass; omega) (by unfold mass; omega)

theorem one_four_forces (hn : n = 7) (hb : OneFour G) (σ : Sym2 (Fin n) → Bool) :
    2*target n ≤ score h σ := by
  obtain ⟨u,v,ha,hc,hs,ht⟩ := hb
  obtain ⟨d,rfl,rfl,rfl⟩ := cover_frame h ha hc
  rw [d.degrees.1] at hs
  rw [d.degrees.2] at ht
  exact d.one_four_lower σ hn (by omega) (by omega)

end Spiro
