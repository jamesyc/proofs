module
public import Spiro.Sink

/-!
# Stars of all positive orders

For any signing, the ordered score on a star is the square of its leaf
count plus the square of the sum of the leaf signs. Splitting the leaves
as evenly as possible attains the parity lower bound.
-/
@[expose] public section
namespace Spiro
open SimpleGraph Finset

variable {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree) {u : Fin n}

theorem star_color (hu : ∀ i, i ≠ u → G.Adj u i) : groupSize h u = 1 := by
  have he : tint h (hue h u) univ = {u} := by
    ext i
    simp only [mem_tint, mem_univ, true_and, mem_singleton]
    refine ⟨fun hc => ?_, fun hi => by rw [hi]⟩
    by_contra hn
    rw [hue_adj h (hu i hn)] at hc
    simp at hc
  rw [groupSize,pop,he,mass_one]

theorem color_star (hu : groupSize h u = 1) : ∀ i, i ≠ u → G.Adj u i := by
  have hw : Units h u := fun _ hv => (star_branch h hu (mem_neighbors.mp hv)).2
  have hm := unit_mass h hw
  have ht := sizes h u
  have hh : {u} ∪ neighbors G u = univ := by
    apply eq_univ_of_card
    have hd : Disjoint {u} (neighbors G u) := disjoint_singleton_left.mpr
      (fun hmem => (mem_neighbors.mp hmem).ne rfl)
    rw [card_union_of_disjoint hd, card_singleton, Fintype.card_fin]
    unfold mass at hm
    omega
  intro i hi
  have hx : i ∈ {u} ∪ neighbors G u := hh.symm ▸ mem_univ _
  exact mem_neighbors.mp ((mem_union.mp hx).resolve_left (mt mem_singleton.mp hi))

theorem other_large (hs : ¬ IsStar G) (u : Fin n) : 2 ≤ groupSize h u := by
  have := group_pos h u
  have : groupSize h u ≠ 1 := fun he => hs ⟨u,color_star h he⟩
  omega

theorem star_min (hs : IsStar G) : MinIndex h (((n-1)^2+1)/2) := by
  obtain ⟨u,hu⟩ := hs
  have hc := star_color h hu
  have hn : 1 ≤ n := by have := u.isLt; omega
  have hb : otherSize h u = (n:ℤ)-1 := by have := sizes h u; omega
  have hw : Units h u := fun _ hv => (star_branch h hc (mem_neighbors.mp hv)).2
  have hm : mass (neighbors G u) = (n:ℤ)-1 := (unit_mass h hw).symm.trans hb
  have ht : (((n-1)^2 : ℕ) : ℤ) = ((n:ℤ)-1)^2 := by
    rw [Nat.cast_pow, Int.natCast_sub hn, Nat.cast_one]
  have hlow : ∀ σ, 2 * (((n-1)^2+1)/2) ≤ score h σ := by
    intro σ
    have hd : Disjoint {u} (neighbors G u) := disjoint_singleton_left.mpr
      (fun hmem => (mem_neighbors.mp hmem).ne rfl)
    have hf : {u} ∪ neighbors G u = univ := by
      ext i
      by_cases hi : i = u
      · simp [hi]
      · simp [hu i hi]
    have he : (score h σ : ℤ) = block h σ ({u} ∪ neighbors G u) := by
      rw [hf]; exact score_int h σ
    have hf' : ∀ i ∈ neighbors G u, G.Adj u i := all_fan u
    rw [block_join h σ hd, block_singleton, hub_total h σ hf', rect_singleton_left,
      sum_value (fun i hi => fee_edge h σ (hf' i hi)), hm] at he
    have := sq_nonneg (∑ i ∈ neighbors G u, pathSum h σ u i)
    have := score_twice h σ
    omega
  obtain ⟨σ,hσ⟩ := unit_score h hw
  have he : squares h (hue h u) u (neighbors G u) = 0 := by
    apply sum_eq_zero
    intro v hv
    rw [(star_branch h hc (mem_neighbors.mp hv)).1]
    decide
  rw [hc,hb,he] at hσ
  have := hlow σ
  have := score_twice h σ
  exact ⟨⟨σ,by omega⟩, hlow⟩

theorem star_tie (hn : 5 ≤ n) (ht : n ≤ 7) : target n = ((n-1)^2+1)/2 := by
  have : n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases this with rfl|rfl|rfl <;> decide

theorem star_sharp (hn : 5 ≤ n) (hs : IsStar G) : Sharp h := by
  obtain ⟨⟨σ,he⟩,_⟩ := star_min h hs
  by_cases ht : n ≤ 7
  · have hh := star_tie hn ht
    exact ⟨σ,by omega,fun _ => Or.inr (Or.inl ⟨ht,hs⟩)⟩
  have hh : (((n-1)^2 : ℕ) : ℤ) = ((n:ℤ)-1)^2 := by
    rw [Nat.cast_pow, Int.natCast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hg : 6*(((n:ℤ)-1)^2+1)+12 ≤ Arith.numerator n := by
    unfold Arith.numerator
    have : (8:ℤ) ≤ n := by omega
    nlinarith
  have := target_eq hn
  exact strict_sharp h ⟨σ,by omega⟩

theorem star_exists (hn : 1 ≤ n) : ∃ G : SimpleGraph (Fin n), G.IsTree ∧ IsStar G := by
  by_cases hn' : n = 1
  · subst n
    exact ⟨⊥,IsTree.of_subsingleton,0,fun i hi => (hi (Subsingleton.elim _ _)).elim⟩
  obtain ⟨d,he⟩ := Frame.exists_frame (n := n) (by omega) 0 (by omega)
  refine ⟨d.graph,d.tree,d.v,fun i hi => ?_⟩
  have hm : i ∈ ({d.u} ∪ d.s) ∪ ({d.v} ∪ d.t) := d.full.symm ▸ mem_univ _
  rw [card_eq_zero.mp he, union_empty] at hm
  simp only [mem_union,mem_singleton,hi,false_or] at hm
  rcases hm with rfl|hm
  · exact d.centers.symm
  · exact d.right hm

end Spiro
