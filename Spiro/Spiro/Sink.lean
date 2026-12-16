module
public import Spiro.EdgeComparison

/-!
# Roots with no arrow

Choose whole branches for the positive heights. No mixed excess is needed.
The same construction treats stars after splitting their unit weights as
evenly as possible, including the five-vertex boundary.
-/
@[expose] public section
namespace Spiro
open SimpleGraph Finset

/-- Stop at a singleton in the middle third or at the first crossing.
The auxiliary total may exceed B/3; it need not equal B. -/
theorem middle_third {V : Type} {I : Finset V} {B : ℤ} (f : V → ℤ)
    (hs : B ≤ 3 * ∑ i ∈ I, f i) (hc : ∀ i ∈ I, 3*f i ≤ 2*B) (hb : 0 ≤ B) :
    ∃ J ⊆ I, B ≤ 3 * ∑ i ∈ J, f i ∧ 3 * (∑ i ∈ J, f i) ≤ 2*B := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [sum_empty] at hs
    exact ⟨∅, Subset.rfl, by rw [sum_empty]; omega, by rw [sum_empty]; omega⟩
  | @insert v I hv ih =>
    rw [sum_insert hv] at hs
    by_cases hbig : B ≤ 3*f v
    · exact ⟨{v},singleton_subset_iff.mpr (mem_insert_self _ _),
        by rwa [sum_singleton], by rw [sum_singleton]; exact hc _ (mem_insert_self _ _)⟩
    by_cases htail : B ≤ 3 * ∑ i ∈ I, f i
    · obtain ⟨J,hJ,h₁,h₂⟩ := ih htail (fun i hi => hc i (mem_insert_of_mem hi))
      exact ⟨J,hJ.trans (subset_insert _ _),h₁,h₂⟩
    · exact ⟨insert v I,Subset.rfl,by rwa [sum_insert hv],by rw [sum_insert hv]; omega⟩

variable {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree)
  {u v : Fin n} {I J : Finset (Fin n)} {b : Bool}

noncomputable def otherSize (u : Fin n) : ℤ := pop h (!(hue h u)) univ

theorem sizes (u : Fin n) : groupSize h u + otherSize h u = n := pop_full h _

theorem other_eq (ha : G.Adj u v) : otherSize h u = groupSize h v := by
  rw [groupSize, hue_adj h ha]
  rfl

theorem same_forest (u : Fin n) :
    pop h (hue h u) (forest h u (neighbors G u)) = groupSize h u - 1 := by
  have hx := pop_join h (hue h u) (forest_split h (all_fan (G := G) u))
  rw [forest_all, pop_single h rfl] at hx
  unfold groupSize
  omega

theorem other_sum (u : Fin n) :
    (∑ v ∈ neighbors G u, count h (!(hue h u)) u v) = otherSize h u := by
  have hx := all_pop h u (!(hue h u))
  rw [pop_exclude h (show hue h u = !(!(hue h u)) by simp), zero_add] at hx
  exact hx.symm

theorem colored_fan (hu : hue h u = !b) (hf : Fan G u I) (J : Finset (Fin n)) :
    Works h b u 0 (crown h u I)
      (∑ v ∈ I, if v ∈ J then count h b u v else 0) 0 0 := by
  induction I using Finset.induction_on with
  | empty => rw [sum_empty]; exact uniform_even h hu hf
  | @insert v I hv ih =>
    have ha := hf v (mem_insert_self _ _)
    have hg := hf.sub (subset_insert v I)
    rw [sum_insert hv]
    have hp : Works h b u 0 (branch h u v) (if v ∈ J then count h b u v else 0) 0 0 := by
      split
      · exact (mono_branch h hu ha).2
      · exact (mono_branch h hu ha).1
    simpa only [add_zero] using join_even h ha hg hv hp (ih hg)

theorem root_score (hJ : J ⊆ neighbors G u) :
    ∃ σ, (score h σ : ℤ) ≤ 2*groupSize h u*otherSize h u + (otherSize h u)^2 +
      (2*(∑ v ∈ J, count h (!(hue h u)) u v) - otherSize h u)^2 +
      2*squares h (hue h u) u (neighbors G u) - 2*n + 2 := by
  have hu : hue h u = !(!(hue h u)) := by simp
  obtain ⟨σ,p⟩ := colored_fan h hu (all_fan (G := G) u) J
  rw [← sum_filter, filter_mem_eq_of_subset hJ] at p
  have he := side_estimate h hu (all_fan u) p
  rw [crown, forest_all, Bool.not_not, same_forest h u] at he
  have hb : (score h σ : ℤ) = block h σ univ := score_int h σ
  refine ⟨σ, ?_⟩
  rw [hb]
  unfold oddRef at he
  have ht := sizes h u
  unfold otherSize at ht ⊢
  linarith only [he,ht]

theorem squares_bounds (hs : Small h u) :
    3*squares h (hue h u) u (neighbors G u) ≤ (groupSize h u-1)*((n:ℤ)-3) ∧
    squares h (hue h u) u (neighbors G u) ≤ (groupSize h u-1)^2 := by
  constructor
  · have he : (∑ v ∈ neighbors G u, count h (hue h u) u v) = groupSize h u-1 := by
      rw [← forest_pop h (all_fan u), same_forest]
    rw [← he, squares, mul_sum, sum_mul]
    apply sum_le_sum
    intro v hv
    have hh := hs v (mem_neighbors.mp hv)
    have ht : 3*count h (hue h u) u v ≤ (n:ℤ)-3 := by omega
    have hp := mul_le_mul_of_nonneg_left ht (count_nonneg h (hue h u) u v)
    linarith only [hp]
  · have he := spread_pos h (all_fan (G := G) u) (hue h u)
    rw [spread, same_forest] at he
    omega

theorem sink (hn : 5 ≤ n) (hu : 2 ≤ groupSize h u) (hs : Small h u)
    (hc : ∀ v, G.Adj u v → 3*count h (!(hue h u)) u v ≤ 2*otherSize h u) :
    ∃ σ, score h σ ≤ 2*target n := by
  have hb : 0 ≤ otherSize h u := pop_nonneg h _ _
  have ht := other_sum h u
  obtain ⟨J,hJ,h₁,h₂⟩ := middle_third (I := neighbors G u) (count h (!(hue h u)) u)
    (by rw [ht]; omega) (fun v hv => hc _ (mem_neighbors.mp hv)) hb
  obtain ⟨σ,hsig⟩ := root_score h hJ
  have he := squares_bounds h hs
  refine ⟨σ,upper_of_bound h σ hn (Arith.sink_bound (sizes h u) hu he.1 he.2 ?_ hsig)⟩
  let d := 2*(∑ v ∈ J, count h (!(hue h u)) u v) - otherSize h u
  have hd₁ : 0 ≤ otherSize h u - 3*d := by unfold d; omega
  have hd₂ : 0 ≤ otherSize h u + 3*d := by unfold d; omega
  change 9*d^2 ≤ (otherSize h u)^2
  linarith only [mul_nonneg hd₁ hd₂]

theorem star_branch (hu : groupSize h u = 1) (ha : G.Adj u v) :
    count h (hue h u) u v = 0 ∧ count h (!(hue h u)) u v = 1 := by
  have hh : count h (hue h u) u v = 0 := by
    have hg := group_split h ha
    have := remain_pos h u v
    have := leaves_pos h v u
    change leaves h v u = 0
    omega
  refine ⟨hh, ?_⟩
  have he : (neighbors G v).erase u = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hne, hw'⟩ := mem_erase.mp hw
    have hv := mem_neighbors.mp hw'
    have hi := branch_nest h ha hv hne.symm (branch_tip h v w)
    have hc : hue h w = hue h u := by rw [hue_adj h hv, hue_adj h ha, Bool.not_not]
    have hp : 1 ≤ count h (hue h u) u v := pop_pos h hi hc
    omega
  rw [count, branch_decomp h ha, he, forest_empty, union_empty, pop_single h (hue_adj h ha)]

theorem star (hn : 5 ≤ n) (hu : groupSize h u = 1) :
    ∃ σ, score h σ ≤ 2*target n := by
  have hs : otherSize h u = n-1 := by have := sizes h u; omega
  have hunit : ∀ v ∈ neighbors G u, count h (!(hue h u)) u v = 1 :=
    fun v hv => (star_branch h hu (mem_neighbors.mp hv)).2
  have hsum := sum_value hunit
  rw [other_sum, mul_one, mass] at hsum
  obtain ⟨J,hJ,hcard⟩ := exists_subset_card_eq (s := neighbors G u)
    (n := (neighbors G u).card / 2) (by omega)
  have hJsum := sum_value (s := J) (fun v hv => hunit v (hJ hv))
  have he : squares h (hue h u) u (neighbors G u) = 0 := by
    unfold squares
    apply sum_eq_zero
    intro v hv
    rw [(star_branch h hu (mem_neighbors.mp hv)).1]
    decide
  obtain ⟨σ,hscore⟩ := root_score h hJ
  rw [hJsum, mass, mul_one, hu, he, hs] at hscore
  let d : ℤ := 2*(J.card:ℤ) - (n-1:ℤ)
  have hd : d = 0 ∨ d = -1 := by unfold d; omega
  have hsq : d^2 ≤ 1 := by rcases hd with hh|hh <;> rw [hh] <;> decide
  have h5 : (n:ℤ) = 5 → d = 0 := by unfold d; omega
  refine ⟨σ, upper_of_bound h σ hn (Arith.star_bound (by omega) hsq h5 ?_)⟩
  unfold d
  linarith only [hscore]

end Spiro
