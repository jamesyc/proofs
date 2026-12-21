module
public import Spiro.Equality

/-!
# Roots with no arrow

Choose whole branches for the positive heights. No mixed excess is needed.
Branches with more than one opposite-color vertex give a strict saving.
For unit weights we can split the branches as evenly as possible.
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

/-- Uniform signs on a branch save the pairs between its tip and
the other vertices of the tip's color, in both orders. -/
theorem branch_gain (hu : hue h u = !b) (ha : G.Adj u v) :
    Works h b u 0 (branch h u v) 0 (2*(count h b u v-1)) 0 := by
  have hv : hue h v = b := by rw [hue_adj h ha, hu, Bool.not_not]
  have hf := below_fan (G := G) v u
  apply attach h ha (Or.inr ⟨hu,rfl⟩) (e := -1)
  unfold count
  rw [branch_decomp h ha]
  apply (odd_spread h hv hf).weaken
  have he := spread_pos h hf b
  unfold spread at he
  unfold crown
  rw [pop_join h b (forest_split h hf), pop_single h hv]
  linarith only [he]

theorem colored_fan (hu : hue h u = !b) (hf : Fan G u I) (J : Finset (Fin n)) :
    Works h b u 0 (crown h u I)
      (∑ v ∈ I, if v ∈ J then count h b u v else 0)
      (∑ v ∈ I, 2*(count h b u v-1)) 0 := by
  induction I using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty]; exact uniform_even h hu hf
  | @insert v I hv ih =>
    have ha := hf v (mem_insert_self _ _)
    have hg := hf.sub (subset_insert v I)
    rw [sum_insert hv,sum_insert hv]
    have hg₀ := branch_gain h hu ha
    have hp : Works h b u 0 (branch h u v) (if v ∈ J then count h b u v else 0)
        (2*(count h b u v-1)) 0 := by
      split
      · simpa only [neg_zero,sub_zero,count] using hg₀.reverse
      · exact hg₀
    exact join_even h ha hg hv hp (ih hg)

theorem root_score (hJ : J ⊆ neighbors G u) :
    ∃ σ, (score h σ : ℤ) + 4*(otherSize h u - mass (neighbors G u)) ≤
      2*groupSize h u*otherSize h u + (otherSize h u)^2 +
      (2*(∑ v ∈ J, count h (!(hue h u)) u v) - otherSize h u)^2 +
      2*squares h (hue h u) u (neighbors G u) - 2*n + 2 := by
  have hu : hue h u = !(!(hue h u)) := by simp
  obtain ⟨σ,p⟩ := colored_fan h hu (all_fan (G := G) u) J
  rw [← sum_filter, filter_mem_eq_of_subset hJ] at p
  rw [← mul_sum, sum_sub_distrib, other_sum, sum_value (a := 1) (fun _ _ => rfl), mul_one] at p
  have he := side_estimate h hu (all_fan u) p
  rw [crown, forest_all, Bool.not_not, same_forest h u] at he
  have hb : (score h σ : ℤ) = block h σ univ := score_int h σ
  refine ⟨σ, ?_⟩
  rw [hb]
  unfold oddRef at he
  have ht := sizes h u
  unfold otherSize at ht he ⊢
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


def Units (u : Fin n) : Prop :=
  ∀ v ∈ neighbors G u, count h (!(hue h u)) u v = 1

theorem unit_mass (hw : Units h u) : otherSize h u = mass (neighbors G u) := by
  rw [← other_sum, sum_value hw, mul_one]

theorem unit_score (hw : Units h u) :
    ∃ σ, (score h σ : ℤ) ≤ 2*groupSize h u*otherSize h u + (otherSize h u)^2 +
      otherSize h u % 2 + 2*squares h (hue h u) u (neighbors G u) - 2*n + 2 := by
  obtain ⟨J,hJ,hcard⟩ := exists_subset_card_eq (s := neighbors G u)
    (n := (neighbors G u).card / 2) (by omega)
  have hJsum := sum_value (s := J) (fun v hv => hw v (hJ hv))
  obtain ⟨σ,hscore⟩ := root_score h hJ
  have hm := unit_mass h hw
  unfold mass at hm
  rw [hJsum, mass, mass, mul_one] at hscore
  have hd : (2*(J.card:ℤ)-otherSize h u)^2 = otherSize h u % 2 := by
    have hh : 2*(J.card:ℤ)-otherSize h u = 0 ∨ 2*(J.card:ℤ)-otherSize h u = -1 := by omega
    rcases hh with hh|hh <;> rw [hh] <;> omega
  rw [hd] at hscore
  exact ⟨σ,by omega⟩

theorem unit_gap {N A B e w : ℤ} (hn : 6 ≤ N) (ht : A+B=N) (ha : 2 ≤ A)
    (he : 3*e ≤ (A-1)*(N-3)) (he' : e ≤ (A-1)^2)
    (hw : w ≤ 2*A*B + B^2 + B%2 + 2*e - 2*N + 2) :
    6*w + 12 ≤ Arith.numerator N ∨ (N = 7 ∧ A = 2 ∧ w ≤ 36) := by
  have hi : Arith.numerator N - 6*(2*A*B+B^2+1+2*e-2*N+2) =
      (N-2*(A+1))^2 + 2*(A+1)^2 - 12 + 4*((A-1)*(N-3)-3*e) := by
    rw [← ht]
    unfold Arith.numerator
    ring
  by_cases h₂ : A = 2
  · subst A
    by_cases h₉ : 9 ≤ N
    · have : 9 ≤ (N-2*(2+1))^2 := by nlinarith
      omega
    · have : N = 6 ∨ N = 7 ∨ N = 8 := by omega
      have hb : B = N-2 := by omega
      rw [hb] at hw
      unfold Arith.numerator
      rcases this with rfl|rfl|rfl <;> norm_num at hw he' ⊢ <;> omega
  · have hg : 16 ≤ (A+1)^2 := by
      have : 3 ≤ A := by omega
      nlinarith
    have := sq_nonneg (N-2*(A+1))
    omega

theorem unit_exception (hw : Units h u) (ha : groupSize h u = 2) (hn : n = 7) :
    OneFour G := by
  obtain ⟨v,hv,hh⟩ := large_branch h (u := u) (by omega)
  have hu₀ : remain h u v = 0 := by
    have := group_split h hv
    have := remain_pos h u v
    omega
  have hv₀ : remain h v u = 0 := by
    have ht := hw v (mem_neighbors.mpr hv)
    rw [← hue_adj h hv, count, branch_pop h hv, pop_single h rfl] at ht
    unfold remain
    omega
  have hc := zero_covers h hv hu₀ hv₀
  have hd := cover_degree h hv hc
  have he := cover_degree h hv.symm hc.swap
  have := group_sum h hv
  exact ⟨v,u,hv.symm,hc.swap,by omega,by omega⟩

theorem sink (hn : 6 ≤ n) (hu : 2 ≤ groupSize h u) (hs : Small h u)
    (hc : ∀ v, G.Adj u v → 3*count h (!(hue h u)) u v ≤ 2*otherSize h u) :
    Sharp h := by
  have he := squares_bounds h hs
  have htgt := target_eq (n := n) (by omega)
  by_cases hw : Units h u
  · obtain ⟨σ,hσ⟩ := unit_score h hw
    rcases unit_gap (by omega) (sizes h u) hu he.1 he.2 hσ with hg|⟨hn',ha,hb⟩
    · exact strict_sharp h ⟨σ,by omega⟩
    · have h7 : n = 7 := by omega
      have ht : target n = 18 := by rw [h7]; decide
      exact ⟨σ,by omega,fun _ => Or.inr (Or.inr ⟨h7,unit_exception h hw ha h7⟩)⟩
  have hb : 0 ≤ otherSize h u := pop_nonneg h _ _
  have ht := other_sum h u
  have hgap : mass (neighbors G u) < otherSize h u := by
    rw [← ht]
    have hpos : ∀ v ∈ neighbors G u, 1 ≤ count h (!(hue h u)) u v :=
      fun v hv => pop_pos h (branch_tip h u v) (hue_adj h (mem_neighbors.mp hv))
    unfold Units at hw
    push Not at hw
    obtain ⟨v,hv,hne⟩ := hw
    have hl := sum_lt_sum hpos ⟨v,hv,lt_of_le_of_ne (hpos _ hv) (Ne.symm hne)⟩
    rw [sum_value (a := 1) (fun _ _ => rfl), mul_one] at hl
    exact hl
  obtain ⟨J,hJ,h₁,h₂⟩ := middle_third (I := neighbors G u) (count h (!(hue h u)) u)
    (by rw [ht]; omega) (fun v hv => hc _ (mem_neighbors.mp hv)) hb
  obtain ⟨σ,hsig⟩ := root_score h hJ
  let d := 2*(∑ v ∈ J, count h (!(hue h u)) u v) - otherSize h u
  have hd₁ : 0 ≤ otherSize h u - 3*d := by unfold d; omega
  have hd₂ : 0 ≤ otherSize h u + 3*d := by unfold d; omega
  have hd : 9*d^2 ≤ (otherSize h u)^2 := by linarith only [mul_nonneg hd₁ hd₂]
  have := Arith.sink_bound (sizes h u) hu he.1 he.2 hd hsig
  exact strict_sharp h ⟨σ,by omega⟩

end Spiro
