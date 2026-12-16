module
public import Spiro.Join

/-!
# Uniform signings and spread at an odd root

A whole part can be filled with either sign. When all heights are negative,
an odd hub also earns twice the cross-part pair count; the singleton hub is
included as its own part.
-/
@[expose] public section
namespace Spiro
open SimpleGraph Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree)
  {u v i j : Fin n} {I J S T : Finset (Fin n)} {σ τ : Sym2 (Fin n) → Bool}
  {d e x y g l m q k r : ℤ} {b : Bool}

theorem Works.weaken {h : G.IsTree} (p : Works h b u d S x g m) (hh : l ≤ g) :
    Works h b u d S x l m := by
  obtain ⟨σ,hp⟩ := p
  exact ⟨σ, { hp with gain := by have := hp.gain; omega }⟩

theorem uniform_of_children (hf : Fan G u I)
    (hh : ∀ v ∈ I, Works h b u (base h b u) (branch h u v) 0 0 0) :
    Works h b u (base h b u) (crown h u I) 0 0 0 := by
  induction I using Finset.induction_on with
  | empty => rw [crown_empty]; exact root_work h _ _
  | @insert v I hv ih =>
    have ha := hf v (mem_insert_self v I)
    have hg := hf.sub (subset_insert v I)
    have p := hh v (mem_insert_self v I)
    have w := ih hg (fun i hi => hh i (mem_insert_of_mem hi))
    by_cases hu : hue h u = b
    · rw [base_odd h hu] at p w ⊢
      have ht := count_nonneg h b u v
      apply (join_negative h ha hg hv p w (by omega)).weaken
      have hp := pop_nonneg h b (crown h u I)
      exact add_nonneg (by decide) (mul_nonneg (by omega) (by omega))
    · rw [base_even h (Bool.eq_not_of_ne hu)] at p w ⊢
      simpa only [add_zero] using join_even h ha hg hv p w

theorem uniform_minus (b : Bool) (u : Fin n) (I : Finset (Fin n)) (hf : Fan G u I) :
    Works h b u (base h b u) (crown h u I) 0 0 0 := by
  apply uniform_of_children h hf
  intro v hv
  have ha := hf v hv
  have ht := uniform_minus b v ((neighbors G v).erase u) (below_fan v u)
  change Works h b v (base h b v) ({v} ∪ forest h v ((neighbors G v).erase u)) 0 0 0 at ht
  rw [← branch_decomp h ha] at ht
  exact attach h ha (base_fits h b u) ht
termination_by (crown h u I).card
decreasing_by exact crown_smaller h hf hv

theorem uniform_branch (b : Bool) (ha : G.Adj u v) :
    Works h b u (base h b u) (branch h u v) 0 0 0 := by
  apply attach h ha (base_fits h b u) (e := base h b v)
  rw [branch_decomp h ha]
  exact uniform_minus h b _ _ (below_fan v u)

theorem uniform_even (hu : hue h u = !b) (hf : Fan G u I) :
    Works h b u 0 (crown h u I) 0 0 0 := by
  have hp := uniform_minus h b u I hf
  rw [base_even h hu] at hp
  exact hp

theorem uniform_odd (hu : hue h u = b) (hf : Fan G u I) :
    Works h b u (-1) (crown h u I) 0 0 0 := by
  have hp := uniform_minus h b u I hf
  rw [base_odd h hu] at hp
  exact hp

theorem mono_branch (hu : hue h u = !b) (ha : G.Adj u v) :
    Works h b u 0 (branch h u v) 0 0 0 ∧
    Works h b u 0 (branch h u v) (count h b u v) 0 0 := by
  have hp := uniform_branch h b ha
  rw [base_even h hu] at hp
  exact ⟨hp, by simpa only [neg_zero, sub_zero, count] using hp.reverse⟩

noncomputable def squares (b : Bool) (u : Fin n) (I : Finset (Fin n)) : ℤ :=
  ∑ v ∈ I, (count h b u v)^2

theorem odd_spread (hu : hue h u = b) (hf : Fan G u I) :
    Works h b u (-1) (crown h u I) 0
      ((pop h b (crown h u I))^2 - 1 - squares h b u I) 0 := by
  induction I using Finset.induction_on with
  | empty =>
    have hp := root_work h b u
    rw [base_odd h hu] at hp
    rw [crown_empty, pop_single h hu]
    simpa [squares] using hp
  | @insert v I hv ih =>
    have ha := hf v (mem_insert_self v I)
    have hg := hf.sub (subset_insert v I)
    have p := uniform_branch h b ha
    rw [base_odd h hu] at p
    have ht := count_nonneg h b u v
    have hw := join_negative h ha hg hv p (ih hg) (by omega)
    rw [crown_pop h b ha hg hv]
    unfold squares at *
    rw [sum_insert hv]
    convert hw using 1
    ring

theorem crown_count (hf : Fan G u I) (b : Bool) :
    pop h b (crown h u I) = pop h b {u} + ∑ v ∈ I, count h b u v := by
  unfold crown
  rw [pop_join h b (forest_split h hf), forest_pop h hf]

theorem spread_bound (hu : hue h u = b) (hf : Fan G u I)
    (h₀ : 2 ≤ 2*pop h b (crown h u I)-r)
    (hs : ∀ v ∈ I, 2*count h b u v ≤ 2*pop h b (crown h u I)-r) :
    pop h b (crown h u I)*r ≤ 2*((pop h b (crown h u I))^2 - 1 - squares h b u I) := by
  let a := pop h b (crown h u I)
  have hh : 2*squares h b u I ≤ (2*a-r) * (∑ v ∈ I, count h b u v) := by
    unfold squares
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro v hv
    have ht := mul_le_mul_of_nonneg_right (hs v hv) (count_nonneg h b u v)
    change 2*_ ≤ (2*pop h b (crown h u I)-r)*_
    linarith only [ht]
  have hi : pop h b (crown h u I) = 1 + ∑ v ∈ I, count h b u v := by
    rw [crown_count h hf, pop_single h hu]
  rw [show (∑ v ∈ I, count h b u v) = a-1 by unfold a; omega] at hh
  unfold a at hh
  linarith only [h₀,hh]

end Spiro
