module
public import Spiro.Targeting

/-!
# The cost of one side

Pairs of even vertices in different branches cost zero. The ordered saving
`spread` is C² minus the sum of squared branch populations. Counting mixed
pairs one row at a time prevents charging the center for an excess.
-/
@[expose] public section
namespace Spiro
open SimpleGraph Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree)
  {u v : Fin n} {I : Finset (Fin n)} {b : Bool}
  {σ : Sym2 (Fin n) → Bool} {x g m : ℤ}

noncomputable def spread (c : Bool) (u : Fin n) (I : Finset (Fin n)) : ℤ :=
  (pop h c (forest h u I))^2 - squares h c u I

theorem mass_insert (c : Bool) (ha : G.Adj u v) (hf : Fan G u I) (hv : v ∉ I) :
    pop h c (forest h u (insert v I)) = count h c u v + pop h c (forest h u I) := by
  rw [forest_insert, pop_join h c (forest_separate h ha hf hv)]
  rfl

theorem spread_insert (c : Bool) (ha : G.Adj u v) (hf : Fan G u I) (hv : v ∉ I) :
    spread h c u (insert v I) =
      spread h c u I + 2*count h c u v*pop h c (forest h u I) := by
  unfold spread squares
  rw [mass_insert h c ha hf hv, sum_insert hv]
  ring

@[simp] theorem spread_empty (c : Bool) (u : Fin n) : spread h c u ∅ = 0 := by
  simp [spread,squares]

theorem spread_pos (hf : Fan G u I) (c : Bool) : 0 ≤ spread h c u I := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert v I hv ih =>
    have hg := hf.sub (subset_insert v I)
    rw [spread_insert h c (hf v (mem_insert_self _ _)) hg hv]
    exact add_nonneg (ih hg) (mul_nonneg (mul_nonneg (by decide) (count_nonneg h c u v))
      (pop_nonneg h _ _))

theorem spread_floor (hf : Fan G u I) (_hm : 0 ≤ m)
    (hc : ∀ v ∈ I, count h b u v ≤ m) :
    2*m*(pop h b (forest h u I) - m) ≤ spread h b u I := by
  induction I using Finset.induction_on with
  | empty =>
    rw [forest_empty, pop_empty, spread_empty]
    nlinarith [sq_nonneg m]
  | @insert v I hv ih =>
    have hg := hf.sub (subset_insert v I)
    have ha := hf v (mem_insert_self _ _)
    rw [spread_insert h b ha hg hv, mass_insert h b ha hg hv]
    exact (Arith.append_part (pop_nonneg h _ _) (count_nonneg h _ _ _)
      (hc v (mem_insert_self _ _)) (spread_pos h hg b)
      (ih hg (fun w hw => hc w (mem_insert_of_mem hw)))).2

theorem even_block (hf : Fan G u I) (c : Bool)
    (hz : ∀ i ∈ tint h c (crown h u I), pathSum h σ u i = 0)
    (hm : ∀ i ∈ tint h c (crown h u I), ∀ j ∈ tint h c (crown h u I), fee h σ i j ≤ 2) :
    block h σ (tint h c (crown h u I)) ≤
      2 * (squares h c u I - pop h c (forest h u I)) := by
  induction I using Finset.induction_on with
  | empty =>
    by_cases hc : hue h u = c
    · simp [tint_single h hc,squares]
    · simp [tint_exclude h (Bool.eq_not_of_ne hc),squares,block,rect]
  | @insert v I hv ih =>
    have hg := hf.sub (subset_insert v I)
    have ha := hf v (mem_insert_self _ _)
    have hd := tint_disj h c (crown_disj h ha hg hv)
    rw [crown_insert, tint_join] at hz hm ⊢
    have hself : block h σ (tint h c (branch h u v)) ≤
        ((count h c u v)^2 - count h c u v)*2 := by
      apply rect_offdiag (fun _ _ => fee_self h σ _)
      intro i hi j hj _
      exact hm i (mem_union_left _ hi) j (mem_union_left _ hj)
    have he := ih hg (fun i hi => hz i (mem_union_right _ hi))
      (fun i hi j hj => hm i (mem_union_right _ hi) j (mem_union_right _ hj))
    have hcross : rect (fee h σ) (tint h c (branch h u v)) (tint h c (crown h u I)) = 0 := by
      have ht : ∀ i ∈ tint h c (branch h u v), ∀ j ∈ tint h c (crown h u I), fee h σ i j = 0 := by
        intro i hi j hj
        have hi' : i ∈ forest h u {v} := by rw [forest_one]; exact tint_sub h _ _ hi
        have hh := sum_trees h σ (one_fan ha) hg (disjoint_singleton_left.mpr hv)
          hi' (tint_sub h _ _ hj)
        rw [fee, hh, hz i (mem_union_left _ hi), hz j (mem_union_right _ hj)]
        decide
      rw [rect_value ht, mul_zero]
    rw [block_join h σ hd, hcross, mass_insert h c ha hg hv]
    unfold squares at *
    rw [sum_insert hv]
    omega

theorem mix_block (hu : hue h u = !b) (hf : Fan G u I)
    (p : Report h b u 0 (crown h u I) σ x g m) :
    rect (fee h σ) (tint h (!b) (crown h u I)) (tint h b (crown h u I)) ≤
      (pop h (!b) (forest h u I)+1)*pop h b (crown h u I) +
        2*pop h (!b) (forest h u I)*m := by
  have hr : rect (fee h σ) {u} (tint h b (crown h u I)) = pop h b (crown h u I) := by
    rw [rect_singleton_left]
    have hh : ∀ i ∈ tint h b (crown h u I), fee h σ u i = 1 := by
      intro i hi
      have hx := p.unit i hi
      simp only [height,zero_add] at hx
      rcases hx with hi|hi <;> rw [fee,hi] <;> decide
    rw [sum_value hh, mul_one]
    rfl
  have ht : rect (fee h σ) (tint h (!b) (forest h u I)) (tint h b (crown h u I)) ≤
      pop h (!b) (forest h u I)*(pop h b (crown h u I)+2*m) := by
    apply sum_cap
    intro i hi
    apply p.mix i
    rw [crown,tint_join]
    exact mem_union_right _ hi
  have hg : tint h (!b) (crown h u I) = {u} ∪ tint h (!b) (forest h u I) := by
    rw [crown,tint_join,tint_single h hu]
  have hd : Disjoint {u} (tint h (!b) (forest h u I)) :=
    (forest_split h hf).mono_right (tint_sub h _ _)
  rw [hg, rect_left hd, hr]
  linarith only [ht]

theorem side_estimate (hu : hue h u = !b) (hf : Fan G u I)
    (p : Report h b u 0 (crown h u I) σ x g m) :
    block h σ (crown h u I) ≤
      oddRef (pop h b (crown h u I)) x - 2*g +
        2*(squares h (!b) u I - pop h (!b) (forest h u I)) +
        2*((pop h (!b) (forest h u I)+1)*pop h b (crown h u I)+
          2*pop h (!b) (forest h u I)*m) := by
  have hz := p.zero
  simp only [height, zero_add] at hz
  have he := even_block h hf (!b) hz p.even
  have hm := mix_block h hu hf p
  have ht := block_join h σ (tint_opposite h b (crown h u I))
  rw [tint_partition, rect_sym (fee_sym h σ)] at ht
  rw [ht]
  exact add_le_add (add_le_add p.gain he) (by omega)

theorem side_upper (hu : hue h u = !b) (hf : Fan G u I)
    (p : Report h b u 0 (crown h u I) σ x g m) :
    block h σ (crown h u I) ≤ sideBound (pop h b (crown h u I)) x
      (pop h (!b) (forest h u I)) g (spread h (!b) u I) := by
  have hh := side_estimate h hu hf p
  have hm := mul_le_mul_of_nonneg_left p.mx (pop_nonneg h (!b) (forest h u I))
  unfold sideBound spread
  linarith only [hm, hh]

theorem crown_mass (hu : hue h u = !b) (hf : Fan G u I) :
    mass (crown h u I) = pop h b (crown h u I) + pop h (!b) (forest h u I) + 1 := by
  rw [← pop_total h b, pop_join h (!b) (forest_split h hf), pop_single h hu]; ring

end Spiro
