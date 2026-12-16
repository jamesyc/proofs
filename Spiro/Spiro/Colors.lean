module
public import Spiro.Regions

/-!
# The bipartition and its branch populations

The color `b` in a local argument is always the *global* color chosen
to mean odd. It is not reset to match a new root during descent.
-/

@[expose] public section
namespace Spiro
open SimpleGraph Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree)
  {u v w i : Fin n} {I J S T : Finset (Fin n)} {b : Bool}

noncomputable def hue (u : Fin n) : Bool := decide (h.coloringTwo u = 0)

theorem hue_adj (ha : G.Adj u v) : hue h v = !(hue h u) := by
  have he := h.coloringTwo.valid ha
  unfold hue
  by_cases hu : h.coloringTwo u = 0
  · have hv : h.coloringTwo v ≠ 0 := fun hv => he (hu.trans hv.symm)
    simp [hu,hv]
  · have hv : h.coloringTwo v = 0 := by omega
    simp [hu,hv]

noncomputable def tint (b : Bool) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter fun i => hue h i = b

noncomputable def pop (b : Bool) (S : Finset (Fin n)) : ℤ := mass (tint h b S)

@[simp] theorem mem_tint : i ∈ tint h b S ↔ i ∈ S ∧ hue h i = b := mem_filter

theorem tint_sub (b : Bool) (S : Finset (Fin n)) : tint h b S ⊆ S :=
  filter_subset _ _

theorem tint_disj (b : Bool) (hd : Disjoint S T) : Disjoint (tint h b S) (tint h b T) :=
  hd.mono (tint_sub h b S) (tint_sub h b T)

theorem tint_partition (b : Bool) (S : Finset (Fin n)) :
    tint h b S ∪ tint h (!b) S = S := by
  ext x
  simp only [mem_union, mem_tint]
  cases b <;> cases hue h x <;> simp

theorem tint_opposite (b : Bool) (S : Finset (Fin n)) :
    Disjoint (tint h b S) (tint h (!b) S) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have hi := (mem_tint h).mp hi
  have hj := (mem_tint h).mp hj
  cases b <;> simp_all

theorem tint_join (b : Bool) (S T : Finset (Fin n)) :
    tint h b (S ∪ T) = tint h b S ∪ tint h b T := filter_union _ S T

@[simp] theorem tint_empty (b : Bool) : tint h b ∅ = ∅ := filter_empty _

theorem tint_single (hb : hue h u = b) : tint h b {u} = {u} := by simp [tint, hb]

theorem tint_exclude (hb : hue h u = !b) : tint h b {u} = ∅ := by simp [tint,hb]

theorem pop_total (b : Bool) (S : Finset (Fin n)) :
    pop h b S + pop h (!b) S = mass S := by
  unfold pop
  rw [← mass_join (tint_opposite h b S), tint_partition]

theorem pop_full (b : Bool) : pop h b univ + pop h (!b) univ = n := by
  rw [pop_total, mass_univ]

theorem pop_nonneg (b : Bool) (S : Finset (Fin n)) : 0 ≤ pop h b S := mass_nonneg _

theorem pop_mono (b : Bool) (hs : S ⊆ T) : pop h b S ≤ pop h b T :=
  mass_mono (filter_subset_filter _ hs)

theorem pop_join (b : Bool) (hd : Disjoint S T) :
    pop h b (S ∪ T) = pop h b S + pop h b T := by
  unfold pop
  rw [tint_join, mass_join (tint_disj h b hd)]

@[simp] theorem pop_empty (b : Bool) : pop h b ∅ = 0 := by simp [pop]

theorem pop_single (hb : hue h u = b) : pop h b {u} = 1 := by
  rw [pop, tint_single h hb, mass_one]

theorem pop_exclude (hb : hue h u = !b) : pop h b {u} = 0 := by
  rw [pop, tint_exclude h hb, mass_empty]

theorem pop_pos (hi : i ∈ S) (hb : hue h i = b) : 1 ≤ pop h b S := by
  rw [← pop_single h hb]
  exact pop_mono h b (singleton_subset_iff.mpr hi)

theorem pop_zero (hz : pop h b S = 0) : tint h b S = ∅ := mass_eq_zero.mp hz

theorem forest_split (hf : Fan G u I) : Disjoint {u} (forest h u I) :=
  disjoint_singleton_left.mpr (forest_base h hf)

theorem branch_pop (ha : G.Adj u v) (b : Bool) :
    pop h b (branch h u v) = pop h b {v} + pop h b (forest h v ((neighbors G v).erase u)) := by
  rw [branch_decomp h ha, pop_join h b (forest_split h (below_fan v u))]

theorem pop_sides (ha : G.Adj u v) (b : Bool) :
    pop h b (branch h u v) + pop h b (branch h v u) = pop h b univ := by
  rw [← pop_join h b (branch_disj h ha), branch_cover h ha]

noncomputable def count (b : Bool) (u v : Fin n) : ℤ := pop h b (branch h u v)

theorem forest_pop (hf : Fan G u I) (b : Bool) :
    pop h b (forest h u I) = ∑ v ∈ I, count h b u v := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert v I hv ih =>
    have ha := hf v (mem_insert_self _ _)
    have hg := hf.sub (subset_insert v I)
    rw [forest_insert, pop_join h b (forest_separate h ha hg hv), ih hg, sum_insert hv]
    rfl

theorem all_pop (u : Fin n) (b : Bool) :
    pop h b univ = pop h b {u} + ∑ v ∈ neighbors G u, count h b u v := by
  rw [← forest_pop h (all_fan u) b, ← pop_join h b (forest_split h (all_fan u)), forest_all]

theorem count_nonneg (b : Bool) (u v : Fin n) : 0 ≤ count h b u v := pop_nonneg h _ _

theorem count_total (ha : G.Adj u v) (b : Bool) :
    count h b u v + count h b v u = pop h b univ := pop_sides h ha b

end Spiro
