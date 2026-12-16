module
public import Spiro.Profiles

/-!
# Local composition of certificates

At an even hub the ordered gains add. At a negative odd hub, attaching
a uniformly negative part of mass a' to a part with a odds and x plus
heights adds exactly 2a'(a − 2x) to the guaranteed ordered gain.
-/
@[expose] public section
namespace Spiro
open SimpleGraph Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree)
  {u v i j : Fin n} {I J S T : Finset (Fin n)} {σ τ : Sym2 (Fin n) → Bool}
  {d e x y g l m q k r : ℤ} {b : Bool}

noncomputable def base (b : Bool) (u : Fin n) : ℤ := if hue h u = b then -1 else 0

theorem base_fits (b : Bool) (u : Fin n) : Fits h b u (base h b u) := by
  by_cases hc : hue h u = b
  · exact Or.inl ⟨hc, Or.inr (ite_eq_left hc)⟩
  · exact Or.inr ⟨Bool.eq_not_of_ne hc, ite_eq_right hc⟩

theorem base_odd (hc : hue h u = b) : base h b u = -1 := ite_eq_left hc

theorem base_even (hc : hue h u = !b) : base h b u = 0 := by simp [base, hc]

theorem root_work (b : Bool) (u : Fin n) : Works h b u (base h b u) {u} 0 0 0 := by
  refine ⟨fun _ => false, ?_⟩
  by_cases hc : hue h u = b
  · have hm : hue h u = !(!b) := by simp [hc]
    constructor <;> simp [base_odd h hc, tint_single h hc, tint_exclude h hm,
      pop, oddRef, block, rect]
  · have he := Bool.eq_not_of_ne hc
    constructor <;> simp [base_even h he, tint_exclude h he, tint_single h he,
      pop, oddRef, block, rect]

def Cross (σ : Sym2 (Fin n) → Bool) (u : Fin n) (d : ℤ) (S T : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ T,
    pathSum h σ i j = height h σ u d i + height h σ u d j - 2*d

theorem common_signing (hf : Fan G u I) (hg : Fan G u J) (hd : Disjoint I J)
    (p : Works h b u d (forest h u I) x g m)
    (w : Works h b u d ({u} ∪ forest h u J) y l q) :
    Disjoint (forest h u I) ({u} ∪ forest h u J) ∧
    ∃ σ, Report h b u d (forest h u I) σ x g m ∧
      Report h b u d ({u} ∪ forest h u J) σ y l q ∧
      Cross h σ u d (forest h u I) ({u} ∪ forest h u J) := by
  obtain ⟨τ,hp⟩ := p
  obtain ⟨ρ,hw⟩ := w
  obtain ⟨σ,ha,hb⟩ := patch_fans h hf hg hd τ ρ
  refine ⟨disjoint_union_right.mpr ⟨(forest_split h hf).symm, forest_disj h hf hg hd⟩, σ,
    hp.paste ha, hw.transport hb ?_, ?_⟩
  · intro i hi
    rw [height, height, hb u (by simp) i hi]
  · intro i hi j hj
    rw [sum_trees h σ hf hg hd hi hj, height, height]; ring

namespace Report
variable {h : G.IsTree} (p : Report h b u d S σ x g m)
    (w : Report h b u d T σ y l q)

include p w

theorem combine (hd : Disjoint S T)
    (hgain : rect (fee h σ) (tint h b S) (tint h b T) ≤
        pop h b S * pop h b T + (2*x-pop h b S)*(2*y-pop h b T) - k)
    (he : ∀ i ∈ tint h (!b) S, ∀ j ∈ tint h (!b) T, fee h σ i j ≤ 2)
    (hm₁ : ∀ i ∈ tint h (!b) S, (∑ j ∈ tint h b T, fee h σ i j) ≤ pop h b T + 2*(r-m))
    (hm₂ : ∀ i ∈ tint h (!b) T, (∑ j ∈ tint h b S, fee h σ i j) ≤ pop h b S + 2*(r-q))
    (hr : 0 ≤ r) (hx : r ≤ x+y) (hy : r ≤ pop h b S + pop h b T - (x+y)) :
    Report h b u d (S ∪ T) σ (x+y) (g+l+k) r := by
  have ho := tint_disj h b hd
  refine ⟨?_, ?_, ?_, add_nonneg p.low w.low, ?_, ?_, ?_, ?_, hr, hx, by rw [pop_join h b hd]; exact hy⟩
  · rw [tint_join]
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact p.unit _ hi
    · exact w.unit _ hi
  · rw [tint_join]
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact p.zero _ hi
    · exact w.zero _ hi
  · rw [tint_join, sum_union ho, p.total, w.total, pop_join h b hd]; ring
  · rw [pop_join h b hd]; exact add_le_add p.high w.high
  · rw [tint_join, block_join h σ ho, pop_join h b hd]
    have hp := p.gain
    have hw := w.gain
    unfold oddRef at *
    linarith only [hp,hw,hgain]
  · rw [tint_join]
    intro i hi j hj
    rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
    · exact p.even _ hi _ hj
    · exact he _ hi _ hj
    · rw [fee_sym]; exact he _ hj _ hi
    · exact w.even _ hi _ hj
  · rw [tint_join, tint_join, pop_join h b hd]
    intro i hi
    rw [sum_union ho]
    rcases mem_union.mp hi with hi | hi
    · have := p.mix i hi
      have := hm₁ i hi
      omega
    · have := w.mix i hi
      have := hm₂ i hi
      omega

end Report

namespace Report
variable {h : G.IsTree}
theorem even_join (p : Report h b u 0 S σ x g m) (w : Report h b u 0 T σ y l q)
    (hd : Disjoint S T) (hc : Cross h σ u 0 S T) :
    Report h b u 0 (S ∪ T) σ (x+y) (g+l) (m+q) := by
  have hx := p.mx
  have hy := p.my
  have hx' := w.mx
  have hy' := w.my
  have hp := p.mpos
  have hq := w.mpos
  rw [← add_zero (g+l)]
  apply p.combine w hd _ _ _ _ (by omega) (by omega) (by omega)
  · have he : rect (fee h σ) (tint h b S) (tint h b T) =
        rect (fun i j => 1 + height h σ u 0 i * height h σ u 0 j) (tint h b S) (tint h b T) := by
      apply rect_congr
      intro i hi j hj
      rw [fee, hc i (tint_sub h _ _ hi) j (tint_sub h _ _ hj), mul_zero, sub_zero]
      exact unit_cross (p.unit i hi) (w.unit j hj)
    rw [he, rect_product, p.total, w.total, sub_zero]
    exact le_rfl
  · intro i hi j hj
    rw [fee, hc i (tint_sub h _ _ hi) j (tint_sub h _ _ hj), p.zero _ hi, w.zero _ hj]
    decide
  · intro i hi
    have he : (∑ j ∈ tint h b T, fee h σ i j) = pop h b T * 1 := by
      apply sum_value
      intro j hj
      rw [fee, hc i (tint_sub h _ _ hi) j (tint_sub h _ _ hj), p.zero _ hi]
      rcases w.unit j hj with h | h <;> rw [h] <;> decide
    omega
  · intro j hj
    have he : (∑ i ∈ tint h b S, fee h σ j i) = pop h b S * 1 := by
      apply sum_value
      intro i hi
      rw [fee_sym, fee, hc i (tint_sub h _ _ hi) j (tint_sub h _ _ hj), w.zero _ hj]
      rcases p.unit i hi with h | h <;> rw [h] <;> decide
    omega

theorem negative_join (p : Report h b u (-1) S σ x g m) (w : Report h b u (-1) T σ 0 l 0)
    (hd : Disjoint S T) (hc : Cross h σ u (-1) S T) (hx : 2*x ≤ pop h b S) :
    Report h b u (-1) (S ∪ T) σ x (g+l+2*pop h b T*(pop h b S-2*x)) x := by
  have hm := p.mx
  have hl := p.low
  have hb := pop_nonneg h b T
  have hi := p.combine (k := 2*pop h b T*(pop h b S-2*x)) (r := x) w hd
  rw [add_zero] at hi
  apply hi _ _ _ _ hl (by omega) (by omega)
  · have he : rect (fee h σ) (tint h b S) (tint h b T) =
        rect (fun i _ => 1 + height h σ u (-1) i) (tint h b S) (tint h b T) := by
      apply rect_congr
      intro i hi j hj
      rw [fee, hc i (tint_sub h _ _ hi) j (tint_sub h _ _ hj), w.minus rfl hj]
      rcases p.unit i hi with hp | hp <;> rw [hp] <;> decide
    rw [he]
    unfold rect
    simp only [sum_const, Int.nsmul_eq_mul, ← mul_sum, sum_add_distrib, p.total]
    unfold pop mass
    exact le_of_eq (by ring)
  · intro i hi j hj
    rw [fee, hc i (tint_sub h _ _ hi) j (tint_sub h _ _ hj), p.zero _ hi, w.zero _ hj]
    decide
  · intro i hi
    have he : (∑ j ∈ tint h b T, fee h σ i j) = pop h b T * 1 := by
      apply sum_value
      intro j hj
      rw [fee, hc i (tint_sub h _ _ hi) j (tint_sub h _ _ hj), p.zero _ hi, w.minus rfl hj]
      decide
    omega
  · intro j hj
    have he : (∑ i ∈ tint h b S, fee h σ j i) =
        ∑ i ∈ tint h b S, (2 + height h σ u (-1) i) := by
      apply sum_congr rfl
      intro i hi
      rw [fee_sym, fee, hc i (tint_sub h _ _ hi) j (tint_sub h _ _ hj), w.zero _ hj]
      rcases p.unit i hi with hp | hp <;> rw [hp] <;> decide
    rw [he, sum_add_distrib, p.total, sum_const, Int.nsmul_eq_mul]
    unfold pop mass
    omega

end Report


/-- A fan with its hub retained. -/
noncomputable abbrev crown (u : Fin n) (I : Finset (Fin n)) := {u} ∪ forest h u I

theorem crown_insert (u v : Fin n) (I : Finset (Fin n)) :
    crown h u (insert v I) = branch h u v ∪ crown h u I := by
  unfold crown
  rw [forest_insert]
  exact union_left_comm _ _ _

@[simp] theorem crown_empty (u : Fin n) : crown h u ∅ = {u} := by simp [crown]

theorem crown_disj (ha : G.Adj u v) (hf : Fan G u I) (hv : v ∉ I) :
    Disjoint (branch h u v) (crown h u I) :=
  disjoint_union_right.mpr ⟨disjoint_singleton_right.mpr (branch_base h ha),
    forest_separate h ha hf hv⟩

theorem crown_pop (b : Bool) (ha : G.Adj u v) (hf : Fan G u I) (hv : v ∉ I) :
    pop h b (crown h u (insert v I)) = count h b u v + pop h b (crown h u I) := by
  rw [crown_insert, pop_join h b (crown_disj h ha hf hv)]
  rfl

theorem crown_smaller (hf : Fan G u I) (hv : v ∈ I) :
    (crown h v ((neighbors G v).erase u)).card < (crown h u I).card := by
  have ht := branch_smaller h hf hv
  rw [branch_decomp h (hf _ hv)] at ht
  exact ht

theorem glue_one (ha : G.Adj u v) (hf : Fan G u I) (hv : v ∉ I)
    (p : Works h b u d (branch h u v) x g m) (w : Works h b u d (crown h u I) y l q) :
    ∃ σ, Report h b u d (branch h u v) σ x g m ∧ Report h b u d (crown h u I) σ y l q ∧
      Cross h σ u d (branch h u v) (crown h u I) := by
  have hp : Works h b u d (forest h u {v}) x g m := by rw [forest_one]; exact p
  have hh := (common_signing h (one_fan ha) hf (disjoint_singleton_left.mpr hv) hp w).2
  rw [forest_one] at hh
  exact hh

theorem join_even (ha : G.Adj u v) (hf : Fan G u I) (hv : v ∉ I)
    (p : Works h b u 0 (branch h u v) x g m) (w : Works h b u 0 (crown h u I) y l q) :
    Works h b u 0 (crown h u (insert v I)) (x+y) (g+l) (m+q) := by
  obtain ⟨σ, hp, hw, hc⟩ := glue_one h ha hf hv p w
  rw [crown_insert]
  exact ⟨σ, hp.even_join hw (crown_disj h ha hf hv) hc⟩

theorem join_negative (ha : G.Adj u v) (hf : Fan G u I) (hv : v ∉ I)
    (p : Works h b u (-1) (branch h u v) x g m) (w : Works h b u (-1) (crown h u I) 0 l 0)
    (hx : 2*x ≤ count h b u v) :
    Works h b u (-1) (crown h u (insert v I)) x
      (g+l+2*pop h b (crown h u I)*(count h b u v-2*x)) x := by
  obtain ⟨σ, hp, hw, hc⟩ := glue_one h ha hf hv p w
  rw [crown_insert]
  exact ⟨σ, hp.negative_join hw (crown_disj h ha hf hv) hc hx⟩

end Spiro
