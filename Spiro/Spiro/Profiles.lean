module
public import Spiro.Glue

/-!
# A rooted signing certificate

A vertex's height is its signed sum from the root, shifted by the chosen
root height. The certificate records the positive count x, an ordered
odd-pair credit g and a uniform per-even-vertex mixed excess m.

The bounds are phrased directly in terms of actual path costs. In particular
the induction need not construct a separate LCA operation: between different
children the path goes through the hub, and inside a child its old signed
sums are unchanged. This is the two-case LCA argument in sum form.
-/

@[expose] public section
namespace Spiro
open SimpleGraph Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree)
  {u v i j : Fin n} {I J S T : Finset (Fin n)} {σ τ : Sym2 (Fin n) → Bool}
  {d e x y g l m q : ℤ} {b : Bool}

noncomputable def height (σ : Sym2 (Fin n) → Bool) (u : Fin n) (d : ℤ) (i : Fin n) : ℤ :=
  d + pathSum h σ u i

@[simp] theorem height_base (σ : Sym2 (Fin n) → Bool) (u : Fin n) (d : ℤ) :
    height h σ u d u = d := by simp [height]

@[simp] theorem height_flip (σ : Sym2 (Fin n) → Bool) (u : Fin n) (d : ℤ) (i : Fin n) :
    height h (flip σ) u (-d) i = -height h σ u d i := by simp [height, add_comm]

def Fits (b : Bool) (u : Fin n) (d : ℤ) : Prop :=
  (hue h u = b ∧ (d = 1 ∨ d = -1)) ∨ (hue h u = !b ∧ d = 0)

theorem fits_step (ha : G.Adj u v) (hu : Fits h b u d) (hv : Fits h b v e) :
    ∃ c, sign c = e - d := by
  have hc := hue_adj h ha
  rcases hu with ⟨hu,hd⟩|⟨hu,rfl⟩ <;> rcases hv with ⟨hv,he⟩|⟨hv,rfl⟩
  · rw [hu,hv] at hc; cases b <;> contradiction
  · rcases hd with rfl|rfl
    · exact ⟨false, by decide⟩
    · exact ⟨true, by decide⟩
  · rcases he with rfl|rfl
    · exact ⟨true, by decide⟩
    · exact ⟨false, by decide⟩
  · rw [hu,hv] at hc; cases b <;> contradiction

structure Report (b : Bool) (u : Fin n) (d : ℤ) (S : Finset (Fin n))
    (σ : Sym2 (Fin n) → Bool) (x g m : ℤ) : Prop where
  unit : ∀ i ∈ tint h b S, height h σ u d i = 1 ∨ height h σ u d i = -1
  zero : ∀ i ∈ tint h (!b) S, height h σ u d i = 0
  total : (∑ i ∈ tint h b S, height h σ u d i) = 2*x - pop h b S
  low : 0 ≤ x
  high : x ≤ pop h b S
  gain : block h σ (tint h b S) ≤ oddRef (pop h b S) x - 2*g
  even : ∀ i ∈ tint h (!b) S, ∀ j ∈ tint h (!b) S, fee h σ i j ≤ 2
  mix : ∀ i ∈ tint h (!b) S, (∑ j ∈ tint h b S, fee h σ i j) ≤ pop h b S + 2*m
  mpos : 0 ≤ m
  mx : m ≤ x
  my : m ≤ pop h b S - x

def Works (b : Bool) (u : Fin n) (d : ℤ) (S : Finset (Fin n)) (x g m : ℤ) : Prop :=
  ∃ σ, Report h b u d S σ x g m

namespace Report
variable {h : G.IsTree} (p : Report h b u d S σ x g m)

include p

theorem fits (hu : u ∈ S) : Fits h b u d := by
  by_cases hc : hue h u = b
  · left
    exact ⟨hc, by simpa using p.unit u ((mem_tint h).mpr ⟨hu,hc⟩)⟩
  · right
    have hb := Bool.eq_not_of_ne hc
    exact ⟨hb, by simpa using p.zero u ((mem_tint h).mpr ⟨hu,hb⟩)⟩

theorem values (hi : i ∈ S) :
    height h σ u d i = 0 ∨ height h σ u d i = 1 ∨ height h σ u d i = -1 := by
  by_cases hc : hue h i = b
  · exact Or.inr (p.unit i ((mem_tint h).mpr ⟨hi,hc⟩))
  · exact Or.inl (p.zero i ((mem_tint h).mpr ⟨hi, Bool.eq_not_of_ne hc⟩))

theorem sum_all : (∑ i ∈ S, height h σ u d i) = 2*x - pop h b S := by
  calc
    _ = ∑ i ∈ tint h b S ∪ tint h (!b) S, height h σ u d i := by rw [tint_partition]
    _ = _ := by rw [sum_union (tint_opposite h b S), p.total, sum_eq_zero p.zero, add_zero]

theorem minus_sum : (∑ i ∈ S, negBit (height h σ u d i)) = pop h b S - x := by
  have hh := sum_signs p.unit
  rw [p.total] at hh
  change 2*x - pop h b S = pop h b S - 2 * _ at hh
  calc
    _ = ∑ i ∈ tint h b S ∪ tint h (!b) S, negBit (height h σ u d i) :=
      by rw [tint_partition]
    _ = _ := by
      rw [sum_union (tint_opposite h b S), sum_eq_zero (s := tint h (!b) S) (by
        intro i hi; rw [p.zero i hi]; decide)]
      omega

theorem minus (hx : x = 0) (hi : i ∈ tint h b S) : height h σ u d i = -1 := by
  by_contra hn
  have hlt : (∑ _ ∈ tint h b S, (-1:ℤ)) < ∑ j ∈ tint h b S, height h σ u d j := by
    apply sum_lt_sum
    · intro j hj
      rcases p.unit j hj with hh|hh <;> omega
    · exact ⟨i,hi,by rw [(p.unit i hi).resolve_right hn]; decide⟩
  rw [sum_value (fun _ _ => rfl), p.total] at hlt
  unfold pop at hlt
  omega

theorem transport (ha : Same h τ σ S)
    (hz : ∀ i ∈ S, height h τ v e i = height h σ u d i) : Report h b v e S τ x g m := by
  have ho := tint_sub h b S
  have he := tint_sub h (!b) S
  refine ⟨?_, ?_, ?_, p.low, p.high, ?_, ?_, ?_, p.mpos, p.mx, p.my⟩
  · intro i hi; rw [hz _ (ho hi)]; exact p.unit _ hi
  · intro i hi; rw [hz _ (he hi)]; exact p.zero _ hi
  · exact (sum_congr rfl (fun i hi => hz i (ho hi))).trans p.total
  · rw [(ha.sub ho).blocks]; exact p.gain
  · intro i hi j hj
    rw [ha.fees (he hi) (he hj)]
    exact p.even _ hi _ hj
  · intro i hi
    exact (sum_congr rfl (fun _ hj => ha.fees (he hi) (ho hj))).trans_le (p.mix _ hi)

theorem paste (ha : Same h τ σ ({u} ∪ S)) : Report h b u d S τ x g m := by
  apply p.transport (ha.sub (subset_union_right))
  intro i hi
  rw [height, height, ha u (by simp) i (mem_union_right _ hi)]

theorem reverse : Report h b u (-d) S (flip σ) (pop h b S - x) g m := by
  have hl := p.low
  have hh := p.high
  refine ⟨?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, p.mpos, p.my, by have := p.mx; omega⟩
  · intro i hi
    rw [height_flip]
    rcases p.unit i hi with hi|hi <;> omega
  · intro i hi; rw [height_flip, p.zero i hi, neg_zero]
  · simp only [height_flip, sum_neg_distrib, p.total]
    ring
  · have he : oddRef (pop h b S) (pop h b S - x) = oddRef (pop h b S) x := by
      unfold oddRef; ring
    rw [he]
    simpa only [block, rect, fee, pathSum_flip, abs_neg] using p.gain
  · intro i hi j hj
    simpa only [fee, pathSum_flip, abs_neg] using p.even _ hi _ hj
  · intro i hi
    simpa only [fee, pathSum_flip, abs_neg] using p.mix _ hi

end Report

namespace Works
variable {h : G.IsTree} (p : Works h b u d S x g m)

include p

theorem fits (hu : u ∈ S) : Fits h b u d := by
  obtain ⟨_,hp⟩ := p
  exact hp.fits hu

theorem low : 0 ≤ x := by obtain ⟨_,hp⟩ := p; exact hp.low
theorem high : x ≤ pop h b S := by obtain ⟨_,hp⟩ := p; exact hp.high

theorem reverse : Works h b u (-d) S (pop h b S - x) g m := by
  obtain ⟨σ,hp⟩ := p
  exact ⟨flip σ, hp.reverse⟩

end Works

theorem attach (ha : G.Adj u v) (hu : Fits h b u d)
    (p : Works h b v e (branch h u v) x g m) : Works h b u d (branch h u v) x g m := by
  obtain ⟨c, hc⟩ := fits_step h ha hu (p.fits (branch_tip h _ _))
  obtain ⟨σ,hp⟩ := p
  obtain ⟨τ, he, _, ht⟩ := patch_branch h ha σ σ c
  refine ⟨τ, hp.transport he ?_⟩
  intro i hi
  rw [height, height, sum_rooted h τ ha hi, ht, hc, he v (branch_tip _ _ _) i hi]
  omega

end Spiro
