module
public import Spiro.Shapes

/-!
# Equality in the edge bound

Carry the equality condition along with the signing. A gap of 12 in the
scaled estimate excludes a tie even after taking the floor.
-/
@[expose] public section
namespace Spiro
open SimpleGraph Finset

variable {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree) {u v : Fin n}

def Listed (G : SimpleGraph (Fin n)) : Prop :=
  BalancedDoubleStar G ∨ (n ≤ 7 ∧ IsStar G) ∨ (n = 7 ∧ OneFour G)

def Sharp (h : G.IsTree) : Prop :=
  ∃ σ, score h σ ≤ 2*target n ∧ (score h σ = 2*target n → Listed G)

theorem strict_sharp (hs : ∃ σ, score h σ < 2*target n) : Sharp h := by
  obtain ⟨σ,hσ⟩ := hs
  exact ⟨σ,hσ.le,fun he => (hσ.ne he).elim⟩

theorem first_edge (hn : 5 ≤ n) (ha : G.Adj u v)
    (hu : (n:ℤ)/3 ≤ leaves h u v) (hv : (n:ℤ)/3 ≤ leaves h v u) :
    Sharp h := by
  obtain ⟨σ,hs⟩ := edge_choice h ha hu hv
  have hc := Arith.forward_upper (K := (n:ℤ)/3) (group_sum h ha) (by omega) (by omega)
  have h₁ := remain_pos h u v
  have h₂ := remain_pos h v u
  have h₃ := mul_nonneg h₁ h₂
  have := saving_pos h u v
  have := saving_pos h v u
  have := sq_nonneg (groupSize h u - groupSize h v)
  refine ⟨σ, upper_of_bound h σ hn (by omega), fun he => Or.inl ?_⟩
  have := target_eq hn
  have hz := zero_covers h ha (by omega) (by omega)
  refine ⟨u,v,ha,hz,?_⟩
  rw [cover_degree h ha hz, cover_degree h ha.symm hz.swap]
  have hd : (groupSize h u - groupSize h v)^2 ≤ 3 := by omega
  have hd' : (groupSize h v - groupSize h u)^2 ≤ 3 := by nlinarith only [hd]
  have hlo : -1 ≤ groupSize h v - groupSize h u := by
    by_contra! hh
    have := show groupSize h v - groupSize h u ≤ -2 by omega
    nlinarith only [this,hd']
  have hhi : groupSize h v - groupSize h u ≤ 1 := by
    by_contra! hh
    have := show 2 ≤ groupSize h v - groupSize h u by omega
    nlinarith only [this,hd']
  omega

theorem large_branch (hu : 2 ≤ groupSize h u) :
    ∃ v, G.Adj u v ∧ 1 ≤ leaves h v u := by
  by_contra! hn
  have he : (∑ v ∈ neighbors G u, count h (hue h u) u v) = 0 := by
    apply sum_eq_zero
    intro v hv
    have := hn v (mem_neighbors.mp hv)
    have := leaves_pos h v u
    change leaves h v u = 0
    omega
  have ht := all_pop h u (hue h u)
  rw [he,pop_single h rfl] at ht
  unfold groupSize at hu
  omega

/-- Any nonstar has an edge whose endpoints both have another neighbor. -/
theorem inner_edge (hg : ∀ u, 2 ≤ groupSize h u) :
    ∃ u v, G.Adj u v ∧ 1 ≤ leaves h u v ∧ 1 ≤ leaves h v u := by
  obtain ⟨i⟩ := h.nonempty
  obtain ⟨u,hi,hu⟩ := large_branch h (hg i)
  by_cases hz : 1 ≤ leaves h i u
  · exact ⟨i,u,hi,hz,hu⟩
  obtain ⟨v,hv,hh⟩ := large_branch h (hg u)
  have hn : v ≠ i := fun he => hz (he ▸ hh)
  have hm := branch_nest h hv.symm hi.symm hn (branch_tip h u i)
  exact ⟨u,v,hv,pop_pos h hm ((hue_adj h hi.symm).trans (hue_adj h hv).symm),hh⟩

end Spiro
