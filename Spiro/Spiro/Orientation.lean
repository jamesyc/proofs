module
public import Spiro.Sink

/-!
# Orienting the tree

Each hub chooses a branch with at least ⌊n/3⌋ vertices of its own color,
if there is one. Only otherwise can an opposite-color branch exceeding
two thirds receive the arrow. Without a sink two hubs must choose the same
edge, since there are more vertices than edges.
-/
@[expose] public section
namespace Spiro
open SimpleGraph Finset

variable {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree) {u v : Fin n}

def Arrow (u v : Fin n) : Prop :=
  G.Adj u v ∧ ((n:ℤ)/3 ≤ leaves h v u ∨
    (Small h u ∧ 3*leaves h u v < groupSize h v))

theorem mutual_arrows (hh : ∀ i, ∃ j, Arrow h i j) :
    ∃ i j, Arrow h i j ∧ Arrow h j i := by
  classical
  choose f hf using hh
  let e : Fin n → G.edgeSet := fun i => ⟨s(i,f i), G.mem_edgeSet.mpr (hf i).1⟩
  have hn : ¬ Function.Injective e := by
    intro he
    have hc := Nat.card_le_card_of_injective e he
    have ht := h.ncard_edgeSet_add_one
    rw [Nat.card_coe_set_eq] at hc
    omega
  unfold Function.Injective at hn
  simp only [not_forall] at hn
  obtain ⟨i,j,he,hne⟩ := hn
  have hp : s(i,f i) = s(j,f j) := congrArg Subtype.val he
  obtain ⟨hi,hj⟩ := (Sym2.eq_iff.mp hp).resolve_left (fun h₀ => hne h₀.1)
  exact ⟨i,j,hj ▸ hf i,hi.symm ▸ hf j⟩

theorem no_arrow (hn : 5 ≤ n) (hu : 2 ≤ groupSize h u) (ho : ¬ ∃ v, Arrow h u v) :
    ∃ σ, score h σ ≤ 2*target n := by
  have hs : Small h u := by
    intro v ha
    have hh : ¬ (n:ℤ)/3 ≤ leaves h v u :=
      fun hv => ho ⟨v,ha,Or.inl hv⟩
    change leaves h v u ≤ _
    omega
  apply sink h hn hu hs
  intro v ha
  have hh : ¬ 3*leaves h u v < groupSize h v :=
    fun hv => ho ⟨v,ha,Or.inr ⟨hs,hv⟩⟩
  have hl := count_total h ha (hue h v)
  change count h (hue h v) u v + leaves h u v = groupSize h v at hl
  rw [other_eq h ha, ← hue_adj h ha]
  omega

theorem mutually_good (hn : 5 ≤ n) (hu : 2 ≤ groupSize h u) (hv : 2 ≤ groupSize h v)
    (huv : Arrow h u v) (hvu : Arrow h v u) : ∃ σ, score h σ ≤ 2*target n := by
  have ha := huv.1
  have ht := group_sum h ha
  rcases huv.2 with h₁ | ⟨su,h₁⟩ <;> rcases hvu.2 with h₂ | ⟨sv,h₂⟩
  · exact first_edge h hn ha h₂ h₁
  · omega
  · omega
  · exact second_edge h hn ha hu hv su sv

theorem upper_bound (hn : 5 ≤ n) : ∃ σ, score h σ ≤ 2*target n := by
  by_cases hs : ∃ u, groupSize h u = 1
  · obtain ⟨u,hu⟩ := hs
    exact star h hn hu
  have hg : ∀ u, 2 ≤ groupSize h u := by
    intro u
    have hx := group_pos h u
    have hy : groupSize h u ≠ 1 := fun he => hs ⟨u,he⟩
    omega
  by_cases ha : ∀ i, ∃ j, Arrow h i j
  · obtain ⟨i,j,hij,hji⟩ := mutual_arrows h ha
    exact mutually_good h hn (hg i) (hg j) hij hji
  · obtain ⟨u,hu⟩ := not_forall.mp ha
    exact no_arrow h hn (hg u) hu

end Spiro
