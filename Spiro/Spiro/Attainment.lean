module
public import Spiro.DoubleStar

/-!
# Exact cost of a balanced witness

Global reversal normalizes the central edge.  Within a wing, the leaf-leaf
matrix is the rank-two matrix `1 + hᵢ hⱼ` with its diagonal removed.
-/
@[expose] public section
namespace Spiro
open SimpleGraph Finset

variable {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree)
  (σ : Sym2 (Fin n) → Bool) {u v i j : Fin n} {s : Finset (Fin n)}

theorem route_edge (ha : G.Adj u i) : route h u i = Walk.cons ha Walk.nil :=
  route_eq h (Walk.IsPath.nil.cons (by simpa using ha.ne))

theorem pathSum_prepend (ha : G.Adj i u) (hi : i ∉ (route h u j).support) :
    pathSum h σ i j = pathSum h σ u i + pathSum h σ u j := by
  have hv : u ∈ (route h i j).support := by
    rw [route_eq h ((route_path h u j).cons (h := ha) hi)]
    simp
  rw [pathSum_via h σ hv, pathSum_sym h σ i u]

theorem leaf_matrix (hi : G.Adj u i) (hj : G.Adj u j) (hne : i ≠ j) :
    fee h σ i j = 1 + pathSum h σ u i * pathSum h σ u j := by
  have hp : i ∉ (route h u j).support := by simp [route_edge h hj, hi.ne.symm, hne]
  rw [fee, pathSum_prepend h σ hi.symm hp, pathSum_edge h σ hi, pathSum_edge h σ hj]
  exact unit_cross (sign_values _) (sign_values _)

theorem hub_total (hs : ∀ i ∈ s, G.Adj u i) :
    block h σ s = mass s ^ 2 + (∑ i ∈ s, pathSum h σ u i)^2 - 2*mass s := by
  have hmat := rect_diag (s := s) (f := fee h σ)
    (g := fun i j => 1 + pathSum h σ u i * pathSum h σ u j) (d := 2)
    (fun i _ => fee_self h σ i) (fun i hi j hj hn => leaf_matrix h σ (hs i hi) (hs j hj) hn)
    (by
      intro i hi
      rw [pathSum_edge h σ (hs i hi)]
      cases σ s(u,i) <;> decide)
  rw [block, hmat, rect_product]
  ring

noncomputable def minusCount (u : Fin n) (s : Finset (Fin n)) : ℤ :=
  ∑ i ∈ s, negBit (pathSum h σ u i)

theorem hub_height (hs : ∀ i ∈ s, G.Adj u i) (i : Fin n) (hi : i ∈ s) :
    pathSum h σ u i = 1 ∨ pathSum h σ u i = -1 := by
  rw [pathSum_edge h σ (hs i hi)]
  exact sign_values _

theorem wing_values (hs : ∀ i ∈ s, G.Adj u i) (i : Fin n) (hi : i ∈ {u} ∪ s) :
    pathSum h σ u i = 0 ∨ pathSum h σ u i = 1 ∨ pathSum h σ u i = -1 := by
  rcases mem_union.mp hi with hi|hi
  · rw [mem_singleton.mp hi, pathSum_self]; exact Or.inl rfl
  · exact Or.inr (hub_height h σ hs i hi)

theorem wing_sums (hu : u ∉ s) (hs : ∀ i ∈ s, G.Adj u i) :
    (∑ i ∈ {u} ∪ s, pathSum h σ u i) = mass s - 2*minusCount h σ u s ∧
    (∑ i ∈ {u} ∪ s, negBit (pathSum h σ u i)) = minusCount h σ u s := by
  rw [sum_union (disjoint_singleton_left.mpr hu), sum_union (disjoint_singleton_left.mpr hu),
    sum_singleton, sum_singleton, pathSum_self, zero_add, show negBit 0 = 0 by decide, zero_add]
  exact ⟨sum_signs (hub_height h σ hs), rfl⟩

theorem wing_cost (hu : u ∉ s) (hs : ∀ i ∈ s, G.Adj u i) :
    block h σ ({u} ∪ s) = sideBound (mass s) (mass s - minusCount h σ u s) 0 0 0 := by
  rw [block_join h σ (disjoint_singleton_left.mpr hu), block_singleton, hub_total h σ hs,
    sum_signs (hub_height h σ hs), rect_singleton_left, sum_value (fun i hi => fee_edge h σ (hs i hi))]
  unfold sideBound oddRef minusCount
  ring

namespace Frame
variable (d : Frame n)

theorem cross {p q : Fin n} (hp : p ∈ {d.u} ∪ d.s) (hq : q ∈ {d.v} ∪ d.t)
    (hb : σ s(d.u,d.v) = true) :
    pathSum d.tree σ p q = pathSum d.tree σ d.u p + 1 + pathSum d.tree σ d.v q := by
  have hsep : ∀ x ∈ ({d.u} ∪ d.s), x ∉ (route d.tree d.v q).support := by
    intro x hx
    have hv : x ≠ d.v := fun ht =>
      (disjoint_left.mp d.disj hx) (by simp [ht])
    have hq' : x ≠ q := fun ht => (disjoint_left.mp d.disj hx) (ht.symm ▸ hq)
    rcases mem_union.mp hq with h|h
    · rw [mem_singleton.mp h]; simp [hv]
    · simp [route_edge d.tree (d.right h), hv, hq']
  have hu := hsep d.u (by simp)
  have huu : pathSum d.tree σ d.u q = 1 + pathSum d.tree σ d.v q := by
    rw [pathSum_prepend d.tree σ d.centers hu, pathSum_sym d.tree σ d.v d.u,
      pathSum_edge d.tree σ d.centers, hb]
    rfl
  rcases mem_union.mp hp with hx|hx
  · rw [mem_singleton.mp hx, pathSum_self, huu, zero_add]
  · have hpu : p ≠ d.u := fun hh => d.us (hh ▸ hx)
    have hs : p ∉ (route d.tree d.u q).support := by
      rw [route_eq d.tree ((route_path d.tree d.v q).cons (h := d.centers) hu)]
      simp [hpu, hsep p hp]
    rw [pathSum_prepend d.tree σ (d.left hx).symm hs, huu, add_assoc]

theorem exact_cost (hb : σ s(d.u,d.v) = true) :
    (score d.tree σ : ℤ) = 2 * Arith.cost n (mass d.t + 1) (mass d.s + 1)
      (minusCount d.tree σ d.u d.s) (minusCount d.tree σ d.v d.t) := by
  have hl : ∀ i ∈ d.s, d.graph.Adj d.u i := fun _ hi => d.left hi
  have hr : ∀ i ∈ d.t, d.graph.Adj d.v i := fun _ hi => d.right hi
  have hs := wing_sums d.tree σ d.us hl
  have ht := wing_sums d.tree σ d.vt hr
  rw [score_join d.tree σ d.disj d.full, wing_cost d.tree σ d.us hl, wing_cost d.tree σ d.vt hr,
    bridge_sum d.tree σ (wing_values d.tree σ hl) (wing_values d.tree σ hr)
      (fun _ hp _ hq => d.cross σ hp hq hb), hs.1, ht.1, hs.2, ht.2,
    mass_join (disjoint_singleton_left.mpr d.us), mass_join (disjoint_singleton_left.mpr d.vt),
    mass_one, mass_one]
  have he := bridge_identity (n := n) (A := mass d.t + 1) (B := mass d.s + 1)
    (a := mass d.s) (b := mass d.t) (C := 0) (D := 0) (by have := d.size; omega)
    (by omega) (by omega) (mass d.s - minusCount d.tree σ d.u d.s)
    (mass d.t - minusCount d.tree σ d.v d.t) 0 0 0 0
  simp only [sub_sub_cancel, add_zero, mul_zero, sub_zero] at he
  rw [← he]
  unfold bridgeBound
  ring

theorem lower_pos (hn : 5 ≤ n) (hb : σ s(d.u,d.v) = true) :
    2 * target n ≤ score d.tree σ := by
  apply lower_of_bound d.tree σ hn
  rw [d.exact_cost σ hb, ← mul_assoc]
  apply Arith.balanced_lower
  · have := d.size; omega
  · have := d.gap₂; omega
  · have := d.gap₁; omega

theorem lower (hn : 5 ≤ n) : 2 * target n ≤ score d.tree σ := by
  by_cases hb : σ s(d.u,d.v) = true
  · exact d.lower_pos σ hn hb
  · rw [← score_flip]
    exact d.lower_pos (flip σ) hn (by simp [flip, hb])

end Frame

/-- The sharp witness, chosen before the signing. -/
theorem attainment (hn : 5 ≤ n) :
    ∃ G : SimpleGraph (Fin n), ∃ h : G.IsTree,
      BalancedDoubleStar G ∧ ∀ σ : Sym2 (Fin n) → Bool, 2 * target n ≤ score h σ := by
  obtain ⟨d⟩ := Frame.exists_frame (n := n) (by omega)
  exact ⟨d.graph, d.tree, d.balanced, fun σ => d.lower σ hn⟩

end Spiro
