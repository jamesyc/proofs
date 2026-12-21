module
public import Spiro.Orientation

/-! # Orders below five and the exceptional seven-vertex witness -/
@[expose] public section
namespace Spiro
open SimpleGraph Finset

variable {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree)

include h in
theorem tiny_star (hn : n ≤ 3) : IsStar G := by
  by_contra hs
  have hg := other_large h hs
  obtain ⟨u,v,ha,_,_⟩ := inner_edge h hg
  have := group_sum h ha
  have := hg u
  have := hg v
  omega

include h in
theorem balanced_nonstar (hn : 4 ≤ n) (hb : BalancedDoubleStar G) : ¬ IsStar G := by
  obtain ⟨u,v,ha,hc,hd⟩ := hb
  rw [cover_degree h ha hc, cover_degree h ha.symm (Covers.swap hc)] at hd
  rintro ⟨w,hw⟩
  have he := star_color h hw
  have ht := group_sum h ha
  by_cases hu : w = u
  · subst w; omega
  have hg : groupSize h v = groupSize h w := by
    unfold groupSize
    rw [hue_adj h ha, hue_adj h (hw u (Ne.symm hu)).symm]
  omega

theorem four_nonstar {G : SimpleGraph (Fin 4)} (h : G.IsTree) (hs : ¬ IsStar G) :
    BalancedDoubleStar G ∧ MinIndex h 4 := by
  have hg := other_large h hs
  obtain ⟨u,v,ha,hu,hv⟩ := inner_edge h hg
  have ht := group_sum h ha
  have hu' := hg u
  have hv' := hg v
  have gu : groupSize h u = 2 := by omega
  have gv : groupSize h v = 2 := by omega
  have ru : remain h u v = 0 := by
    have := group_split h ha
    have := remain_pos h u v
    omega
  have rv : remain h v u = 0 := by
    have := group_split h ha.symm
    have := remain_pos h v u
    omega
  have hc := zero_covers h ha ru rv
  have du := cover_degree h ha hc
  have dv := cover_degree h ha.symm hc.swap
  refine ⟨⟨u,v,ha,hc,by omega⟩,?_⟩
  obtain ⟨σ,hσ⟩ := edge_choice h ha hu hv
  rw [ru,rv,gu,gv] at hσ
  have := saving_pos h u v
  have := saving_pos h v u
  have hcost : Arith.cost 4 2 2 1 1 = 4 := by decide
  norm_num [hcost] at hσ
  have hlow : ∀ τ, 2*4 ≤ score h τ := by
    intro τ
    obtain ⟨d,rfl,rfl,rfl⟩ := cover_frame h ha hc
    rw [d.degrees.1] at du
    rw [d.degrees.2] at dv
    obtain ⟨X,Y,_,he⟩ := d.score_form τ
    have hds : mass d.s = 1 := by unfold mass; omega
    have hdt : mass d.t = 1 := by unfold mass; omega
    rw [hds,hdt] at he
    have hq := Arith.quadratic_nonneg (X-1) (Y-1)
    have hw : (8:ℤ) ≤ score d.tree τ := by
      unfold Arith.cost at he
      norm_num at he
      linarith only [he,hq]
    omega
  exact ⟨⟨σ,by have := hlow σ; omega⟩,hlow⟩

theorem path_four_exists :
    ∃ G : SimpleGraph (Fin 4), ∃ h : G.IsTree, BalancedDoubleStar G ∧ MinIndex h 4 := by
  obtain ⟨d,hd⟩ := Frame.exists_frame (n := 4) (by decide) 1 (by decide)
  have he := d.size
  unfold mass at he
  have hb := d.balanced (by unfold mass; omega) (by unfold mass; omega)
  exact ⟨d.graph,d.tree,four_nonstar d.tree (balanced_nonstar d.tree (by decide) hb)⟩

theorem extra_exists :
    ∃ G : SimpleGraph (Fin 7), ∃ h : G.IsTree, OneFour G ∧ MinIndex h 18 := by
  obtain ⟨d,hd⟩ := Frame.exists_frame (n := 7) (by decide) 1 (by decide)
  have he := d.size
  unfold mass at he
  have hb : OneFour d.graph := ⟨d.u,d.v,d.centers,d.cover,
    by rw [d.degrees.1,hd], by rw [d.degrees.2]; omega⟩
  exact ⟨d.graph,d.tree,hb,(classification d.tree (by decide)).mpr (Or.inr (Or.inr ⟨rfl,hb⟩))⟩

/-- The extra witness really is a third shape, with color classes of sizes 2 and 5. -/
theorem extra_distinct {G : SimpleGraph (Fin 7)} (h : G.IsTree) (he : OneFour G) :
    ¬ IsStar G ∧ ¬ BalancedDoubleStar G := by
  obtain ⟨u,v,ha,hc,hu,hv⟩ := he
  have hd := cover_degree h ha hc
  have hf := cover_degree h ha.symm (Covers.swap hc)
  have hg : ∀ i, groupSize h i = 2 ∨ groupSize h i = 5 := by
    intro i
    by_cases hi : hue h i = hue h u
    · right
      rw [show groupSize h i = groupSize h u by unfold groupSize; rw [hi]]
      omega
    · left
      rw [show groupSize h i = groupSize h v by
        unfold groupSize; rw [hue_adj h ha, Bool.eq_not_of_ne hi]]
      omega
  constructor
  · rintro ⟨i,hi⟩
    have := star_color h hi
    have := hg i
    omega
  · rintro ⟨i,j,hij,hcov,hgap⟩
    rw [cover_degree h hij hcov, cover_degree h hij.symm (Covers.swap hcov)] at hgap
    have := group_sum h hij
    have := hg i
    omega

end Spiro
