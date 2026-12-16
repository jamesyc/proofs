module
public import Spiro.Side

/-!
# Selecting the counts on opposite sides of an edge

`leaves h u v` denotes the number of odd vertices on the u side of uv,
not necessarily actual leaves. The two choices interact through the XY
term in the proxy, so the second target uses the first *achieved* count.
-/
@[expose] public section
namespace Spiro
open SimpleGraph Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree)
  {u v : Fin n} {σ : Sym2 (Fin n) → Bool} {x g m y l q X Y : ℤ}

noncomputable def groupSize (u : Fin n) : ℤ := pop h (hue h u) univ

noncomputable def leaves (u v : Fin n) : ℤ := count h (hue h v) v u

noncomputable def remain (u v : Fin n) : ℤ :=
  pop h (hue h u) (forest h u ((neighbors G u).erase v))

noncomputable def saving (u v : Fin n) : ℤ :=
  spread h (hue h u) u ((neighbors G u).erase v)

theorem group_pos (u : Fin n) : 1 ≤ groupSize h u :=
  pop_pos h (mem_univ u) rfl

theorem leaves_pos (u v : Fin n) : 0 ≤ leaves h u v := count_nonneg h _ _ _
theorem remain_pos (u v : Fin n) : 0 ≤ remain h u v := pop_nonneg h _ _
theorem saving_pos (u v : Fin n) : 0 ≤ saving h u v := spread_pos h (below_fan u v) _

theorem group_sum (ha : G.Adj u v) : groupSize h u + groupSize h v = n := by
  unfold groupSize
  rw [hue_adj h ha, pop_full]

theorem group_split (ha : G.Adj u v) :
    groupSize h u = leaves h v u + remain h u v + 1 := by
  unfold groupSize leaves count remain
  rw [← pop_sides h ha (hue h u), branch_pop h ha.symm, pop_single h rfl]
  ring

theorem leaves_cap (ha : G.Adj u v) : leaves h u v ≤ n-1 := by
  have := group_sum h ha
  have := group_split h ha.symm
  have := group_pos h u
  have := remain_pos h v u
  omega

theorem side_mass (ha : G.Adj u v) : mass (branch h v u) = leaves h u v + remain h u v + 1 := by
  unfold leaves count remain
  rw [branch_decomp h ha.symm]
  have hu := hue_adj h ha.symm
  have hh := crown_mass h hu (below_fan u v)
  rw [← hu] at hh
  exact hh

theorem wing_upper (ha : G.Adj u v)
    (p : Report h (hue h v) u 0 (branch h v u) σ x g m) :
    block h σ (branch h v u) ≤ sideBound (leaves h u v) x (remain h u v) g (saving h u v) := by
  unfold leaves count remain saving
  rw [branch_decomp h ha.symm] at p ⊢
  have hu := hue_adj h ha.symm
  have hh := side_upper h hu (below_fan u v) p
  rw [← hu] at hh
  exact hh

theorem wing_choice (ha : G.Adj u v) (hx : X ≤ leaves h u v) (hy : Y ≤ (n : ℤ)-1) :
    ∃ x g m, Works h (hue h v) u 0 (branch h v u) x g m ∧
      Arith.cost n (groupSize h u) (groupSize h v) (leaves h u v-x) Y - g ≤
        Arith.cost n (groupSize h u) (groupSize h v) X Y := by
  let r := 2*leaves h u v - ((n:ℤ)-1-Y)
  have hf := below_fan (G := G) u v
  have hu := hue_adj h ha.symm
  by_cases hr : 0 ≤ r
  · have hhi : r ≤ 2*pop h (hue h v) (crown h u ((neighbors G u).erase v)) := by
      change r ≤ 2*pop h (hue h v) ({u} ∪ forest h u ((neighbors G u).erase v))
      rw [← branch_decomp h ha.symm]
      change r ≤ 2*leaves h u v
      unfold r
      omega
    obtain ⟨x,g,m,p,hg⟩ := even_target h hu hf hr hhi
    exact ⟨x,g,m,by rw [branch_decomp h ha.symm]; exact p, Arith.target_cost rfl hg⟩
  · refine ⟨0,0,0,?_,?_⟩
    · rw [branch_decomp h ha.symm]
      exact uniform_even h hu hf
    · rw [sub_zero, sub_zero]
      apply Arith.boundary_cost hx
      unfold r at hr
      omega

theorem cross_cost (ha : G.Adj u v) (hb : σ s(u,v) = true)
    (p : Report h (hue h v) u 0 (branch h v u) σ x g m)
    (w : Report h (hue h u) v 0 (branch h u v) σ y l q) :
    rect (fee h σ) (branch h v u) (branch h u v) =
      bridgeBound (leaves h u v) x (remain h u v) (leaves h v u) y (remain h v u) := by
  have hp := p.sum_all
  have hw := w.sum_all
  have hm := p.minus_sum
  have hn := w.minus_sum
  simp only [height,zero_add] at hp hw hm hn
  have he := bridge_sum h σ (s := branch h v u) (t := branch h u v) (i := u) (j := v)
    (fun _ hi => by simpa only [height,zero_add] using p.values hi)
    (fun _ hj => by simpa only [height,zero_add] using w.values hj)
    (fun _ hi _ hj => by
      rw [branch_sum h σ ha.symm hi hj, Sym2.eq_swap (a := v) (b := u), hb]
      rfl)
  rw [he, hp, hw, hm, hn, side_mass h ha, side_mass h ha.symm]
  rfl

theorem edge_raw (ha : G.Adj u v)
    (p : Works h (hue h v) u 0 (branch h v u) x g m)
    (w : Works h (hue h u) v 0 (branch h u v) y l q) :
    ∃ σ, (score h σ : ℤ) ≤
      2*Arith.cost n (groupSize h u) (groupSize h v) (leaves h u v-x) (leaves h v u-y)
      - 2*(g+l) - 4*(remain h u v+remain h v u+remain h u v*remain h v u)
      - 2*(saving h u v+saving h v u) := by
  obtain ⟨σ,hp⟩ := p
  obtain ⟨τ,hw⟩ := w
  obtain ⟨ρ, h₁, h₂, hb⟩ := patch_branch h ha.symm σ τ true
  have p' : Report h (hue h v) u 0 (branch h v u) ρ x g m := by
    apply hp.transport h₁
    intro i hi
    rw [height, height, h₁ u (branch_tip h _ _) i hi]
  have w' : Report h (hue h u) v 0 (branch h u v) ρ y l q := by
    apply hw.transport h₂
    intro i hi
    rw [height, height, h₂ v (branch_tip h _ _) i hi]
  rw [Sym2.eq_swap] at hb
  refine ⟨ρ, ?_⟩
  rw [score_join h ρ (branch_disj h ha.symm) (branch_cover h ha.symm), cross_cost h ha hb p' w',
    ← bridge_identity (group_sum h ha) (group_split h ha) (group_split h ha.symm)]
  exact add_le_add (add_le_add (wing_upper h ha p') (wing_upper h ha.symm w')) le_rfl

theorem edge_choice (ha : G.Adj u v) (hx : X ≤ leaves h u v) (hy : Y ≤ leaves h v u) :
    ∃ σ, (score h σ : ℤ) ≤
      2*Arith.cost n (groupSize h u) (groupSize h v) X Y
      - 4*(remain h u v+remain h v u+remain h u v*remain h v u)
      - 2*(saving h u v+saving h v u) := by
  obtain ⟨x,g,m,p,hg⟩ := wing_choice h ha hx (hy.trans (leaves_cap h ha.symm))
  have hx' : leaves h u v - x ≤ (n:ℤ)-1 := by
    have := p.low
    have := leaves_cap h ha
    omega
  obtain ⟨y,l,q,w,hl⟩ := wing_choice h ha.symm hy hx'
  rw [Arith.cost_swap, Arith.cost_swap _ _ _ Y] at hl
  obtain ⟨σ,hs⟩ := edge_raw h ha p w
  exact ⟨σ, by omega⟩

theorem first_edge (hn : 5 ≤ n) (ha : G.Adj u v)
    (hu : (n:ℤ)/3 ≤ leaves h u v) (hv : (n:ℤ)/3 ≤ leaves h v u) :
    ∃ σ, score h σ ≤ 2*target n := by
  obtain ⟨σ,hs⟩ := edge_choice h ha hu hv
  have hc := Arith.forward_upper (K := (n:ℤ)/3) (group_sum h ha) (by omega) (by omega)
  have h₁ := remain_pos h u v
  have h₂ := remain_pos h v u
  have h₃ := mul_nonneg h₁ h₂
  have := saving_pos h u v
  have := saving_pos h v u
  exact ⟨σ, upper_of_bound h σ hn (by omega)⟩


/-- No branch at this hub can receive a type-one arrow. -/
def Small (u : Fin n) : Prop :=
  ∀ v, G.Adj u v → count h (hue h u) u v ≤ (n:ℤ)/3 - 1

theorem saving_floor (hn : 5 ≤ n) (ha : G.Adj u v) (hs : Small h u) :
    0 ≤ saving h u v + 2*leaves h v u*remain h u v ∧
    2*((n:ℤ)/3-1)*(groupSize h u-(n:ℤ)/3) ≤ saving h u v + 2*leaves h v u*remain h u v := by
  let k := (n:ℤ)/3
  have hf := below_fan (G := G) u v
  have ht : 2*(k-1)*(remain h u v-(k-1)) ≤ saving h u v :=
    spread_floor h hf (by unfold k; omega) (fun w hw => hs w (hf w hw))
  have hh := Arith.append_part (remain_pos h u v) (leaves_pos h v u) (hs v ha) (saving_pos h u v) ht
  have he : groupSize h u - k = leaves h v u + remain h u v - (k-1) := by
    rw [group_split h ha]; ring
  change 0 ≤ _ ∧ 2*(k-1)*(groupSize h u-k) ≤ _
  rw [he]
  exact hh

theorem second_edge (hn : 5 ≤ n) (ha : G.Adj u v)
    (gu : 2 ≤ groupSize h u) (gv : 2 ≤ groupSize h v) (hu : Small h u) (hv : Small h v) :
    ∃ σ, score h σ ≤ 2*target n := by
  obtain ⟨σ,hs⟩ := edge_choice h ha (le_refl _) (le_refl _)
  have hp := saving_floor h hn ha hu
  have hq := saving_floor h hn ha.symm hv
  have ht := Arith.reverse_bound (show (5:ℤ) ≤ n by omega) (group_sum h ha)
    gu gv (by omega) (by omega) hp.1 hp.2 hq.1 hq.2
  have hc := Arith.reverse_cost (group_sum h ha) (group_split h ha) (group_split h ha.symm) ht
  exact ⟨σ, upper_of_bound h σ hn (by omega)⟩

end Spiro
