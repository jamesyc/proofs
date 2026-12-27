module
public import LyubichPinching.Jordan
public import LyubichPinching.Geometry
public import LyubichPinching.Separation
public import LyubichPinching.Modulus
public import LyubichPinching.Order

@[expose] public section
noncomputable section
open Set Real Metric
namespace LyubichPinching

open Filter Topology
theorem hairpins (μ : ℝ) (hμ : 0 < μ) :
    ∃ (L : ℝ) (G : ℝ → Set ℂ), 0 < L ∧
      Filter.Tendsto (fun t => hausdorffDist (G t) (sphere (0 : ℂ) 1))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      ∀ t : ℝ, 0 < t → t < 1/2 →
        collars (G t) L μ ∧ sides (G t) L μ ∧ width (G t) = 2*t ∧
        diam (G t) = 2 * Real.exp (2*t) ∧
        ∃ H C, G t = H ∪ C ∧ splitJordan H C 1 (ray t) ∧
          diam H = diam (G t) ∧ diam C = 2 ∧ dist 1 (ray t) < t ∧
          ∀ k : ℝ, 0 < k → k ≤ Real.exp (-(2*t)) → pinched (G t) k t := by
  refine ⟨μ+1,curve,by linarith,?_,?_⟩
  · have h : Tendsto (fun t : ℝ => Real.exp (2*t)-1) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => Real.exp (2*t)-1) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => hausdorffDist_nonneg)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds pi_pos)] with t ht hp using close t ht hp
  intro t ht hsmall
  have hp : t < π := by linarith [Real.two_le_pi]
  have hc : collars (curve t) (μ+1) μ := by
    refine ⟨?_,0,2*t,by linarith,by linarith,?_⟩
    · intro z hz
      have b := band ht hp hz
      exact ⟨lt_of_lt_of_le (Real.exp_lt_one_iff.mpr (by linarith)) b.1,
        b.2.trans_lt (Real.exp_lt_exp.mpr (by linarith))⟩
    · simpa using (fun z hz => band ht hp (z := z) hz)
  obtain ⟨dg,dh,dc⟩ := diameters ht hp
  have hj := jordan ht hp
  refine ⟨hc,collar_sides (a := 0) (b := 2*t) hμ (by linarith)
    (by linarith) (by linarith) (by simpa using (fun z hz => band ht hp (z := z) hz))
    (fun _ _ => separated ht hp),
    curve_width ht hp,dg,H t,C t,rfl,hj,dh.trans dg.symm,dc,chord ht,?_⟩
  intro k _ hk
  have kl : k * Real.exp (2*t) ≤ 1 := by
    rw [Real.exp_neg,← one_div, le_div_iff₀ (Real.exp_pos _)] at hk
    exact hk
  have he : 1 ≤ Real.exp (2*t) := by simp [ht.le]
  exact ⟨H t,C t,1,ray t,rfl,hj,by rw [dg,dh]; nlinarith,
    by rw [dg,dc]; nlinarith,chord ht⟩

theorem counterexample (μ k : ℝ) (hμ : 0 < μ) (hk : 0 < k) (hk' : k < 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ w ε : ℝ, 0 < w → 0 < ε →
      ∃ G : Set ℂ, collars G L μ ∧ sides G L μ ∧
        pinched G k ε ∧ width G < w ∧ 2 ≤ diam G := by
  obtain ⟨L,G,hL,_,props⟩ := hairpins μ hμ
  refine ⟨L,hL,?_⟩
  intro w ε hw hε
  have hn := Real.log_neg hk hk'
  obtain ⟨t,ht,hu⟩ := exists_between (show (0:ℝ) < min (min (1/2) ε)
    (min (w/2) (-Real.log k/2)) by simp only [lt_min_iff]; constructor <;> constructor <;> linarith)
  simp only [lt_min_iff] at hu
  obtain ⟨hc,hs,hwid,hd,_,_,_,_,_,_,_,hpin⟩ := props t ht hu.1.1
  obtain ⟨A,B,p,q,e,j,a,b,c⟩ := hpin k hk
    (le_of_lt ((Real.log_lt_iff_lt_exp hk).mp (by linarith)))
  exact ⟨G t,hc,hs,⟨A,B,p,q,e,j,a,b,c.trans hu.1.2⟩,by linarith,
    by rw [hd]; linarith [Real.one_le_exp_iff.mpr (show 0 ≤ 2*t by linarith)]⟩
end LyubichPinching
