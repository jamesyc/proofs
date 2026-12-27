module
public import LyubichPinching.Statement

@[expose] public section
noncomputable section
open Set Real Metric
namespace LyubichPinching

open Complex MeasureTheory

private theorem rectangle {U : Set ℂ} {m x y : ℝ} {F : ℂ → ℂ}
    (h : stripMap U m F) (hxy : x ≤ y)
    (inside : ∀ z : ℂ, z.re ∈ Icc x y → Complex.exp z ∈ U) : y - x ≤ m := by
  let T := 2*π
  have ht : 0 < T := by unfold T; positivity
  let f (z : ℂ) := F z - z
  have hf : DifferentiableOn ℂ f (Complex.exp ⁻¹' U) := h.1.sub differentiableOn_id
  have eq := integral_boundary_rect_eq_zero_of_differentiableOn f ⟨x,0⟩ ⟨y,T⟩
    (hf.mono (by
      intro z hz
      exact inside z (by simpa [uIcc_of_le hxy] using (mem_reProdIm.mp hz).1)))
  change (∫ r : ℝ in x..y, f (r + (↑(0:ℝ) : ℂ) * I)) -
    (∫ r : ℝ in x..y, f (r + (T : ℂ) * I)) +
    I • (∫ s : ℝ in 0..T, f (y + s * I)) - I • (∫ s : ℝ in 0..T, f (x + s * I)) = 0 at eq
  have cancel : (∫ r : ℝ in x..y, f (r + (↑(0:ℝ) : ℂ) * I)) =
      ∫ r : ℝ in x..y, f (r + (T : ℂ) * I) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hxy] at hr
    have e := (h.2 r (inside r hr)).2.2
    change F (r + (T : ℂ)*I) = _ at e
    simp only [f]
    rw [e]
    simp [T]
  rw [cancel,sub_self,zero_add,sub_eq_zero,smul_eq_mul,smul_eq_mul,
    mul_right_inj' I_ne_zero] at eq
  have bounds (a : ℝ) (ha : a ∈ Icc x y) :
      T * (-a) ≤ (∫ s : ℝ in 0..T, f (a + s * I)).re ∧
      (∫ s : ℝ in 0..T, f (a + s * I)).re ≤ T * (m-a) := by
    have mem (s : ℝ) := inside (a + s * I) (by simpa using ha)
    have con : Continuous (fun s : ℝ => f (a + s * I)) := by
      exact hf.continuousOn.comp_continuous (by fun_prop) mem
    have he : (∫ s : ℝ in 0..T, (f (a + s * I)).re) =
        (∫ s : ℝ in 0..T, f (a + s * I)).re :=
      intervalIntegral.intervalIntegral_re (con.intervalIntegrable 0 T)
    rw [← he]
    have hi := con.re.intervalIntegrable 0 T (μ := volume)
    have low := intervalIntegral.integral_mono_on ht.le
      (intervalIntegrable_const (c := -a)) hi (by
        intro s _
        simpa [f] using (h.2 _ (mem s)).1.le)
    have high := intervalIntegral.integral_mono_on ht.le hi
      (intervalIntegrable_const (c := m-a)) (by
        intro s _
        simpa [f] using (h.2 _ (mem s)).2.1.le)
    simpa [intervalIntegral.integral_const, mul_sub] using And.intro low high
  have lo := (bounds x ⟨le_rfl,hxy⟩).1
  have hi := (bounds y ⟨hxy,le_rfl⟩).2
  rw [eq] at hi
  exact (mul_le_mul_iff_right₀ ht).mp (by linarith)

theorem collar_bound {G : Set ℂ} {a b L μ : ℝ} (hlen : μ < b-a)
    (hμ : 0 < μ) (hc : ringDomain a b ⊆ ringDomain (-L) L \ G) :
    modAtLeast (connectedComponentIn (ringDomain (-L) L \ G)
      (Complex.exp ((a+b)/2 : ℝ))) μ := by
  let D := ringDomain (-L) L \ G
  let U := connectedComponentIn D (Complex.exp ((a+b)/2 : ℝ))
  have cv : Convex ℝ {z : ℂ | a < z.re ∧ z.re < b} :=
    (convex_halfSpace_gt Complex.reCLM.isLinear a).inter
      (convex_halfSpace_lt Complex.reCLM.isLinear b)
  have sub : Complex.exp '' {z : ℂ | a < z.re ∧ z.re < b} ⊆ U := by
    apply (cv.isPreconnected.image _ Complex.continuous_exp.continuousOn).subset_connectedComponentIn
    · exact ⟨↑((a+b)/2), by simp; constructor <;> linarith, rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      apply hc
      simpa [ringDomain,Complex.norm_exp] using hz
  constructor
  · refine ⟨2*L, fun z => z + ↑L, by fun_prop, ?_⟩
    intro z hz
    have h := (connectedComponentIn_subset _ _ hz).1
    simp [ringDomain,Complex.norm_exp] at h
    simp only [add_re,ofReal_re]
    exact ⟨by linarith, by linarith, by ring⟩
  · intro m F h
    let x := (a+b-μ)/2
    have hm := rectangle (x := x) (y := x+μ) h (by linarith) (by
      intro z hz
      apply sub
      exact ⟨z, by simp only [mem_ofPred_eq]; unfold x at *; rw [mem_Icc] at hz
                   constructor <;> linarith, rfl⟩)
    linarith

theorem collar_sides {G : Set ℂ} {L μ a b : ℝ} (hμ : 0 < μ)
    (ha : μ < a - (-L)) (hb : μ < L-b) (hab : a ≤ b)
    (h : ∀ z ∈ G, Real.exp a ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp b)
    (sep : ∀ x y : ℝ, -L < x → x < a → b < y → y < L →
      connectedComponentIn (ringDomain (-L) L \ G) (Complex.exp x) ≠
      connectedComponentIn (ringDomain (-L) L \ G) (Complex.exp y)) : sides G L μ := by
  refine ⟨(-L+a)/2,(b+L)/2,by linarith,by linarith,by linarith,?_,
    sep _ _ (by linarith) (by linarith) (by linarith) (by linarith),
    collar_bound ha hμ ?_,collar_bound hb hμ ?_⟩
  · intro w hw
    exact ⟨lt_of_lt_of_le (Real.exp_lt_exp.mpr (by linarith)) (h w hw).1,
      lt_of_le_of_lt (h w hw).2 (Real.exp_lt_exp.mpr (by linarith))⟩
  · intro w hw
    exact ⟨⟨hw.1, hw.2.trans (Real.exp_lt_exp.mpr (by linarith))⟩,
      fun e => (h w e).1.not_gt hw.2⟩
  · intro w hw
    exact ⟨⟨lt_trans (Real.exp_lt_exp.mpr (by linarith)) hw.1, hw.2⟩,
      fun e => (not_lt_of_ge (h w e).2) hw.1⟩
end LyubichPinching
