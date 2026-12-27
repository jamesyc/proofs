module
public import LyubichPinching.Lift

@[expose] public section
noncomputable section
open Set Real Metric
namespace LyubichPinching

variable {t : ℝ}

theorem band (ht : 0 < t) (hp : t < π) {z : ℂ} (hz : z ∈ curve t) :
    1 ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp (2*t) := by
  rcases hz with ⟨x,hx,rfl⟩ | ⟨x,_,rfl⟩
  · simpa [hair] using (lift_bounds ht hp hx).2.1
  · simp [rest, ht.le]

theorem curve_width (ht : 0 < t) (hp : t < π) : width (curve t) = 2*t := by
  let S := (fun z : ℂ => Real.log ‖z‖) '' curve t
  have sub : S ⊆ Icc 0 (2*t) := by
    rintro _ ⟨z,hz,rfl⟩
    have h := band ht hp hz
    exact ⟨Real.log_nonneg h.1, (Real.log_le_iff_le_exp (by linarith [h.1])).mpr h.2⟩
  have h₁ : 0 ∈ S := ⟨ray t, Or.inr (rest_mem ⟨le_rfl,by linarith⟩),by simp⟩
  have h₂ : 2*t ∈ S := ⟨polar 0 (2*t), Or.inl (top_mem ht ⟨le_rfl,pi_pos.le⟩),by simp⟩
  apply le_antisymm
  · apply diam_le_of_forall_dist_le (by linarith)
    intro a ha b hb
    rw [Real.dist_eq, abs_le]
    have := sub ha
    have := sub hb
    grind
  · simpa [width,S,Real.dist_eq,abs_of_pos ht] using
      dist_le_diam_of_mem (isCompact_Icc.isBounded.subset sub) h₂ h₁

theorem antipodal {S : Set ℂ} {z : ℂ} (hz : z ∈ S) (hn : -z ∈ S)
    (bound : ∀ w ∈ S, ‖w‖ ≤ ‖z‖) : diam S = 2 * ‖z‖ := by
  have hb : S ⊆ closedBall 0 ‖z‖ := fun w hw => by simpa using bound w hw
  apply le_antisymm (diam_le_of_subset_closedBall (norm_nonneg _) hb)
  have h := dist_le_diam_of_mem (isBounded_closedBall.subset hb) hz hn
  rw [dist_eq_norm,sub_neg_eq_add,← two_mul,norm_mul] at h
  simpa using h

theorem diameters (ht : 0 < t) (hp : t < π) :
    diam (curve t) = 2 * Real.exp (2*t) ∧ diam (H t) = 2 * Real.exp (2*t) ∧
    diam (C t) = 2 := by
  have ha := top_mem ht (a := 0) ⟨le_rfl,pi_pos.le⟩
  have hb : -polar 0 (2*t) ∈ H t := by
    simpa [polar] using top_mem ht (a := π) ⟨pi_pos.le,le_rfl⟩
  have hu : ∀ z ∈ curve t, ‖z‖ ≤ ‖polar 0 (2*t)‖ := by
    intro z hz
    rw [norm_polar]
    exact (band ht hp hz).2
  refine ⟨by simpa using antipodal (Or.inl ha) (Or.inl hb) hu,
    by simpa using antipodal ha hb (fun z hz => hu z (Or.inl hz)), ?_⟩
  have hn : -ray t ∈ C t := by
    have e : ray (t+π) = -ray t := by
      simp [ray, Circle.exp_add, Circle.coe_exp]
    rw [← e]
    exact rest_mem ⟨by linarith,by linarith⟩
  have b : ∀ z ∈ C t, ‖z‖ ≤ ‖ray t‖ := by
    rintro _ ⟨x,_,rfl⟩
    simp [rest]
  simpa using antipodal (rest_mem ⟨le_rfl,by linarith⟩) hn b

theorem chord (ht : 0 < t) : dist 1 (ray t) < t := by
  rw [dist_comm, dist_eq_norm, ray, Circle.coe_exp, mul_comm,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs, abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := Real.abs_sin_lt_abs (show t/2 ≠ 0 by linarith)
  rw [abs_of_pos (by linarith : 0 < t/2)] at h
  linarith

end LyubichPinching
