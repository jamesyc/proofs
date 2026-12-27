module
public import LyubichPinching.Lift

@[expose] public section
noncomputable section
open Set Real Metric
namespace LyubichPinching

theorem angle_exists {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ∃ a ∈ Icc 0 (2*π), ray a = z := by
  have hn : ‖z‖ = 1 := by simpa using hz
  have he : ray z.arg = z := by
    simpa [ray,Circle.coe_exp,hn] using Complex.norm_mul_exp_arg_mul_I z
  have h := Complex.arg_le_pi z
  have l := Complex.neg_pi_lt_arg z
  by_cases ha : 0 ≤ z.arg
  · exact ⟨z.arg,⟨ha,by linarith⟩,he⟩
  · exact ⟨z.arg+2*π,⟨by linarith,by linarith⟩,by simpa [ray,Circle.exp_add_two_pi] using he⟩

theorem radial (a s : ℝ) (hs : 0 ≤ s) :
    dist (polar a s) (ray a) = Real.exp s - 1 := by
  rw [dist_eq_norm,polar,← sub_one_mul,norm_mul,ray_norm,mul_one,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hs))]

theorem close (t : ℝ) (ht : 0 < t) (hp : t < π) :
    hausdorffDist (curve t) (sphere (0 : ℂ) 1) ≤ Real.exp (2*t)-1 := by
  have e : 0 ≤ Real.exp (2*t)-1 := by simpa using ht.le
  apply hausdorffDist_le_of_mem_dist e
  · rintro _ (⟨x,hx,rfl⟩ | ⟨x,_,rfl⟩)
    · have b := (lift_bounds ht hp hx).2.1
      exact ⟨ray (lift t x).1, by simp, by
        rw [hair,radial _ _ b.1]
        gcongr; exact b.2⟩
    · exact ⟨rest x, by simp [rest],by simpa using e⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := angle_exists hz
    by_cases h : a ≤ π
    · exact ⟨polar a (2*t),Or.inl (top_mem ht ⟨ha.1,h⟩), by
        rw [dist_comm,radial _ _ (by linarith)]⟩
    · exact ⟨ray a,Or.inr (rest_mem ⟨by linarith,ha.2⟩),by simpa using e⟩

end LyubichPinching
