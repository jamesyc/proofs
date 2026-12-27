module
public import LyubichPinching.Limit
public import LyubichPinching.Geometry

@[expose] public section
noncomputable section
open Set Real Metric
namespace LyubichPinching

private def box (a b c d : ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ => polar p.1 p.2) '' (Icc a b ×ˢ Icc c d)

private theorem closed_box (a b c d : ℝ) : IsClosed (box a b c d) := by
  have h : Continuous (fun p : ℝ × ℝ => polar p.1 p.2) :=
    (Complex.continuous_ofReal.comp continuous_snd.rexp).mul (ray_cont.comp continuous_fst)
  exact ((isCompact_Icc.prod isCompact_Icc).image h).isClosed

private def inside (t : ℝ) :=
  {z : ℂ | ‖z‖ ≤ 1} ∪ box 0 t 0 t ∪ box 0 π t (2*t)
private def outside (t : ℝ) :=
  {z : ℂ | Real.exp (2*t) ≤ ‖z‖} ∪ box t (2*π) 0 t ∪ box π (2*π) t (2*t)

variable {t : ℝ}

private theorem cover (_ht : 0 < t) (z : ℂ) : z ∈ inside t ∪ outside t := by
  by_cases h : ‖z‖ ≤ 1
  · exact Or.inl (Or.inl (Or.inl h))
  by_cases hh : Real.exp (2*t) ≤ ‖z‖
  · exact Or.inr (Or.inl (Or.inl hh))
  have hpos : 0 < ‖z‖ := by linarith
  obtain ⟨a,ha,he⟩ := angle_exists (z := ray z.arg) (by simp)
  let s := Real.log ‖z‖
  have eq : polar a s = z := by
    rw [polar,he,Real.exp_log hpos]
    exact Complex.norm_mul_exp_arg_mul_I z
  have hs : 0 ≤ s := Real.log_nonneg (by linarith)
  have hs' : s ≤ 2*t := (Real.log_le_iff_le_exp hpos).mpr (by linarith)
  rcases le_total s t with l|l
  · rcases le_total a t with p|p
    · exact Or.inl (Or.inl (Or.inr ⟨(a,s),⟨⟨ha.1,p⟩,hs,l⟩,eq⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨(a,s),⟨⟨p,ha.2⟩,hs,l⟩,eq⟩))
  · rcases le_total a π with p|p
    · exact Or.inl (Or.inr ⟨(a,s),⟨⟨ha.1,p⟩,l,hs'⟩,eq⟩)
    · exact Or.inr (Or.inr ⟨(a,s),⟨⟨p,ha.2⟩,l,hs'⟩,eq⟩)

private theorem on_hair (ht : 0 < t) (hp : t < π) {a s : ℝ}
    (h : (a = 0 ∧ 0 ≤ s ∧ s ≤ 2*t) ∨ (a = t ∧ 0 ≤ s ∧ s ≤ t) ∨
      (a = π ∧ t ≤ s ∧ s ≤ 2*t) ∨ (s = t ∧ t ≤ a ∧ a ≤ π)) :
    polar a s ∈ curve t := by
  left
  rcases h with ⟨rfl,h⟩|⟨e,h⟩|⟨rfl,h⟩|⟨e,h⟩
  · exact ⟨s,by unfold stop; grind,by simp [hair,lift,h.2]⟩
  · subst a
    refine ⟨stop t-s,by unfold stop; grind,?_⟩
    unfold hair lift stop
    split_ifs <;> simp only <;> congr 1 <;> grind
  · refine ⟨4*t+π-s,by unfold stop; grind,?_⟩
    unfold hair lift
    split_ifs <;> simp only <;> congr 1 <;> grind
  · subst s
    refine ⟨3*t+2*π-a,by unfold stop; grind,?_⟩
    unfold hair lift
    split_ifs <;> simp only <;> congr 1 <;> grind

private theorem seam (ht : 0 < t) (hp : t < π) {a b s u : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 2*π) (h : polar a s = polar b u)
    (hi : (a ≤ t ∧ 0 ≤ s ∧ s ≤ t) ∨ (a ≤ π ∧ t ≤ s ∧ s ≤ 2*t))
    (ho : (t ≤ b ∧ 0 ≤ u ∧ u ≤ t) ∨ (π ≤ b ∧ t ≤ u ∧ u ≤ 2*t)) :
    polar a s ∈ curve t := by
  have e := congrArg norm h
  simp only [norm_polar,Real.exp_injective.eq_iff] at e
  subst u
  unfold polar at h
  have he := mul_left_cancel₀ (by simp : (Real.exp s : ℂ) ≠ 0) h
  have hab : a = b ∨ a = 0 := by
    rcases hb.eq_or_lt with rfl|l
    · right
      exact ray_inj ⟨ha,by grind⟩ ⟨le_rfl,by linarith⟩ (he.trans (by simp))
    · exact Or.inl (ray_inj ⟨ha,by grind⟩ ⟨by grind,l⟩ he)
  apply on_hair ht hp
  grind

private theorem boundary (ht : 0 < t) (hp : t < π) : inside t ∩ outside t ⊆ curve t := by
  rintro z ⟨(h|⟨⟨a,s⟩,⟨ha,hs⟩,rfl⟩)|⟨⟨a,s⟩,⟨ha,hs⟩,rfl⟩,ho⟩
  · change ‖z‖ ≤ 1 at h
    rcases ho with (b|⟨⟨a,s⟩,⟨ha,hs⟩,rfl⟩)|⟨⟨a,s⟩,⟨ha,hs⟩,rfl⟩
    · exact False.elim ((not_lt_of_ge h) (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by linarith : 0 < 2*t)) b))
    · change ‖polar a s‖ ≤ 1 at h
      simp at h
      change polar a s ∈ _
      rw [show s = 0 by grind,polar_zero]
      exact Or.inr (rest_mem ha)
    · change ‖polar a s‖ ≤ 1 at h
      simp at h
      grind
  all_goals
    change polar a s ∈ _
    rcases ho with (b|⟨⟨b,u⟩,⟨hb,hu⟩,e⟩)|⟨⟨b,u⟩,⟨hb,hu⟩,e⟩
    · change Real.exp (2*t) ≤ ‖polar a s‖ at b
      simp at b
      rw [show s = 2*t by grind]
      exact Or.inl (top_mem ht (by grind))
    all_goals exact seam ht hp ha.1 hb.2 e.symm (by grind) (by grind)

theorem separated (ht : 0 < t) (hp : t < π) {L x y : ℝ}
    (hx : -L < x) (h0 : x < 0) (hy : 2*t < y) (hl : y < L) :
    connectedComponentIn (ringDomain (-L) L \ curve t) (Complex.exp x) ≠
    connectedComponentIn (ringDomain (-L) L \ curve t) (Complex.exp y) := by
  let D := ringDomain (-L) L \ curve t
  let S := connectedComponentIn D (Complex.exp x)
  have hi : IsClosed (inside t) :=
    ((isClosed_le continuous_norm continuous_const).union (closed_box ..)).union (closed_box ..)
  have ho : IsClosed (outside t) :=
    ((isClosed_le continuous_const continuous_norm).union (closed_box ..)).union (closed_box ..)
  have mx : Complex.exp x ∈ inside t := Or.inl (Or.inl (by
    change ‖Complex.exp (x : ℂ)‖ ≤ 1
    simp [Complex.norm_exp,h0.le]))
  have my : Complex.exp y ∈ outside t := Or.inl (Or.inl (by
    change Real.exp (2*t) ≤ ‖Complex.exp (y : ℂ)‖
    simp [Complex.norm_exp,hy.le]))
  have dis : ∀ z ∈ S, z ∉ curve t := fun _ h => (connectedComponentIn_subset _ _ h).2
  intro e
  have aux : ∀ z : ℂ, z ∈ D → z ∈ connectedComponentIn D z := fun _ h => mem_connectedComponentIn h
  have ex : Complex.exp x ∈ S := by
    apply aux
    refine ⟨by simp [ringDomain,Complex.norm_exp]; constructor <;> linarith,?_⟩
    intro h
    have he := (band ht hp h).1
    simp [Complex.norm_exp] at he
    linarith
  have ey : Complex.exp y ∈ S := by
    unfold S D
    rw [e]
    apply aux
    refine ⟨by simp [ringDomain,Complex.norm_exp]; constructor <;> linarith,?_⟩
    intro h
    have he := (band ht hp h).2
    simp [Complex.norm_exp] at he
    linarith
  obtain ⟨z,hz,hb⟩ := isPreconnected_closed_iff.mp
    (show IsPreconnected S from isPreconnected_connectedComponentIn)
    _ _ hi ho (fun z _ => cover ht z) ⟨_,ex,mx⟩ ⟨_,ey,my⟩
  exact dis z hz (boundary ht hp hb)
end LyubichPinching
