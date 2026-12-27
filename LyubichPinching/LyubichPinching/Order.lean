module
public import LyubichPinching.Lift

@[expose] public section
noncomputable section
open Set Real Metric
namespace LyubichPinching

/-- Ordinary arc decomposition, with no winding or position requirement. -/
def arcPair (A B : Set ℂ) (p q : ℂ) : Prop :=
  ∃ (b d : ℝ) (f g : ℝ → ℂ),
    0 < b ∧ 0 < d ∧ p ≠ q ∧
    ContinuousOn f (Icc 0 b) ∧ ContinuousOn g (Icc 0 d) ∧
    InjOn f (Icc 0 b) ∧ InjOn g (Icc 0 d) ∧
    f 0 = p ∧ f b = q ∧ g 0 = p ∧ g d = q ∧
    A = f '' Icc 0 b ∧ B = g '' Icc 0 d ∧ A ∩ B = {p,q}

/- Any connected subset joining the marked points contains one entire arc.
Cut both arcs at a putative omitted point and apply closed separation. -/
private theorem full_arc {A B K : Set ℂ} {p q : ℂ}
    (hj : arcPair A B p q) (hc : IsPreconnected K)
    (hp : p ∈ K) (hq : q ∈ K) (hs : K ⊆ A ∪ B) : A ⊆ K ∨ B ⊆ K := by
  obtain ⟨b,d,f,g,hb,hd,_,cf,cg,fi,gi,fp,fq,gp,gq,rfl,rfl,inter⟩ := hj
  by_contra! h
  obtain ⟨x,⟨i,hi,rfl⟩,hx⟩ := not_subset.mp h.1
  obtain ⟨y,⟨j,hj,rfl⟩,hy⟩ := not_subset.mp h.2
  have hi0 : 0 < i := hi.1.lt_of_ne (by rintro rfl; exact hx (fp.symm ▸ hp))
  have hj0 : 0 < j := hj.1.lt_of_ne (by rintro rfl; exact hy (gp.symm ▸ hp))
  have hib : i < b := hi.2.lt_of_ne (by rintro rfl; exact hx (fq.symm ▸ hq))
  have hjd : j < d := hj.2.lt_of_ne (by rintro rfl; exact hy (gq.symm ▸ hq))
  let U := f '' Icc 0 i ∪ g '' Icc 0 j
  let V := f '' Icc i b ∪ g '' Icc j d
  have cu : IsClosed U :=
    (isCompact_Icc.image_of_continuousOn (cf.mono (Icc_subset_Icc_right hi.2))).isClosed.union
      (isCompact_Icc.image_of_continuousOn (cg.mono (Icc_subset_Icc_right hj.2))).isClosed
  have cv : IsClosed V :=
    (isCompact_Icc.image_of_continuousOn (cf.mono (Icc_subset_Icc_left hi.1))).isClosed.union
      (isCompact_Icc.image_of_continuousOn (cg.mono (Icc_subset_Icc_left hj.1))).isClosed
  have cov : K ⊆ U ∪ V := by
    intro z hz
    rcases hs hz with ⟨s,bs,rfl⟩|⟨s,bs,rfl⟩
    · rcases le_total s i with l|l
      · exact Or.inl (Or.inl ⟨s,⟨bs.1,l⟩,rfl⟩)
      · exact Or.inr (Or.inl ⟨s,⟨l,bs.2⟩,rfl⟩)
    · rcases le_total s j with l|l
      · exact Or.inl (Or.inr ⟨s,⟨bs.1,l⟩,rfl⟩)
      · exact Or.inr (Or.inr ⟨s,⟨l,bs.2⟩,rfl⟩)
  have meet (s r : ℝ) (hs : s ∈ Icc 0 b) (hr : r ∈ Icc 0 d) (e : f s = g r) :
      (s = 0 ∧ r = 0) ∨ (s = b ∧ r = d) := by
    have hm : f s ∈ ({p,q} : Set ℂ) := by
      rw [← inter]
      exact ⟨⟨s,hs,rfl⟩,r,hr,e.symm⟩
    rcases (show f s = p ∨ f s = q from hm) with h|h
    · exact Or.inl ⟨fi hs ⟨le_rfl,hb.le⟩ (h.trans fp.symm),
        gi hr ⟨le_rfl,hd.le⟩ (e.symm.trans (h.trans gp.symm))⟩
    · exact Or.inr ⟨fi hs ⟨hb.le,le_rfl⟩ (h.trans fq.symm),
        gi hr ⟨hd.le,le_rfl⟩ (e.symm.trans (h.trans gq.symm))⟩
  obtain ⟨z,hz,hu,hv⟩ := isPreconnected_closed_iff.mp hc U V cu cv cov
    ⟨p,hp,Or.inl ⟨0,⟨le_rfl,hi.1⟩,fp⟩⟩ ⟨q,hq,Or.inl ⟨b,⟨hi.2,le_rfl⟩,fq⟩⟩
  rcases hu with ⟨s,bs,rfl⟩|⟨s,bs,rfl⟩ <;> rcases hv with ⟨r,br,e⟩|⟨r,br,e⟩
  · have := fi (by grind : r ∈ Icc 0 b) (by grind : s ∈ Icc 0 b) e
    exact hx ((show s = i by grind) ▸ hz)
  · have := meet s r (by grind) (by grind) e.symm
    grind
  · have := meet r s (by grind) (by grind) e
    grind
  · have := gi (by grind : r ∈ Icc 0 d) (by grind : s ∈ Icc 0 d) e
    exact hy ((show s = j by grind) ▸ hz)

private theorem ray_dist (a b : ℝ) :
    dist (ray a) (ray b) = 2 * Real.sin (|a-b|/2) ∨ π < |a-b| := by
  rcases le_or_gt |a-b| π with h|h
  · left
    have e : ray a = ray (a-b) * ray b := by
      rw [← show ray (a-b+b) = ray (a-b) * ray b by simp [ray],sub_add_cancel]
    rw [dist_eq_norm,e,← sub_one_mul,norm_mul,ray_norm,mul_one,ray,Circle.coe_exp,
      mul_comm,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity : 0 ≤ |a-b|/2)
      (by linarith [pi_pos])
    rcases le_total 0 (a-b) with l|l
    · rw [abs_of_nonneg l] at hs ⊢
      rw [abs_of_nonneg hs]
    · rw [abs_of_nonpos l,neg_div,Real.sin_neg] at hs ⊢
      rw [abs_of_nonpos (by linarith : Real.sin ((a-b)/2) ≤ 0)]
  · exact Or.inr h

private theorem short_path {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ S : Set ℂ, IsPreconnected S ∧ u ∈ S ∧ v ∈ S ∧ S ⊆ sphere 0 1 ∧
      ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ dist u v := by
  let a := (v/u).arg
  let r := fun x => ray x * u
  have e : r a = v := by
    have nz : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
    have eq : ray a = v/u := by
      simpa [a,ray,Circle.coe_exp,norm_div,hu,hv] using Complex.norm_mul_exp_arg_mul_I (v/u)
    exact (congrArg (· * u) eq).trans (div_mul_cancel₀ _ nz)
  have r0 : r 0 = u := by simp [r]
  have rd (s t : ℝ) : dist (r s) (r t) = dist (ray s) (ray t) := by
    simp [r,dist_eq_norm,← sub_mul,hu]
  refine ⟨r '' uIcc 0 a,isPreconnected_uIcc.image _ (ray_cont.mul continuous_const).continuousOn,
    ⟨0,left_mem_uIcc,r0⟩,⟨a,right_mem_uIcc,e⟩,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    simp [r,hu]
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have h := Real.dist_le_of_mem_uIcc hx hy
    simp only [Real.dist_eq] at h
    have ha : |0-a| ≤ π := by simpa [a] using Complex.abs_arg_le_pi (v/u)
    rw [rd,← e,← r0,rd,(ray_dist x y).resolve_right (not_lt_of_ge (h.trans ha)),
      (ray_dist 0 a).resolve_right (not_lt_of_ge ha)]
    exact mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [abs_nonneg (x-y),pi_pos]) (by linarith) (by linarith)) (by norm_num)

theorem traversal (G : Set ℂ) (f : ℂ → ℂ) (δ k : ℝ)
    (hf : ContinuousOn f (sphere 0 1)) (onto : f '' sphere 0 1 = G)
    (move : ∀ u ∈ sphere (0 : ℂ) 1, dist (f u) u ≤ δ)
    (A B : Set ℂ) (p q : ℂ) (hG : G = A ∪ B) (j : arcPair A B p q)
    (hA : k * diam G ≤ diam A) (hB : k * diam G ≤ diam B) :
    k * diam G - 4*δ ≤ dist p q := by
  have pq : p ∈ G ∧ q ∈ G := by
    obtain ⟨b,_,g,_,hb,_,_,_,_,_,_,gp,gq,_,_,rfl,_⟩ := j
    rw [hG]
    exact ⟨Or.inl ⟨0,⟨le_rfl,hb.le⟩,gp⟩, Or.inl ⟨b,⟨hb.le,le_rfl⟩,gq⟩⟩
  rw [← onto] at pq
  obtain ⟨⟨u,hu,rfl⟩,v,hv,rfl⟩ := pq
  obtain ⟨S,hS,su,sv,sub,bound⟩ := short_path
    (show ‖u‖ = 1 by simpa using hu) (show ‖v‖ = 1 by simpa using hv)
  have arc := full_arc j (hS.image f (hf.mono sub)) (mem_image_of_mem f su)
    (mem_image_of_mem f sv) ((image_mono sub).trans (onto.trans hG).subset)
  have le (T : Set ℂ) (hs : T ⊆ f '' S) : diam T ≤ dist (f u) (f v) + 4*δ := by
    have dn := (dist_nonneg (x := f u) (y := u)).trans (move u hu)
    apply diam_le_of_forall_dist_le (by positivity)
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := hs hx
    obtain ⟨b,hb,rfl⟩ := hs hy
    linarith [dist_triangle4 (f a) a b (f b),bound a ha b hb,move a (sub ha),
      move b (sub hb),dist_comm (f b) b,dist_triangle4 u (f u) (f v) v,
      move u hu,move v hv,dist_comm (f u) u]
  rcases arc with l|l
  · linarith [le A l]
  · linarith [le B l]
end LyubichPinching
