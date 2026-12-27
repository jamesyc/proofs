module
public import LyubichPinching.Lift

@[expose] public section
noncomputable section
open Set Real Metric
namespace LyubichPinching

variable {t : ℝ}

theorem jordan (ht : 0 < t) (hp : t < π) : splitJordan (H t) (C t) 1 (ray t) := by
  have hs : 0 < stop t := by unfold stop; linarith
  have hd : 0 < 2*π-t := by linarith
  have f0 : hair t 0 = 1 := by simp [hair, lift_start ht]
  have f1 : hair t (stop t) = ray t := by simp [hair, lift_end ht hp]
  have g0 : rest 0 = 1 := by simp [rest]
  have g1 : rest (2*π-t) = ray t := by simp [rest]
  have hc := cont_lift ht hp
  refine ⟨stop t, 2*π-t, hair t, rest, fun x => (lift t x).1, fun x => 2*π-x,
    hs, hd, ?_, ?_, ?_, ?_, ?_, f0, f1, g0, g1, rfl, rfl, ?_,
    hc.fst.continuousOn, by fun_prop, ?_, ?_, ?_⟩
  · intro h
    have := ray_inj (a := 0) (b := t) ⟨le_rfl, by linarith⟩ ⟨ht.le, by linarith⟩
      (ray_zero.trans h)
    linarith
  · exact ((Complex.continuous_ofReal.comp hc.snd.rexp).mul
      (ray_cont.comp hc.fst)).continuousOn
  · exact (ray_cont.comp (show Continuous (fun x : ℝ => 2*π-x) by fun_prop)).continuousOn
  · intro x hx y hy he
    have e := congrArg norm he
    simp only [hair, norm_polar, Real.exp_injective.eq_iff] at e
    apply lift_inj ht hp hx hy
    refine Prod.ext ?_ e
    have h₁ := (lift_bounds ht hp hx).1
    have h₂ := (lift_bounds ht hp hy).1
    unfold hair polar at he
    rw [e] at he
    exact ray_inj ⟨h₁.1, by linarith [h₁.2]⟩ ⟨h₂.1, by linarith [h₂.2]⟩
      (mul_left_cancel₀ (by simp) he)
  · intro x hx y hy he
    have h := Circle.exp_injOn_Icc (a := t) (b := 2*π) (by linarith)
      (show 2*π-x ∈ Icc t (2*π) by grind)
      (show 2*π-y ∈ Icc t (2*π) by grind) (Subtype.ext he)
    linarith
  · ext z
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,y,_,he⟩
      have e := congrArg norm he.symm
      simp [rest,hair] at e
      rcases (lift_bounds ht hp hx).2.2 e with rfl | rfl
      · exact Or.inl f0
      · exact Or.inr f1
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨⟨0,⟨le_rfl,hs.le⟩,f0⟩,0,⟨le_rfl,hd.le⟩,g0⟩
      · exact ⟨⟨_,⟨hs.le,le_rfl⟩,f1⟩,_,⟨hd.le,le_rfl⟩,g1⟩
  · intro x _
    rw [hair, norm_polar]
    rfl
  · intro x _
    simp [rest]
  · simp [lift_start ht,lift_end ht hp]

end LyubichPinching
