module
public import Pivot.Chain.BlueLoop

/-! # A marked cycle avoiding the ordinary right state -/
@[expose] public section
namespace Pivot.Wall
open Line
noncomputable section
variable {k m : Nat} (W : Wall k m)

abbrev baseArc (z : State (k+1)) := W.M.Valid z ∧ W.cut (z ∘ Fin.castAdd 1)
abbrev rowAt (a : Nat) := addLast W.l a
abbrev topAt (a : Nat) := addLast W.v a

theorem C_as_last : W.C = addLast W.u W.f := (addLast_eta W.C).symm

theorem arc_tag {y : State k} {a}
    (t : Tagged (Sheet W.cut W.Opt) (StripAdj Flip) (W.v,W.f) (y,W.f)
      (W.l,a) (W.l,W.d)) :
    Tagged W.baseArc Flip (W.topAt W.f) (addLast y W.f) (W.rowAt a) W.L := by
  have lift : ∀ x b z c,
      Marked (Sheet W.cut W.Opt) (StripAdj Flip) (W.v,W.f) (y,W.f) (x,b) (z,c) →
      Marked W.baseArc Flip (W.topAt W.f) (addLast y W.f) (addLast x b) (addLast z c) := by
    intro x b z c p
    refine Detour.imageMark p (fun z => addLast z.1 z.2) ?_ ?_ ?_
    · rintro ⟨i,a⟩ _ ⟨j,b⟩ _ eq
      exact Prod.ext (addLast_inj eq).1 (addLast_inj eq).2
    · rintro ⟨i,a⟩ _ ⟨j,b⟩ _ edge; exact addLast_flip edge
    · intro q
      constructor
      · rintro ⟨hq,d⟩
        exact ⟨(q ∘ Fin.castAdd 1,q (Fin.last k)),⟨d,(mem_options _).mpr
          (by rw [addLast_eta]; exact hq)⟩,addLast_eta _⟩
      · rintro ⟨⟨i,a⟩,⟨d,ha⟩,rfl⟩
        have eq : addLast i a ∘ Fin.castAdd 1 = i := funext fun j => addLast_low _ _ _
        exact ⟨(mem_options _).mp ha,by rw [eq]; exact d⟩
  rcases t with p | p
  · have p' := lift _ _ _ _ p
    rw [W.left_as_last] at p'
    exact .inl p'
  · have p' := lift _ _ _ _ p
    rw [W.left_as_last] at p'
    exact .inr p'

theorem arc_iff (z) : W.baseArc z ∨ z = W.C ↔ W.Before z := by
  constructor
  · rintro (⟨h,c⟩ | rfl)
    · refine ⟨h,?_⟩
      intro e
      subst z
      exact c.2 (funext fun i => W.R_low _ (by simp))
    · refine ⟨(to_full W.M (W.h _ (by omega)) (W.innerL _) W.innerA
        (fun _ => W.P.diff _)).ends.2,?_⟩
      intro e
      exact W.ef ((congrFun e (Fin.last k)).trans W.R_last).symm
  · rintro ⟨h,nr⟩
    let x := z ∘ Fin.castAdd 1
    let a := z (Fin.last k)
    have eq : addLast x a = z := addLast_eta z
    have hv : W.M.Valid (addLast x a) := by rw [eq]; exact h
    by_cases same : x = W.u
    · rw [same] at hv eq
      rcases W.pure ((mem_options _).mpr hv) with e | e
      · exact False.elim (nr (by rw [← eq,e,← W.right_as_last]))
      · exact .inr (by rw [← eq,e,← W.C_as_last])
    · exact .inl ⟨h,((terminal_valid _ _ _).mp hv).1,same⟩

theorem beforePath (jump : HasJump W.G) :
    ∃ a, (a = W.f ∨ a = W.e) ∧ Hamilton W.Before Flip (W.rowAt a) W.L := by
  obtain ⟨w,wu,order⟩ := W.lowOrder jump
  obtain ⟨y,hy,ne,ay⟩ := W.secondLive jump
  have labels : ∀ x, W.cut x → W.f ∈ W.Opt x ∧ W.e ∈ W.Opt x :=
    fun x hx => ⟨(W.option_iff (.inr rfl)).mpr hx.1,(W.option_iff (.inl rfl)).mpr hx.1⟩
  have atL : Options W.cut W.Opt W.f W.e (W.l,W.d) :=
    ⟨⟨W.live W.labelD (Ne.symm W.el) (Ne.symm W.fd),W.labelD⟩,Ne.symm W.fd,Ne.symm W.el⟩
  obtain ⟨a,ha,p⟩ := order.markRails Flip.symm (Ne.symm W.ef)
    labels W.connected atL hy ne ay
  have tag := W.arc_tag p
  have ds : ∀ z, W.baseArc z → z = W.C → False := by
    rintro _ h rfl
    exact h.2.2 rfl
  have first : Flip (addLast w W.f) W.C := by
    rw [W.C_as_last]
    exact addLast_flip (.inl ⟨wu.symm,rfl⟩)
  have second : Flip W.C (W.topAt W.f) := by
    rw [W.C_as_last]
    exact addLast_flip (.inl ⟨W.atFirst,rfl⟩)
  have all := (tag.join (Hamilton.singleton W.C Flip) ds first).congr W.arc_iff
  exact ⟨_,ha,all.close Flip.symm second⟩

end
end Pivot.Wall
