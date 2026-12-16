module
public import Pivot.Chain.Wall

/-! # The part avoiding the internal exit on a jump-free line -/
@[expose] public section
namespace Pivot.Wall
open Line
noncomputable section
variable {k m : Nat} (W : Wall k m)

abbrev Skirt (x : State (k+1+(m+1))) := W.G.Valid x ∧ x W.t ≠ W.e ∧ x ≠ W.P.E
abbrev Tied (x : State (k+1+(m+1))) := W.Skirt x ∧ x 0 = W.P.a

theorem e_not_c : W.e ≠ W.P.c W.t := W.ef
theorem t_ne : W.t ≠ W.endPt := by
  intro eq
  have q := congrArg Fin.val eq
  simp at q; omega

theorem right_t : W.right W.t = W.f :=
  W.P.ray_before _ _ (by simp; omega)

theorem E_t : W.P.E W.t = W.f := by
  rw [Ring.E,firstBreak,ite_eq_right (by simp [Nat.ne_of_gt W.kpos])]
  rfl

theorem right_valid : W.G.Valid W.right :=
  ⟨fun _ => (W.trueRight _).1,
   fun i => partial_right W.G W.trueRight (d := 0) (fun _ _ => rfl) i (Nat.zero_le _)⟩

theorem right_first : W.right 0 ≠ W.P.a := Ne.symm (W.sep 0)

theorem right_skirt : W.Skirt W.right := by
  refine ⟨W.right_valid,by rw [W.right_t]; exact Ne.symm W.ef,?_⟩
  intro eq
  apply W.right_first
  rw [eq]
  rfl

theorem single : SingleForward W.G W.right :=
  fun i _ a m e => W.simple i a _ m (W.trueRight i).1 (e.trans (W.trueRight _).2.symm)

theorem onlyRightOfOutside (nj : ¬ HasJump W.G) {x} (hx : W.Skirt x)
    (ne : x 0 ≠ W.P.a) : x = W.right := by
  apply Classical.byContradiction
  intro notRight
  obtain ⟨i,p⟩ := departure notRight
  have ex := departure_exit W.G W.trueRight nj W.single hx.1 p
  by_cases z : i = 0
  · subst i
    exact ne (W.simple 0 _ _ ex.1 W.L_exit.1 (ex.2.trans W.L_exit.2.symm))
  by_cases b : i = W.endPt
  · subst i
    have ee : W.G.head W.endPt (W.right W.endPt) = none :=
      (W.trueRight W.endPt).2.trans (by rw [last_eq]; simp [rightHead]; omega)
    exact p.2 (W.simple _ _ _ ex.1 (W.trueRight _).1 (ex.2.trans ee.symm))
  have nz : i.val ≠ 0 := fun e => z (Fin.ext e)
  have nb : i.val ≠ k+1+m := fun e => b (Fin.ext e)
  have t : i = W.t := Fin.ext (W.sole i _ ⟨by omega,by omega,ex⟩)
  subst i
  exact hx.2.1 (W.simple _ _ _ ex.1 W.internal.1 (ex.2.trans W.internal.2.symm))

theorem tied :
    Hamilton W.Tied Flip W.P.l (addFirst W.P.a (W.P.rayTail W.a)) := by
  let Q := W.P.erase W.t W.e W.el W.e_not_c
  have he : Q.LastExit W.a := ⟨(W.P.erase_mem _ _).mpr
    ⟨W.terminal.1,fun e => (W.t_ne e.symm).elim⟩,W.terminal.2⟩
  obtain ⟨ma,na,nb,head⟩ := Q.terminal_copy he
  have path := Q.base.omit_right (W.h _ (by omega)) ma na nb head
  have en : Chain.set Q.base.right Q.last W.a = Q.rayTail W.a := (Q.rayTail_eq _).symm
  rw [en] at path
  have init : addFirst Q.a Q.base.left = W.P.l := Q.left_eq
  rw [← init]
  refine path.map (addFirst Q.a) (fun _ _ _ _ e => (addFirst_inj e).2)
    (fun _ _ _ _ => rest_flip _) ?_
  intro z
  constructor
  · rintro ⟨⟨hz,nz,ne⟩,first⟩
    have et : addFirst Q.a (z ∘ Fin.succ) = z := by
      have eq : z 0 = Q.a := first
      rw [← eq,addFirst_eta]
    have qz : Q.G.Valid z := (W.P.erase_valid _).mpr ⟨hz,nz⟩
    refine ⟨_,⟨(first_valid Q.G Q.exit_a _).mp (by rw [et]; exact qz),?_⟩,et⟩
    intro eq
    apply ne
    exact et.symm.trans ((congrArg (addFirst Q.a) eq).trans Q.break_eq)
  · rintro ⟨y,⟨hy,ne⟩,rfl⟩
    have qz := (first_valid Q.G Q.exit_a _).mpr hy
    have hz := (W.P.erase_valid _).mp qz
    refine ⟨⟨hz.1,hz.2,?_⟩,addFirst_zero _ _⟩
    intro eq
    exact ne (addFirst_inj (eq.trans Q.break_eq.symm)).2

theorem outsidePath (nj : ¬ HasJump W.G) : Hamilton W.Skirt Flip W.P.l W.right := by
  have edge := first_flip (W.P.rayTail W.a) (Ne.symm W.right_first)
  have e : addFirst (W.right 0) (W.P.rayTail W.a) = W.right := addFirst_eta _
  rw [e] at edge
  apply (W.tied.join (Hamilton.singleton W.right Flip)
    (by rintro _ h rfl; exact W.right_first h.2) edge).congr
  intro z
  constructor
  · rintro (hz|rfl)
    · exact hz.1
    · exact W.right_skirt
  · intro hz
    by_cases eq : z 0 = W.P.a
    · exact .inl ⟨hz,eq⟩
    · exact .inr (W.onlyRightOfOutside nj hz eq)

end
end Pivot.Wall
