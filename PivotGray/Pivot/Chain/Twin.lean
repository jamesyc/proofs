module
public import Pivot.Chain.Support

/-! # The marked two-position listing -/
@[expose] public section
namespace Pivot.Two
open Line
noncomputable section
variable {g : Nat} (D : Two g)

def Goal := ∃ x y, D.P.K D.e x ∧ D.P.K D.e y ∧ Marked D.G.Valid Flip D.P.l D.P.E x y

theorem start {y : State (g+1)} {a : Nat} (ok : D.G.Valid (addLast y a))
    (ne : a ≠ D.P.l (Fin.last (g+1))) :
    Hamilton D.Red Flip D.P.l (addLast D.u a) :=
  vPath D.G (Nat.zero_lt_succ g) D.P.size D.P.left D.right D.diff D.ends
    (oneEndedA (fun j hj => D.h j (by omega))) D.closing.1 D.closing.2 ok ne

theorem clear_seam {a} (ha : D.minus a) (core : CoreEq a D.z) :
    Flip (D.out a) (addLast D.x D.e) := by
  have e := D.option_minus a ha
  rw [core_iff.mp core] at e
  exact e

theorem byDirect (no : ¬ InternalExit D.T) {a} (ex : Exit D.T (Fin.last g) a) :
    D.Goal := by
  obtain ⟨b,edge,p⟩ := D.direct ex
  have clear := (D.clear_lift p).rev Flip.symm
  have blue := D.fullBlue no
  have red := D.start blue.ends.1.1 (by
    have ne := D.diff (Fin.last (g+1)); rw [r,D.P.ray_last] at ne
    exact Ne.symm ne)
  have seam := D.clear_seam p.ends.1 (fun _ _ => rfl)
  have tail := clear.markJoin blue (fun _ hc hb => D.blue_not_clear hb hc) seam
  have all := red.joinMarked tail (fun _ hr h =>
    h.elim (D.red_not_clear hr) (D.red_not_blue hr)) (addLast_flip (.inl ⟨edge,rfl⟩))
  refine ⟨_,_,D.x_clique _ (fun _ _ => rfl) clear.ends.2.1,D.x_clique' blue.ends.1.1,
    all.congr ?_⟩
  intro p
  rw [D.split]
  simp only [or_left_comm,or_comm]

theorem byResidual (cases : InternalExit D.T ∨ onlyFirst D.T) : D.Goal := by
  obtain ⟨a,b,core,notx,avoid,legal,path⟩ := nonclosingPath D.T D.pos
    (fun j hj => D.h j (by omega)) D.tz D.tu D.tc D.td
      (cases.imp_right (fun only => ⟨only,D.third⟩))
  let y := D.link (b ∘ Fin.castAdd 1)
  have hy : D.rest y := by
    refine ⟨(D.fixed_iff _).mpr ⟨_,(D.link_valid _).mp legal,rfl⟩,?_⟩
    intro eq
    exact notx (core_iff.mpr (D.link_inj eq))
  have alt : onlyFirst D.T ∨ y ≠ D.bridge := by
    refine avoid.imp_right (fun h eq => h (core_iff.mpr ?_))
    have key := D.link_inj (show D.link _ = D.link _ from eq)
    rw [key]
    funext i
    simp only [firstBreak,Function.comp_apply,Fin.val_castAdd,low,high]
  obtain ⟨w,d,edge,back⟩ := D.residualRows hy alt
  have diff : d ≠ D.P.l (Fin.last (g+1)) := by
    intro eq
    have ok := back.ends.2.1
    rw [eq] at ok
    have hw := back.ends.2.2.1.1
    have em : addLast w d ∘ Fin.castAdd 1 = w := funext fun i => addLast_low _ _ i
    rw [em] at hw
    exact terminal_disjoint D.G _ w ((terminal_left _ _ D.P.left _).mp ok) hw
  have red := D.start back.ends.2.1 diff
  have redBlue := red.join (back.rev Flip.symm)
    (fun _ hr hb => D.red_not_blue hr ⟨hb.1,hb.2.1⟩) (addLast_flip (.inl ⟨edge,rfl⟩))
  have clear := (D.clear_lift path).rev Flip.symm
  have left := redBlue.join clear (by
    rintro _ (hr | hb) hc
    · exact D.red_not_clear hr hc
    · exact D.blue_not_clear ⟨hb.1,hb.2.1⟩ hc) (Flip.symm (D.option_minus b path.ends.2))
  have pair := D.pair_path
  have marked := left.markJoin pair (by
    rintro z ((hr | hw) | hc) hp
    · exact D.red_not_blue hr ((D.blue_split _).mpr (.inr hp))
    · exact D.rest_pair hw hp
    · exact D.blue_not_clear ((D.blue_split _).mpr (.inr hp)) hc)
    (D.clear_seam path.ends.1 core)
  refine ⟨_,_,D.x_clique _ core clear.ends.2.1,D.x_clique' pair.ends.1.1,marked.congr ?_⟩
  intro p
  rw [D.split,D.blue_split]
  simp only [or_left_comm,or_comm]

theorem listing : D.Goal := by
  by_cases internal : InternalExit D.T
  · exact D.byResidual (.inl internal)
  by_cases last : ∃ a, Exit D.T (Fin.last g) a
  · obtain ⟨a,ex⟩ := last
    exact D.byDirect internal ex
  apply D.byResidual
  right
  intro i a ex
  by_cases e : i = Fin.last g
  · subst i
    exact False.elim (last ⟨a,ex⟩)
  have ne : i.val ≠ g := fun eq => e (Fin.ext eq)
  by_cases nz : 0 < i.val
  · exact False.elim (internal ⟨i,nz,by omega,a,ex⟩)
  · omega

end
end Pivot.Two
