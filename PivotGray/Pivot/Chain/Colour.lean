module
public import Pivot.Chain.Two

/-! # The nonclosing rows of the blue class

A forward jump permits reversing the order of two consecutive positions
in the increasing rank function. It therefore gives a row distinct from
the right ray even after the first vertex is forgotten.
-/
@[expose] public section
namespace Pivot.Two
open Line
noncomputable section
variable {g : Nat} (D : Two g)

abbrev Red (p : State (g+2)) := D.G.Valid p ∧ D.V.Valid (p ∘ Fin.castAdd 1)
abbrev Blue (p : State (g+2)) := D.G.Valid p ∧ D.fixed (p ∘ Fin.castAdd 1)
abbrev Clear (p : State (g+2)) := D.G.Valid p ∧ p 0 ≠ D.P.a

theorem split (p : State (g+2)) : D.G.Valid p ↔ D.Red p ∨ D.Blue p ∨ D.Clear p := by
  constructor
  · intro hp
    have aux := (terminal_valid D.G _ _).mp (show D.G.Valid (addLast (p ∘ Fin.castAdd 1)
      (p (Fin.last (g+1)))) from (addLast_eta p).symm ▸ hp)
    rcases (terminal_partition D.G (Nat.zero_lt_succ g) _).mpr aux.1 with h | h
    · exact .inl ⟨hp,h⟩
    by_cases e : p 0 = D.P.a
    · exact .inr (.inl ⟨hp,h,e⟩)
    · exact .inr (.inr ⟨hp,e⟩)
  · rintro (h | h | h) <;> exact h.1

theorem red_not_blue {p} (hr : D.Red p) (hb : D.Blue p) : False :=
  terminal_disjoint D.G _ _ hr.2 hb.2.1

theorem red_not_clear {p} (hr : D.Red p) (hc : D.Clear p) : False :=
  hc.2 (vFirst D.G _ D.P.left D.diff D.ends hr.2)

theorem blue_not_clear {p} (hb : D.Blue p) (hc : D.Clear p) : False := hc.2 hb.2.2

theorem off_red {p} (hc : D.Clear p) :
    p (Fin.last (g+1)) = D.e ∧ D.minus (reflect (p ∘ Fin.castAdd 1)) := by
  have eq := (eitherExit D.G D.ends p hc.1).resolve_left hc.2
  have blue : D.W.Valid (p ∘ Fin.castAdd 1) := by
    have hp : D.G.Valid (addLast (p ∘ Fin.castAdd 1) (p (Fin.last (g+1)))) := by
      rw [addLast_eta]; exact hc.1
    exact ((terminal_partition D.G _ _).mpr ((terminal_valid _ _ _).mp hp).1).resolve_left
      (fun h => D.red_not_clear ⟨hc.1,h⟩ hc)
  refine ⟨eq.trans (D.P.ray_last _),mirror_valid _ blue,?_⟩
  rw [U_last,reflect,Function.comp_apply,Fin.rev_last]
  exact hc.2

def out (a : State (g+1)) := addLast (reflect a) D.e

theorem clear_iff (p : State (g+2)) :
    D.Clear p ↔ ∃ a, D.minus a ∧ D.out a = p := by
  constructor
  · intro hp
    obtain ⟨e,h⟩ := D.off_red hp
    exact ⟨_,h,by rw [out,reflect_twice,← e,addLast_eta]⟩
  · rintro ⟨a,⟨ha,ne⟩,rfl⟩
    have blue : D.W.Valid (reflect a) := by simpa only [T,mirror_twice] using mirror_valid D.T ha
    have valid := (terminal_right D.G D.right _).mpr ((terminal_partition D.G _ _).mp (.inr blue))
    rw [r,D.P.ray_last] at valid
    refine ⟨valid,?_⟩
    rw [show D.out a 0 = reflect a 0 from addLast_low _ _ (0 : Fin (g+1)),
      reflect,Function.comp_apply,Fin.rev_zero]
    rwa [D.U_last] at ne

theorem clear_lift {a b} (path : Hamilton D.minus Flip a b) :
    Hamilton D.Clear Flip (D.out a) (D.out b) := by
  refine path.map D.out ?_ (fun _ _ _ _ h => addLast_flip (.inl ⟨flip_reflect h,rfl⟩))
    D.clear_iff
  intro y _ z _ h
  have same := (addLast_inj h).1
  simpa using congrArg reflect same

private theorem increasing {n : Nat} {p : Fin n → Option (Fin n)} (f : Fin n → Nat)
    (lt : ∀ i, f i < n) (inc : ∀ i j, p i = some j → f i < f j) (i : Fin n) :
    Escapes p i := by
  suffices ∀ d, ∀ i, n - f i ≤ d → Escapes p i from this n i (by omega)
  intro d
  induction d with
  | zero =>
    intro i hi
    have := lt i
    omega
  | succ d ih =>
    intro i hi
    cases e : p i with
    | none => exact .exit e
    | some j =>
      exact .step e (ih j (by have := inc i j e; omega))

theorem third : ∃ a, D.minus a ∧ ¬ CoreEq a D.z := by
  obtain ⟨i,t,ht,b,hb,eb⟩ := D.jump
  let j : Fin (g+2) := ⟨i.val+1,by omega⟩
  have vj : j.val = i.val+1 := rfl
  have ij : i ≠ j := by omega
  let x := Chain.set (Chain.set D.r i b) j (D.P.l j)
  have xi : x i = b := (Chain.set_other _ ij _).trans (Chain.set_self _ _ _)
  have xj : x j = D.P.l j := Chain.set_self _ _ _
  have elsewhere (m) (mi : m ≠ i) (mj : m ≠ j) : x m = D.r m :=
    (Chain.set_other _ mj _).trans (Chain.set_other _ mi _)
  have hx : D.G.Valid x := by
    constructor
    · intro m
      by_cases mi : m = i
      · rw [mi,xi]; exact hb
      by_cases mj : m = j
      · rw [mj,xj]; exact (D.P.left _).1
      rw [elsewhere _ mi mj]; exact (D.right _).1
    · let rank := fun m : Fin (g+2) => if m = i then j.val else if m = j then i.val else m.val
      apply increasing rank (by intro m; unfold rank; split <;> (try split) <;> omega)
      intro m q e
      unfold Net.parent at e
      by_cases mi : m = i
      · subst m; rw [xi,eb] at e
        have eq := Option.some.inj e
        subst q
        simp [rank,show t ≠ i by omega,show t ≠ j by omega]; omega
      by_cases mj : m = j
      · subst m
        have ej : D.G.head j (x j) = some i := by
          rw [xj,(D.P.left _).2]
          simp [leftHead,vj]
        rw [ej] at e
        have eq := Option.some.inj e
        subst q
        simp [rank,Ne.symm ij,vj]
      rw [elsewhere m mi mj,(D.right m).2] at e
      have hq : m.val + 1 = q.val := by
        unfold rightHead at e
        split at e
        · exact congrArg Fin.val (Option.some.inj e)
        · contradiction
      simp only [rank,ite_eq_right mi,ite_eq_right mj]
      split <;> (try split) <;> omega
  have nx : x 0 ≠ D.P.a := by
    by_cases he : 0 = i
    · subst i
      rw [xi]
      intro eq
      rw [eq,D.P.exit_a.2] at eb
      contradiction
    · rw [elsewhere 0 he (by intro eq; have h := congrArg Fin.val eq; exact Nat.succ_ne_zero _ h.symm)]; exact Ne.symm (D.diff 0)
  have nz := (D.off_red (p := x) ⟨hx,nx⟩).2
  refine ⟨_,nz,?_⟩
  intro core
  let s : Fin (g+1) := ⟨j.val,by omega⟩
  have eq := core s.rev (by simp [Fin.val_rev,s]; omega)
  simp only [z,reflect,Function.comp_apply,Fin.rev_rev] at eq
  exact D.diff j (xj.symm.trans eq)

/-- In the two-blue-exit case the outermost blue exit replaces the
closing choice, so an ordinary line listing suffices. -/
theorem direct {a : Nat} (ex : Exit D.T (Fin.last g) a) :
    ∃ b, Flip D.u (reflect b) ∧ Hamilton D.minus Flip D.z b := by
  let i := Fin.last g
  let N := Line.exclude D.T i (D.U i)
  let b := Chain.set D.U i a
  have ne : a ≠ D.U i := by
    intro e
    have no := ex.2
    rw [e,(D.tc _ rfl).2] at no
    contradiction
  have left : Left N D.z := by
    intro j
    exact ⟨(exclude_mem _ _ _ _ _).mpr ⟨(D.tz _).1,by intro e; subst j; exact D.td _⟩,
      (D.tz _).2⟩
  have right' : Right N b := by
    intro j
    by_cases e : j = i
    · subst j
      rw [show b i = a from Chain.set_self _ _ _]
      exact ⟨(exclude_mem _ _ _ _ _).mpr ⟨ex.1,fun _ => ne⟩,ex.2.trans (by simp [i,rightHead])⟩
    · have hj : j.val+1 < g+1 := by simp [i,Fin.ext_iff] at e; omega
      rw [show b j = D.U j from Chain.set_other _ e _]
      exact ⟨(exclude_mem _ _ _ _ _).mpr ⟨(D.tu j hj).1,fun h => (e h).elim⟩,(D.tu j hj).2⟩
  have hn := D.pos
  have diff : ∀ j, D.z j ≠ b j := by
    intro j eq
    have l := (left j).2
    rw [eq,(right' j).2] at l
    exact left_right_ne (by omega) l.symm
  have path := to_full N (D.h _ (by omega)) left right' diff
  refine ⟨b,?_,path.congr (exclude_valid _ _ _)⟩
  have edge : Flip D.U b := ⟨i,by rw [show b i = a from Chain.set_self _ _ _]; exact Ne.symm ne,
    fun _ h => (Chain.set_other _ h _).symm⟩
  simpa only [U,reflect_twice] using flip_reflect edge

theorem option_minus (a : State (g+1)) (ha : D.minus a) :
    Flip (D.out a) (addLast (D.link (a ∘ Fin.castAdd 1)) D.e) := by
  have edge : Flip a (addLast (a ∘ Fin.castAdd 1) (D.U (Fin.last g))) := by
    conv => lhs; rw [← addLast_eta a]
    exact addLast_flip (.inr ⟨rfl,ha.2⟩)
  exact addLast_flip (.inl ⟨flip_reflect edge,rfl⟩)

end
end Pivot.Two
