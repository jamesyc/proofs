module
public import Pivot.Chain.Simplify
public import Pivot.Chain.InwardPair
public import Pivot.Chain.Omission
public import Pivot.Local.Departure

/-! # A full line with a single internal exit

Freeze the prefix ending at that exit. The outer line has two
distinguished full right states `A` and `B`, one using a true exit and
the other the closing edge. Inside, `R` terminates at the internal exit.
-/
@[expose] public section
namespace Pivot
open Line

structure Wall (k m : Nat) where
  P : Ring (k+1+m)
  kpos : 0 < k
  e : Nat
  a : Nat
  internal : Exit P.G ((Fin.last k).castAdd (m+1)) e
  terminal : P.LastExit a
  simple : P.Distinct
  sole : ∀ i d, InternalExitAt P.G i d → i.val = k
  cross : ∀ i j : Fin (k+1+(m+1)), i.val + 1 < j.val →
    ∀ d ∈ P.G.labels i, P.G.head i d = some j → j.val = k+1
  h : ∀ j, j ≤ k+1+(m+1) → H j

namespace Wall
noncomputable section
variable {k m : Nat} (W : Wall k m)

abbrev G : Line (k+1+(m+1)) := W.P.G
abbrev D (_ : Wall k m) := interval (k+1) (m+1)
abbrev t := W.D.lo (Fin.last k)
abbrev endPt := W.D.hi (Fin.last m)
abbrev b := W.P.c W.endPt
abbrev right := W.P.ray W.a
abbrev rows := W.G.exterior W.D
abbrev net (y : State (m+1)) := W.G.interior W.D y
abbrev X := W.P.l ∘ W.D.hi
abbrev B := W.P.c ∘ W.D.hi
abbrev A := W.right ∘ W.D.hi
abbrev L := W.P.l ∘ W.D.lo
abbrev C := W.P.c ∘ W.D.lo
abbrev R := turn (k := k+1) (m := m+1) W.P.c W.e
abbrev E := firstBreak W.L W.C
abbrev f := W.C (Fin.last k)

@[simp] theorem t_val : W.t.val = k := rfl
@[simp] theorem last_eq : W.endPt = Fin.last (k+1+m) := rfl
@[simp] theorem outA : W.A (Fin.last m) = W.a := W.P.ray_last W.a
@[simp] theorem outB : W.B (Fin.last m) = W.b := rfl
@[simp] theorem R_last : W.R (Fin.last k) = W.e := by simp [R,turn]
theorem R_low (i : Fin (k+1)) (hi : i.val < k) : W.R i = W.C i := by
  rw [R,turn,ite_eq_right (by omega)]; rfl
theorem trueRight : Right W.G W.right := by
  intro j
  by_cases hj : j.val < k+1+m
  · rw [right,W.P.ray_before _ _ hj]; exact W.P.forward _ (by omega)
  · have eq : j = Fin.last (k+1+m) := Fin.ext (by simp; omega)
    subst j; rw [right,W.P.ray_last]
    exact ⟨W.terminal.1,W.terminal.2.trans (by simp [rightHead]; omega)⟩

theorem sep (i) : W.P.l i ≠ W.right i := by
  intro e
  have eq := (W.P.left i).2
  rw [e,(W.trueRight i).2] at eq
  exact left_right_ne (by omega) eq.symm

theorem L_exit : Exit W.G 0 (W.P.l 0) := W.P.exit_a
theorem b_head : W.G.head W.endPt W.b = some 0 := W.P.close_head

theorem ef : W.e ≠ W.f := by
  intro eq
  have h := W.internal.2
  change W.G.head W.t W.e = none at h
  rw [eq,show W.f = W.P.c W.t from rfl,(W.P.forward _ (by simp; omega)).2] at h
  simp [rightHead,show k+1 < k+1+m+1 by omega] at h

theorem el : W.e ≠ W.P.l W.t := by
  intro eq
  have h := W.internal.2
  change W.G.head W.t W.e = none at h
  rw [eq,(W.P.left _).2] at h
  simp [leftHead,W.kpos] at h

theorem ab : W.a ≠ W.b := by
  intro eq
  have h := W.terminal.2
  rw [eq,b,W.last_eq,W.P.close_head] at h
  contradiction

theorem rx : Right W.rows W.A := ext_right (k := k+1) (m := m+1) W.G W.trueRight
theorem rb : Right W.rows W.B := ext_final (k := k+1) (m := m+1) W.G W.P.forward
  (final_closing (k := k+1) (m := m+1) W.G W.P.closing (Nat.zero_lt_succ k))
theorem lx : Left W.rows W.X := ext_left (k := k+1) (m := m+1) W.G W.P.left

def Y : Chain (m+1) where
  labels := W.rows.labels
  head := W.rows.head
  left := W.X
  right := W.B
  left_mem i := (W.lx i).1
  right_mem i := (W.rb i).1
  diff _ := W.P.diff _
  head_left i := (W.lx i).2
  head_right i := (W.rb i).2

theorem outerA : Right W.rows W.A := W.rx
theorem AB : W.A = Chain.set W.B (Fin.last m) W.a := by
  funext i
  by_cases e : i = Fin.last m
  · subst i; rw [outA,Chain.set_self]
  · rw [Chain.set_other _ e]
    have ne : i.val ≠ m := fun eq => e (Fin.ext eq)
    exact W.P.ray_before _ _ (by simp; omega)

theorem change : Flip W.A W.B := by
  rw [W.AB]
  exact ⟨Fin.last m,by rw [Chain.set_self,outB]; exact W.ab,
    fun _ h => Chain.set_other _ h _⟩

theorem outer : Marked W.rows.Valid Flip W.X W.B W.A W.B := by
  have ha := (W.rx (Fin.last m)).1
  have eq := (W.rx (Fin.last m)).2
  have diff := W.sep W.endPt
  change W.X (Fin.last m) ≠ W.A (Fin.last m) at diff
  rw [W.outA] at ha eq diff
  rw [W.AB]
  exact W.Y.penultimate (W.h _ (by omega)) ha (Ne.symm diff) W.ab
    ((W.rb _).2.trans eq.symm)

theorem outerReverse : Hamilton W.rows.Valid Flip W.A W.X :=
  (to_full W.rows (W.h _ (by omega)) W.lx W.rx (fun _ => W.sep _)).rev Flip.symm

theorem outerCycle : Hamilton W.rows.Valid Flip W.A W.B := by
  have ha := (W.rx (Fin.last m)).1
  have eq := (W.rx (Fin.last m)).2
  rw [W.outA] at ha eq
  have p := double_right W.rows (W.h m (by omega)) W.lx W.rb
    (fun _ => W.P.diff _) (e := W.a) ⟨ha,eq.trans (by simp [rightHead])⟩ W.ab
  have low : W.B ∘ Fin.castAdd 1 = W.A ∘ Fin.castAdd 1 := by
    funext j
    rw [W.AB,Function.comp_apply,Function.comp_apply,Chain.set_other _ (by simp [Fin.ext_iff]; omega)]
  rw [low,← W.outA,addLast_eta] at p
  exact p

theorem innerL (y) : Left (W.net y) W.L := int_left (k := k+1) (m := m+1) W.G W.P.left _
theorem innerF (y) : Forward (W.net y) W.C := int_forward (k := k+1) (m := m+1) W.G W.P.forward _
theorem innerB : Closing (W.net W.B) W.C :=
  int_close_final (k := k+1) (m := m+1) W.G W.P.forward W.P.closing (Nat.zero_lt_succ m) (Nat.zero_lt_succ k)
theorem innerR (y) : Right (W.net y) W.R :=
  int_right_exit (k := k+1) (m := m+1) W.G W.P.forward (Nat.zero_lt_succ k) W.internal _
theorem innerE (y) : Exit (W.net y) (Fin.last k) W.e := by
  refine ⟨W.internal.1,?_⟩
  change W.D.resolve _ (W.G.head W.t W.e) = none
  rw [show W.G.head W.t W.e = none from W.internal.2,Split.resolve_none]
theorem innerA : Right (W.net W.A) W.C := by
  have eq : W.right ∘ W.D.lo = W.C := by
    funext i; exact W.P.ray_before _ _ (by simp; omega)
  rw [← eq]
  exact int_right_final (k := k+1) (m := m+1) W.G W.trueRight (Nat.zero_lt_succ m)

theorem ineq (i) : W.L i ≠ W.R i := by
  intro e
  have h := (W.innerL W.A i).2
  rw [e,(W.innerR W.A i).2] at h
  exact left_right_ne (Nat.succ_lt_succ W.kpos) h.symm

theorem listing (y) : Hamilton (W.net y).Valid Flip W.L W.R :=
  to_full _ (W.h _ (by omega)) (W.innerL y) (W.innerR y) W.ineq

theorem lastER : Hamilton (W.net W.B).Valid Flip W.R W.E := by
  apply Hamilton.rev _ Flip.symm
  exact ER _ (Nat.succ_lt_succ W.kpos) (fun j hj => W.h _ (by omega))
    (W.innerL _) (W.innerR _) W.innerB (fun i hi => (W.R_low i (by omega)).symm)
    (fun _ => W.P.diff _)

theorem finalPaste : W.D.paste W.E W.B = W.P.E :=
  paste_break (k := k+1) (m := m+1) (Nat.zero_lt_succ k) W.P.l W.P.c

end
end Wall
end Pivot
