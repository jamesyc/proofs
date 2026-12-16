module
public import Pivot.Chain.Scene

/-!
# Size induction on the original chain

After removing parallel choices, the internal-exit and binary cases
are settled independently of the host constructions. For the remaining
case choose the largest predecessor of the first position (§3.3,
formula (1)). Theorem `line_from_clocks` in `Assembly` supplies both
inputs to `line_from_steps` from the constructions of §§4–10.
-/
@[expose] public section
namespace Pivot
open Line

theorem bounded_max {α : Type} (f : α → Nat) (P : α → Prop)
    (exists_ : ∃ x, P x) (n : Nat) (bound : ∀ x, P x → f x ≤ n) :
    ∃ x, P x ∧ ∀ y, P y → f y ≤ f x := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := exists_
    exact ⟨x,hx,fun y hy => Nat.le_trans (bound y hy) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases top : ∃ x, P x ∧ f x = n+1
    · obtain ⟨x,hx,h⟩ := top
      exact ⟨x,hx,fun y hy => h.symm ▸ bound y hy⟩
    · apply ih
      intro x hx
      have b := bound x hx
      have l : f x ≠ n+1 := fun e => top ⟨x,hx,e⟩
      omega

def HostStep : Prop := ∀ {k m : Nat}, ∀ S : Scene k m,
  (∀ j, j < k+1+m → H j) → S.layout.Hosts

def PredecessorStep : Prop := ∀ {n : Nat} (C : Chain n) (hn : 2 < n),
  (∀ j, j < n → H j) → C.Simple → ¬ InternalExit C.net →
  (∀ i : Fin n, i.val = 0 ∨ i.val+1=n → ¬ Binary C.net C.left C.right i) →
  ¬ Hamilton C.Valid Flip C.left C.right →
  ∃ D : Chain n, D.Simple ∧ ¬ InternalExit D.net ∧
    ¬ Binary D.net D.left D.right ⟨0,by omega⟩ ∧
    (∀ i : Fin n, i.val+1=n → ∀ a ∈ D.labels i, D.head i a ≠ some ⟨0,by omega⟩) ∧
    (∃ i : Fin n, 1<i.val ∧ ∃ a ∈ D.labels i, D.head i a=some ⟨0,by omega⟩) ∧
    ¬ Hamilton D.Valid Flip D.left D.right

theorem at_predecessor (host : HostStep) {n : Nat} (C : Chain n) (hn : 2 < n)
    (h : ∀ j, j < n → H j) (simple : C.Simple) (noExit : ¬ InternalExit C.net)
    (wide : ¬ Binary C.net C.left C.right ⟨0,by omega⟩)
    (endFree : ∀ i : Fin n, i.val+1=n → ∀ a ∈ C.labels i, C.head i a ≠ some ⟨0,by omega⟩)
    (pred : ∃ i : Fin n, 1<i.val ∧ ∃ a ∈ C.labels i, C.head i a=some ⟨0,by omega⟩) :
    Hamilton C.Valid Flip C.left C.right := by
  let P := fun i : Fin n => 1<i.val ∧ ∃ a ∈ C.labels i, C.head i a=some ⟨0,by omega⟩
  obtain ⟨i,⟨hi,a,ha,ea⟩,maximal⟩ := bounded_max Fin.val P pred n
    (fun j _ => Nat.le_of_lt j.isLt)
  have nonfinal : i.val + 1 ≠ n := fun e => endFree i e a ha ea
  suffices ∀ k m, k + 1 + m = n → i.val = k → Hamilton C.Valid Flip C.left C.right from
    this i.val (n-(i.val+1)) (by omega) rfl
  intro k m eq ik
  subst n
  have ii : i = (Fin.last k).castAdd m := Fin.ext ik
  subst i
  have hk : 2 ≤ k := by simp only [Fin.val_castAdd,Fin.val_last] at hi; omega
  have hm : 0 < m := by simp only [Fin.val_castAdd,Fin.val_last] at nonfinal; omega
  have mx : ∀ j : Fin m, ∀ b ∈ C.labels (j.natAdd (k+1)),
      C.head (j.natAdd (k+1)) b ≠ some ((0 : Fin (k+1)).castAdd m) := by
    intro j b mb eb
    have hm' := maximal (j.natAdd (k+1))
      ⟨by simp only [Fin.val_natAdd]; omega,b,mb,eb⟩
    simp only [Fin.val_natAdd,Fin.val_castAdd,Fin.val_last] at hm'
    omega
  let S : Scene k m := ⟨C,hk,hm,simple,noExit,wide,a,ha,ea,mx⟩
  exact S.assemble h (host S h)

theorem line_from_steps (pred : PredecessorStep) (host : HostStep) : LineTheorem := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n ≤ 2
    · exact small_line n hn
    apply Chain.simple_reduction
    intro C simple
    apply Classical.byContradiction
    intro failed
    have no : ¬InternalExit C.net := fun e => failed (internal_exit C ih e)
    have nb : ∀ i : Fin n, i.val = 0 ∨ i.val+1=n → ¬ Binary C.net C.left C.right i :=
      fun i endpt b => failed (binary C (by omega) ih ⟨i,endpt,b⟩)
    obtain ⟨D,s,t,w,e,p,f⟩ := pred C (by omega) ih simple no nb failed
    exact f (at_predecessor host D (by omega) ih s t w e p)

end Pivot
