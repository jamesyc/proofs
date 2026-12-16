module
public import Pivot.Local.SingleImage
public import Pivot.Local.ColourOrder

/-!
# Coordinates of the interior between the two ends

Promote the terminal vertex, then the first vertex. In the resulting
interior line a blue exit leads to the terminal, a red exit to the
first vertex. Literal labels, including parallel exits, are retained.
-/
@[expose] public section
namespace Pivot
namespace Split

theorem outside_some_iff {A B V : Type} (D : Split A B V) {v : Option V} {j : B} :
    D.outside v = some j ↔ v = some (D.hi j) := by
  constructor
  · intro h
    cases v with
    | none => contradiction
    | some v =>
      rcases D.onto v with ⟨a,rfl⟩|⟨i,rfl⟩
      · rw [D.outside_lo] at h; contradiction
      · rw [D.outside_hi] at h; rw [Option.some.inj h]
  · rintro rfl; exact D.outside_hi _

end Split
namespace ClockFrame
open Line

variable {n m : Nat} (P : ClockFrame (n+1) m) {w : Nat} {y : State m}
    {f : Fin (n+2)}

def middle (_P : ClockFrame (n+1) m) (i : Fin n) : Fin (n+2) := i.succ.castAdd 1

def slice (x : State (n+2)) : State n := x ∘ P.middle

def borderL := P.L ∘ Fin.castAdd 1
def borderR := P.R ∘ Fin.castAdd 1
def innerL := P.slice P.L
def innerR := P.slice P.R

noncomputable def board := (P.net P.X).exterior (terminal (n+1))
noncomputable def mids := P.board.exterior (removeFirst n)

def dye (i : Fin n) (a : Nat) := P.board.head i.succ a = none

def pack (z : State n) (a : Nat) := addLast (addFirst a z) P.e

theorem midIndex (i : Fin n) : (P.middle i).val = i.val+1 := rfl

theorem isMiddle {j : Fin (n+2)} (pos : 0 < j.val) (lt : j.val < n+1) :
    ∃ i : Fin n, j = P.middle i :=
  ⟨⟨j.val-1,by omega⟩,Fin.ext (by simp [middle];omega)⟩

theorem board_left : Left P.board P.borderL := terminal_left_prefix _ (P.intL P.X)
theorem board_right : Right P.board P.borderR := terminal_full _ (P.intR P.X)
theorem inner_left : Left P.mids P.innerL := remove_first_left _ P.board_left
theorem inner_right : Right P.mids P.innerR := rightTail _ P.board_right

theorem inner_diff (i : Fin n) : P.innerL i ≠ P.innerR i := by
  intro eq
  exact left_right_ne (by omega : 1 < n+2)
    (((P.intL P.X (P.middle i)).2.symm.trans
      (congrArg ((P.net P.X).head (P.middle i)) eq)).trans (P.intR _ _).2)

theorem inner_path (h : H n) : Hamilton P.mids.Valid Flip P.innerL P.innerR :=
  to_full _ h P.inner_left P.inner_right P.inner_diff

theorem midHead {i j : Fin n} {a : Nat} :
    P.mids.head i a = some j ↔
      P.G.head (P.D.lo (P.middle i)) a = some (P.D.lo (P.middle j)) := by
  change (removeFirst n).outside ((terminal (n+1)).outside
    ((P.net P.X).head (P.middle i) a)) = some j ↔ _
  rw [Split.outside_some_iff,Split.outside_some_iff]
  change (P.net P.X).head (P.middle i) a = some (P.middle j) ↔ _
  constructor
  · intro h
    rcases P.projectedHead h with h|⟨s,_,e⟩
    · exact h
    · rw [P.destX] at e
      have eq := congrArg Fin.val (Option.some.inj e)
      simp only [Fin.val_last,midIndex] at eq
      omega
  · exact P.headInside

theorem innerNoJump (simple : P.SimpleLast) : ¬ HasJump P.mids := by
  rintro ⟨i,j,lt,a,mem,e⟩
  exact P.noJumpInside simple (P.middle i) (P.middle j) (by simp only [midIndex];omega)
    a mem (P.midHead.mp e)

theorem innerSingle (thin : P.Slim w) : SingleForward P.mids P.innerR := by
  intro i hi a mem e
  let j : Fin n := ⟨i.val+1,hi⟩
  have eq : rightHead i = some j := by simp [rightHead,hi,j]
  have ea := P.midHead (i := i) (j := j) (a := a) |>.mp (e.trans eq)
  have eb := P.midHead (i := i) (j := j) (a := P.innerR i) |>.mp
    ((P.inner_right _).2.trans eq)
  have nz : P.D.lo (P.middle i) ≠ P.root := by
    intro h
    have en := congrArg Fin.val h
    simp [D,middle,root] at en
  exact P.noAlias thin nz mem (P.inner_right i).1 (ea.trans eb.symm)

theorem redLeft (hn : 0 < n) : ¬ P.dye ⟨0,hn⟩ (P.innerL ⟨0,hn⟩) := by
  let j : Fin n := ⟨0,hn⟩
  change P.board.head j.succ (P.borderL j.succ) ≠ none
  rw [(P.board_left _).2]
  simp [leftHead]

theorem innerExtra (inside : P.InternalCross) :
    ∃ i a, P.dye i a ∧ Exit P.mids i a ∧ a ≠ P.innerL i ∧ a ≠ P.innerR i := by
  obtain ⟨s,hs,lt,a,e⟩ := inside
  obtain ⟨i,rfl⟩ := P.isMiddle hs lt
  have blue : P.dye i a := by
    change (terminal (n+1)).outside ((P.net P.X).head (P.middle i) a) = none
    rw [P.crossX e]
    exact (terminal (n+1)).outside_lo 0
  have exit : Exit P.mids i a := by
    refine ⟨e.1,?_⟩
    change (removeFirst n).outside (P.board.head i.succ a) = none
    rw [show P.board.head i.succ a = none from blue]; rfl
  refine ⟨i,a,blue,exit,?_,?_⟩
  · intro h
    have d := P.crossX e
    rw [h,show P.innerL i = P.L (P.middle i) from rfl,(P.intL _ _).2] at d
    simp [leftHead,middle,Fin.ext_iff] at d
    omega
  · intro h
    obtain ⟨_,j,hi⟩ := e
    let t := P.D.lo (P.middle i)
    have tb : t.val+1<n+2+m := by simp [t,D,middle];omega
    have eq : P.innerR i = P.c t := by
      change P.R (P.middle i) = P.c t
      unfold R turn
      rw [ite_eq_right (by omega)]
      rfl
    change P.G.head t a = some (P.D.hi j) at hi
    rw [h,eq,(P.forward _ tb).2] at hi
    simp [rightHead,tb,Fin.ext_iff] at hi
    simp [t,D,middle] at hi
    omega

theorem pack_front (z : State n) (a : Nat) : P.pack z a 0 = a :=
  (addLast_low (addFirst a z) P.e 0).trans (addFirst_zero _ _)

theorem pack_inner (z : State n) (a : Nat) (i : Fin n) : P.pack z a (P.middle i) = z i :=
  (addLast_low (addFirst a z) P.e i.succ).trans (addFirst_succ _ _ _)

theorem pack_last (z : State n) (a : Nat) : P.pack z a (Fin.last (n+1)) = P.e :=
  addLast_high _ _

theorem pack_eta (x : State (n+2)) :
    P.pack (P.slice x) (x 0) = P.force x := by
  have eq : addFirst (x 0) (P.slice x) = x ∘ Fin.castAdd 1 := addFirst_eta (x ∘ Fin.castAdd 1)
  rw [pack,eq,P.forceAsLast]

theorem pack_down {x : State (n+2)} (dx : P.Down P.X x) :
    P.pack (P.slice x) (x 0) = x := by
  rw [P.pack_eta,← P.forceAsLast,← dx.2,addLast_eta]

theorem pack_right : P.pack P.innerR (P.R 0) = P.R := by
  change P.pack (P.slice P.R) (P.R 0) = _
  rw [P.pack_eta,← P.forceAsLast,← P.Rlast,addLast_eta]

theorem pack_inj {x z : State n} {a b : Nat} (e : P.pack x a = P.pack z b) :
    x = z ∧ a = b :=
  let h := addFirst_inj (addLast_inj e).1
  ⟨h.2,h.1⟩

theorem pack_step {x z : State n} {a b : Nat} (e : StripAdj Flip (x,a) (z,b)) :
    Flip (P.pack x a) (P.pack z b) := by
  apply addLast_flip
  refine .inl ⟨?_,rfl⟩
  change (Flip x z ∧ a = b) ∨ (x = z ∧ a ≠ b) at e
  rcases e with ⟨h,rfl⟩|⟨rfl,h⟩
  · exact rest_flip _ h
  · exact first_flip _ h

theorem pack_valid (z : State n) (a : Nat) :
    P.Down P.X (P.pack z a) ↔ P.board.Valid (addFirst a z) := by
  have h := terminal_right _ (P.intR P.X) (addFirst a z)
  rw [P.Rlast] at h
  exact (and_iff_left (P.pack_last z a)).trans h

theorem validSlice {x : State (n+2)} (hx : P.Down P.X x) : P.mids.Valid (P.slice x) := by
  have h := (P.pack_valid (P.slice x) (x 0)).mp (by rw [P.pack_down hx]; exact hx)
  exact ((first_head_eq _ _).mp h).1

end ClockFrame
end Pivot

