module
public import Pivot.Local.Canvas
public import Pivot.Local.Colour
public import Pivot.Chain.NoJump

/-!
# The two arcs of the interior cycle

The initial arc consists exactly of assignments for which a trajectory
from the first interior vertex terminates at the right boundary. The two
extremal assignments and the active neighbours of the right state have
no immediate exit to the left boundary.
-/

@[expose] public section
namespace Pivot.ClockFrame
open Line Line.Departure

variable {n m : Nat} (P : ClockFrame (n+1) m) {w : Nat} {y : State m}
    {f : Fin (n+2)} {z : State n}

def Arch (z : State n) := z = P.innerR ∨ Region P.mids P.innerR P.dye z
def Wall := Region P.mids P.innerR (fun i a => ¬ P.dye i a)
def Clear (z : State n) := ∀ i, P.board.head i.succ (z i) ≠ some 0

theorem inner_Pos (inside : P.InternalCross) : 0 < n := by
  obtain ⟨i,hi,lt,_⟩ := inside
  omega

theorem innerPartition (h : H n) (c : P.Crossing w y f) (x : State n) :
    P.Arch x ∨ P.Wall x ↔ P.mids.Valid x := by
  unfold Arch Wall
  rw [or_assoc,partition P.inner_right (P.innerNoJump c.simple) (P.innerSingle c.slim)]
  by_cases e : x = P.innerR
  · subst x; simp [(P.inner_path h).ends.2]
  · simp [e]

theorem innerOdd (inside : P.InternalCross) : OddEdge P.mids.Valid Flip := by
  let G : Chain n := ⟨P.mids.labels,P.mids.head,P.innerL,P.innerR,
    fun i => (P.inner_left i).1,fun i => (P.inner_right i).1,
    P.inner_diff,fun i => (P.inner_left i).2,fun i => (P.inner_right i).2⟩
  apply G.triangle
  intro bare
  obtain ⟨i,a,_,e,nl,nr⟩ := P.innerExtra inside
  rcases bare i a e.1 with l|r|loop
  · exact nl l
  · exact nr r
  · have bad := e.2.symm.trans loop
    contradiction

theorem blueCycle (h : ∀ j, j ≤ n → H j) (c : P.Crossing w y f)
    (inside : P.InternalCross) :
    ∃ b p q, Corridor.Band P.Arch P.Wall Flip P.innerR b p q ∧ P.Clear b := by
  obtain ⟨j,d,col,ex,_,nr⟩ := P.innerExtra inside
  obtain ⟨i,a,p,q,ha,band⟩ := colourBand (P.inner_Pos inside) h (fun t _ => inward_rule t)
    P.inner_left P.inner_right P.inner_diff (P.innerNoJump c.simple)
    (P.redLeft _) ⟨j,d,ex,nr,col⟩
  refine ⟨_,p,q,band,?_⟩
  intro t
  by_cases eq : t = i
  · subst t; rw [Departure.middle]
    have e : P.board.head i.succ a = none := ha.2.2
    rw [e]; simp
  by_cases lt : t.val < i.val
  · rw [lower lt,show P.innerR t = P.borderR t.succ from rfl,(P.board_right _).2]
    simp [rightHead,Fin.ext_iff]
  · have it : i.val < t.val := by omega
    rw [upper it,show P.innerL t = P.borderL t.succ from rfl,(P.board_left _).2]
    simp [leftHead,Fin.ext_iff];omega

theorem rightClear : P.Clear P.innerR := by
  intro i
  rw [show P.innerR i = P.borderR i.succ from rfl,(P.board_right _).2]
  simp [rightHead,Fin.ext_iff]

theorem archNeighbour (az : P.Arch z) (e : Flip z P.innerR) : P.Clear z := by
  rcases az with rfl|⟨i,_,_,_,di,blue⟩
  · exact P.rightClear
  obtain ⟨j,_,eq⟩ := e
  have ij : i = j := Classical.byContradiction fun ne => di (eq i ne)
  subst j
  intro t
  by_cases ti : t = i
  · subst t;rw [show P.board.head i.succ (z i) = none from blue]; simp
  · rw [eq _ ti]
    exact P.rightClear _

/-- The head at the first nonordinary position determines the colour. -/
theorem firstColour (hn : 0 < n) (hz : P.mids.Valid z)
    {i : Fin n} (before : ∀ j : Fin n, j.val < i.val → z j = P.innerR j)
    (exit : Exit P.mids i (z i)) :
    P.board.dest (removeFirst n) z ⟨0,hn⟩ = none ↔ P.dye i (z i) := by
  let D := removeFirst n
  let r := P.board.fixed D z
  have ok : D.OutsideOK r := hz.2
  have all : ∀ d, ∀ j : Fin n, j.val ≤ i.val → j.val < d →
      P.board.dest D z ⟨0,hn⟩ = P.board.dest D z j := by
    intro d
    induction d with
    | zero => intro j;omega
    | succ d ih =>
      intro j le jd
      by_cases pos : 0 < j.val
      · let s : Fin n := ⟨j.val-1,by omega⟩
        have sj : s.val+1 = j.val := by simp [s];omega
        have step : r s = some (D.hi j) := by
          change P.board.head s.succ (z s) = some j.succ
          rw [before _ (by omega),show P.innerR s = P.borderR s.succ from rfl,(P.board_right s.succ).2]
          simp [rightHead,sj,Fin.ext_iff]
        exact (ih s (by omega) (by omega)).trans
          ((D.resolve_hi r ok s).trans (congrArg (D.resolve r) step))
      · have zero : j = ⟨0,hn⟩ := Fin.ext (Nat.eq_zero_of_not_pos pos)
        rw [zero]
  change P.board.dest D z ⟨0,hn⟩ = none ↔ r i = none
  rw [all n i (Nat.le_refl _) i.isLt,Net.dest,D.resolve_hi _ ok]
  cases eq : r i with
  | none => simp
  | some a =>
    rcases D.onto a with ⟨t,rfl⟩|⟨t,rfl⟩
    · simp
    · have bad : D.outside (r i) = none := exit.2
      rw [eq,D.outside_hi] at bad
      contradiction

theorem activeArch (c : P.Crossing w y f) (hn : 0 < n)
    (hz : P.mids.Valid z) : P.board.dest (removeFirst n) z ⟨0,hn⟩ = none ↔ P.Arch z := by
  by_cases e : z = P.innerR
  · subst z
    let i := lastPos n hn
    have hi : i.val+1=n := lastPos_spec hn
    have ex : Exit P.mids i (P.innerR i) :=
      ⟨(P.inner_right _).1,(P.inner_right _).2.trans (by simp [rightHead,hi])⟩
    have colour : P.dye i (P.innerR i) := by
      change P.board.head i.succ (P.borderR i.succ) = none
      rw [(P.board_right _).2]; simp [rightHead,hi]
    exact iff_of_true ((P.firstColour hn hz (fun _ _ => rfl) ex).mpr colour) (.inl rfl)
  obtain ⟨i,dep⟩ := departure e
  have exit := departure_exit _ P.inner_right (P.innerNoJump c.simple) (P.innerSingle c.slim) hz dep
  rw [P.firstColour hn hz dep.1 exit]
  constructor
  · exact fun blue => .inr ⟨i,hz,dep,exit,dep.2,blue⟩
  · rintro (rfl|⟨j,_,d,_,_,col⟩)
    · contradiction
    · have eq := dep.unique d
      subst j; exact col

theorem obstruct (c : P.Crossing w y f) (hn : 0 < n)
    {u : State (n+2)} (hu : P.Up P.X u) : ¬ P.Clear (P.slice u) := by
  intro clear
  have no : ∀ j : Fin (n+2), 0 < j.val →
      (P.net P.X).head j (u j) ≠ some 0 := by
    intro j pos
    by_cases last : j = Fin.last (n+1)
    · subst j
      obtain ⟨s,_,head⟩ := P.upBack c hu
      intro eq
      have z := Option.some.inj ((P.headInside (y := P.X) (i := Fin.last (n+1)) head).symm.trans eq)
      subst s
      exact c.noBack (by omega) _ (hu.1.1 _) head
    · obtain ⟨i,rfl⟩ := P.isMiddle pos (by simp [Fin.ext_iff] at last;omega)
      intro eq
      apply clear i
      exact (terminal (n+1)).outside_some_iff.mpr eq
  have bad : ∀ j, Escapes ((P.net P.X).parent u) j → 0 < j.val → False := by
    intro j e
    induction e with
    | @exit j eq =>
      intro pos
      rcases P.endsOnly c P.validX j _ ⟨hu.1.1 _,eq⟩ with ⟨rfl,_⟩|⟨rfl,er⟩
      · simp at pos
      · exact hu.2 (er.trans P.Rlast)
    | @step j t eq _ rec =>
      intro pos
      exact rec (Nat.pos_of_ne_zero (fun e => no j pos (eq.trans (congrArg some (Fin.ext e)))))
  exact bad (Fin.last (n+1)) (hu.1.2 _) (by simp)

end Pivot.ClockFrame

