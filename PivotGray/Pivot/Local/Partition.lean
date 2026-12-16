module
public import Pivot.Local.TailBreak
public import Pivot.Chain.ExitSheet

/-!
# The two classes at a specified interior vertex

Redirecting the rejected colour gives a line with prescribed closing
step. Correct its one remaining missing step to enter the opposite
class. The position of this entry on the opposite listing is unrestricted.
-/

@[expose] public section
namespace Pivot.ClockFrame
open Line

variable {n m : Nat} (P : ClockFrame (n+1) m) (d : Fin n)

def Tone (z : State n) := P.mids.Valid z ∧ P.board.dest (removeFirst n) z d ≠ none
def Vone (z : State n) := P.mids.Valid z ∧ P.board.dest (removeFirst n) z d = none

noncomputable def redSide := P.board.redirect (removeFirst n) d (· ≠ none)
noncomputable def blueSide := P.board.redirect (removeFirst n) d (· = none)

theorem tone (z : State n) : (P.redSide d).Valid z ↔ P.Tone d z :=
  P.board.redirect_valid _ _ _ _

theorem vone (z : State n) : (P.blueSide d).Valid z ↔ P.Vone d z :=
  P.board.redirect_valid _ _ _ _

theorem toneVone (z : State n) : P.Tone d z ∨ P.Vone d z ↔ P.mids.Valid z := by
  simp only [Tone,Vone,← and_or_left]
  exact and_iff_left (Classical.em _).symm

theorem toneDisjoint (z : State n) (hz : P.Tone d z) (gz : P.Vone d z) : False :=
  hz.2 gz.2

theorem redLeftSide : Left (P.redSide d) P.innerL := by
  intro i
  refine ⟨(P.inner_left _).1,?_⟩
  have e : P.board.head i.succ (P.innerL i) = leftHead i.succ := (P.board_left _).2
  by_cases pos : 0 < i.val
  · let j : Fin n := ⟨i.val-1,by omega⟩
    have he : P.board.head i.succ (P.innerL i) = some j.succ :=
      e.trans (by simp [leftHead,j,Fin.ext_iff];omega)
    exact (P.board.redirect_hi (removeFirst n) d (· ≠ none) (i := j) (j := i) he).trans
      (by simp [leftHead,pos,j])
  · have he : P.board.head i.succ (P.innerL i) = some 0 :=
      e.trans (by simp [leftHead,Fin.ext_iff];omega)
    exact (P.board.redirect_lo (removeFirst n) d (· ≠ none) (i := 0) (j := i) he).trans
      (by simp [leftHead,pos,Split.gate])

theorem blueBackward : Backward (P.blueSide d) P.innerL := by
  intro i pos
  let j : Fin n := ⟨i.val-1,by omega⟩
  have he : P.board.head i.succ (P.innerL i) = some j.succ :=
    (P.board_left _).2.trans (by simp [leftHead,j,Fin.ext_iff];omega)
  exact ⟨(P.inner_left _).1,
    (P.board.redirect_hi (removeFirst n) d (· = none) (i := j) (j := i) he).trans
      (by simp [leftHead,pos,j])⟩

theorem sideForwardAt (test : Option (Fin 1) → Prop) :
    Forward (P.board.redirect (removeFirst n) d test) P.innerR := by
  intro i hi
  let j : Fin n := ⟨i.val+1,hi⟩
  have he : P.board.head i.succ (P.innerR i) = some j.succ :=
    (P.board_right _).2.trans (by simp [rightHead,hi,j])
  exact ⟨(P.inner_right _).1,
    (P.board.redirect_hi (removeFirst n) d test (i := j) (j := i) he).trans
      (by simp [rightHead,hi,j])⟩

theorem redReturns : ReturnsTo (P.redSide d) P.innerR d := by
  intro i hi
  have he : P.board.head i.succ (P.innerR i) = none :=
    (P.board_right _).2.trans (by simp [rightHead,hi])
  exact ⟨(P.inner_right _).1,
    (P.board.redirect_none (removeFirst n) d (· ≠ none) (j := i) he).trans
      (by simp [Split.gate])⟩

theorem blueRightSide : Right (P.blueSide d) P.innerR := by
  intro i
  by_cases hi : i.val+1<n
  · exact P.sideForwardAt d _ i hi
  · have he : P.board.head i.succ (P.innerR i) = none :=
      (P.board_right _).2.trans (by simp [rightHead,hi])
    exact ⟨(P.inner_right _).1,
      (P.board.redirect_none (removeFirst n) d (· = none) (j := i) he).trans
        (by simp [Split.gate,rightHead,hi])⟩

theorem rightDestination {z : State n} (hz : P.mids.Valid z)
    (suffix : ∀ i : Fin n, d.val ≤ i.val → z i = P.innerR i) :
    P.Vone d z := by
  refine ⟨hz,?_⟩
  let D := removeFirst n
  let q := P.board.fixed D z
  have ok : D.OutsideOK q := hz.2
  suffices ∀ t, ∀ i : Fin n, n-i.val ≤ t → d.val ≤ i.val →
      D.resolve q (some (D.hi i)) = none from this n d (by omega) (Nat.le_refl _)
  intro t
  induction t with
  | zero => intro i; omega
  | succ t rec =>
    intro i hi le
    rw [D.resolve_hi _ ok]
    change D.resolve q (P.board.head i.succ (z i)) = none
    rw [suffix _ le,show P.innerR i = P.borderR i.succ from rfl,(P.board_right _).2]
    by_cases lt : i.val+1<n
    · let j : Fin n := ⟨i.val+1,lt⟩
      rw [show rightHead i.succ = some (D.hi j) by simp [D,rightHead,lt,j]]
      exact rec j (by simp [j];omega) (by simp [j];omega)
    · simp [rightHead,lt]

theorem toBlue {z : State n} (hz : P.Tone d z) (missing : Missing P.innerR d z) :
    ∃ v, Flip z v ∧ P.Vone d v := by
  obtain ⟨i,le,rest⟩ := missing
  let x := Chain.set z i (P.innerR i)
  have after : ∀ j : Fin n, d.val ≤ j.val → x j = P.innerR j := by
    intro j hj
    by_cases ji : j = i
    · subst j; exact Chain.set_self _ _ _
    · exact (Chain.set_other _ ji _).trans (rest _ hj ji)
  have valid : P.mids.Valid x := by
    have safe := partial_right P.mids P.inner_right after i le
    refine ⟨?_,fun j => Escapes.reroute ?_ safe (hz.1.2 j)⟩
    · intro j
      by_cases ji : j = i
      · subst j;rw [after i le];exact (P.inner_right _).1
      · rw [show x j = z j from Chain.set_other _ ji _]
        exact hz.1.1 _
    · intro j hj
      rw [Net.parent,Net.parent,show x j = z j from Chain.set_other _ hj _]
  have colour := P.rightDestination d valid after
  have neq : z ≠ x := fun e => P.toneDisjoint d x (e ▸ hz) colour
  exact ⟨x,Fold.oneChange neq i (fun _ hj => (Chain.set_other _ hj _).symm),colour⟩

theorem partitions (h : ∀ j, j ≤ n → H j) (d : Fin n) :
    ∃ v w u, Hamilton (P.Tone d) Flip P.innerL v ∧ Flip v w ∧
      P.Vone d w ∧ Hamilton (P.Vone d) Flip P.innerR u := by
  obtain ⟨v,miss,path⟩ := oneEndedPartial h (P.redSide d) P.innerL P.innerR d
    (P.redLeftSide d) (P.sideForwardAt d _) (P.redReturns d) P.inner_diff
  have red := path.congr (P.tone d)
  obtain ⟨w,e,hw⟩ := P.toBlue d red.ends.2 miss
  obtain ⟨u,blue⟩ := reverseA _ (oneEndedA h) (P.blueBackward d) (P.blueRightSide d)
  exact ⟨v,w,u,red,e,hw,blue.congr (P.vone d)⟩

end Pivot.ClockFrame

