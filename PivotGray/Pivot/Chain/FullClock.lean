module
public import Pivot.Chain.Door
public import Pivot.Chain.PairRepair

/-! # Proposition 4.1(1–2): clockwise endpoints with a right exit

The two-exit case uses §6. In §7, `pairRepair` reduces the remaining
internal-exit cases to a single exit position and jumps, if any,
ending just beyond it. -/
@[expose] public section
namespace Pivot
open Line
namespace Ring
variable {k : Nat} (P : Ring k)

theorem lastInternal (h : ∀ j, j ≤ k+1 → H j) (simple : P.Distinct)
    {a} (ha : P.LastExit a) {t e} (ex : InternalExitAt P.G t e)
    (single : ∀ i b, InternalExitAt P.G i b → i = t)
    (cross : ∀ i j : Fin (k+1), i.val+1 < j.val → ∀ b ∈ P.G.labels i,
      P.G.head i b = some j → j.val = t.val+1) :
    Hamilton P.G.Valid Flip P.l P.E := by
  have upper := ex.2.1
  have pos := ex.1
  suffices ∀ n m, n+1+m=k → t.val=n → Hamilton P.G.Valid Flip P.l P.E from
    this t.val (k-(t.val+1)) (by omega) rfl
  intro n m eq et
  subst k
  have ti : t = (Fin.last n).castAdd (m+1) := Fin.ext et
  let W : Wall n m := {
    P := P
    kpos := by omega
    a := a
    e := e
    internal := ti ▸ ex.2.2
    terminal := ha
    simple := simple
    sole := fun i b hi => (congrArg Fin.val (single i b hi)).trans et
    cross := fun i j lt b mb eb => (cross _ _ lt b mb eb).trans (congrArg Nat.succ et)
    h := h }
  by_cases jump : HasJump P.G
  · exact W.boundary jump
  · exact W.plain jump

theorem internalClock (h : ∀ j, j ≤ k+1 → H j) (simple : P.Distinct)
    {a} (ha : P.LastExit a) (inside : InternalExit P.G) :
    Hamilton P.G.Valid Flip P.l P.E :=
  P.pairRepair h simple ha inside (fun _ _ ex => P.lastInternal h simple ha ex)

end Ring

theorem Line.fullClock {n : Nat} (h : ∀ j, j ≤ n → H j) : FullClock n := by
  intro G l c hn hl hf hc diff last active
  cases n with
  | zero => omega
  | succ k =>
    let P : Ring k := ⟨G,l,c,by omega,hl,hf,hc,diff⟩
    obtain ⟨i,hi,a,ha⟩ := last
    have e : i = Fin.last k := Fin.ext (by simp; omega)
    subst i
    exact P.simplifyClock h (fun Q s _ he => Q.internalClock h s he) ha active

end Pivot
