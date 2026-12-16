module
public import Pivot.Local.TerminalChange
public import Pivot.Chain.EndsPair

/-!
# One-ended clockwise lines

For Proposition 4.1(3) (§§8–10), smaller full clockwise lines are
available at this point in the induction. Changes confined to the
two ends have distinct constructions according as a first head
changes or not.
-/
@[expose] public section
namespace Pivot.Line

theorem oneClock {n : Nat} (h : ∀ j, j ≤ n → H j)
    (full : ∀ j, j < n → FullClock j) : OneClock n := by
  apply oneClock_of_firstChange h full
  intro k m eq P w y f c bare first
  subst n
  exact P.endsPair h c bare first

end Pivot.Line
