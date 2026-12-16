module
public import Pivot.Local.LastTriangle

/-! # The first pair when changes occur only at the terminal vertex -/

@[expose] public section
namespace Pivot.ClockFrame
open Line

variable {n m : Nat} (P : ClockFrame (n+1) m) {w : Nat} {y : State m}
    {f : Fin (n+2)}

theorem onlyEndChanges (h : ∀ j, j ≤ n+2 → H j) (c : P.Crossing w y f)
    (bare : ¬ P.InternalCross) (calm : P.Calm y) : P.Pair y := by
  obtain ⟨u,v,path,enter,last⟩ := P.switchPath (fun j hj => h j (by omega)) c bare calm
  have hv := path.ends.2
  obtain ⟨force,ne,neq⟩ := P.switchForce c hv
  have rem : Hamilton (fun z : State (n+2) × Bool => (P.net P.X).Valid z.1 ∧ z.1 ≠ P.L)
      (StripAdj Flip) (P.force v,true) (P.R,true) := by
    by_cases zero : f = 0
    · exact (P.prefixPath (h _ (Nat.le_refl _)) P.X).forcedRemainder force.1 neq ne Flip.symm
        (P.changeEnds c hv (last zero))
    · exact P.tipRemainder (fun j hj => h j (by omega)) c bare zero hv
  have all := Hamilton.sideDetour (P.upLeft P.X).1 path enter (P.upForceFlip (P.switchUp hv))
    (fun _ vx sw => P.noLoop c vx sw.2) rem
  apply all.congr
  rintro ⟨t,i⟩
  cases i
  · exact Iff.rfl
  · exact P.switchCover c bare calm t

theorem lastOnlyPair {k m : Nat} (Q : ClockFrame k m) (h : ∀ j, j ≤ k+1 → H j)
    {w : Nat} {y : State m} {f : Fin (k+1)} (c : Q.Crossing w y f)
    (bare : ¬ Q.InternalCross)
    (calm : ¬ ∃ a ∈ Q.G.labels Q.root, (Q.net Q.X).head 0 a ≠ (Q.net y).head 0 a) :
    Q.Pair y := by
  cases k with
  | zero => exact (Nat.lt_irrefl _ Q.hk).elim
  | succ k => exact Q.onlyEndChanges h c bare calm

end Pivot.ClockFrame

namespace Pivot.Line

/-- The residual first-pair case, with a change of head at the first vertex. -/
def FirstChangeRule (n : Nat) : Prop :=
  ∀ k m, k+1+m = n → ∀ (P : ClockFrame k m) (w : Nat) (y : State m) (f : Fin (k+1)),
    P.Crossing w y f → ¬ P.InternalCross →
    (∃ a ∈ P.G.labels P.root, (P.net P.X).head 0 a ≠ (P.net y).head 0 a) → P.Pair y

theorem oneClock_of_firstChange {n : Nat} (h : ∀ j, j ≤ n → H j)
    (full : ∀ j, j < n → FullClock j) (first : FirstChangeRule n) : OneClock n := by
  apply oneClock_of_ends h full
  intro k m eq P w y f c bare
  by_cases move : ∃ a ∈ P.G.labels P.root, (P.net P.X).head 0 a ≠ (P.net y).head 0 a
  · exact first _ _ eq P w y f c bare move
  · exact P.lastOnlyPair (fun j hj => h j (by omega)) c bare move

end Pivot.Line
