module
public import Pivot.Chain.Requested
public import Pivot.Chain.Induction
public import Pivot.Chain.Predecessor
public import Pivot.Chain.JumpMark

/-!
# Closing the size induction from the clockwise lemmas

In §5.1 the marked construction of §6 is applied to the projected ring
itself; in particular, no duplicate of the last ordinary step is
suppressed here. Every use of a clockwise line has strictly fewer
coordinates than the original line.
-/
@[expose] public section
namespace Pivot
open Line

theorem jumpOrder_of_smaller {k : Nat} (h : ∀ j, j ≤ k+1 → H j) : JumpOrder k :=
  fun P => P.markedJump h

namespace Scene
variable {k m : Nat} (S : Scene k m)

theorem hosts (h : ∀ j, j ≤ k+1 → H j) (clock : FullClock (k+1))
    (one : OneClock (k+1)) : S.layout.Hosts := by
  intro g hg reg A F req
  by_cases last : g = S.final
  · subst g
    exact ⟨A,fun ne => (ne rfl).elim,fun _ => S.final_host h hg req⟩
  by_cases haveA : ∃ b, A b
  · obtain ⟨b,hb⟩ := haveA
    obtain ⟨D,t⟩ := S.A_host (h k (by omega)) clock one hg req hb
    exact ⟨D,fun _ => t,fun e => (last e).elim⟩
  · exact ⟨A,fun _ => S.noA_host (h k (by omega)) clock one
      (jumpOrder_of_smaller h) hg reg req (fun b hb => haveA ⟨b,hb⟩),
      fun e => (last e).elim⟩

end Scene

def FullClockStep : Prop :=
  ∀ {n : Nat}, (∀ j, j ≤ n → H j) → FullClock n

def OneClockStep : Prop :=
  ∀ {n : Nat}, (∀ j, j ≤ n → H j) → (∀ i, i < n → FullClock i) → OneClock n

theorem hosts_from_clocks (full : FullClockStep) (one : OneClockStep) : HostStep := by
  intro k m S h
  have hm := S.hm
  have small : ∀ j, j ≤ k+1 → H j := fun j hj => h j (by omega)
  exact S.hosts small (full small) (one small (fun i hi => full (fun j hj => small j (by omega))))

theorem line_from_clocks (full : FullClockStep) (one : OneClockStep) : LineTheorem :=
  line_from_steps Line.predecessor (hosts_from_clocks full one)

end Pivot
