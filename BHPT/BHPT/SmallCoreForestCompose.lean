module
public import BHPT.SmallCoreForestRun

@[expose] public section

namespace BHPT.SmallCore.ForestRun

/-- Join two real adaptive forest stages. The second law is a function
of the actually reached first history, not a separate independent
draw. The index order avoids any casts in the recursive step. -/
def thenReached {n k : Nat} (R : ForestRun w n)
    (follow : (tr : List (Fin w))→R.Reached tr→ForestRun w k) : ForestRun w (k+n) :=
  match R with
  | .finished => follow [] .finish
  | .draw A p nd next =>
      .draw A p nd (fun a => thenReached (next a) (fun tr h => follow (a.val::tr) (.step h)))

theorem then_enough {R : ForestRun w n} (follow : (tr : List (Fin w))→R.Reached tr→ForestRun w k)
    (floor : Nat) (a : R.enough floor)
    (b : ∀ t h,(follow t h).enough floor) :
    (R.thenReached follow).enough floor := by
  induction R with
  | finished => exact b [] .finish
  | draw A pos nd next ih =>
    exact ⟨a.1,fun x => ih x _ (a.2 x) (fun t h => b (x.val::t) (.step h))⟩

theorem then_reached {R : ForestRun w n} (follow : (tr : List (Fin w))→R.Reached tr→ForestRun w k)
    (whole : List (Fin w)) (h : (R.thenReached follow).Reached whole) :
    ∃ first,∃ reached : R.Reached first,∃ later,
      (follow first reached).Reached later ∧ whole=first++later := by
  induction R generalizing whole with
  | finished => exact ⟨[],.finish,whole,h,rfl⟩
  | draw A p nd next ih =>
    change (ForestRun.draw A p nd
      (fun a => thenReached (next a) (fun tr h => follow (a.val::tr) (.step h)))).Reached whole at h
    cases h with
    | @step _ _ _ _ _ x tail step =>
      obtain ⟨first,hr,later,rr,eq⟩ := ih x _ tail step
      exact ⟨x.val::first,.step hr,later,rr,congrArg (List.cons x.val) eq⟩

end BHPT.SmallCore.ForestRun
