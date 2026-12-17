module
public import BHPT.SmallCoreExceptionalLightReceipt

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.Light.Tape

variable {Event Final : Type} {w k : Nat}

theorem map_event_read {B : Type} (f : Event→B) (T : Tape Event Final w k) (tr : List (Fin w)) :
    (T.mapEvent f).read tr=(T.read tr).map (fun q=>(q.1.map f,q.2)) := by
  induction T generalizing tr with
  | finish out => cases tr <;> rfl
  | draw A pos nd ev next ih =>
    cases tr with
    | nil => rfl
    | cons a tail =>
      by_cases yes : a∈A
      · simp only [mapEvent,read,dite_eq_left yes,ih ⟨a,yes⟩]
        cases (next ⟨a,yes⟩).read tail <;> rfl
      · simp [mapEvent,read,yes]

/-- Read the uniquely entered two dates from one chronological word,
rather than independently selecting another date after a score test. -/
theorem read_bind_split {Q : Type} {ℓ : Nat} (f : Final→Tape Event Q w ℓ)
    (T : Tape Event Final w k) (tr : List (Fin w)) (seen : List Event) (out : Q)
    (read : (T.bind f).read tr=some (seen,out)) :
    ∃ u v e s b,tr=u++v ∧ seen=e++b ∧ T.read u=some (e,s) ∧ (f s).read v=some (b,out) := by
  induction T generalizing tr seen with
  | finish last =>
    exact ⟨[],tr,[],last,seen,rfl,rfl,rfl,read⟩
  | @draw k A pos nd ev next ih =>
    cases tr with
    | nil => contradiction
    | cons a tail =>
      by_cases yes : a∈A
      · let u : {y // y∈A} := ⟨a,yes⟩
        simp only [bind,Tape.read,dite_eq_left yes] at read
        change Option.map (fun q=>(ev u::q.1,q.2)) (((next u).bind f).read tail)=some (seen,out) at read
        cases eq : ((next u).bind f).read tail with
        | none => simp only [eq,Option.map_none,reduceCtorEq] at read
        | some s =>
          obtain ⟨earlier,endState⟩ := s
          simp only [eq,Option.map_some,Option.some.injEq,Prod.mk.injEq] at read
          rcases read with ⟨rfl,rfl⟩
          obtain ⟨p,q,e,d,b,h₁,h₂,paid,more⟩ := ih u tail earlier eq
          refine ⟨a::p,q,ev u::e,d,b,congrArg _ h₁,congrArg _ h₂,?_,more⟩
          simp only [Tape.read,dite_eq_left yes]
          change Option.map (fun q=>(ev u::q.1,q.2)) ((next u).read p)=some (ev u::e,d)
          rw [paid]
          rfl
      · simp [bind,Tape.read,yes] at read

end BHPT.SmallCore.ExceptionalSelected.Light.Tape
