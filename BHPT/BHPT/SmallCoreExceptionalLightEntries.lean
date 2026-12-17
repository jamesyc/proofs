module
public import BHPT.SmallCoreExceptionalLightTapeSplit
public import BHPT.SmallCoreExceptionalLightEndgame

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.Light.Tape
open SafePairs BlockEligibility.Weighted
variable {Event Final : Type} {w k : Nat}

/-- The actual finite menu at one reached state of the whole law.
Every conditional mean is recovered from this preceding state. -/
structure Entry (Event : Type) (w : Nat) where
  keys : List (Fin w)
  positive : 0<keys.length
  nd : keys.Nodup
  event : {a : Fin w // a∈keys}→Event

def Entry.center (e : Entry Event w) (value : Event→Rat) : Rat :=
  (uniform e.positive).average (fun a=>value (e.event a))

def entries : {k : Nat}→Tape Event Final w k→List (Fin w)→List (Entry Event w)
  | _,.finish _,_ => []
  | _,.draw A pos nd event next,a::tr =>
    if h : a∈A then ⟨A,pos,nd,event⟩::entries (next ⟨a,h⟩) tr else []
  | _,_,[] => []

theorem entry_means {B : Rat} (T : Tape Event Final w k)
    (val : Event→Rat) (box : ∀ e,0≤val e ∧ val e≤B)
    (tr : List (Fin w)) (reached : T.run.Reached tr) :
    ((T.score val box).observed tr).2=rowMass (T.entries tr) (fun e=>e.center val) := by
  induction T generalizing tr with
  | finish last => cases reached; rfl
  | @draw k A pos nd event next ih =>
    change (Run.draw A nd (uniform pos) (fun a=>(next a).run)).Reached tr at reached
    cases reached with
    | @step _ _ _ _ _ a path h =>
      simp only [score,Score.observed,entries,dite_eq_left a.property,Entry.center,ScoreRow.mu]
      exact congrArg (fun t=>(uniform pos).average (fun b=>val (event b))+t) (ih a path h)

theorem entries_mapFinal {B : Type} (T : Tape Event Final w k) (f : Final→B) (tr : List (Fin w)) :
    (T.mapFinal f).entries tr=T.entries tr := by
  induction T generalizing tr with
  | finish => rfl
  | draw A pos nd event next ih =>
    cases tr with
    | nil => rfl
    | cons a tr =>
      by_cases h : a∈A
      · simp only [entries,mapFinal,dite_eq_left h,ih ⟨a,h⟩]
      · simp [entries,mapFinal,h]

def Entry.mapEvent {B : Type} (e : Entry Event w) (f : Event→B) : Entry B w :=
  ⟨e.keys,e.positive,e.nd,fun a=>f (e.event a)⟩

theorem entries_mapEvent {B : Type} (T : Tape Event Final w k) (f : Event→B) (tr : List (Fin w)) :
    (T.mapEvent f).entries tr=(T.entries tr).map (fun e=>e.mapEvent f) := by
  induction T generalizing tr with
  | finish => rfl
  | draw A pos nd event next ih =>
    cases tr with
    | nil => rfl
    | cons a tr =>
      by_cases h : a∈A
      · simp only [entries,mapEvent,dite_eq_left h,ih ⟨a,h⟩,List.map_cons,Entry.mapEvent]
      · simp [entries,mapEvent,h]

theorem entries_bind {B : Type} {ℓ : Nat} (T : Tape Event Final w k) (f : Final→Tape Event B w ℓ)
    (u v : List (Fin w)) (es : List Event) (s : Final) (seen : T.read u=some (es,s)) :
    (T.bind f).entries (u++v)=T.entries u++(f s).entries v := by
  induction T generalizing u es with
  | finish last =>
    cases u with
    | nil =>
      simp only [Tape.read,Option.some.injEq,Prod.mk.injEq] at seen
      rcases seen with ⟨rfl,rfl⟩
      rfl
    | cons a tail => contradiction
  | draw A pos nd event next ih =>
    cases u with
    | nil => contradiction
    | cons a u =>
      by_cases yes : a∈A
      · simp only [Tape.read,dite_eq_left yes] at seen
        cases eq : (next ⟨a,yes⟩).read u with
        | none => simp only [eq,Option.map_none,reduceCtorEq] at seen
        | some p =>
          obtain ⟨earlier,terminal⟩ := p
          simp only [eq,Option.map_some,Option.some.injEq,Prod.mk.injEq] at seen
          rcases seen with ⟨rfl,rfl⟩
          simp only [bind,entries,List.cons_append,dite_eq_left yes]
          exact congrArg (List.cons ⟨A,pos,nd,event⟩) (ih ⟨a,yes⟩ u earlier eq)
      · simp [Tape.read,yes] at seen

end BHPT.SmallCore.ExceptionalSelected.Light.Tape
