module
public import BHPT.SmallCoreExceptionalLightTape

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.Light.Tape
variable {Event Final : Type} {w k : Nat}

/-- A terminal projection may use the exact original tape prefix
that led there; it therefore cannot use a different guest placement. -/
structure Receipt (T : Tape Event Final w k) where
  draws : List (Fin w)
  events : List Event
  last : Final
  read : T.read draws=some (events,last)

def receipts : {k : Nat}→(T : Tape Event Final w k)→Tape Event T.Receipt w k
  | _,.finish last => .finish ⟨[],[],last,rfl⟩
  | _,.draw A pos nd event next => .draw A pos nd event fun a=>
    (receipts (next a)).mapFinal (fun p=>
      ⟨a.val::p.draws,event a::p.events,p.last,by simp only [read,dite_eq_left a.property,p.read,Option.map_some]⟩)

theorem receipt_follows (T : Tape Event Final w k) (tr : List (Fin w))
    (es : List Event) (P : T.Receipt) (h : T.receipts.read tr=some (es,P)) :
    P.draws=tr ∧ P.events=es := by
  induction T generalizing tr es with
  | finish last =>
    cases tr with
    | nil =>
      simp only [receipts,read,Option.some.injEq,Prod.mk.injEq] at h
      rw [←h.1,←h.2]
      exact ⟨rfl,rfl⟩
    | cons a path => contradiction
  | @draw k A pos nd event next ih =>
    cases tr with
    | nil => contradiction
    | cons a path =>
      by_cases yes : a∈A
      · let u : {y // y∈A} := ⟨a,yes⟩
        let T' := next u
        let U := Tape.draw A pos nd event next
        let join : T'.Receipt→U.Receipt := fun p=>
          ⟨a::p.draws,event u::p.events,p.last,
            by
              simp only [U,read,dite_eq_left yes]
              change Option.map (fun q=>(event u::q.1,q.2)) (T'.read p.draws)=_
              rw [p.read]
              rfl⟩
        change (if h : a∈A then _ else none)=some (es,P) at h
        simp only [dite_eq_left yes] at h
        change Option.map (fun (q : List Event×U.Receipt)=>(event u::q.1,q.2))
          ((T'.receipts.mapFinal join).read path)=some (es,P) at h
        rw [Tape.map_read join T'.receipts path] at h
        cases e : T'.receipts.read path with
        | none => simp only [e,Option.map_none,reduceCtorEq] at h
        | some pair =>
          obtain ⟨prior,r⟩ := pair
          simp only [e,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
          rcases h with ⟨rfl,rfl⟩
          obtain ⟨b,c⟩ := ih u path prior r e
          exact ⟨congrArg (List.cons a) b,congrArg (List.cons (event u)) c⟩
      · simp [receipts,read,yes] at h

/-- The stop branch spends the remaining tape positions but installs
nothing and carries the same physical receipt unchanged. -/
def inactive {w : Nat} (sentinel : Fin w) (last : Final) : (k : Nat)→Tape (Option Event) Final w k
  | 0 => .finish last
  | k+1 => .draw [sentinel] (by simp) (by simp) (fun _=>none) (fun _=>inactive sentinel last k)

def mapEvent {Event' : Type} (f : Event→Event') : {k : Nat}→Tape Event Final w k→Tape Event' Final w k
  | _,.finish win => .finish win
  | _,.draw A pos nd event next => .draw A pos nd (fun a=>f (event a)) (fun a=>mapEvent f (next a))

theorem inactive_read (sentinel : Fin w) (last : Final) (k : Nat) (tr : List (Fin w))
    (es : List (Option Event)) (out : Final)
    (seen : (inactive sentinel last k).read tr=some (es,out)) :
    es=List.replicate k none ∧ out=last := by
  induction k generalizing tr es with
  | zero =>
    cases tr with
    | nil =>
      change some ([],last)=some (es,out) at seen
      have p := Prod.mk.inj (Option.some.inj seen)
      exact ⟨p.1.symm,p.2.symm⟩
    | cons a tr => contradiction
  | succ k ih =>
    cases tr with
    | nil => contradiction
    | cons a tail =>
      by_cases yes : a∈[sentinel]
      · change (if h : a∈[sentinel] then _ else none)=some (es,out) at seen
        simp only [dite_eq_left yes] at seen
        change Option.map (fun (q : List (Option Event) × Final) => (none::q.1,q.2))
          ((inactive (Event:=Event) sentinel last k).read tail)=some (es,out) at seen
        cases eq : (inactive (Event:=Event) sentinel last k).read tail with
        | none => rw [eq] at seen; contradiction
        | some p =>
          obtain ⟨events,value⟩ := p
          rw [eq] at seen
          simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at seen
          rcases seen with ⟨rfl,rfl⟩
          obtain ⟨e,e'⟩ := ih tail events eq
          exact ⟨congrArg (List.cons none) e,e'⟩
      · simp [inactive,read,yes] at seen

end BHPT.SmallCore.ExceptionalSelected.Light.Tape
