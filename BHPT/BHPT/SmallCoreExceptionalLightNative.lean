module
public import BHPT.SmallCoreExceptionalLightTape
public import BHPT.SmallCoreAssistedInterleave

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.Light
open Assisted DiffuseOwner

variable {T : Tree} {H : Graph w}

/-- Preserve original source names, auxiliary occupancy and genuine
selected charges throughout the native partial placements. -/
def siteBook {L : List (Fin T.order)} (f : PartialEmbedding T.graph H L)
    (selected aux : List (Fin T.order)) : Book w :=
  (L.filter (fun u=>decide (u∈selected ∨ u∈aux))).map
    (fun u=>(f.image u, if u∈selected then tipCount T u else 0))

structure NamedEvent (T : Tree) (w : Nat) where
  source : Fin T.order
  label : Fin w
  weight : Nat
  before : Book w

structure Placed (f : PartialEmbedding T.graph H old) (steps : List (CoreMove T.order)) where
  frame : PartialEmbedding T.graph H (finalLive old steps)
  kept : ∀ u∈old,frame.image u=f.image u

def Placed.extend {old : List (Fin T.order)} {f : PartialEmbedding T.graph H old}
    {rest : List (CoreMove T.order)} {x : Fin T.order} {a : Fin w}
    (new : x∉old) (free : a∉old.map f.image)
    (edge : ∀ y∈old,T.graph.Adj x y→H.Adj a (f.image y))
    (b : Bool) (p : Placed (f.grow x a new free edge) rest) :
    Placed f ((x,b)::rest) where
  frame := p.frame.relist (by intro z; rw [CoreRun.step_live_mono])
  kept u hu := (p.kept u (List.mem_cons_of_mem _ hu)).trans (f.grow_old new free edge hu)

namespace CoreRun
variable {old : List (Fin T.order)} {f : PartialEmbedding T.graph H old}
    {steps : List (CoreMove T.order)}

/-- Reinterpret the existing exact core walk as a uniform light law
with the *same* growing native embedding at every branch. Donor
choices already determined by that branch consume no random word. -/
def lightTape (selected aux : List (Fin T.order)) :
    {old : List (Fin T.order)}→{f : PartialEmbedding T.graph H old}→
    {steps : List (CoreMove T.order)}→(R : CoreRun T H old f steps)→
    Tape (NamedEvent T w) (Placed f steps) w (sampled steps).length
  | _,f,_,.finish => .finish ⟨f,fun _ _=>rfl⟩
  | _,_,_,.donor _ _ new free edge next =>
    (lightTape selected aux next).mapFinal (Placed.extend new free edge false)
  | _,f,_,.center x A new pos nd legal next =>
    .draw A pos nd (fun a=>⟨x,a.val,tipCount T x,siteBook f selected aux⟩) fun a=>
      (lightTape selected aux (next a)).mapFinal (Placed.extend new (legal a).1 (legal a).2 true)

theorem lightTape_centers (selected aux : List (Fin T.order))
    (R : CoreRun T H old f steps) (tr : List (Fin w)) (es : List (NamedEvent T w))
    (out : Placed f steps) (read : (lightTape selected aux R).read tr=some (es,out)) :
    es.map NamedEvent.source=sampled steps ∧
      es.map NamedEvent.label=(sampled steps).map out.frame.image := by
  induction R generalizing tr es with
  | finish =>
    cases tr with
    | nil =>
      simp only [lightTape,Tape.read,Option.some.injEq,Prod.mk.injEq] at read
      simp [←read.1,sampled]
    | cons a tail => contradiction
  | @donor old f rest x a new free edge next ih =>
    let changeF := Placed.extend (rest:=rest) new free edge false
    change (((lightTape selected aux next).mapFinal changeF).read tr)=some (es,out) at read
    rw [Tape.map_read changeF (lightTape selected aux next) tr] at read
    cases eq : (lightTape selected aux next).read tr with
    | none => simp [eq] at read
    | some package =>
      obtain ⟨events,placement⟩ := package
      simp only [eq,Option.map_some,Option.some.injEq,Prod.mk.injEq] at read
      rcases read with ⟨rfl,rfl⟩
      exact ih tr events placement eq
  | @center old f rest x A new pos nd legal next ih =>
    cases tr with
    | nil => contradiction
    | cons a tail =>
      by_cases h : a∈A
      · simp only [lightTape,Tape.read,dite_eq_left h] at read
        let k : {x // x∈A} := ⟨a,h⟩
        let move := Placed.extend (rest:=rest) new (legal k).1 (legal k).2 true
        let ev : NamedEvent T w := ⟨x,a,tipCount T x,siteBook f selected aux⟩
        change Option.map (fun (q : List (NamedEvent T w) × Placed f ((x,true)::rest)) => (ev::q.1,q.2))
          (((lightTape selected aux (next k)).mapFinal move).read tail)=some (es,out) at read
        rw [Tape.map_read move (lightTape selected aux (next k)) tail] at read
        cases eq : (lightTape selected aux (next k)).read tail with
        | none => simp [eq] at read
        | some package =>
          obtain ⟨events,placement⟩ := package
          simp only [eq,Option.map_some,Option.some.injEq,Prod.mk.injEq] at read
          rcases read with ⟨rfl,rfl⟩
          have p := ih k tail events placement eq
          have atX : placement.frame.image x=k.val :=
            (placement.kept x List.mem_cons_self).trans (f.grow_self new (legal k).1 (legal k).2)
          have chosen : (⟨x,a,tipCount T x,siteBook f selected aux⟩ : NamedEvent T w).label=
              (Placed.extend new (legal k).1 (legal k).2 true placement).frame.image x := atX.symm
          refine ⟨congrArg (List.cons x) p.1,?_⟩
          change _::_=(move placement).frame.image x::_
          rw [chosen]
          exact congrArg (List.cons _) p.2
      · simp [lightTape,Tape.read,h] at read

end CoreRun
end BHPT.SmallCore.ExceptionalSelected.Light
