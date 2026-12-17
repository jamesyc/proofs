module
public import BHPT.SmallCoreExceptionalLightMean

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.Light
open SafePairs BlockEligibility.Weighted

/-- Attach physical event/terminal receipts to the existing uniform
selector, rather than rebuilding them from a different choice. A
stopped prefix can emit idle events without installing any more sites. -/
inductive Tape (Event Final : Type) (w : Nat) : Nat→Type where
  | finish (last : Final) : Tape Event Final w 0
  | draw {k : Nat} (A : List (Fin w)) (pos : 0<A.length) (nd : A.Nodup)
      (event : {a : Fin w // a∈A}→Event)
      (next : {a : Fin w // a∈A}→Tape Event Final w k) : Tape Event Final w (k+1)

namespace Tape
variable {Event Final : Type} {w k : Nat}

def run : {k : Nat}→Tape Event Final w k→Run w k
  | _,.finish _ => .finish
  | _,.draw A pos nd _ next => .draw A nd (uniform pos) (fun a => run (next a))

def read : {k : Nat}→Tape Event Final w k→List (Fin w)→Option (List Event × Final)
  | _,.finish last,[] => some ([],last)
  | _,.draw A _ _ event next,a::tr =>
    if h : a∈A then ((next ⟨a,h⟩).read tr).map (fun q=>(event ⟨a,h⟩::q.1,q.2)) else none
  | _,_,_ => none

def score {B : Rat} (value : Event→Rat)
    (bounded : ∀ e,0≤value e ∧ value e≤B) :
    {k : Nat}→(T : Tape Event Final w k)→Score B T.run
  | _,.finish _ => .finish
  | _,.draw _ _ _ event next =>
    .draw ⟨fun a=>value (event a),fun a=>bounded (event a)⟩
      (fun a=>score value bounded (next a))

theorem exact_events (T : Tape Event Final w k) (tr : List (Fin w))
    (reach : T.run.Reached tr) :
    ∃ es last,T.read tr=some (es,last) ∧ es.length=k := by
  induction T generalizing tr with
  | finish last =>
    cases reach
    exact ⟨[],last,rfl,rfl⟩
  | @draw k A pos nd event next ih =>
    change (Run.draw A nd (uniform pos) (fun a=>(next a).run)).Reached tr at reach
    cases reach with
    | @step _ _ _ _ _ a tail enters =>
      obtain ⟨es,last,eq,len⟩ := ih a tail enters
      refine ⟨event a::es,last,?_,by simp [len]⟩
      simp only [read,dite_eq_left a.property,eq,Option.map_some]

theorem exact_score {B : Rat} (T : Tape Event Final w k) (tr : List (Fin w))
    (reach : T.run.Reached tr) (es : List Event) (last : Final)
    (paid : T.read tr=some (es,last)) (val : Event→Rat)
    (box : ∀ e,0≤val e ∧ val e≤B) :
    (T.score val box).rawTotal tr=rowMass es val := by
  induction T generalizing tr es with
  | finish l =>
    cases reach
    simp only [read,Option.some.injEq,Prod.mk.injEq] at paid
    rw [←paid.1]
    rfl
  | @draw k A pos nd event next ih =>
    change (Run.draw A nd (uniform pos) (fun a=>(next a).run)).Reached tr at reach
    cases reach with
    | @step _ _ _ _ _ a tail enters =>
      obtain ⟨d,f,seen,_⟩ := (next a).exact_events tail enters
      simp only [read,dite_eq_left a.property,seen,Option.map_some,Option.some.injEq,Prod.mk.injEq] at paid
      rw [←paid.1]
      simp only [score,Score.rawTotal,dite_eq_left a.property]
      have h := ih a tail enters d (paid.2 ▸ seen)
      exact congrArg (fun b=>val (event a)+b) h

/-- Repack a terminal receipt without changing any choice. -/
def mapFinal {Q : Type} (f : Final→Q) : {k : Nat}→Tape Event Final w k→Tape Event Q w k
  | _,.finish last => .finish (f last)
  | _,.draw A pos nd e next => .draw A pos nd e (fun a=>mapFinal f (next a))

/-- A later local law depends on the selected physical end-state of
the previous law. No choice is made between the laws out of order. -/
def bind {Q : Type} {ℓ : Nat} (f : Final→Tape Event Q w ℓ) :
    {k : Nat}→Tape Event Final w k→Tape Event Q w (ℓ+k)
  | 0,.finish last => f last
  | _+1,.draw A pos nd e next => .draw A pos nd e (fun a=>bind f (next a))

theorem map_read {Q : Type} (f : Final→Q) (T : Tape Event Final w k) (tr : List (Fin w)) :
    (T.mapFinal f).read tr=(T.read tr).map (fun j=>(j.1,f j.2)) := by
  induction T generalizing tr with
  | finish last => cases tr <;> rfl
  | draw A pos nd event next ih =>
    cases tr with
    | nil => rfl
    | cons a tail =>
      by_cases h : a∈A
      · simp only [mapFinal,read,dite_eq_left h,ih ⟨a,h⟩]
        cases (next ⟨a,h⟩).read tail <;> rfl
      · simp [mapFinal,read,h]

theorem read_bind {Q : Type} {ℓ : Nat} (f : Final→Tape Event Q w ℓ)
    (T : Tape Event Final w k) (u v : List (Fin w))
    (es : List Event) (s : Final) (more : List Event) (last : Q)
    (left : T.read u=some (es,s)) (right : (f s).read v=some (more,last)) :
    (T.bind f).read (u++v)=some (es++more,last) := by
  induction T generalizing u es with
  | finish val =>
    cases u with
    | nil =>
      simp only [read,Option.some.injEq,Prod.mk.injEq] at left
      rcases left with ⟨rfl,rfl⟩
      exact right
    | cons a tail => contradiction
  | draw A pos nd event next ih =>
    cases u with
    | nil => contradiction
    | cons a tail =>
      by_cases h : a∈A
      · change ((if _ : a∈A then _ else none) : Option (List Event×Final))=some (es,s) at left
        simp only [dite_eq_left h] at left
        cases readEq : (next ⟨a,h⟩).read tail with
        | none => simp [readEq] at left
        | some val =>
          obtain ⟨before,prev⟩ := val
          simp only [readEq,Option.map_some,Option.some.injEq,Prod.mk.injEq] at left
          rcases left with ⟨rfl,rfl⟩
          have tailRead := ih ⟨a,h⟩ tail before readEq
          simp only [bind,List.cons_append,read,dite_eq_left h,tailRead,Option.map_some]
      · simp [read,h] at left

/-- All signed tests select the same list of original physical
events and the same end-state. No resampling after conditioning on
the absence of a bad read or on a safe terminal path. -/
structure Test (Event : Type) (B : Rat) where
  val : Event→Rat
  box : ∀ e,0≤val e ∧ val e≤B
  below : Bool

theorem choose {B : Rat} (T : Tape Event Final w k) (B0 : 0≤B)
    (tests : List (Test Event B)) (N K : Nat) (z : Rat) (z0 : 0<z)
    (large : tinyCutoff K z≤N) (tiny : B≤1/(N.log2:Rat)^3)
    (means : ∀ e∈tests,∀ tr,T.run.Reached tr→((T.score e.val e.box).observed tr).2≤2)
    (many : (4:Rat)*(tests.length:Rat)+1≤(2:Rat)^Nibble.dyadicOrder N K) :
    ∃ tr es last,T.run.Reached tr ∧ T.read tr=some (es,last) ∧
      ∀ e∈tests, let μ := ((T.score e.val e.box).observed tr).2
        let actual := rowMass es e.val
        (if e.below then μ-actual else actual-μ)<z := by
  let key (e : Test Event B) := (T.score e.val e.box,e.below)
  let W := tests.map key
  have budgets (s : Score B T.run × Bool) (h : s∈W) (tr : List (Fin w)) (live : T.run.Reached tr) :
      (s.1.observed tr).2≤2 := by
    obtain ⟨e,em,rfl⟩ := List.mem_map.mp h
    exact means e em tr live
  obtain ⟨tr,live,good⟩ := tiny_select_trace B0 W N K z z0 large tiny budgets
    (by simpa only [W,List.length_map] using many)
  obtain ⟨es,last,paid,_⟩ := T.exact_events tr live
  refine ⟨tr,es,last,live,paid,?_⟩
  intro e em
  let obs := (T.score e.val e.box).observed tr
  have total := (T.score e.val e.box).observed_parts tr live
  rw [T.exact_score tr live es last paid e.val e.box] at total
  have ticket := good (key e) (List.mem_map.mpr ⟨e,em,rfl⟩)
  change (if e.below then -obs.1 else obs.1)<z at ticket
  change (if e.below then obs.2-rowMass es e.val else rowMass es e.val-obs.2)<z
  change obs.1+obs.2=rowMass es e.val at total
  cases b : e.below <;> simp only [b,ite_true,Bool.false_eq_true,ite_false] at ticket ⊢ <;> grind

end Tape
end BHPT.SmallCore.ExceptionalSelected.Light
