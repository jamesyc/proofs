module
public import BHPT.SmallCoreAssistedExactRates

@[expose] public section

namespace BHPT.SmallCore.Assisted

variable {v w : Nat}

abbrev CoreMove (v : Nat) := Fin v × Bool

def sampled (steps : List (CoreMove v)) : List (Fin v) :=
  (steps.filter Prod.snd).map Prod.fst

def finalLive (old : List (Fin v)) (steps : List (CoreMove v)) : List (Fin v) :=
  (steps.reverse.map Prod.fst)++old

/-- Native interleaving of deterministic donor insertions and uniform
center draws, each step into the actual partial embedding. Donor
addresses between draws adapt to all earlier choices, and have no
probability cost. -/
inductive CoreRun (T : Tree) (A : Graph w) :
    (old : List (Fin T.order))→PartialEmbedding T.graph A old→
      List (CoreMove T.order)→Type
  | finish {old f} : CoreRun T A old f []
  | donor {old f rest} (x : Fin T.order) (a : Fin w) (new : x∉old)
      (fresh : a∉old.map f.image)
      (edge : ∀ y∈old,T.graph.Adj x y→A.Adj a (f.image y))
      (next : CoreRun T A (x::old) (f.grow x a new fresh edge) rest) :
      CoreRun T A old f ((x,false)::rest)
  | center {old f rest} (x : Fin T.order) (L : List (Fin w)) (new : x∉old)
      (pos : 0<L.length) (nd : L.Nodup)
      (legal : ∀ a : {a // a∈L},a.val∉old.map f.image ∧
        ∀ y∈old,T.graph.Adj x y→A.Adj a.val (f.image y))
      (next : (a : {a // a∈L})→CoreRun T A (x::old)
        (f.grow x a.val new (legal a).1 (legal a).2) rest) :
      CoreRun T A old f ((x,true)::rest)

namespace CoreRun
variable {T : Tree} {A : Graph w} {old : List (Fin T.order)}
  {P : PartialEmbedding T.graph A old} {steps : List (CoreMove T.order)}

noncomputable def law (R : CoreRun T A old P steps) : ForestRun w (sampled steps).length := by
  induction R with
  | finish => exact .finished
  | donor x a new free edge next ih => exact ih
  | center x L new pos nd okay next ih => exact .draw L pos nd ih

def stock (Q : List (Fin w)) (floor : Nat)
    (R : CoreRun T A old P steps) : Prop := R.law.enough floor ∧ inPalette Q R.law

theorem step_live_mono (old : List (Fin v)) (x : Fin v) (steps : List (CoreMove v))
    (b : Bool) : finalLive (x::old) steps=finalLive old ((x,b)::steps) := by
  simp [finalLive,List.append_assoc]

theorem place (R : CoreRun T A old P steps) (tr : List (Fin w)) (reached : R.law.Reached tr) :
    ∃ f : PartialEmbedding T.graph A (finalLive old steps),
      (∀ x∈old,f.image x=P.image x) ∧ (sampled steps).map f.image=tr := by
  induction R generalizing tr with
  | @finish old f => exact ⟨f,fun _ _ => rfl,by cases reached; rfl⟩
  | @donor old f rest x a new free edge next ih =>
    obtain ⟨G,holds,read⟩ := ih tr reached
    let out := G.relist (nextLive:=finalLive old ((x,false)::rest))
      (by intro z; rw [step_live_mono])
    exact ⟨out,fun z zm => (holds z (List.mem_cons_of_mem _ zm)).trans
      (f.grow_old new free edge zm),read⟩
  | @center old f rest x L new pos nd okay next ih =>
    change (ForestRun.draw L pos nd (fun a => (next a).law)).Reached tr at reached
    cases reached with
    | @step _ _ _ _ _ a sub entered =>
      obtain ⟨G,holds,read⟩ := ih a sub entered
      let out := G.relist (nextLive:=finalLive old ((x,true)::rest))
        (by intro z; rw [step_live_mono])
      have atX : out.image x=a.val :=
        (holds x List.mem_cons_self).trans (f.grow_self new (okay a).1 (okay a).2)
      refine ⟨out,?_,?_⟩
      · intro z zm
        exact (holds z (List.mem_cons_of_mem _ zm)).trans (f.grow_old new (okay a).1 (okay a).2 zm)
      · change out.image x::(sampled rest).map out.image=a.val::sub
        rw [atX]
        exact congrArg (List.cons a.val) read

open Classical in
/-- The real interleaved placement can be selected using the paper's
compatibility tests. The supplied stock theorem must hold on *all*
branches of the constructed native CoreRun. -/
theorem favorable (R : CoreRun T A old P steps) {B : Graph w} {Q : List (Fin w)}
    {E : List (Edge w)} (tests : List (Test (Fin w))) (cap : Fin T.order→Nat)
    (L q floor : Nat) (L0 : 0<L)
    (budget : R.stock Q floor)
    (weightTop : ∀ u∈sampled steps,cap u≤L)
    (weightMass : 1000*q≤((sampled steps).map cap).sum)
    (number : tests.length≤q) (full : ∀ x∈Q,∀ y∈Q,x≠y→B.Adj x y)
    (inside : ∀ t∈tests,t.heads⊆Q) (fee : ∀ t∈tests,10*(incompat E t).length≤9*floor) :
    ∃ f : PartialEmbedding T.graph A (finalLive old steps), ∃ tr,
      R.law.Reached tr ∧ (sampled steps).map f.image=tr ∧
      let score (t : Test (Fin w)) := mass (sampled steps)
        (fun u => if (∀ y∈t.heads,(debitForest B E).Adj (f.image u) y) then cap u else 0)
      (((tests.filter (fun t => decide (score t<3*q))).length:Nat):Rat)<(L:Rat)/10 := by
  exact choose_actual_centers R.law tests (sampled steps) cap L q floor L0 rfl
    budget.1 budget.2 (fun tr traced => by
      obtain ⟨f,_,rows⟩ := R.place tr traced
      exact ⟨f,rows⟩) weightTop weightMass number full inside fee

end CoreRun
end BHPT.SmallCore.Assisted
