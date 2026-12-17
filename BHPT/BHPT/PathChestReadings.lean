module
public import BHPT.PathChestRound

@[expose] public section

/-! Native, role-labelled tests for partial cover-down.  A reading
is either the value for an unused edge or a function of the unique
triangle paid through that edge.  This includes the masked task
and projection counts, not only the number of covered edges. -/
namespace BHPT.PathCase.Engine.Round
open Linear Coins Nibble
variable {b : Nat}

structure Cue (b : Nat) where
  edge : EdgeRef b
  vacant : Bool
  mark : Trio b → Bool

namespace Cue

def read (q : Cue b) (L : List (Trio b)) : Bool :=
  ((L.find? (fun d => decide (q.edge ∈ refs d))).map q.mark).getD q.vacant

def forecast (q : Cue b) (B : Book b) : Rat :=
  indicator q.vacant + total B.M (fun z =>
    let d := rotate q.edge.1 q.edge.2.1 q.edge.2.2 z
    B.pay d*(indicator (q.mark d)-indicator q.vacant))

def factor (B : Book b) (q : Cue b) : Factor B.resources B.bids :=
  ⟨B.stamp q.edge,indicator q.vacant,q.forecast B,
    fun i => indicator (q.mark (B.proposal i))⟩

theorem forecast_eq (B : Book b) (q : Cue b) (h : q.edge ∈ board B.M) :
    (factor B q).ref = originalObservation B.net B.price (factor B q) := by
  have p := board_mem.mp h
  have w := B.marked_row q.edge.1 p.1 p.2 (fun d => indicator (q.mark d)-indicator q.vacant)
  exact congrArg (indicator q.vacant + ·) w.symm

theorem i_box (a : Bool) : Box (indicator a) 1 := by unfold Box indicator; split <;> constructor <;> grind

theorem unit_box (B : Book b) (cap : ∀ x, rowStock (initial B.net) x B.price ≤ 1)
    (q : Cue b) (h : q.edge ∈ board B.M) : (factor B q).Boxed 1 := by
  have base : Box (factor B q).base 1 := i_box q.vacant
  have mark : ∀ i, Box ((factor B q).value i) 1 := fun _ => i_box _
  refine ⟨base,?_,mark⟩
  rw [forecast_eq B q h]
  exact observation_convex B.net B.price _ 1 base mark (fun i => Rat.le_of_lt (B.price_pos i))
    (cap _)

theorem read_eq (B : Book b) (S : State B.net) (q : Cue b) :
    S.valueAt (factor B q) = indicator (q.read (Book.chosen (B:=B) S)) := by
  have eq : (fun i => decide (B.stamp q.edge ∈ B.net.support i)) =
      (fun d => decide (q.edge ∈ refs d)) ∘ B.proposal := by
    funext i
    simp only [Function.comp_apply,B.locate]
  unfold State.valueAt
  rw [factor,read,Book.chosen,List.find?_map]
  simp only [eq]
  cases S.matching.find? ((fun d => decide (q.edge ∈ refs d)) ∘ B.proposal) <;> rfl

end Cue

abbrev Check (b : Nat) := List (List (Cue b))

def watch (B : Book b) (T : Check b) : ProductTest B.resources B.bids :=
  T.map (List.map (Cue.factor B))

def predicted (B : Book b) (T : Check b) : Rat :=
  total T (fun t => (t.map (fun q => q.forecast B)).prod)

def recorded (L : List (Trio b)) (T : Check b) : Rat :=
  total T (fun t => (t.map (fun q => indicator (q.read L))).prod)

theorem observe (B : Book b) (S : State B.net) (T : Check b) :
    actualTest S (watch B T) = recorded (Book.chosen (B:=B) S) T := by
  simp only [actualTest,watch,List.map_map,Function.comp_def,actualProduct,
    recorded,total,Cue.read_eq]

theorem predict (B : Book b) (T : Check b) :
    referenceTest (watch B T) = predicted B T := by
  simp only [referenceTest,watch,List.map_map,Function.comp_def,referenceProduct,
    predicted,total,Cue.factor]

end BHPT.PathCase.Engine.Round
