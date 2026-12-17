module
public import BHPT.AtomTraceLaw

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble
variable {v : Nat} {p : Rat}

def restrictTrace (test : Trace v→Bool) (s : WeightedTrace v) : WeightedTrace v :=
  (s.1,if test s.1 then s.2 else 0)

def prependConstraint (D : FiniteDemand v p) (test : Trace v→Bool) : Trace v→Bool
  | [] => false
  | x::s => test s && agrees x D.prescribed

def traceConstraint (D : List (FiniteDemand v p)) (test : Trace v→Bool) : Trace v→Bool :=
  D.foldl (fun t d => prependConstraint d t) test

theorem reveal_mask_commute (D : FiniteDemand v p) (test : Trace v→Bool)
    (F : List (WeightedTrace v)) :
    reveal D (F.map (restrictTrace test)) =
      (reveal (freeStep D.step) F).map (restrictTrace (prependConstraint D test)) := by
  unfold reveal
  simp only [List.flatMap_map,List.map_flatMap]
  congr 1
  funext s
  unfold nextTraces
  simp only [List.map_map,Function.comp_def,restrictTrace,prependConstraint,freeStep,agrees,ite_true]
  apply List.map_congr_left
  intro x _
  change (x::s.1,if agrees x D.prescribed then (if test s.1 then s.2 else 0)*D.step.mass s.1 x else 0)=
    (x::s.1,if test s.1 && agrees x D.prescribed then s.2*D.step.mass s.1 x else 0)
  by_cases a : test s.1=true <;> by_cases b : agrees x D.prescribed=true <;>
    simp [a,b,Rat.zero_mul]

theorem trace_mask_commute (A : List (FiniteDemand v p)) (test : Trace v→Bool)
    (F : List (WeightedTrace v)) :
    runReveals A (F.map (restrictTrace test))=
      (runReveals (A.map fun d => freeStep d.step) F).map (restrictTrace (traceConstraint A test)) := by
  induction A generalizing F test with
  | nil => rfl
  | cons D A ih =>
    change runReveals A (reveal D (F.map (restrictTrace test))) =
      (runReveals (A.map fun d => freeStep d.step) (reveal (freeStep D.step) F)).map
        (restrictTrace (traceConstraint A (prependConstraint D test)))
    rw [reveal_mask_commute]
    exact ih (prependConstraint D test) (reveal (freeStep D.step) F)

theorem trace_mean_of_restriction (F : List (WeightedTrace v)) (test : Trace v→Bool) :
    totalTraceMass (F.map (restrictTrace test))=traceMean F (fun s => indicator (test s)) := by
  unfold totalTraceMass traceMean
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro s _
  cases b : test s.1 <;> simp [restrictTrace,indicator,b,Rat.mul_zero,Rat.mul_one]

theorem trace_constraint_probability (A : List (FiniteDemand v p)) (F : List (WeightedTrace v)) :
    traceMean (runReveals (A.map fun d => freeStep d.step) F)
        (fun s => indicator (traceConstraint A (fun _ => true) s))=totalTraceMass (runReveals A F) := by
  rw [←trace_mean_of_restriction,←trace_mask_commute]
  have e : (restrictTrace (fun _ : Trace v => true))=id := by
    funext s
    rfl
  rw [e,List.map_id]

/-- Actual unforced trace probabilities, not those of an artificial
product: a cylinder selecting some coordinates of the same reveal law
is bounded by the product of only its prescribed-position caps. -/
theorem trace_cylinder_probability_bound (A : List (FiniteDemand v p)) (F : List (WeightedTrace v))
    (p0 : 0≤p) (pos : ∀ s∈F,0≤s.2) :
    traceMean (runReveals (A.map fun d => freeStep d.step) F)
        (fun s => indicator (traceConstraint A (fun _ => true) s)) ≤
      p^(prescribedCount A)*totalTraceMass F := by
  rw [trace_constraint_probability]
  exact reveal_prescribed_bound p0 A F pos

end BHPT.AtomPrep
