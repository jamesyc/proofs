module
public import BHPT.SmallCoreForestTail

@[expose] public section

/-! Finite selection against simultaneous bad tests on an actual
uniform forest run; positive expected slack gives one real trace. -/
namespace BHPT.SmallCore
namespace ForestRun

open Coins Nibble
variable {α : Type}

theorem mean_add (R : ForestRun w n) (f g : List (Fin w)→Rat) :
    R.mean (fun tr => f tr+g tr)=R.mean f+R.mean g := by
  induction R generalizing f g with
  | finished => rfl
  | draw A pos nd next ih => simp only [mean,ih,forestAverage_add]

theorem mean_sum (R : ForestRun w n) (A : List α) (f : α→List (Fin w)→Rat) :
    R.mean (fun tr => (A.map (fun a => f a tr)).sum) =
      (A.map fun a => R.mean (f a)).sum := by
  induction A with
  | nil => exact mean_const R 0
  | cons a A ih => simp only [List.map_cons,List.sum_cons,mean_add,ih]

/-- Strictly more than a vacuous mean bound: a legal trace lies below
the supplied threshold. No independence or universal quantification over
unreachable assignments is used. -/
theorem exists_below (R : ForestRun w n) (f : List (Fin w)→Rat) (target : Rat)
    (average : R.mean f<target) : ∃ tr, R.Reached tr ∧ f tr<target := by
  apply Classical.byContradiction
  intro no
  have all tr (reached : R.Reached tr) : target≤f tr := by
    by_cases h : f tr<target
    · exact False.elim (no ⟨tr,reached,h⟩)
    · grind
  have h := mean_mono R (fun _ => target) f all
  rw [mean_const] at h
  grind

/-- Return a single reachable trace good for every test when their
total bad mass is strictly less than one. -/
theorem exists_no_bad (R : ForestRun w n) (A : List α) (bad : α→List (Fin w)→Bool)
    (budget : (A.map (fun a => R.mean (fun tr => indicator (bad a tr)))).sum<1) :
    ∃ tr, R.Reached tr ∧ ∀ a∈A, bad a tr=false := by
  let count (tr : List (Fin w)) := (A.map (fun a => indicator (bad a tr))).sum
  have meanSmall : R.mean count<1 := by
    change R.mean (fun tr => (A.map (fun a => indicator (bad a tr))).sum)<1
    rw [mean_sum]
    exact budget
  obtain ⟨tr,hr,small⟩ := exists_below R count 1 meanSmall
  refine ⟨tr,hr,?_⟩
  intro a ha
  cases hx : bad a tr with
  | false => rfl
  | true =>
    have ex := one_mem_le_sum A (fun u => indicator (bad u tr))
      (by intro u _; unfold indicator; split <;> decide) ha
    simp only [hx,indicator,ite_true] at ex
    change (A.map (fun a => indicator (bad a tr))).sum < 1 at small
    exact ((Rat.not_le.mpr small) ex).elim

/-- A single legal trace can simultaneously avoid every protected
failure and keep the number of difficult rows below its threshold. This
is the union-plus-Markov step, with no independence between the risks. -/
theorem exists_few_bad (R : ForestRun w n) (hard ordinary : List α)
    (badHard badOrdinary : α→List (Fin w)→Bool) (cut : Rat) (cutPos : 0<cut)
    (budget : (hard.map (fun a => R.mean (fun tr => indicator (badHard a tr)))).sum+
      (ordinary.map (fun a => R.mean (fun tr => indicator (badOrdinary a tr)))).sum/cut<1) :
    ∃ tr, R.Reached tr ∧ (∀ a∈hard, badHard a tr=false) ∧
      (ordinary.map (fun a => indicator (badOrdinary a tr))).sum<cut := by
  let fh (tr : List (Fin w)) := (hard.map fun a => indicator (badHard a tr)).sum
  let fo (tr : List (Fin w)) := (ordinary.map fun a => indicator (badOrdinary a tr)).sum
  let combined (tr : List (Fin w)) := fh tr + cut⁻¹*fo tr
  have small : R.mean combined<1 := by
    unfold combined fh fo
    rw [mean_add,mean_scale,mean_sum,mean_sum,Rat.mul_comm cut⁻¹,←Rat.div_def]
    exact budget
  obtain ⟨tr,legal,ok⟩ := exists_below R combined 1 small
  have zero (b : Bool) : 0≤indicator b := by cases b <;> decide
  have h0 : 0≤fh tr := sum_nonneg hard _ (fun a _ => zero (badHard a tr))
  have o0 : 0≤fo tr := sum_nonneg ordinary _ (fun a _ => zero (badOrdinary a tr))
  have inv0 : 0≤cut⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr cutPos)
  have scaled0 := Rat.mul_nonneg inv0 o0
  have invCancel := Rat.inv_mul_cancel cut (Rat.ne_of_gt cutPos)
  change fh tr + cut⁻¹*fo tr<1 at ok
  refine ⟨tr,legal,?_,?_⟩
  · intro a ha
    cases h : badHard a tr with
    | false => rfl
    | true =>
      have le : 1≤fh tr := by
        simpa only [fh,h,indicator,ite_true] using
          (one_mem_le_sum hard (fun u => indicator (badHard u tr)) (fun u _ => zero (badHard u tr)) ha)
      grind
  · change fo tr<cut
    by_cases h : fo tr<cut
    · exact h
    · have opposite : cut≤fo tr := by grind
      have scale := Rat.mul_le_mul_of_nonneg_left opposite inv0
      rw [invCancel] at scale
      grind

end ForestRun
end BHPT.SmallCore
