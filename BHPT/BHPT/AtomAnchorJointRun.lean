module
public import BHPT.AtomAnchorScoreCutoff

@[expose] public section

/-! The same actual paid chronological run can satisfy both its
signed forecasts and its hard contact limits. Prices can differ
between tests; no step or resource is resampled for a test. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun

open Coins Nibble
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
variable {A P : NativeAnchorState D v O E} {W : List (Fin g)}

def Reaches : ∀ {B : NativeAnchorState D v O E} {U : List (Fin g)},
    NativeAnchorRun good p B U→NativeAnchorState D v O E→Trace v→Prop
  | _,_,.finish B _,Q,[] => Q=B
  | _,_,.draw _ _ _ _ row next,Q,u::t => ∃ h : 0<row.mass u,Reaches (next u h) Q t
  | _,_,_,_,_ => False

theorem Reaches.length_done (R : NativeAnchorRun good p A W) {t : Trace v} (reachable : R.Reaches P t) :
    t.length=W.length ∧ P.cur.done := by
  induction R generalizing t with
  | finish B done =>
    cases t with
    | nil =>
      have e : P=B := reachable
      exact ⟨rfl,e.symm ▸ done⟩
    | cons _ _ => exact False.elim reachable
  | draw B i U hk row next ih =>
    cases t with
    | nil => exact False.elim reachable
    | cons u t =>
      obtain ⟨h,q⟩ := reachable
      obtain ⟨e,done⟩ := ih u h q
      exact ⟨by simp only [List.length_cons,e],done⟩

theorem positive_actual (R : NativeAnchorRun good p A W) (f : Test D v O E)
    (pos : 0<R.mean f) : ∃ P t,R.Reaches P t ∧ 0<f P t := by
  induction R generalizing f with
  | finish B _ => exact ⟨B,[],rfl,pos⟩
  | draw B i U hk row next ih =>
    let test (u : Fin v) := fun Q tr => f Q (u::tr)
    have g : ∃ u,∃ h : 0<row.mass u,0<(next u h).mean (test u) := by
      by_cases yes : ∃ u,∃ h : 0<row.mass u,0<(next u h).mean (test u)
      · exact yes
      · have no : (NativeAnchorRun.draw B i U hk row next).mean f≤0 := by
          change anchorSum _≤0
          have cut := rat_sum_map_le (List.finRange v) (fun u => if h : 0<row.mass u then
            row.mass u*(next u h).mean (test u) else 0) (fun _ => 0) (fun u _ => by
              split
              · rename_i h
                have h' := Rat.not_lt.mp (fun q => yes ⟨u,h,q⟩)
                simpa only [Rat.mul_zero] using Rat.mul_le_mul_of_nonneg_left h' (row.bounds u).1
              · exact Rat.le_refl)
          rw [rat_sum_const,Rat.mul_zero] at cut
          exact cut
        exact False.elim ((Rat.not_lt.mpr no) pos)
    obtain ⟨u,h,q⟩ := g
    obtain ⟨Q,t,pay,meet⟩ := ih u h (test u) q
    exact ⟨Q,u::t,⟨h,pay⟩,meet⟩

structure Alarm (R : NativeAnchorRun good p A W) where
  fail : NativeAnchorState D v O E→Trace v→Bool
  cost : Rat
  upper : R.mean (fun Q t => indicator (fail Q t))≤cost

private theorem alarm_mono (R : NativeAnchorRun good p A W) (L : List (R.Alarm)) :
    R.mean (fun P t => (L.map (fun a => indicator (a.fail P t))).sum)≤(L.map Alarm.cost).sum := by
  induction L with
  | nil =>
    have h := R.mean_scale 0 (fun _ _ => 1)
    simp only [List.map_nil,List.sum_nil,Rat.zero_mul] at h ⊢
    rw [h]
    exact Rat.le_refl
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,mean_add]
    exact rat_add_le a.upper ih

private theorem sum_least_hit (L : List Bool) (m : true∈L) :
    1≤(L.map indicator).sum := by
  induction L with
  | nil => simp at m
  | cons a L ih =>
    cases a
    · have h : true∈L := by simpa only [List.mem_cons,Bool.true_eq_false,false_or] using m
      simpa only [List.map_cons,List.sum_cons,indicator,ite_false,Bool.false_eq_true,Rat.zero_add] using ih h
    · have z := sum_nonneg L indicator (fun u _ => by cases u <;> decide)
      simp only [List.map_cons,List.sum_cons,indicator,ite_true] at *
      grind

/-- A single reachable paid trace simultaneously satisfies all
accounted tests, including a mixture of signed upper/lower tails
and set-overload alarms. -/
theorem choose_joint_alarms (R : NativeAnchorRun good p A W) (L : List (R.Alarm))
    (total : (L.map Alarm.cost).sum<1) :
    ∃ P t,R.Reaches P t ∧ ∀ a∈L,a.fail P t=false := by
  let bad : Test D v O E := fun Q t => (L.map fun a => indicator (a.fail Q t)).sum
  have x : R.mean bad<1 := by
    have y := alarm_mono R L
    change R.mean bad≤_ at y
    grind
  have pos : 0<R.mean (fun Q t => 1+(-1)*bad Q t) := by
    rw [R.mean_add,R.mean_one,R.mean_scale]
    change R.mean bad<1 at x
    grind
  obtain ⟨Q,t,act,h⟩ := R.positive_actual _ pos
  refine ⟨Q,t,act,?_⟩
  intro a m
  cases yes : a.fail Q t
  · rfl
  · have hit : true∈L.map (fun b => b.fail Q t) := List.mem_map.mpr ⟨a,m,yes⟩
    have row := sum_least_hit _ hit
    simp only [List.map_map,Function.comp_def] at row
    change 1≤bad Q t at row
    grind

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
