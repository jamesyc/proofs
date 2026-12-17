module
public import BHPT.SmallCoreHybridRun

@[expose] public section

/-! Charge all hybrid-law observations against the exact reached
physical word. Fixed singleton placements do not add random mass
to the ordinary-load observation when their original read is zero. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted.Hybrid
open SafePairs
open Chronology (Ledger Task ready options next)
variable {F : Family b} {r p : Nat}
variable {P : SampleFactorial.PoolLayout b p} {mode : Mode b} {a : Fin b} {stop : Ledger F r→Bool}
  {policy : Policy P mode F r} {S : Ledger F r} {T : List (Task F p r)} {R : Run b T.length}

structure Entered (policy : Policy P mode F r) where
  base : Visit (F:=F) (r:=r) P mode
  row : Row P mode base.before base.task
  sound : row=policy base.before base.task base.okay

namespace Entered

noncomputable def forecast (V : Entered policy) (read : Ledger F r→Task F p r→Fin b→Rat) : Rat :=
  V.row.law.average (fun x => read V.base.before V.base.task x.val)

theorem forecast_zero (V : Entered policy) (read : Ledger F r→Task F p r→Fin b→Rat)
    (zero : ∀ x,read V.base.before V.base.task x=0) :
    V.forecast read=0 := by
  unfold forecast
  calc
    _=V.row.law.average (fun _ => 0) := V.row.law.average_eq _ _ (fun x => zero x.val)
    _=0 := V.row.law.average_const 0

theorem actual_weighted {kind : Task F p r→ChoiceKind} {weight : Fin b→Rat}
    {positive : ∀ x,0<weight x} {price : Ledger F r→Task F p r→Fin b→Rat}
    (V : Entered (choosePolicy P mode kind weight positive price)) (h : kind V.base.task=.proportional)
    (v : Ledger F r→Task F p r→Rat) (x : Fin b) :
    V.forecast (fun S t y => if y=x then v S t else 0)=
      if x∈options P mode V.base.before V.base.task then
        v V.base.before V.base.task*weight x/rowMass (options P mode V.base.before V.base.task) weight else 0 := by
  unfold forecast
  rw [V.sound]
  unfold choosePolicy
  rw [h]
  exact Row.weighted_named V.base.okay weight positive x (v V.base.before V.base.task)

end Entered

namespace Walk

noncomputable def entered : ∀ {S T R},Walk P mode a stop policy S T R→
    List (Fin b)→List (Entered policy)
  | _,_,_,.finish _,_ => []
  | _,_,_,.frozen _ _ _,_ => []
  | _,_,_,.move _ _ _ _ _ _ _ _ _,[] => []
  | _,_,_,.move S t _ _ okay row sound _ rest,x::tr =>
    if yes : x∈row.labels then ⟨⟨S,t,okay⟩,row,sound⟩::entered (rest ⟨x,yes⟩) tr else []

theorem realized_extends (D : Walk P mode a stop policy S T R) (tr : List (Fin b))
    (live : R.Reached tr) : S.block.Extends (D.realized tr).block := by
  induction D generalizing tr with
  | finish | frozen => exact ⟨fun _ _ h => h,fun _ h => h⟩
  | move S t T alive okay row sound branches rest ih =>
    cases live with
    | @step _ _ _ _ _ x tr went =>
      simp only [realized,dite_eq_left x.property]
      exact Chronology.state_extends_trans (Chronology.one P mode S t okay (row.lift x)).recorded.retains (ih x tr went)

theorem entered_extends (D : Walk P mode a stop policy S T R) (tr : List (Fin b))
    (live : R.Reached tr) : ∀ v∈D.entered tr,v.base.before.block.Extends (D.realized tr).block := by
  induction D generalizing tr with
  | finish | frozen => simp [entered]
  | move S t T alive okay row sound branches rest ih =>
    cases live with
    | @step _ _ _ _ _ x tr went =>
      simp only [entered,realized,dite_eq_left x.property,List.mem_cons]
      intro v hv
      rcases hv with top | h
      · subst v
        exact Chronology.state_extends_trans (Chronology.one P mode S t okay (row.lift x)).recorded.retains
          ((rest x).realized_extends tr went)
      · exact ih x tr went v h

theorem entered_tasks_prefix (D : Walk P mode a stop policy S T R) (tr : List (Fin b))
    (live : R.Reached tr) : ∃ A,T=(D.entered tr).map (fun v => v.base.task)++A := by
  induction D generalizing tr with
  | finish => exact ⟨[],rfl⟩
  | frozen S T h => exact ⟨T,rfl⟩
  | move S t T alive okay row sound branches rest ih =>
    cases live with
    | @step _ _ _ _ _ x tr went =>
      obtain ⟨A,e⟩ := ih x tr went
      refine ⟨A,?_⟩
      simp only [entered,dite_eq_left x.property,List.map_cons,List.cons_append]
      exact congrArg (List.cons t) e

theorem entered_full (D : Walk P mode a stop policy S T R) (tr : List (Fin b))
    (live : R.Reached tr) (safe : stop (D.realized tr)=false) : (D.entered tr).map (fun v => v.base.task)=T := by
  induction D generalizing tr with
  | finish => rfl
  | frozen S T h =>
    change stop S=false at safe
    rw [safe] at h
    contradiction
  | move S t T alive okay row sound branches rest ih =>
    cases live with
    | @step _ _ _ _ _ x tr went =>
      simp only [entered,realized,dite_eq_left x.property,List.map_cons] at safe ⊢
      exact congrArg (List.cons t) (ih x tr went safe)

theorem actual_task (D : Walk P mode a stop policy S T R) (tr : List (Fin b)) (live : R.Reached tr)
    (V : Entered policy) (present : V∈D.entered tr) : V.base.task∈T := by
  obtain ⟨A,h⟩ := D.entered_tasks_prefix tr live
  have m : V.base.task∈(D.entered tr).map (fun v => v.base.task) := List.mem_map.mpr ⟨V,present,rfl⟩
  exact h.symm ▸ List.mem_append_left A m

theorem observed_compensator (D : Walk P mode a stop policy S T R) (tr : List (Fin b))
    (live : R.Reached tr) (B0 : 0≤B) (read : Ledger F r→Task F p r→Fin b→Rat)
    (valid : ∀ S t x,0≤read S t x ∧ read S t x≤B) :
    ((D.score B0 read valid).observed tr).2=rowMass (D.entered tr) (fun v => v.forecast read) := by
  induction D generalizing tr with
  | finish => cases live; rfl
  | frozen S T stop =>
    change ((Score.zeros B0 (.frozen a T.length)).observed tr).2=0
    rw [Score.zeros_observed]
  | move S t T alive okay row sound branches rest ih =>
    cases live with
    | @step _ _ _ _ _ x tr went =>
      simp only [score,Score.observed,entered,dite_eq_left x.property,ScoreRow.mu]
      change row.law.average (fun x => read S t x.val)+(((rest x).score B0 read valid).observed tr).2=
        row.law.average (fun x => read S t x.val)+rowMass ((rest x).entered tr) (fun v => v.forecast read)
      rw [ih x tr went]

end Walk
end BHPT.SmallCore.BlockEligibility.Weighted.Hybrid
