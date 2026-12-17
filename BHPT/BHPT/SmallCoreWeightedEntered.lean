module
public import BHPT.SmallCoreTinyMean

@[expose] public section

/-! Reaching a weighted word exposes an exact prefix of original
tasks. Scalar forecasts and fixed-host exclusion fees use the same
prior states, not an independently supplied action list. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted
open SafePairs
open Chronology (Ledger Task ready options next)
variable {F : Family b} {r p : Nat}

structure Visit (P : SampleFactorial.PoolLayout b p) (mode : Mode b) where
  before : Ledger F r
  task : Task F p r
  okay : ready P mode before task

namespace Visit
variable {P : SampleFactorial.PoolLayout b p} {mode : Mode b}

def fee (v : Visit (F:=F) (r:=r) P mode) : Charge F :=
  ⟨v.before.block,v.task.read.guest,v.task.original,v.task.read.weight,v.task.read.weight0⟩

noncomputable def expectation (v : Visit (F:=F) (r:=r) P mode)
    (weight : Fin b→Rat) (positive : ∀ x,0<weight x)
    (read : Ledger F r→Task F p r→Fin b→Rat) : Rat :=
  (actualLaw P mode v.before v.task v.okay weight positive).average
    (fun x => read v.before v.task x.val)

theorem named_expectation (v : Visit (F:=F) (r:=r) P mode)
    (weight : Fin b→Rat) (positive : ∀ x,0<weight x)
    (value : Ledger F r→Task F p r→Rat) (j : Fin b) :
    v.expectation weight positive (fun S t x => if x=j then value S t else 0)=
      if j∈options P mode v.before v.task then
        value v.before v.task*weight j/rowMass (options P mode v.before v.task) weight else 0 :=
  Law.named_hit_mean (Chronology.options_nodup P mode v.before v.task)
    (Nat.lt_of_lt_of_le (P.pos v.task.read.pool) v.okay.2)
    weight (fun x _ => positive x) (value v.before v.task) j

end Visit

namespace Program
variable {P : SampleFactorial.PoolLayout b p} {mode : Mode b} {a : Fin b}
  {stop : Ledger F r→Bool} {weight : Fin b→Rat} {positive : ∀ x,0<weight x}
  {S : Ledger F r} {T : List (Task F p r)} {R : Run b T.length} {B : Rat}

noncomputable def entered : ∀ {S T R},Program P mode a stop weight positive S T R→
    List (Fin b)→List (Visit (F:=F) (r:=r) P mode)
  | _,_,_,.finish _,_ => []
  | _,_,_,.frozen _ _ _,_ => []
  | _,_,_,.moving _ _ _ _ _ _ _,[] => []
  | _,_,_,.moving S t _ _ okay _ entry,x::tr =>
    if yes : x∈options P mode S t then ⟨S,t,okay⟩::entered (entry ⟨x,yes⟩) tr else []

theorem realized_extends (D : Program P mode a stop weight positive S T R) (tr : List (Fin b))
    (live : R.Reached tr) : S.block.Extends (D.realized tr).block := by
  induction D generalizing tr with
  | finish | frozen => exact ⟨fun _ _ h => h,fun _ h => h⟩
  | moving S t T alive okay branches entry ih =>
    cases live with
    | @step _ _ _ _ _ x tr went =>
      simp only [realized,dite_eq_left x.property]
      exact Chronology.state_extends_trans (Chronology.one P mode S t okay x).recorded.retains (ih x tr went)

theorem entered_extends (D : Program P mode a stop weight positive S T R) (tr : List (Fin b))
    (live : R.Reached tr) : ∀ v∈D.entered tr,v.before.block.Extends (D.realized tr).block := by
  induction D generalizing tr with
  | finish | frozen => simp [entered]
  | moving S t T alive okay branches entry ih =>
    cases live with
    | @step _ _ _ _ _ x tr went =>
      simp only [entered,realized,dite_eq_left x.property,List.mem_cons]
      intro v hv
      rcases hv with top | h
      · subst v
        exact Chronology.state_extends_trans (Chronology.one P mode S t okay x).recorded.retains
          ((entry x).realized_extends tr went)
      · exact ih x tr went v h

theorem entered_tasks_prefix (D : Program P mode a stop weight positive S T R) (tr : List (Fin b))
    (live : R.Reached tr) : ∃ A,T=(D.entered tr).map Visit.task++A := by
  induction D generalizing tr with
  | finish => exact ⟨[],rfl⟩
  | frozen S T h => exact ⟨T,rfl⟩
  | moving S t T alive okay branches entry ih =>
    cases live with
    | @step _ _ _ _ _ x tr went =>
      obtain ⟨A,e⟩ := ih x tr went
      refine ⟨A,?_⟩
      simp only [entered,dite_eq_left x.property,List.map_cons,List.cons_append]
      exact congrArg (List.cons t) e

theorem entered_full (D : Program P mode a stop weight positive S T R) (tr : List (Fin b))
    (live : R.Reached tr) (safe : stop (D.realized tr)=false) : (D.entered tr).map Visit.task=T := by
  induction D generalizing tr with
  | finish => rfl
  | frozen S T h =>
    change stop S=false at safe
    rw [safe] at h
    contradiction
  | moving S t T alive okay branches entry ih =>
    cases live with
    | @step _ _ _ _ _ x tr went =>
      simp only [entered,realized,dite_eq_left x.property,List.map_cons] at safe ⊢
      exact congrArg (List.cons t) (ih x tr went safe)

theorem observed_compensator (D : Program P mode a stop weight positive S T R) (tr : List (Fin b))
    (live : R.Reached tr) (B0 : 0≤B) (read : Ledger F r→Task F p r→Fin b→Rat)
    (valid : ∀ S t x,0≤read S t x ∧ read S t x≤B) :
    ((D.score B0 read valid).observed tr).2=
      rowMass (D.entered tr) (fun v => v.expectation weight positive read) := by
  induction D generalizing tr with
  | finish => cases live; rfl
  | frozen S T stop =>
    change ((Score.zeros B0 (.frozen a T.length)).observed tr).2=0
    rw [Score.zeros_observed]
  | moving S t T alive okay branches entry ih =>
    cases live with
    | @step _ _ _ _ _ x tr went =>
      simp only [score,Score.observed,entered,dite_eq_left x.property,ScoreRow.mu]
      change (actualLaw P mode S t okay weight positive).average (fun x => read S t x.val)+
        (((entry x).score B0 read valid).observed tr).2=
          (actualLaw P mode S t okay weight positive).average (fun x => read S t x.val)+
            rowMass ((entry x).entered tr) (fun v => v.expectation weight positive read)
      rw [ih x tr went]

theorem entered_guest_fee_exact (D : Program P mode a stop weight positive S T R)
    (tr : List (Fin b)) (live : R.Reached tr) (i : Fin b) (j : Fin p) :
    rowMass ((D.entered tr).filter (fun v => decide (v.task.read.pool=j))) (fun v => v.fee.guestFee i)≤
      SampleFactorial.siteMass (T.map Task.read) i j := by
  obtain ⟨A,h⟩ := D.entered_tasks_prefix tr live
  have e : rowMass ((D.entered tr).filter (fun v => decide (v.task.read.pool=j))) (fun v => v.fee.guestFee i)=
      SampleFactorial.siteMass (((D.entered tr).map Visit.task).map Task.read) i j := by
    rw [rowMass_filter]
    unfold SampleFactorial.siteMass
    rw [rowMass_map,rowMass_map]
    apply rowMass_congr
    intro v _
    unfold Visit.fee Charge.guestFee
    dsimp only []
    by_cases hp : v.task.read.pool=j <;> by_cases hg : v.task.read.guest=i <;> simp [hp,hg]
  rw [e]
  have t : ∃ L : List (SampleFactorial.Site b p),
      T.map Task.read=((D.entered tr).map Visit.task).map Task.read++L := by
    refine ⟨A.map Task.read,?_⟩
    exact (congrArg (List.map Task.read) h).trans List.map_append
  obtain ⟨L,eq⟩ := t
  rw [eq]
  unfold SampleFactorial.siteMass
  simp only [rowMass,List.map_append,List.sum_append]
  have z := SampleFactorial.siteMass_nonneg L i j
  simp only [SampleFactorial.siteMass,rowMass] at z
  grind

end Program
end BHPT.SmallCore.BlockEligibility.Weighted
