module
public import BHPT.PathCaseMultiplicityWatchReady
public import BHPT.AtomBulkFinishDoorInvoice

@[expose] public section

/-! The exact native experiment receipt realizes the original
`BulkWatch` readouts and can be consumed by an unchanged `Built`
object, with no fresh call to settle or choose. -/
namespace BHPT.AtomPrep
open Coins Nibble Binary PathCase

variable {v g j : Nat} {S : Fin j→AtomTemplate v g}
  {T U : List (AtomChoice S)} {a : Fin T.length→Rat}
variable {K M power : Nat} {L ν η C Q ε : Rat}
variable (P : RoundingSchedule (2*K+2) 1 C Q Q η)
    (tests : List (BulkWatch S))
local notation "Hord" => (padRank (atomChoiceHypergraph T) (2*K+2))
local notation "Ids" => (bulkRows tests)
local notation "Tau" => (bulkTest T a)
local notation "Sites" => (bulkSites S)
local notation "TauP" => (fun (f : BulkIndex S)=>liftTest (2*K+2) (Tau f))
local notation "SitesP" => (fun (f : BulkIndex S)=>List.map (oldSite (List.length T) (2*K+2)) (Sites f))
variable (reserve : BulkReserve T U K L ν)

theorem actual_watch_trace
    (A : CalibratedHistorySpec Hord P.J (2*K+2) v power (fractionRows Hord a Ids TauP) Ids TauP SitesP
  P.surv P.lam P.rowNoise (P.supportNoise*(v:Rat)) (2*(P.mixedNoise*(v:Rat))) P.rowNoise
    (Q*energyConstant (2*K+2) C*P.lam*P.lam*(v:Rat)))
    (data : FractionalTests (atomChoiceHypergraph T) a (2*K+2) 1 C (BulkIndex S) Ids Tau Sites)
    (C1 : 1≤C) (size : ∀ i∈Ids,((Sites i).length:Rat)≤Q*(v:Rat))
    (meter : ∀ W∈tests,BulkMeter S C W) (total : η*(v:Rat)+(((K+3)*M:Nat):Rat)*C≤ε*(v:Rat))
    (L0 : 0≤L) (ν0 : 0<ν) (v0 : 0<v) (rank : ∀ a,(S a).free≤K)
    (M0 : 0<M) (linear : η*(v:Rat)≤(M:Rat)) (square : (g:Rat)*(η*(v:Rat))≤((2*M*M:Nat):Rat))
    (one : (M:Rat)*bulkOnePrice v K L ν ≤ 1/(100*((K:Rat)+1)))
    (two : (M:Rat)*(M:Rat)*bulkTwoPrice v K L ν ≤ 1/(100*((K:Rat)+1)))
    (z : List (History Hord)×Rat)
    (hz : z∈histories (A.steps.map BoundedStep.trial) (initial Hord,[]))
    (ok : passes (A.steps.map BoundedStep.guard) z.1=true) :
    let R := reserve.native_factory (B:=2*K+2) L0 ν0 v0 η rank M0 linear square one two
    ∀ w∈histories (((R.plan z.1).steps (fun _=>none)).map BoundedStep.trial) (R.start z.1),
    ∃ (y : History Hord) (u : BackupSnapshot U (R.unpaid z.1) M)
      (receipt : BulkReceipt T U (projectPad (atomChoiceHypergraph T) (2*K+2) y.1) M),
      z.1.getLast?=some y ∧ w.1.getLast?=some u ∧ receipt.repair.paid=u.paid.paid ∧
      ∀ W∈tests,Box (W.cost receipt.paid.choices-W.mean T a) (ε*(v:Rat)) := by
  intro R w hw
  obtain ⟨y,hy⟩ := histories_last_exists _ _ z hz
  obtain ⟨u,hu⟩ := histories_last_exists _ _ w hw
  let Y := projectPad (atomChoiceHypergraph T) (2*K+2) y.1
  have done := projected_ordinary_test P C1 data A z hz ok y hy size
  have pub : publicOrdinary z.1=Y := by rw [publicOrdinary,hy]
  have miss : nativeDeficits η Y := by
    intro i
    exact actual_atom_vacancy_bound T Y (atomDeficitMask S i) _ (done (.inl i)
      (List.mem_append_left _ (List.mem_map.mpr ⟨i,any_deficit_label i,rfl⟩)))
  have pm : nativeDeficits η (publicOrdinary z.1) := pub.symm ▸ miss
  obtain ⟨rec,eq⟩ := reserve.factory_receipt (B:=2*K+2) L0 ν0 v0 η rank M0 linear square one two z.1 pm w hw u hu
  let rec' : BulkReceipt T U Y M := pub ▸ rec
  have eq_map {x x' : State (atomChoiceHypergraph T)} (h : x=x') (r : BulkReceipt T U x M) :
      ((h ▸ r : BulkReceipt T U x' M)).repair.paid=r.repair.paid := by subst x'; rfl
  refine ⟨y,u,rec',hy,hu,(eq_map pub rec).trans eq,?_⟩
  intro W h
  have pay := done (.inr W) (List.mem_append_right _ (List.mem_map.mpr ⟨W,h,rfl⟩))
  change Box (actualTest Y (BulkWatch.test T a W)-referenceTest (BulkWatch.test T a W)) (η*(v:Rat)) at pay
  rw [W.actual,W.reference] at pay
  have bill := (meter W h).charge reserve rec' rank (show 0≤C by grind)
  exact (rec'.corrected W a _ _ pay bill).weaken total

end BHPT.AtomPrep
