module
public import BHPT.PathCaseMultiplicityTerminalBudget
public import BHPT.PathCaseMultiplicityFactory
public import BHPT.PathCaseMultiplicityChart

@[expose] public section

/-! Hooks that hold unconditionally on the original combined weighted
experiment: positive total good mass, and actual ordinary projected
tests along every admitted trajectory. -/
namespace BHPT.PathCase
open Coins Nibble Binary AtomPrep

theorem histories_last_exists {S : Type} (T : List (S→List (S×Rat))) (s : S)
    (z : List S×Rat) (m : z∈histories T s) : ∃ a,z.1.getLast?=some a := by
  have fst := histories_root T s z m
  cases h : z.1 with
  | nil => rw [h] at fst; contradiction
  | cons a as =>
    have ne : a::as≠[] := List.cons_ne_nil _ _
    rw [List.getLast?_eq_some_getLast ne]
    exact ⟨_,rfl⟩

namespace ReserveFactory
variable {n v m j g : Nat} {G : Hypergraph n m} {ι : Type}
variable {J B N K : Nat} {Rows : List (TrackedRow n m)} {L : List ι}
    {T : ι→ProductTest n m} {U : ι→List (Fin n)} {s lam r u t rb tb : Rat}
variable {F : Fin j→AtomTemplate v g} {M rank : Nat} {p q : Rat}
variable (A : CalibratedHistorySpec G J B N K Rows L T U s lam r u t rb tb)
variable {V : List (AtomChoice F)} (R : ReserveFactory (G:=G) V M rank p q)

theorem experiment_nonnegative (init : History G)
    (z : (Σ h : List (History G),List (BackupSnapshot V (R.unpaid h) M))×Rat)
    (hz : z∈R.experiment A init) : 0≤z.2 := by
  unfold experiment jointOutcomes at hz
  apply bind_nonnegative _ _ _ _ z hz
  · apply histories_nonnegative
    intro t ht x a am
    obtain ⟨step,_,rfl⟩ := List.mem_map.mp ht
    exact step.nonnegative x a am
  · intro h _ a am
    apply histories_nonnegative _ _ _ a am
    intro t ht x a am
    obtain ⟨step,_,rfl⟩ := List.mem_map.mp ht
    exact step.nonnegative x a am

theorem success_half (room : 2*J≤N) :
    (1/2:Rat)≤weightedEvent (R.experiment A (initial G,[])) (R.success A) := by
  rw [R.success_mass]
  exact Rat.le_trans (ordinary_success_more_than_half N J (by have := A.N2; omega) room)
    (A.complete_ordinary_floor (initial G,[]) (fun row _=>stock_row_initial G row.1 row.2 s B (r+rb)))

end ReserveFactory

variable {v m B D N K : Nat} {G : Hypergraph v m} {ι : Type}
variable {L : List ι} {T : ι→ProductTest v m} {U : ι→List (Fin v)} {C Ucap Tcap η : Rat}
variable {a : Fin m→Rat}

theorem projected_ordinary_test
    (P : RoundingSchedule B D C Ucap Tcap η) (C1 : 1≤C)
    (data : FractionalTests G a B D C ι L T U)
    (A : CalibratedHistorySpec (padRank G B) P.J B N K (fractionRows (padRank G B) a L (fun i=>liftTest B (T i))) L
      (fun i=>liftTest B (T i)) (fun i=>(U i).map (oldSite m B)) P.surv P.lam
      P.rowNoise (P.supportNoise*(N:Rat)) (2*(P.mixedNoise*(N:Rat))) P.rowNoise
      (Tcap*energyConstant B C*P.lam*P.lam*(N:Rat)))
    (z : List (History (padRank G B))×Rat) (hz : z∈histories (A.steps.map BoundedStep.trial) (initial (padRank G B),[]))
    (ok : passes (A.steps.map BoundedStep.guard) z.1=true)
    (y : History (padRank G B)) (last : z.1.getLast?=some y)
    (size : ∀ i∈L,((U i).length:Rat)≤Ucap*(N:Rat)) :
    ∀ i∈L,Box (actualTest (projectPad G B y.1) (T i)-referenceTest (T i)) (η*(N:Rat)) := by
  intro i hi
  let lift := lift_fractional_tests G B D C a L T U data
  have h := chronological_terminal_budget P C1 A z hz ok y last i hi
    (fun t ht=>(lift.shape i hi t ht).1) (lift.boxed i hi) (lift.covers i hi)
    (fun x _=>lift.degree i hi x) (by simpa only [List.length_map] using size i hi)
  rwa [lift_test_actual,lift_test_reference] at h

end BHPT.PathCase
