module
public import BHPT.SmallCoreHeavyAddresses

@[expose] public section
namespace BHPT.SmallCore.Heavy
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open DiffuseOwner DiffuseOwner.SampleSchedule DiffuseOwner.SampleSchedule.Plan Weighted.Hybrid.TinyTape
variable {F : Family b} {T R : Nat} {A : Source F T R}

namespace Phases
variable (P : Phases A)

theorem original (s : Task F 1 4) (sm : s∈P.all) :
    s.original∈(F s.read.guest).coreLabels ∧ s.original∉A.seed.live s.read.guest := by
  obtain ⟨tag,i,u,m,rfl⟩ := P.genuine _ sm
  exact A.off i u m

/-- Charge a physical predecessor either to this guest's seat in the
seed, or to a specific earlier nonseed parent's register-1 booking.
The second charge holds across the sample/greedy boundary. -/
theorem underlying {E : Ledger F 4} (e : Entry A) (real : P.Actual E e) (x : Fin b)
    (hit : x∈e.state.block.predecessorNames e.step.read.guest e.step.original) :
    e.step.read.guest∈A.seed.usersOf x ∨
      ∃ s∈P.all,A.debit E.block x s e.step=(e.step.increment 3:Rat) := by
  obtain ⟨L,K,ys,cut,tr,keep,_⟩ := real
  obtain ⟨v,vm,ad,loc⟩ := (e.state.block.predecessor_names_iff _ _ _).mp hit
  by_cases seen : v∈A.seed.live e.step.read.guest
  · left
    exact (A.seed.users_iff _ _).mpr (List.mem_map.mpr
      ⟨v,seen,(tr.keeps_original _ _ seen).2.symm.trans loc⟩)
  right
  obtain ⟨a,am,eq,past⟩ := tr.new_original_has_task _ v vm seen
  have used : a∈P.all := cut ▸ List.mem_append_left _ am
  have ord := (P.before_task cut a am eq).2
  rw [past] at ord
  have live := P.original e.step (cut ▸ List.mem_append_right _ List.mem_cons_self)
  have adj := (F e.step.read.guest).graph.adj_symm ad
  have isChild := (children_iff _ (A.root e.step.read.guest) _ _ _).mpr
    ⟨live,adj,(adjacent_depth_direction _ _ adj).resolve_right (by omega)⟩
  have same := (keep _ v vm).2.trans loc
  obtain ⟨tag,i,u,_,rfl⟩ := P.genuine _ used
  change i=e.step.read.guest at eq
  subst i
  change u=v at past
  subst u
  refine ⟨_,used,?_⟩
  unfold Source.debit
  have whereAt : address E.block (A.task tag e.step.read.guest v)=x := same
  rw [ite_eq_left whereAt]
  unfold localFee
  rw [dite_eq_left (show e.step.read.guest=(A.task tag e.step.read.guest v).read.guest from rfl)]
  exact ite_eq_left isChild

private theorem nonnegative {α : Type} (L : List α) (w : α→Rat) (pos : ∀ a∈L,0≤w a) :
    0≤rowMass L w := by
  have bound := rowMass_le L (fun _ => 0) w pos
  rwa [rowMass_const,Rat.zero_mul] at bound

theorem pointwise {E : Ledger F 4} (e : Entry A) (real : P.Actual E e) (x : Fin b) :
    e.fee.predecessorFee x ≤ rowMass (A.seed.usersOf x) (fun i => e.fee.guestFee i)
      +rowMass P.all (fun s => A.debit E.block x s e.step) := by
  have l0 (i : Fin b) (_ : i∈A.seed.usersOf x) := e.fee.guest_fee_nonneg i
  have r0 (s : Task F 1 4) (_ : s∈P.all) := A.debit0 E.block x s e.step
  have l := nonnegative _ _ l0
  have r := nonnegative _ _ r0
  unfold Charge.predecessorFee
  split
  next hit =>
    rcases P.underlying e real x hit with seed | ⟨s,sm,pay⟩
    · have h := DiffuseOwner.test_not_too_large _ _ l0 _ seed
      have q : e.fee.guestFee e.step.read.guest=e.fee.w :=
        ite_eq_left (show e.fee.guest=e.step.read.guest from rfl)
      rw [q] at h
      exact Rat.le_trans h (by grind)
    · have h := DiffuseOwner.test_not_too_large _ _ r0 s sm
      rw [pay] at h
      exact Rat.le_trans h (by grind)
  next => exact Rat.add_nonneg l r

theorem predecessor_cost {S : Ledger F 4} {xs : List (Fin b)}
    (first : Trace A.layout .directed A.start (P.stream true) xs S)
    (H : P.Finished S (P.stream false)) (x : Fin b) :
    rowMass (H.entered.map Entry.fee) (fun c => c.predecessorFee x)≤(K R:Rat)*exactMean F := by
  rw [rowMass_map]
  have partials := rowMass_le H.entered _ _ (fun e m => P.pointwise e (H.actual e m) x)
  rw [rowMass_add] at partials
  have left := P.seed_sum H x
  have right := P.debit_sum first H x
  have physical := (A.row_pressure _ H.caps x (H.cost x)).2
  grind

end Phases
end BHPT.SmallCore.Heavy
