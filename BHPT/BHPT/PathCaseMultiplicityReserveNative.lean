module
public import BHPT.PathCaseMultiplicityPaidExperiment
public import BHPT.AtomBulkFinishJoin

@[expose] public section

namespace BHPT.AtomPrep
open Coins Nibble Binary
variable {v g j M K : Nat} {S : Fin j→AtomTemplate v g}

/-- Construct the true reserve schedule from the same native coloured
table and deficit bounds as the original bulk repair. Its pending jobs
are exactly the uncovered IDs of the supplied ordinary state. -/
noncomputable def BulkReserve.as_native_plan {T U : List (AtomChoice S)} {L μ : Rat}
    (plan : BulkReserve T U K L μ)
    (L0 : 0≤L) (μ0 : 0<μ) (v0 : 0<v) (A : State (atomChoiceHypergraph T))
    (η : Rat) (rank : ∀ a,(S a).free≤K)
    (miss : ∀ i,(count (uncoveredAtomJobs T A) (atomDeficitMask S i):Rat)≤η*(v:Rat))
    (M0 : 0<M) (linear : η*(v:Rat)≤(M:Rat)) (square : (g:Rat)*(η*(v:Rat))≤((2*M*M:Nat):Rat))
    (one : (M:Rat)*bulkOnePrice v K L μ ≤ 1/(100*((K:Rat)+1)))
    (two : (M:Rat)*(M:Rat)*bulkTwoPrice v K L μ ≤ 1/(100*((K:Rat)+1))) :
    NativeReserveSchedule U (uncoveredAtomJobs T A) M K (bulkOnePrice v K L μ) (bulkTwoPrice v K L μ) := by
  have scale : 0≤L/μ := Rat.mul_nonneg L0 (Rat.le_of_lt (Rat.inv_pos.mpr μ0))
  have one0 : 0≤(L/μ)/(v:Rat) := Rat.mul_nonneg scale
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
  have two0 : 0≤(L/μ)/((v*v:Nat):Rat) := Rat.mul_nonneg scale
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.mul_pos v0 v0))))
  let law (a : Fin j) := normalized_position_law U a plan.distinct plan.weight
    plan.nonnegative L μ L0 μ0 plan.stock v0 (plan.point a)
  have per (i : AtomDeficit v g) : count (uncoveredAtomJobs T A) (atomDeficitMask S i)≤M :=
    Rat.natCast_le_natCast.mp (Rat.le_trans (miss i) linear)
  exact ⟨(fun a=>(law a).toBackup U a K (rank a) _ _ one0 two0 (plan.incident a)),
    M0,Rat.mul_nonneg Rat.natCast_nonneg one0,Rat.mul_nonneg Rat.natCast_nonneg two0,rank,
    fun a _=>plan.fixed a,bulk_total_misses T A η (fun i=>miss (.inl i)) square,
    fun i=>per (.inl i),fun x=>per (.inr x),one,two,plan.degree⟩

namespace NativeReserveSchedule
open BHPT.PathCase
variable {p q : Rat} {V : List (AtomChoice S)} {U : List (Fin j)}
    (P : NativeReserveSchedule V U M K p q)

theorem reserve_last_paid (A : List (Fin j)) (B : BackupSnapshot V U M)
    (h : List (BackupSnapshot V U M)×Rat)
    (hh : h∈histories (A.map P.reserveTrial) B)
    (Z : BackupSnapshot V U M) (last : h.1.getLast?=some Z) :
    B.done⊆Z.done ∧ ∀ a∈A,a∈U→a∈Z.done := by
  induction A generalizing B h Z with
  | nil =>
    have e := List.mem_singleton.mp hh
    have f : B=Z := by
      apply Option.some.inj
      simpa [e] using last
    exact ⟨fun _ h=>f ▸ h,fun _ h=>nomatch h⟩
  | cons a A ih =>
    obtain ⟨y,hy,h₁⟩ := List.mem_flatMap.mp hh
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h₁
    have root := histories_root (A.map P.reserveTrial) y.1 w hw
    have tail : w.1.getLast?=some Z := by
      cases h : w.1 with
      | nil => simp [h] at root
      | cons x L => simpa only [h,List.getLast?_cons_cons] using last
    have paid := P.reserve_trial_paid a B y hy
    have z := ih y.1 w hw Z tail
    refine ⟨fun _ h=>z.1 (paid.1 h),?_⟩
    intro g hg gu
    rcases List.mem_cons.mp hg with rfl|hg
    · exact z.1 (paid.2 gu)
    · exact z.2 g hg gu

theorem finish_original_reserve (U_nd : U.Nodup)
    (h : List (BackupSnapshot V U M)×Rat)
    (hh : h∈histories ((P.steps (fun _=>none)).map BoundedStep.trial) (BackupSnapshot.start V U M))
    (Z : BackupSnapshot V U M) (last : h.1.getLast?=some Z) :
    Z.done.Perm (U.reverse++[]) := by
  rw [P.same_trial_steps] at hh
  have all := (P.reserve_last_paid (List.finRange j) _ h hh Z last).2
  have e : Z.done.Perm U := (List.perm_ext_iff_of_nodup Z.distinct U_nd).mpr
    (fun a=>⟨(fun h=>Z.allowed h),all a (List.mem_finRange _)⟩)
  exact e.trans (by simpa only [List.append_nil] using (List.reverse_perm U).symm)

end NativeReserveSchedule

theorem BulkReserve.receipt_from_final_ledger {T U : List (AtomChoice S)} {L μ : Rat}
    (plan : BulkReserve T U K L μ) (A : State (atomChoiceHypergraph T))
    (η : Rat) (miss : ∀ i,(count (uncoveredAtomJobs T A) (atomDeficitMask S i):Rat)≤η*(v:Rat))
    (linear : η*(v:Rat)≤(M:Rat)) (square : (g:Rat)*(η*(v:Rat))≤((2*M*M:Nat):Rat))
    {pending : List (Fin j)} (Z : BackupSnapshot U pending M)
    (order : Z.done.Perm ((uncoveredAtomJobs T A).reverse++[])) :
    ∃ R : BulkReceipt T U A M,R.repair.paid=Z.paid.paid := by
  let J := uncoveredAtomJobs T A
  let C : BackupLedger S M (J.reverse++[]) :=
    ⟨Z.paid.paid,Z.paid.jobs.trans order,Z.paid.edgesDistinct,Z.paid.slotsDistinct,Z.paid.hostCap⟩
  have total := bulk_total_misses T A η (fun i => miss (.inl i)) square
  have per (i : AtomDeficit v g) : count J (atomDeficitMask S i)≤M :=
    Rat.natCast_le_natCast.mp (Rat.le_trans (miss i) linear)
  have safe (t : AtomChoice S) (h : t∈C.paid) : AtomReserveSafe (paidChoices T A) t :=
    bulk_separated_tables T U plan.edgeColor plan.slotColor plan.ordinaryEdge plan.ordinarySlot
      plan.reserveEdge plan.reserveSlot A t (Z.fromTable h)
  have roster : (J.reverse++[]).Perm J := by simpa only [List.append_nil] using List.reverse_perm J
  refine ⟨⟨C,Z.fromTable,⟨paidChoices T A ++ C.paid,?_,?_,?_⟩,rfl,
    fun i=>per (.inl i),fun x=>per (.inr x),total⟩,rfl⟩
  · rw [List.map_append]
    exact ((C.jobs.trans roster).append_left _).trans (uncovered_jobs_partition T A)
  · rw [List.flatMap_append]
    refine List.nodup_append.mpr ⟨paid_edges_distinct T A,C.edgesDistinct,?_⟩
    intro e old f used eq
    subst f
    obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp used
    exact (safe t ht).1 e h old
  · rw [List.flatMap_append]
    refine List.nodup_append.mpr ⟨paid_guest_slots_distinct T A,C.slotsDistinct,?_⟩
    intro e old f used eq
    subst f
    obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp used
    exact (safe t ht).2 e h old

open BHPT.PathCase in
theorem BulkReserve.receipt_from_native_trace {T U : List (AtomChoice S)} {L μ : Rat}
    (plan : BulkReserve T U K L μ)
    (L0 : 0≤L) (μ0 : 0<μ) (v0 : 0<v) (A : State (atomChoiceHypergraph T))
    (η : Rat) (rank : ∀ a,(S a).free≤K)
    (miss : ∀ i,(count (uncoveredAtomJobs T A) (atomDeficitMask S i):Rat)≤η*(v:Rat))
    (M0 : 0<M) (linear : η*(v:Rat)≤(M:Rat)) (square : (g:Rat)*(η*(v:Rat))≤((2*M*M:Nat):Rat))
    (one : (M:Rat)*bulkOnePrice v K L μ ≤ 1/(100*((K:Rat)+1)))
    (two : (M:Rat)*(M:Rat)*bulkTwoPrice v K L μ ≤ 1/(100*((K:Rat)+1)))
    (h : List (BackupSnapshot U (uncoveredAtomJobs T A) M)×Rat)
    (hh : h∈histories (((plan.as_native_plan L0 μ0 v0 A η rank miss M0 linear square one two).steps
      (fun _=>none)).map BoundedStep.trial) (BackupSnapshot.start U (uncoveredAtomJobs T A) M))
    (Z : BackupSnapshot U (uncoveredAtomJobs T A) M) (last : h.1.getLast?=some Z) :
    ∃ R : BulkReceipt T U A M,R.repair.paid=Z.paid.paid := by
  let P := plan.as_native_plan L0 μ0 v0 A η rank miss M0 linear square one two
  have order := P.finish_original_reserve (uncovered_jobs_distinct T A) h hh Z last
  exact plan.receipt_from_final_ledger A η miss linear square Z order

end BHPT.AtomPrep
