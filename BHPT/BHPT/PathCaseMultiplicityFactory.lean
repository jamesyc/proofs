module
public import BHPT.PathCaseMultiplicityReserveNative
public import BHPT.PathCaseMultiplicityTerminal

@[expose] public section

/-! Construct the state-dependent reserve factory from the same
physical reserve table. Invalid ordinary histories have the empty
repair roster; successful histories use the exact uncovered jobs,
with the native scalar margins. -/
namespace BHPT.AtomPrep
open Coins Nibble Binary PathCase
variable {v g j B K M : Nat} {F : Fin j→AtomTemplate v g}
    {T V : List (AtomChoice F)} {L μ : Rat} (P : BulkReserve T V K L μ)

def publicOrdinary (h : List (History (padRank (atomChoiceHypergraph T) B))) :=
  match h.getLast? with
  | none => initial (atomChoiceHypergraph T)
  | some z=>projectPad (atomChoiceHypergraph T) B z.1

def nativeDeficits (η : Rat) (A : State (atomChoiceHypergraph T)) : Prop :=
  ∀ i,(count (uncoveredAtomJobs T A) (atomDeficitMask F i):Rat)≤η*(v:Rat)

include P in
noncomputable def BulkReserve.native_factory
    (L0 : 0≤L) (μ0 : 0<μ) (v0 : 0<v) (η : Rat)
    (rank : ∀ a,(F a).free≤K)
    (M0 : 0<M) (linear : η*(v:Rat)≤(M:Rat)) (square : (g:Rat)*(η*(v:Rat))≤((2*M*M:Nat):Rat))
    (one : (M:Rat)*bulkOnePrice v K L μ ≤ 1/(100*((K:Rat)+1)))
    (two : (M:Rat)*(M:Rat)*bulkTwoPrice v K L μ ≤ 1/(100*((K:Rat)+1))) :
    ReserveFactory (G:=padRank (atomChoiceHypergraph T) B) V M K
      (bulkOnePrice v K L μ) (bulkTwoPrice v K L μ) := by
  classical
  let need (h : List (History (padRank (atomChoiceHypergraph T) B))) := if nativeDeficits η (publicOrdinary h)
    then uncoveredAtomJobs T (publicOrdinary h) else []
  refine ⟨need,?_⟩
  intro H
  by_cases good : nativeDeficits η (publicOrdinary H)
  · simpa only [need,ite_eq_left good] using
      (P.as_native_plan L0 μ0 v0 (publicOrdinary H) η rank good M0 linear square one two)
  · rw [show need H=[] by simp [need,good]]
    have scale : 0≤L/μ := Rat.mul_nonneg L0 (Rat.le_of_lt (Rat.inv_pos.mpr μ0))
    have one0 : 0≤(L/μ)/(v:Rat) := Rat.mul_nonneg scale
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
    have two0 : 0≤(L/μ)/((v*v:Nat):Rat) := Rat.mul_nonneg scale
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.mul_pos v0 v0))))
    let law (a : Fin j) := normalized_position_law V a P.distinct P.weight
      P.nonnegative L μ L0 μ0 P.stock v0 (P.point a)
    exact ⟨(fun a=>(law a).toBackup V a K (rank a) _ _ one0 two0 (P.incident a)),
      M0,Rat.mul_nonneg Rat.natCast_nonneg one0,Rat.mul_nonneg Rat.natCast_nonneg two0,rank,
      (fun _ h=>nomatch h),Nat.zero_le _,(fun _=>Nat.zero_le _),(fun _=>Nat.zero_le _),
      one,two,P.degree⟩

theorem BulkReserve.native_factory_exact
    (L0 : 0≤L) (μ0 : 0<μ) (v0 : 0<v) (η : Rat)
    (rank : ∀ a,(F a).free≤K)
    (M0 : 0<M) (linear : η*(v:Rat)≤(M:Rat)) (square : (g:Rat)*(η*(v:Rat))≤((2*M*M:Nat):Rat))
    (one : (M:Rat)*bulkOnePrice v K L μ ≤ 1/(100*((K:Rat)+1)))
    (two : (M:Rat)*(M:Rat)*bulkTwoPrice v K L μ ≤ 1/(100*((K:Rat)+1)))
    (H : List (History (padRank (atomChoiceHypergraph T) B)))
    (good : nativeDeficits η (publicOrdinary H)) :
    (P.native_factory L0 μ0 v0 η rank M0 linear square one two).unpaid H=
      uncoveredAtomJobs T (publicOrdinary H) := by
  unfold BulkReserve.native_factory
  simp only [good,ite_true]

theorem BulkReserve.factory_receipt
    (L0 : 0≤L) (μ0 : 0<μ) (v0 : 0<v) (η : Rat)
    (rank : ∀ a,(F a).free≤K)
    (M0 : 0<M) (linear : η*(v:Rat)≤(M:Rat)) (square : (g:Rat)*(η*(v:Rat))≤((2*M*M:Nat):Rat))
    (one : (M:Rat)*bulkOnePrice v K L μ ≤ 1/(100*((K:Rat)+1)))
    (two : (M:Rat)*(M:Rat)*bulkTwoPrice v K L μ ≤ 1/(100*((K:Rat)+1)))
    (H : List (History (padRank (atomChoiceHypergraph T) B)))
    (good : nativeDeficits η (publicOrdinary H)) :
    let R := P.native_factory (B:=B) L0 μ0 v0 η rank M0 linear square one two
    ∀ w ∈ histories (((R.plan H).steps (fun _=>none)).map BoundedStep.trial) (R.start H),
    ∀ Z,w.1.getLast?=some Z→
      ∃ S : BulkReceipt T V (publicOrdinary H) M,S.repair.paid=Z.paid.paid := by
  intro R w hw Z last
  have scope := P.native_factory_exact L0 μ0 v0 η rank M0 linear square one two H good
  have nd : (R.unpaid H).Nodup :=
    scope.symm ▸ uncovered_jobs_distinct T (publicOrdinary H)
  have order := (R.plan H).finish_original_reserve nd w hw Z last
  have e := congrArg (fun d : List (Fin j)=>d.reverse++[]) scope
  exact P.receipt_from_final_ledger (publicOrdinary H) η good linear square Z
    (Eq.mp (congrArg (fun d=>Z.done.Perm d) e) order)

end BHPT.AtomPrep
