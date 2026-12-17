module
public import BHPT.SmallCoreDonorTerminalPay

@[expose] public section

namespace BHPT.SmallCore.Regular.Panel
open SafePairs BlockEligibility SampleFactorial.Tickets MultiLeaf
variable {F : Family b} {δ : Rat} {B : SettledBlock F δ} (A : Panel B v)

private theorem global_right_inside {y : Fin b} :
    A.globalResidual.rightDegree (A.loc.toFun y)=
      (residualGraph B.core.frames A.ledger).rightDegree y := by
  unfold BipartiteCopies.rightDegree bucket
  change (List.filter (fun i => decide (A.loc.toFun ((residualGraph B.core.frames A.ledger).right i)=
      A.loc.toFun y)) _).length=_
  have same : (fun i => decide (A.loc.toFun ((residualGraph B.core.frames A.ledger).right i)=
        A.loc.toFun y))=(fun i => decide ((residualGraph B.core.frames A.ledger).right i=y)) := by
    funext i
    exact decide_eq_decide.mpr ⟨A.loc.injective,congrArg A.loc.toFun⟩
  rw [same]
  rfl

private theorem global_right_outside {y : Fin v} (out : ∀ x,A.loc.toFun x≠y) :
    A.globalResidual.rightDegree y=0 := by
  unfold BipartiteCopies.rightDegree bucket
  apply congrArg List.length (show List.filter (fun i => decide (A.globalResidual.right i=y)) _=[] from ?_)
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i im
  exact out _ (of_decide_eq_true (List.mem_filter.mp im).2)

private theorem remains_subset (i : Table.ID B) (hi : i∈A.remainder) :
    i∈residualIDs B.core.frames (B.paid.map Prod.fst) := by
  apply (residual_id_iff _).mpr
  intro old
  exact (residual_id_iff _).mp hi (List.mem_append_left _ old)

private theorem degree_no_increase (key : Table.ID B→Fin b) (x : Fin b) :
    (bucket A.remainder key x).length ≤
    (bucket (residualIDs B.core.frames (B.paid.map Prod.fst)) key x).length := by
  have nd : (bucket A.remainder key x).Nodup := (residual_ids_nodup _ _).filter _
  exact nd.length_le_of_subset (fun {_} h =>
    List.mem_filter.mpr ⟨A.remains_subset _ (List.mem_filter.mp h).1,(List.mem_filter.mp h).2⟩)

/-- Paying the fixed fringe edges cannot increase any original
guest or donor-tail degree. No extra slack proportional to the
size of the fringe is needed for this upper bound. -/
theorem physical_upper (k : Nat) (fits : exactMean F+δ*exactMean F≤(k:Rat)) :
    (∀ x,A.globalResidual.leftDegree x≤k) ∧ (∀ y,A.globalResidual.rightDegree y≤k) := by
  constructor
  · intro x
    change (residualGraph B.core.frames A.ledger).leftDegree x≤k
    rw [residualGraph,BipartiteCopies.restrict_left]
    have h := (B.degree.1 x).2
    rw [residualGraph,BipartiteCopies.restrict_left] at h
    exact Rat.natCast_le_natCast.mp (Rat.le_trans
      (Rat.natCast_le_natCast.mpr (A.degree_no_increase _ x)) (Rat.le_trans h fits))
  · intro y
    by_cases existsX : ∃ x,A.loc.toFun x=y
    · obtain ⟨x,rfl⟩ := existsX
      rw [A.global_right_inside,residualGraph,BipartiteCopies.restrict_right]
      have h := (B.degree.2 x).2
      rw [residualGraph,BipartiteCopies.restrict_right] at h
      exact Rat.natCast_le_natCast.mp (Rat.le_trans
        (Rat.natCast_le_natCast.mpr (A.degree_no_increase _ x)) (Rat.le_trans h fits))
    · rw [A.global_right_outside (fun x hx => existsX ⟨x,hx⟩)]
      exact Nat.zero_le _

end BHPT.SmallCore.Regular.Panel
