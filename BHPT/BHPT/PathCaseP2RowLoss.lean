module
public import BHPT.PathCaseP2MarkedCensus
public import BHPT.AtomBulkFinishErasure

@[expose] public section

/-! Each real marked row loses at most the deterministic masking
radius times its original number of endpoint tokens. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c) (M : B.Changes)

theorem marked_omitted_row (i : Fin g)
    (thin : B.Sparse) (short : ∀ a,(B.prior a).length≤2) :
    ((List.finRange v).map (B.markedOmitted M i)).sum≤
      ((3*((B.degree+1)^B.reach+(B.edits+2*(B.degree+1)^B.reach)):Nat):Rat)*B.markedNominal M i := by
  let r := 3*((B.degree+1)^B.reach+(B.edits+2*(B.degree+1)^B.reach))
  let hit (y : Fin v) (a : Fin D.jobs.length) (x : Fin (B.job a).free) :=
    indicator (B.tagged M a x && !(B.passed M a x y))
  have h (a : Fin D.jobs.length) (x : Fin (B.job a).free) :
      ((List.finRange v).map (fun y=>hit y a x)).sum≤
        (r:Rat)*indicator (B.tagged M a x) := by
    let A := (B.cell a).ground.exclusions (B.job a)
    have width : A.unary.length≤r := by
      change (((B.cell a).ground.exclusions (B.job a)).unary).length≤r
      rw [B.space]
      exact ((B.sparse.withEarlier B.bank.roster B.reach (B.prior a)).width B.bank.roster
        B.reach B.bank.cap (B.sparse.earlier_budget B.bank.roster B.reach (B.prior a)
        (short a) B.bank.cap thin) (D.job a).2.boundary).1
    have eq (y : Fin v) : A.pass [y]=true ↔ y∉A.unary := by
      rw [A.spec]
      simp
    have e : (fun y=>hit y a x)=
        (fun y=>if decide (y∈A.unary) then indicator (B.tagged M a x) else 0) := by
      funext y
      change indicator (B.tagged M a x && !(B.tagged M a x && A.pass [y]))=_
      cases B.tagged M a x
      · by_cases b : y∈A.unary <;> simp [b,indicator]
      · cases u : A.pass [y]
        · have b : y∈A.unary := by
            by_cases e : y∈A.unary
            · exact e
            · exact False.elim (Bool.false_ne_true (u.symm.trans ((eq y).mpr e)))
          simp [b,indicator]
        · have b := (eq y).mp u
          simp [b,indicator]
    rw [e,←sum_filter_as_ite,rat_sum_const]
    apply Rat.mul_le_mul_of_nonneg_right _ (by unfold indicator; split <;> decide)
    apply Rat.natCast_le_natCast.mpr
    exact Nat.le_trans (List.Nodup.length_le_of_subset ((List.nodup_finRange v).filter _)
      (fun _ hy=>of_decide_eq_true (List.mem_filter.mp hy).2)) width
  change ((List.finRange v).map (fun y=>(D.atGuest i).map (fun a=>
    ((List.finRange (B.job a).free).map (hit y a)).sum) |>.sum)).sum≤(r:Rat)*B.markedNominal M i
  rw [rat_sum_map_swap]
  unfold markedNominal total
  rw [←rat_sum_map_scale]
  apply rat_sum_map_le
  intro a _
  rw [rat_sum_map_swap,←rat_sum_map_scale]
  exact rat_sum_map_le _ _ _ (fun x _=>h a x)

end BHPT.AtomPrep.PinMerge.BulkBoard
