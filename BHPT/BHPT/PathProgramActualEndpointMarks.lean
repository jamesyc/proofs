module
public import BHPT.PathCaseAScopedExterior
public import BHPT.PathCaseMultiplicityCropBook
public import BHPT.PathCaseMarked
public import BHPT.PathCSevenSweep

@[expose] public section

/-! Exact coordinate bridge from the paid native board's flags to actual crop
endpoints. No additional sampling and no assumed correspondence of labels. -/
namespace BHPT.AtomPrep.Parity.Program
open Coins Nibble Binary Decomp PathCase StageG PinMerge CPanel
variable {g K w l b c : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l (hostOrder b)) {J₀ : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans J₀) (high : 2≤baseCut w K (hostOrder b)) (ok : ∀ i,(S.plans i).Allowed (C i))
    (I : S.D.Installed (hostOrder b))
    {R : (S.trim C high ok).body.Expansion} (B : BulkBoard R (hostOrder b) c)
    (clean : R.clean (S.flagged C high ok))
local notation "M" => (S.pathChanges C high ok clean B)
variable {keep : NativePort (hostOrder b) g→Bool} {tests : List (BulkWatch B.job)} {η : Rat}
variable (scope : ScopedActivation (B.policyAt (S.pathChanges C high ok clean B) false) (B.policyAt (S.pathChanges C high ok clean B) true) B.status B.tape
  (R.table I.label I.slotOK I.edgeOK)) (Q : B.Built (S.pathChanges C high ok clean B) keep tests η)
local notation "E" => (S.exterior_from_scoped C high ok I B M scope Q)

private theorem located_guest (t : Tip C) :
    (B.job (S.locator C high ok t).1).guest=t.1.1 :=
  congrArg Sigma.fst (S.located C high ok t)

theorem marked_at_iff_active_crop (i : Fin g) (x : Fin (hostOrder b)) :
    markedHere Q.paid (B.tagged M) i x=true ↔ i∈OddActual.anchored E x := by
  rw [markedHere_iff,OddActual.anchored_mem]
  constructor
  · rintro ⟨j,z,own,tag,atx⟩
    rw [S.pathChanges_canonical C high ok clean B] at tag
    obtain ⟨t,ht⟩ := (S.flags C high ok _).mp tag
    have a := S.located_guest C high ok B t
    rw [ht] at a
    have e := S.exterior_from_scoped_endpoint C high ok I B M scope Q t
    unfold actualSortedTip at e
    rw [ht] at e
    change (E).image (site C t).1 (site C t).2=(Q.paid.pick j).atFree ((R.origin j).up ((R.origin j).down z)) at e
    have eq : (R.origin j).up ((R.origin j).down z)=z := (R.origin j).up_down z
    have f := e.trans ((congrArg (Q.paid.pick j).atFree eq).trans atx)
    obtain ⟨⟨r,h⟩,u⟩ := t
    change (B.job j).guest=r at a
    have ir : i=r := own.symm.trans a
    clear a own
    subst r
    refine ⟨(h,u),?_⟩
    cases u <;> exact f
  · rintro ⟨⟨h,u⟩,atx⟩
    let t : Tip C := (⟨i,h⟩,u)
    refine ⟨(S.locator C high ok t).1,S.actualSortedTip C high ok R t,
        S.located_guest C high ok B t,S.endpoint_is_original_mark C high ok clean B t,
        (S.exterior_from_scoped_endpoint C high ok I B M scope Q t).symm.trans ?_⟩
    cases u <;> exact atx

theorem marked_active_stays (E' : Exterior C b) (same : E'.image=(E).image)
    (i : Fin g) (x : Fin (hostOrder b)) :
    markedHere Q.paid (B.tagged M) i x=true ↔ i∈OddActual.anchored E' x := by
  rw [S.marked_at_iff_active_crop C high ok I B clean scope Q,OddActual.anchored_mem,OddActual.anchored_mem]
  unfold OddActual.image
  rw [same]

theorem marked_col_anchored_count (E' : Exterior C b) (same : E'.image=(E).image)
    (A : List (Fin g)) (x : Fin (hostOrder b)) (watch : Fin g→Bool) :
    A.countP (fun i=>markedHere Q.paid (B.tagged M) i x && watch i) =
    A.countP (fun i=>decide (i∈OddActual.anchored E' x) && watch i) := by
  congr 1
  funext i
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact S.marked_active_stays C high ok I B clean scope Q E' same i x

end BHPT.AtomPrep.Parity.Program
