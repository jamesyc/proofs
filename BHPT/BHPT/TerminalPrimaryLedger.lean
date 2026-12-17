module
public import BHPT.TerminalOrdinaryFullBill
public import BHPT.AtomAnchorScorePrices
public import BHPT.AtomAnchorHostTail
public import BHPT.AtomAnchorJointRun

@[expose] public section

/-! Extract the immutable primary weights from the actual job
roster, then express the final primary count in anchor-run receipt
units. This separates the empirical martingale error from the
conditional-mean replacement on the same tape. -/
namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open Coins Nibble Binary PinMerge PinColor FamilyAnchorState
variable {v g K : Nat} {F : Family g} {D : AtomDecomposition F K}
variable (R : D.Expansion)

noncomputable def primaryWeight : SourceWeight F :=
  fun i a => R.due i .primary [] (fun _ => 1) a

theorem primary_weight_exact (i : Fin g) (x : Fin (F i).order) :
    (R.primaryWeight i x:Rat)=BulkBoard.priceAt R (fun _=>1) i x := by
  unfold primaryWeight due Tariff.issue BulkBoard.priceAt
  rw [R.post_at]
  simp only [Nat.one_mul,PinColor.cast_sum_nat,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [List.countP_eq_length_filter]
  change (Binary.count _ (fun y => decide (y=x)):Rat)=_
  rw [←sum_indicators]
  simp only [indicator,decide_eq_true_eq]
  exact congrArg List.sum (List.map_congr_left fun p _ =>
    ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl))

end BHPT.AtomPrep.AtomDecomposition.Expansion

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary AtomDecomposition Decomp FamilyAnchorState
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K} {R : D.Expansion}
    {O : Fin g→List (Fin v)} {E : List (Edge v)} (H : BulkBoard R v c)

theorem primary_is_measured (A : FamilyAnchorState D v O E)
    (done : A.done) (label : H.label=A.label) (y : Fin v) :
    H.primaryCount y=(A.measuredWeight R.primaryWeight [y]:Rat) := by
  unfold primaryCount atSource FamilyAnchorState.measuredWeight FamilyAnchorState.measuredRow Series
  simp only [Rat.one_mul,A.full_placed done,PinColor.cast_sum_nat,List.map_ofFn]
  rw [show ∀ (f : Fin g → Rat),List.ofFn f=(List.finRange g).map f from by intro f;rw [List.finRange,List.map_ofFn];rfl]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [PinColor.cast_sum_nat,List.map_map,Function.comp_def,List.mem_singleton,label]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases h : A.label i a=y
  · simp only [h,ite_true,R.primary_weight_exact]
  simp only [h,ite_false,Rat.natCast_ofNat]

end BHPT.AtomPrep.PinMerge.BulkBoard

namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open Coins Nibble Binary AtomDecomposition
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
    {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
variable {A P : NativeAnchorState D v O E} {W : List (Fin g)}

def primaryHostValue (w : SourceWeight F) (y : Fin v) : RawValue D v O E :=
  fixedHostValue y (fun Q i => (nextSourcePrice w Q i:Rat))

def pathPredictable (f : RawValue D v O E) :
    ∀ {A : NativeAnchorState D v O E} {W : List (Fin g)},NativeAnchorRun good p A W→Trace v→Rat
  | _,_,.finish _ _,_ => 0
  | _,_,.draw _ _ _ _ _ _,[] => 0
  | _,_,.draw A i _ _ row next,u::tr =>
      if z : 0<row.mass u then rowMean row (f A i)+pathPredictable f (next u z) tr else 0

theorem measured_source_path (N : NativeAnchorRun good p A W) (w : SourceWeight F)
    (y : Fin v) {tr : Trace v} (reach : N.Reaches P tr) :
    (P.cur.measuredWeight w [y]:Rat) =
      (A.cur.measuredWeight w [y]:Rat)+pathPredictable (primaryHostValue w y) N tr+
        rawResidual (primaryHostValue w y) N tr := by
  induction N generalizing tr with
  | finish Q _ =>
    cases tr with
    | nil =>
      have eq : P=Q := reach
      subst P
      simp only [pathPredictable,rawResidual,Rat.add_zero]
    | cons _ _ => exact False.elim reach
  | draw Q i tail hk row next ih =>
    cases tr with
    | nil => exact False.elim reach
    | cons u tr =>
      obtain ⟨h,reach⟩ := reach
      have eq := ih u h reach
      have advance := Q.cur.weight_advance good i (row.paid u h).val w [y]
      change (Q.next good i row u h).cur.measuredWeight w [y]=_ at advance
      rw [(row.paid u h).property] at advance
      simp only [List.mem_singleton] at advance
      rw [eq,advance,Rat.natCast_add,pathPredictable,rawResidual,dite_eq_left h]
      have due : (↑(if u=y then w i ((D i).current (Q.cur.A i).1 hk) else 0 : Nat):Rat)=primaryHostValue w y Q i u := by
        simp only [primaryHostValue,fixedHostValue,givenHostWeight,next_source_at w i hk]
        split <;> rfl
      rw [due]
      grind

def primaryExpected (w : SourceWeight F) (y : Fin v) :
    ∀ {A : NativeAnchorState D v O E} {W : List (Fin g)},NativeAnchorRun good p A W→Trace v→Rat
  | _,_,.finish _ _,_ => 0
  | _,_,.draw _ _ _ _ _ _,[] => 0
  | _,_,.draw A i _ _ row next,u::tr =>
      if z : 0<row.mass u then row.mass y*(nextSourcePrice w A i:Rat)+
        primaryExpected w y (next u z) tr else 0

theorem primary_expected_eq (N : NativeAnchorRun good p A W) (w : SourceWeight F)
    (y : Fin v) (tr : Trace v) :
    pathPredictable (primaryHostValue w y) N tr=primaryExpected w y N tr := by
  induction N generalizing tr with
  | finish => cases tr <;> rfl
  | draw A i tail hk row next ih =>
    cases tr with
    | nil => rfl
    | cons u tr =>
      unfold pathPredictable primaryExpected
      split
      · next z =>
        rw [ih u z tr]
        exact congrArg (·+primaryExpected w y (next u z) tr)
          (given_host_expectation (fixedRow row) [] y (nextSourcePrice w A i:Rat))
      · rfl

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary AtomDecomposition FamilyAnchorState NativeAnchorRun
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K} {R : D.Expansion}
    {O : Fin g→List (Fin v)} {E : List (Edge v)} (H : BulkBoard R v c)
    {p : Rat} {good : D.Sound} {A P : NativeAnchorState D v O E} {W : List (Fin g)}
    {limit : Fin g→Nat}

theorem primary_reached_exact (N : NativeAnchorRun good p A W) {tr : Trace v}
    (reach : N.Reaches P tr) (label : H.label=P.cur.label) (y : Fin v) :
    H.primaryCount y=(A.cur.measuredWeight R.primaryWeight [y]:Rat) +
      primaryExpected R.primaryWeight y N tr + rawResidual (primaryHostValue R.primaryWeight y) N tr := by
  rw [H.primary_is_measured P.cur (reach.length_done N).2 label,
    N.measured_source_path R.primaryWeight y reach,N.primary_expected_eq]

/-- The remaining §6(E) correction compares the initial physical
weighted source stock plus chronological compensator against the
licensed sum of cut-law primary marginals. The sampled fluctuation
is a separate single signed raw residual. -/
theorem paid_primary_from_reached (N : NativeAnchorRun good p A W) {tr : Trace v}
    (reach : N.Reaches P tr) (label : H.label=P.cur.label) (y : Fin v)
    (meanFee tailFee : Rat)
    (calibrate : H.sourcePlan (fun _ => 1) y/(v:Rat)-meanFee ≤
      (A.cur.measuredWeight R.primaryWeight [y]:Rat)+primaryExpected R.primaryWeight y N tr)
    (fluctuation : -tailFee≤rawResidual (primaryHostValue R.primaryWeight y) N tr) :
    H.sourcePlan (fun _ => 1) y/(v:Rat)-(meanFee+tailFee)≤H.primaryCount y := by
  rw [H.primary_reached_exact N reach label y]
  grind
end BHPT.AtomPrep.PinMerge.BulkBoard
