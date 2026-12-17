module
public import BHPT.TerminalPrimaryLedger
public import BHPT.PathCaseAVolumeDebit

@[expose] public section

/-! The actual P crop may remove path interiors, so its new topology
cannot be passed as a Sound original tree. Run the anchors on the
true original topology and price those exact same anchor draws with
the post-crop primary occurrences. No cropped Sound or ghost draw. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary AtomDecomposition Decomp FamilyAnchorState NativeAnchorRun
variable {v g c K : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
    {O : Fin g→List (Fin v)} {E : List (Edge v)} (B : BulkBoard R v c)
    {p : Rat} {good : U.Sound} {A Z : NativeAnchorState U v O E} {W : List (Fin g)}

theorem path_primary_is_measured (crop : D.Recrop U) (A : FamilyAnchorState U v O E)
    (done : A.done) (label : B.label=A.label) (y : Fin v) :
    B.primaryCount y=(A.measuredWeight R.primaryWeight [y]:Rat) := by
  unfold primaryCount atSource FamilyAnchorState.measuredWeight FamilyAnchorState.measuredRow Series
  simp only [Rat.one_mul,A.full_placed done,←crop.anchors,PinColor.cast_sum_nat,List.map_ofFn]
  rw [show ∀ (f : Fin g → Rat),List.ofFn f=(List.finRange g).map f from by
    intro f;rw [List.finRange,List.map_ofFn];rfl]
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

theorem path_primary_reached_exact (crop : D.Recrop U)
    (N : NativeAnchorRun good p A W) {tr : Trace v}
    (reach : N.Reaches Z tr) (label : B.label=Z.cur.label) (y : Fin v) :
    B.primaryCount y=(A.cur.measuredWeight R.primaryWeight [y]:Rat)+
      primaryExpected R.primaryWeight y N tr+
      rawResidual (primaryHostValue R.primaryWeight y) N tr := by
  rw [B.path_primary_is_measured crop Z.cur (reach.length_done N).2 label,
    N.measured_source_path R.primaryWeight y reach,N.primary_expected_eq]

theorem path_primary_paid_reached (crop : D.Recrop U)
    (N : NativeAnchorRun good p A W) {tr : Trace v}
    (reach : N.Reaches Z tr) (label : B.label=Z.cur.label) (y : Fin v)
    (meanFee tailFee : Rat)
    (calibrate : B.sourcePlan (fun _=>1) y/(v:Rat)-meanFee ≤
      (A.cur.measuredWeight R.primaryWeight [y]:Rat)+primaryExpected R.primaryWeight y N tr)
    (tail : -tailFee≤rawResidual (primaryHostValue R.primaryWeight y) N tr) :
    B.sourcePlan (fun _=>1) y/(v:Rat)-(meanFee+tailFee)≤B.primaryCount y := by
  rw [B.path_primary_reached_exact crop N reach label y]
  grind

end BHPT.AtomPrep.PinMerge.BulkBoard
