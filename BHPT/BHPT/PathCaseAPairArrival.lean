module
public import BHPT.TerminalPhysicalPrimaryTail
public import BHPT.TerminalPhysicalComparison

@[expose] public section

/-! Rebase only the tariff to the cropped template. The actual
chronological arrival draw still runs on the full original topology
with its unchanged prior/anchor labels. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary PinColor AtomDecomposition Decomp FamilyAnchorState NativeAnchorRun
variable {v g c K w : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
    {O : Fin g→List (Fin v)} {E : List (Edge v)} (B : BulkBoard R v c)
    {p : Rat} {good : U.Sound} {A Z : NativeAnchorState U v O E} {W : List (Fin g)}
    {limit : Fin g→Nat} (crop : D.Recrop U)
    (cost : D.Costed w v limit)

include crop cost in
theorem arrivals_measured_on_original (X : FamilyAnchorState U v O E)
    (done : X.done) (label : B.label=X.label) (y z : Fin v) :
    B.arrivals y z=X.realizedFare (B.measuredArrivalFare y z) z := by
  classical
  rw [B.arrivals_at_source cost,atSource,realizedFare]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [←rat_sum_map_scale,X.full_placed done,←crop.anchors,label]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  unfold measuredArrivalFare
  split
  · rfl
  exact Rat.mul_zero _

variable (N : NativeAnchorRun good p A W) {tr : Trace v} (reach : N.Reaches Z tr)
    (label : B.label=Z.cur.label)

include crop cost reach label in
theorem arrivals_reached_on_original (y z : Fin v) :
    B.arrivals y z=A.cur.realizedFare (B.measuredArrivalFare y z) z+
      fareMean (B.measuredArrivalFare y z) z N tr+
      rawResidual (fixedHostValue z (nextFare (B.measuredArrivalFare y z))) N tr := by
  rw [B.arrivals_measured_on_original crop cost Z.cur (reach.length_done N).2 label,N.fare_reached _ _ reach]

noncomputable def pathArrivalMean (f : Edge v) (tr : Trace v) : Rat :=
  let a := B.measuredArrivalFare f.low f.high
  let b := B.measuredArrivalFare f.high f.low
  (A.cur.realizedFare a f.high+A.cur.realizedFare b f.low)+
    (fareMean a f.high N tr+fareMean b f.low N tr)

noncomputable def pathArrivalNoise (f : Edge v) (tr : Trace v) : Rat :=
  let a := B.measuredArrivalFare f.low f.high
  let b := B.measuredArrivalFare f.high f.low
  rawResidual (twoHostValue f.high f.low (nextFare a) (nextFare b)) N tr

include crop cost reach label in
theorem path_two_arrivals_original (f : Edge v) (keep : f.low∉B.ground.banned (.inl f.high)) :
    B.arrivalMeasure f.low f.high+B.arrivalMeasure f.high f.low=
      B.pathArrivalMean N f tr+
        B.pathArrivalNoise N f tr := by
  have rev : f.high∉B.ground.banned (.inl f.low) := fun x=>keep (B.ground.flip _ _ x)
  unfold arrivalMeasure
  rw [ite_eq_left keep,ite_eq_left rev,B.arrivals_reached_on_original crop cost N reach label,
    B.arrivals_reached_on_original crop cost N reach label f.high f.low]
  unfold pathArrivalMean pathArrivalNoise
  dsimp only
  rw [N.two_host_residual]
  grind

include crop cost reach label in
theorem path_arrival_from_original (f : Edge v) {η τ : Rat} (η0 : 0≤η)
    (mean : f.low∉B.ground.banned (.inl f.high) →
      (v:Rat)*B.pathArrivalMean N f tr -
        B.before.pairTarget f ≤ (v:Rat)^2*η-(v:Rat)*τ)
    (noise : B.pathArrivalNoise N f tr≤τ) :
    (v:Rat)*(B.arrivalMeasure f.low f.high+B.arrivalMeasure f.high f.low)≤
      B.before.pairTarget f+(v:Rat)^2*η := by
  by_cases barred : f.low∈B.ground.banned (.inl f.high)
  · rw [B.blocked_arrival_pair f barred,Rat.mul_zero,B.before.pairTarget_agrees B rfl]
    exact Rat.add_nonneg (B.pairPlan_nonneg f) (Rat.mul_nonneg
      (Rat.pow_nonneg Rat.natCast_nonneg) η0)
  rw [B.path_two_arrivals_original crop cost N reach label f barred]
  have h := mean barred
  have s := Rat.mul_le_mul_of_nonneg_left noise (Rat.natCast_nonneg (a:=v))
  grind

end BHPT.AtomPrep.PinMerge.BulkBoard
