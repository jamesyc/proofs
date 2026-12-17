module
public import BHPT.PathCaseAPairMeasure
public import BHPT.PathCaseAStockFees

@[expose] public section

/-! Exact P3 physical comparison; the interior and primary-arrival
counts share their signed stock before the common edge-color charge. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary PinColor AtomDecomposition
variable {v g K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {N : NativeBank v g} {C : PColorScale}
    (T : PColorTargets N C) (n : Nat) (scale : N.scale=inflationPair C.physicalKeep C.slotKeep C.ζ)
    (B : BulkBoard R v 5) (M : B.Changes)
    (paint : B.paint=T.bulkPaint n scale) (ink : B.ink=SColorScale.ink)

include paint ink in
theorem path_measured_pair_fee (f : Edge v)
    (compensator : let x := T.remainder f.low f.high-C.path
      B.pathPhysicalMeasure M f-(v:Rat)^2*x≤(x+C.slack)*((v:Rat)^2*(C.slack/2)))
    (fees : B.pathPhysicalError f≤(v:Rat)^2*(C.slack/2)) :
    B.pathPhysicalBase f+B.pathPhysicalDebit M f-
      edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge f.low f.high*
        ((v:Rat)^2*(T.remainder f.low f.high-C.path))≤(v:Rat)^2*C.slack := by
  let x := T.remainder f.low f.high-C.path
  let t := (v:Rat)^2*(C.slack/2)
  let Z := edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge f.low f.high
  let a := BulkSlice.BulkPaintRead B.status B.tape B.paint (physicalPort f,B.ink.ordinaryEdge)
  have z : Z=a/(x+C.slack) := by
    unfold Z
    rw [edgeFactor_of_ne _ _ _ _ _ _ f.low_ne_high,f.canonical_low_high,rawFactor,paint,ink,T.color_density,T.physical_colors]
    unfold a
    rw [paint,ink]
    rfl
  have pos : 0<x+C.slack := Rat.not_le.mp (fun h=>Rat.not_le.mpr
    (Rat.mul_pos C.δ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<2)))
    (Rat.le_trans (T.normal_edge_floor f.low f.high) h))
  have z0 : 0≤Z := by
    rw [z,Rat.div_def]
    exact Rat.mul_nonneg (finite_color_term_unit _ _ _ _).1 (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  have p : 0≤C.slack := by
    have room := C.physicalRoom
    have h := C.σ0
    have z := C.ζ0
    grind
  have t0 : 0≤t := Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg)
    (Rat.mul_nonneg p (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<2))))
  have D : Z*(x+C.slack)≤1 := by
    rw [z,Rat.div_mul_cancel (Rat.ne_of_gt pos)]
    exact (finite_color_term_unit _ _ _ _).2
  have s := Rat.mul_le_mul_of_nonneg_left compensator z0
  have r := Rat.mul_le_mul_of_nonneg_right D t0
  change Z*(B.pathPhysicalMeasure M f-(v:Rat)^2*x)≤Z*((x+C.slack)*t) at s
  change Z*(x+C.slack)*t≤1*t at r
  rw [B.path_physical_measure_exact M f]
  change Z*B.pathPhysicalMeasure M f+B.pathPhysicalError f-Z*((v:Rat)^2*x)≤(v:Rat)^2*C.slack
  change B.pathPhysicalError f≤t at fees
  unfold t at r s fees
  grind

end BHPT.AtomPrep.PinMerge
