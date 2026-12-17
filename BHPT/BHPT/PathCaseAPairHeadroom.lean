module
public import BHPT.PathCaseAPairPressure

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary PinColor Decomp AtomDecomposition
variable {v g K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g→Nat}
    {N : NativeBank v g} {C : PColorScale} (T : PColorTargets N C)
    (n : Nat) (scale : N.scale=inflationPair C.physicalKeep C.slotKeep C.ζ)
    (B : BulkBoard R v 5) (M : B.Changes)
    (paint : B.paint=T.bulkPaint n scale) (ink : B.ink=SColorScale.ink)

include paint ink in
/-- Charge the paid comparison once against the actual color density.
Both signs enter the same signed central comparison, prior to this charge. -/
theorem path_spend_physical_headroom (f : Edge v) (v0 : 0<v) (e : Rat)
    (live : B.Current M) (loose : ∀ a,(B.cell a).Loose (M a))
    (early : B.Earlier) (cost : D.Costed w v limit) (within : ∀ i,(F i).order≤v)
    (ordinary : ∀ i y z,(B.ordinaryInner M i y z).Banked e)
    (parents : ∀ i z,(B.census i z (B.spurParents M) (B.spur_parents_coeffs M)).Banked e)
    (signed : let x := T.remainder f.low f.high-C.path
      B.pathReportMeasure M f≤(v:Rat)^2*(x+(C.slack/2)*(x+C.slack)))
    (fees : B.pathReportError M e f≤(v:Rat)^2*(C.slack/2)) :
    B.wholeAt M f≤1 := by
  let x := T.remainder f.low f.high-C.path
  let d := x+C.slack
  let q := (v:Rat)^2
  let Z := edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge f.low f.high
  let a := BulkSlice.BulkPaintRead B.status B.tape B.paint (physicalPort f,B.ink.ordinaryEdge)
  have eq : Z=a/d := by
    unfold Z d x
    rw [edgeFactor_of_ne _ _ _ _ _ _ f.low_ne_high,f.canonical_low_high,rawFactor,paint,ink,
      T.color_density,T.physical_colors]
    unfold a
    rw [paint,ink]
    rfl
  have d0 : 0<d := Rat.not_le.mp (fun h=>Rat.not_le.mpr
    (Rat.mul_pos C.δ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<2)))
    (Rat.le_trans (T.normal_edge_floor f.low f.high) h))
  have s0 : 0≤C.slack := by
    have := C.physicalRoom
    have := C.σ0
    have := C.ζ0
    grind
  have d1 : d≤1 := by
    unfold d x
    have p := C.q0
    have u := (T.remainderRoom f.low f.high).2
    grind
  have s : 0≤C.slack/2 := Rat.mul_nonneg s0 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<2)))
  have q0 : 0<q := Rat.pow_pos (Rat.natCast_pos.mpr v0)
  have za : 0≤Z := by
    rw [eq,Rat.div_def]
    exact Rat.mul_nonneg (finite_color_term_unit _ _ _ _).1 (Rat.le_of_lt (Rat.inv_pos.mpr d0))
  have zb : Z*d≤1 := by
    rw [eq,Rat.div_mul_cancel (Rat.ne_of_gt d0)]
    exact (finite_color_term_unit _ _ _ _).2
  have read := Rat.mul_le_mul_of_nonneg_left signed za
  change Z*B.pathReportMeasure M f≤Z*(q*(x+(C.slack/2)*d)) at read
  have cap := Rat.mul_le_mul_of_nonneg_right zb (Rat.mul_nonneg (Rat.le_of_lt q0) s)
  have hd := T.path_normal_physical_headroom n scale B.status B.tape f
  rw [←ink,←paint] at hd
  change Z*(q*x)≤q*(1-C.slack/d) at hd
  have reserve : C.slack≤C.slack/d := by
    apply Rat.le_of_mul_le_mul_right _ d0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt d0)]
    have p := Rat.mul_le_mul_of_nonneg_left d1 s0
    rwa [Rat.mul_one] at p
  have qr := Rat.mul_le_mul_of_nonneg_left reserve (Rat.le_of_lt q0)
  have h := B.path_physical_from_reports M live loose early cost within f e ordinary parents
  change q*B.wholeAt M f≤Z*B.pathReportMeasure M f+B.pathReportError M e f at h
  change B.pathReportError M e f≤q*(C.slack/2) at fees
  apply Rat.le_of_mul_le_mul_left _ q0
  rw [Rat.mul_one]
  simp only [Rat.div_def] at read cap fees qr hd
  grind

end BHPT.AtomPrep.PinMerge
