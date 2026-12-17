module
public import BHPT.PathCaseANormalHeadroom
public import BHPT.PathCaseABoardSlotPressure

@[expose] public section

/-! One fixed physical slack pays both orientations together. The
analogous slot slack is one κ/20 unit, not a separate pot for each atom. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary PinColor AtomDecomposition
variable {v g K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {N : NativeBank v g} {C : PColorScale}
    (T : PColorTargets N C) (n : Nat) (scale : N.scale=inflationPair C.physicalKeep C.slotKeep C.ζ)
    (B : BulkBoard R v 5) (M : B.Changes)
    (paint : B.paint=T.bulkPaint n scale) (ink : B.ink=SColorScale.ink)

private theorem fee_le_fraction {e d : Rat} (e0 : 0≤e) (d0 : 0<d) (d1 : d≤1) :
    e≤e/d := by
  apply Rat.le_of_mul_le_mul_right _ d0
  rw [Rat.div_mul_cancel (Rat.ne_of_gt d0)]
  have h := Rat.mul_le_mul_of_nonneg_left d1 e0
  rwa [Rat.mul_one] at h

include paint ink in
theorem path_paid_fixed_headroom
    (sites : ∀ i y,B.pathSlotBase i y+B.pathSlotDebit M i y-
      slotFactor B.paint B.status B.tape B.ink.ordinarySlot i y*((v:Rat)*T.ordinary i y)≤
      (v:Rat)*(C.κ/20))
    (pairs : ∀ f,B.pathPhysicalBase f+B.pathPhysicalDebit M f-
      edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge f.low f.high*
        ((v:Rat)^2*(T.remainder f.low f.high-C.path))≤(v:Rat)^2*C.slack) :
    (∀ i y,B.pathSlotBase i y+B.pathSlotDebit M i y≤(v:Rat)) ∧
    (∀ f,B.pathPhysicalBase f+B.pathPhysicalDebit M f≤(v:Rat)^2) := by
  have κ : 0<C.κ/20 := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
  have s : 0≤C.slack := by
    have a := C.physicalRoom
    have b := C.ζ0
    have p := C.σ0
    grind
  constructor
  · intro i y
    let d := T.ordinary i y+C.κ/20
    have d0 : 0<d := by unfold d; have h := T.ordinary_nonneg i y; grind
    have d1 : d≤1 := by
      unfold d
      have x := T.combined i y
      have y := nativePinMass_nonnegative N (guestSlotPort i y)
      have p := C.slotRoom
      have a := C.ζ0
      have b := C.σ0
      have c := C.r0
      grind
    have margin := Rat.mul_le_mul_of_nonneg_left (fee_le_fraction (Rat.le_of_lt κ) d0 d1)
      (Rat.natCast_nonneg (a:=v))
    have head := T.path_normal_site_headroom n scale B.status B.tape i y
    have left := sites i y
    rw [paint,ink] at left
    change _≤(v:Rat)*(1-(C.κ/20)/d) at head
    grind
  intro f
  let d := T.remainder f.low f.high-C.path+C.slack
  have d0 : 0<d := Rat.not_le.mp (fun h=>Rat.not_le.mpr
    (Rat.mul_pos C.δ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<2)))
    (Rat.le_trans (T.normal_edge_floor f.low f.high) h))
  have d1 : d≤1 := by
    unfold d
    have p := C.q0
    have u := (T.remainderRoom f.low f.high).2
    grind
  have margin := Rat.mul_le_mul_of_nonneg_left (fee_le_fraction s d0 d1)
    (Rat.pow_nonneg (n:=2) (Rat.natCast_nonneg (a:=v)))
  have head := T.path_normal_physical_headroom n scale B.status B.tape f
  have left := pairs f
  rw [paint,ink] at left
  change _≤(v:Rat)^2*(1-C.slack/d) at head
  grind

end BHPT.AtomPrep.PinMerge
