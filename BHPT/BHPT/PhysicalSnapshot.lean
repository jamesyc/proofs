module
public import BHPT.PhysicalJointCapacity

@[expose] public section

/-! The true nominal stock supplies an anchor snapshot with no
predecessor-distribution premise. Its rate constant can be fixed
before the atom size is known. -/
namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open PinMerge PinColor Coins Nibble FamilyAnchorState NativeAnchorRun BulkSnapshot
variable {v g K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)

def chartRate (floor : Rat) : Rat := 2+floor⁻¹

theorem actual_spokes : BulkSpokes (T.actualAnchor t scale protect)
    SColorScale.ink.ordinaryEdge (chartRate C.jointFloor) C.jointFloor := by
  have inv := Rat.inv_pos.mpr C.joint_floor.1
  have slots := T.colors.anchor_shadow_and_direct t scale protect (fun _ _=>true)
    (fun _=>true) (J.law none).first
  refine ⟨J.v0,by unfold chartRate; grind only, C.joint_floor.1,
    by unfold chartRate; grind only,?_,fun i y _=>slots.1 i y,fun E _=>slots.2 E,?_⟩
  · intro y
    have b : J.κ≤(J.law none).first y ∧ (J.law none).first y≤2-J.κ :=
      (J.book.envelope J.v0 J.b0 J.b1 J.m1 J.k0 J.gap none).left y
    have pos := J.k0
    change Box ((J.law none).first y) (2+C.jointFloor⁻¹)
    constructor <;> grind only
  intro E _
  change C.jointFloor≤T.colors.want (physicalPort E) 0
  rw [T.colors.physical_colors]
  change C.jointFloor≤(C.stock-C.leaf+C.ε)*T.colors.ideal E.low E.high
  have p := Rat.mul_le_mul_of_nonneg_left (T.colors.ideal_floor E.low E.high) (Rat.le_of_lt C.ε0)
  have q := Rat.mul_le_mul_of_nonneg_right (show C.ε≤C.stock-C.leaf+C.ε by have t := C.leaf_le; grind)
    (Rat.le_trans (Rat.le_of_lt C.δ0) (T.colors.ideal_floor E.low E.high))
  exact Rat.le_trans (Rat.le_trans C.joint_floor.2.1 p) q

noncomputable def nativeSnapshot :
    BulkSnapshot (T.colors.bulkPaint t scale protect) (T.actualAnchor t scale protect)
      SColorScale.ink.ordinaryEdge (1-C.ρ) (chartRate C.jointFloor) C.jointFloor :=
  BulkSnapshot.uniform (T.actual_spokes t scale protect) rfl rfl (fun _=>rfl) (fun _=>rfl)
    (fun u=>Rat.le_of_lt ((J.law none).first_pos u))

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
