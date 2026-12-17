module
public import BHPT.AtomDecompAZdir

@[expose] public section

/-! The genuine coefficient restraint is independent of the location
of any paid request. Thus the same row is legal even at the earlier
stage where we prelist the signed observations. -/
namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Binary Coins Nibble PinMerge TerminalMoments PinColor
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)

noncomputable def rows (a : Rat) :=
  (J.plan.pre T.colors (fun _ => true)).coeffs
    (terminalCoefficientCap (TipPlan.floor a C.δ C.κ J.M))

theorem legal {a : Rat} (a0 : 0<a) (small : a≤C.leaf)
    (u : D.LeafID) (y z : Fin v) :
    0≤(T.rows a).weight u y z ∧ (T.rows a).weight u y z≤1 := by
  let c := TipPlan.floor a C.δ C.κ J.M
  have c0 : 0<c := TipPlan.floor_pos a0 C.δ0 C.κ0 (show 0<J.M by have := J.m1;grind)
  have left : c≤a*C.δ := lower_min_left _ _
  have right : c≤C.κ/20 := Rat.le_trans (lower_min_right _ _) (lower_min_left _ _)
  have a1 := Rat.le_trans small (Rat.le_trans C.leaf_le C.stock_le)
  have l := Rat.mul_le_mul_of_nonneg_right a1 (Rat.le_of_lt C.δ0)
  rw [Rat.one_mul] at l
  have cb := Rat.le_trans left (Rat.le_trans l T.rem)
  have cap : 2*J.M≤c⁻¹ := TipPlan.floor_inverse a0 C.δ0 C.κ0 J.m1
  have K0 : 0<terminalCoefficientCap c := Rat.pow_pos (Rat.inv_pos.mpr c0)
  let H : TerminalDensities v g :=
    ⟨fun _ => true,fun _ => (J.plan.law u).joint,fun _ => (J.plan.law u).first,
      TipPlan.density T.colors,TipPlan.gate T.colors⟩
  have pos := T.colors.terminal_nonneg (D.treeOf u) z
  have h := coefficient_bound H c c0 (y,D.treeOf u) y z
    ⟨(J.plan.law u).joint_nonneg (y,z),Rat.le_trans ((J.valid.profile u).joint y z) cap⟩
    (Rat.le_trans cb ((J.valid.profile u).left y).1)
    (Rat.le_trans left (TipPlan.physical_at T.colors a0 small y z).1)
    (Rat.le_trans right (show C.κ/20≤TipPlan.gate T.colors (D.treeOf u) z by
      unfold TipPlan.gate; grind))
  have den := Rat.le_of_lt (Rat.inv_pos.mpr K0)
  refine ⟨Rat.mul_nonneg den h.1,?_⟩
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h.2 den)
    (by rw [show (c⁻¹)^4=terminalCoefficientCap c from rfl,
        Rat.inv_mul_cancel _ (Rat.ne_of_gt K0)];exact Rat.le_refl)

theorem boxed {a : Rat} (a0 : 0<a) (small : a≤C.leaf)
    (u : D.LeafID) (y z : Fin v) : Box ((T.rows a).weight u y z) 1 := by
  have h := T.legal a0 small u y z
  exact ⟨Rat.le_trans (by decide) h.1,h.2⟩

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
