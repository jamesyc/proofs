module
public import BHPT.AtomDecompAQmass

@[expose] public section

/-! A cutoff coefficient chosen independently of order and of
the selected individual request count. -/
namespace BHPT.AtomPrep.PinMerge.TipPlan
open Coins Nibble Binary TerminalMoments PinColor
variable {m v g : Nat} {B : NativeBank v g} {C : SColorScale}
    {a b κ M d : Rat} (L : TipPlan m v g) (P : TerminalRoster m v g)
    (T : SColorTargets B C) (far : Directed v→Bool)

def floor (a δ pad M : Rat) := min (a*δ) (min (pad/20) (2*M)⁻¹)

theorem floor_pos {δ pad : Rat} (a0 : 0<a) (d0 : 0<δ) (k0 : 0<pad)
    (m0 : 0<M) : 0<floor a δ pad M := by
  have l := Rat.mul_pos a0 d0
  have r : 0<pad/20 := Rat.mul_pos k0 (Rat.inv_pos.mpr (by decide))
  have s := Rat.inv_pos.mpr (Rat.mul_pos (show (0:Rat)<2 by decide) m0)
  have pos {x y : Rat} (xx : 0<x) (yy : 0<y) : 0<min x y := by
    rw [Rat.min_def]
    split <;> assumption
  exact pos l (pos r s)

theorem floor_le_one {δ pad : Rat} (m1 : 1≤M) : floor a δ pad M≤1 := by
  have m : 0<2*M := by grind
  have e : (2*M)⁻¹≤1 := by
    apply Rat.le_of_mul_le_mul_right _ m
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt m),Rat.one_mul]
    grind
  exact Rat.le_trans (lower_min_right _ _) (Rat.le_trans (lower_min_right _ _) e)

theorem floor_inverse {δ pad : Rat} (a0 : 0<a) (d0 : 0<δ) (k0 : 0<pad)
    (m1 : 1≤M) : 2*M≤(floor a δ pad M)⁻¹ := by
  have s := floor_pos a0 d0 k0 (show 0<M by grind)
  apply Rat.le_of_mul_le_mul_right _ s
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt s)]
  have h : floor a δ pad M≤(2*M)⁻¹ :=
    Rat.le_trans (lower_min_right _ _) (lower_min_right _ _)
  have p : 0<2*M := by grind
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt p))
    (by rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt p)];exact Rat.le_refl)

theorem terminal_le (i : Fin g) (y : Fin v) :
    T.terminal i y≤1 ∧ gate T i y≤1 := by
  have p := T.pin_nonneg i y
  have t := T.ordinary_nonneg i y
  have h := T.combined i y
  have c := C.κ0
  have q : (20:Rat)⁻¹≤2⁻¹ := by decide +kernel
  have k := Rat.mul_le_mul_of_nonneg_left q (Rat.le_of_lt c)
  unfold gate
  simp only [Rat.div_def] at h ⊢
  have j := Rat.mul_nonneg (Rat.le_of_lt c)
    (Rat.le_of_lt (Rat.inv_pos.mpr (show (0:Rat)<2 by decide)))
  grind

theorem physical_at (a0 : 0<a) (low : a≤C.leaf) (y z : Fin v) :
    a*C.δ≤density T (y,z) ∧ density T (y,z)≤1 := by
  have lead0 : 0<C.leaf := by grind
  have j := T.ideal_floor y z
  have j0 := Rat.le_trans (Rat.le_of_lt C.δ0) j
  refine ⟨Rat.le_trans (Rat.mul_le_mul_of_nonneg_right low (Rat.le_of_lt C.δ0))
    (Rat.mul_le_mul_of_nonneg_left j (Rat.le_of_lt lead0)),?_⟩
  have p : 0<C.stock := SColorTargets.stock_pos
  have r : C.stock*T.ideal y z=T.remainder y z := by
    rw [Rat.mul_comm,SColorTargets.ideal,Rat.div_mul_cancel (Rat.ne_of_gt p)]
  have q := Rat.mul_le_mul_of_nonneg_right C.leaf_le j0
  rw [r] at q
  exact Rat.le_trans q (T.remainderRoom y z).2

end BHPT.AtomPrep.PinMerge.TipPlan
