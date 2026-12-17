module
public import BHPT.PathCaseMultiplicityReadyBoard

@[expose] public section

/-! A nonoptimized but uniform marked-role bound: the existing
admitted color stock slack pays the whole numerator. It is fixed
from the original three scalar board parameters. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary Decomp

def fixedRoleCap (α ρ μ : Rat) : Rat :=
  ρ⁻¹+(1+(ρ^36)⁻¹+α^3/(ρ^36))/μ

theorem fixedRoleCap_nonneg (α ρ μ : Rat) (α0 : 0≤α) (ρ0 : 0<ρ) (μ0 : 0<μ) :
    0≤fixedRoleCap α ρ μ := by
  have power0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n:=36) ρ0))
  have main : 0≤1+(ρ^36)⁻¹+α^3/(ρ^36) :=
    Rat.add_nonneg (Rat.add_nonneg (by decide) power0) (Rat.mul_nonneg (Rat.pow_nonneg α0) power0)
  exact Rat.add_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr ρ0))
    (Rat.mul_nonneg main (Rat.le_of_lt (Rat.inv_pos.mpr μ0)))

variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c)

theorem fixedRoleCap_pays :
    B.floor⁻¹+roleError K B.amp B.floor B.δ B.error B.ε B.μ≤fixedRoleCap B.amp B.floor B.μ := by
  have c0 := Rat.le_of_lt B.window.static
  have raw := B.window.raw
  have μ0 := Rat.le_of_lt B.window.min
  have slack := B.window.slack
  let a := rowError K B.amp B.floor B.δ B.error
  have a0 : 0≤a := raw
  have a1 : a≤1 := by dsimp [a] at *; grind
  have c1 : B.ε≤1 := by dsimp [a] at *; grind
  have add1 : a+B.ε≤1 := by dsimp [a] at *; grind
  have α0 : 0≤B.amp := by have := B.window.constant; grind
  have r0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n:=36) B.bank.positive))
  have p0 := Rat.mul_nonneg (Rat.pow_nonneg (n:=3) α0) r0
  have t1 := Rat.mul_le_mul_of_nonneg_left c1 r0
  have t2 := Rat.mul_le_mul_of_nonneg_left add1 p0
  unfold fixedRoleCap roleError
  apply Rat.add_le_add_left.mpr
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt (Rat.inv_pos.mpr B.window.min))
  dsimp [a] at *
  simp only [Rat.mul_one] at t1 t2
  exact sum_le (sum_le a1 t1) t2

end BHPT.AtomPrep.PinMerge.BulkBoard
