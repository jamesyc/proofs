module
public import BHPT.PathCaseAPairAndSlotJoin

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor

/-- All budgets are normalized by the original order. Fix the two
pressures together before any atom-size dependent tolerance. -/
def pathPressureSlope (α ρ : Rat) :=
  4*(doubleFactor α ρ + ρ⁻¹*ρ⁻¹ + 6*(2+ρ⁻¹*ρ⁻¹))+2

def pathPressureTick (α ρ κ slack : Rat) :=
  min (κ/140) (slack/(2*pathPressureSlope α ρ))

theorem path_pressure_slope_pos {α ρ : Rat} (α1 : 1≤α) (ρ0 : 0<ρ) :
    0<pathPressureSlope α ρ := by
  unfold pathPressureSlope
  have k := doubleFactor_pos α1 ρ0
  have v := Rat.le_of_lt (Rat.inv_pos.mpr ρ0)
  have w := Rat.mul_nonneg v v
  have p := Rat.mul_nonneg (by decide : (0:Rat)≤6) (Rat.add_nonneg (by decide : (0:Rat)≤2) w)
  have q := Rat.mul_nonneg (by decide : (0:Rat)≤4) (Rat.add_nonneg (Rat.add_nonneg (Rat.le_of_lt k) w) p)
  grind only

theorem path_pressure_tick_pos {α ρ κ a : Rat} (α1 : 1≤α) (ρ0 : 0<ρ) (κ0 : 0<κ) (a0 : 0<a) :
    0<pathPressureTick α ρ κ a := by
  have k := Rat.mul_pos κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<140))
  have h := Rat.mul_pos (by decide : (0:Rat)<2) (path_pressure_slope_pos α1 ρ0)
  have d := Rat.mul_pos a0 (Rat.inv_pos.mpr h)
  unfold pathPressureTick
  simp only [Rat.min_def]
  split <;> assumption

theorem path_pressure_tick_budget {α ρ κ a q h r : Rat}
    (α1 : 1≤α) (ρ0 : 0<ρ) (κ0 : 0<κ) (a0 : 0<a)
    (debit : q≤pathPressureTick α ρ κ a)
    (host : h≤pathPressureTick α ρ κ a)
    (role : r≤pathPressureTick α ρ κ a) :
    q+6*r≤κ/20 ∧
    4*((doubleFactor α ρ+ρ⁻¹*ρ⁻¹)*q+6*(r+(1+ρ⁻¹*ρ⁻¹)*r))+2*h≤a/2 := by
  let t := pathPressureTick α ρ κ a
  have t0 := path_pressure_tick_pos α1 ρ0 κ0 a0
  have x : t≤κ/140 := by unfold t pathPressureTick;simp only [Rat.min_def];split <;> grind only
  have y : t≤a/(2*pathPressureSlope α ρ) := by
    unfold t pathPressureTick
    simp only [Rat.min_def]
    split <;> grind only
  have slope := path_pressure_slope_pos α1 ρ0
  have d := Rat.mul_le_mul_of_nonneg_right y (Rat.le_of_lt slope)
  rw [show 2*pathPressureSlope α ρ=pathPressureSlope α ρ*2 by grind only,Rat.div_def,Rat.inv_mul_rev] at d
  have inv := Rat.inv_mul_cancel _ (Rat.ne_of_gt slope)
  have finish : t*pathPressureSlope α ρ≤a/2 := by
    have eq : a * (2⁻¹ * (pathPressureSlope α ρ)⁻¹) * pathPressureSlope α ρ = a*2⁻¹ := by
      calc
        _ = (a*(2:Rat)⁻¹)*((pathPressureSlope α ρ)⁻¹*pathPressureSlope α ρ) := by grind only
        _ = _ := by rw [inv,Rat.mul_one]
    exact Rat.le_trans d (eq ▸ Rat.le_refl)
  have i0 := Rat.le_of_lt (Rat.inv_pos.mpr ρ0)
  have f0 := Rat.mul_nonneg i0 i0
  have A := Rat.mul_le_mul_of_nonneg_left debit
    (Rat.add_nonneg (Rat.le_of_lt (doubleFactor_pos α1 ρ0)) f0)
  have B := Rat.mul_le_mul_of_nonneg_left role (Rat.add_nonneg (by decide : (0:Rat)≤1) f0)
  have C := Rat.mul_le_mul_of_nonneg_left (rat_add_le role B) (by decide : (0:Rat)≤6)
  have s := rat_add_le (Rat.mul_le_mul_of_nonneg_left (rat_add_le A C) (by decide : (0:Rat)≤4))
    (Rat.mul_le_mul_of_nonneg_left host (by decide : (0:Rat)≤2))
  refine ⟨?_,Rat.le_trans s (Rat.le_trans ?_ finish)⟩
  · have z := rat_add_le debit (Rat.mul_le_mul_of_nonneg_left role (by decide : (0:Rat)≤6))
    have k := Rat.mul_le_mul_of_nonneg_left x (by decide : (0:Rat)≤7)
    have eq : 7*(κ/140)=κ/20 := by
      simp only [Rat.div_def]
      calc
        _ = κ*(7*(140:Rat)⁻¹) := by grind only
        _ = _ := by rw [show (7:Rat)*(140:Rat)⁻¹=(20:Rat)⁻¹ by decide +kernel]
    exact Rat.le_trans z (Rat.le_trans (by grind only) (eq ▸ k))
  · unfold pathPressureSlope
    grind only

end BHPT.AtomPrep.PinMerge
