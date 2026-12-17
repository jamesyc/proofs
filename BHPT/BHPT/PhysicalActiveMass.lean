module
public import BHPT.PhysicalStopMass

@[expose] public section
namespace BHPT.AtomPrep.Decomp.Stage
open SmallMenu FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion
open Scaffold Scaffold.Price
variable {v g w s b x r d c t q j m u reject : Nat} {τ α ρ F Δ C ζ ε δ e η : Rat}
local notation "V" => (v:Rat)
local notation "base" => pressureTick C α ρ F ε c
local notation "row" => (pressureTick C α ρ F ε c*rowSlope C)

/-- The lower main charge is already covered by the *same* tick
as the upper gates: this proof does not retune the preselected tick
using the density or the matching tolerance. -/
theorem primary_drift_part (c0 : 0≤C) (a1 : 1≤α) (p : 0<ρ) (hi : ρ≤1)
    (f0 : 0≤F) (e0 : 0<ε) :
    base*driftSlope C 1 c ≤ ε/2 := by
  have a0 : 0≤α := Rat.le_trans (by decide) a1
  have i0 := Rat.le_of_lt (Rat.inv_pos.mpr p)
  have ai := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hi a1) i0
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt p)] at ai
  have h := Rat.le_of_lt (row_pos c0).1
  have h' := Rat.le_of_lt (row_pos c0).2
  have c4 : 0≤C^4 := Rat.pow_nonneg c0
  have x := Rat.mul_nonneg h' (Rat.natCast_nonneg (a:=c))
  have y := Rat.mul_nonneg (Rat.mul_nonneg c0 c0)
    (Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg h c0)
        (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) c4) c0)) h)
  have z : 0≤driftSlope C 1 c := by unfold driftSlope; grind only
  have l := Rat.mul_le_mul_of_nonneg_right ai z
  have mul : ρ⁻¹*α*driftSlope C 1 c=driftSlope C (ρ⁻¹*α) c := by unfold driftSlope; grind only
  rw [Rat.one_mul,mul] at l
  have p₁ := paint_nonneg c0 a0 p f0 (Rat.natCast_nonneg (a:=c))
  have p₂ := inside_pos a0 p f0
  have bound : driftSlope C 1 c≤insideSlope α ρ F+marginSlope C α ρ F c := by
    unfold marginSlope totalSlope
    grind only
  have t := pressure_tick c0 a0 p f0 e0 c
  have upper := Rat.mul_le_mul_of_nonneg_right hi
    (Rat.mul_nonneg (Rat.le_of_lt e0) (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<2))))
  rw [Rat.one_mul,←Rat.div_def] at upper
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left bound (Rat.le_of_lt t.1)) (Rat.le_trans t.2.2.2 upper)

theorem primary_active_mass (v0 : 0<v) (w0 : 0<w) (c0 : 0≤C) (a1 : 1≤α)
    (p : 0<ρ) (hi : ρ≤1) (f0 : 0≤F) (e0 : 0<ε)
    (rail : (d:Rat)/V≤base) (host : 1/(w:Rat)≤base)
    (stop : (reject:Rat)≤20*τ*V*V) :
    activeFee v d w c reject C row τ ≤ V^2*(ε/2+τ*(20*C^4+2)) := by
  have part := primary_drift_part (c:=c) c0 a1 p hi f0 e0
  have drift := Rat.le_trans (drift_bound (c:=c) w0 v0 c0 (by decide : (0:Rat)≤1)
    (Rat.le_refl (a:=row)) rail host) (Rat.mul_le_mul_of_nonneg_left part
      (Rat.pow_nonneg Rat.natCast_nonneg))
  have veto := Rat.mul_le_mul_of_nonneg_left stop (Rat.pow_nonneg (n:=4) c0)
  unfold activeFee
  exact Rat.le_trans (rat_add_le (rat_add_le drift veto) (Rat.le_refl (a:=2*τ*V^2))) (by grind only)

end BHPT.AtomPrep.Decomp.Stage
