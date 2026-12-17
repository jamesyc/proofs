module
public import BHPT.PathProgramTraced
public import BHPT.PathProgramPriorFixed
public import BHPT.PathCaseAPairPrimaryMenu

@[expose] public section

namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot

theorem path_primary_bill (v : Nat) (p : 0<v) (M C ρ : Rat) :
    ((2*v:Nat):Rat)*pathPrimaryCap v (2*M) C ρ = 2*(2*M*(C+ρ⁻¹)^2) := by
  have t := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr p))
  rw [pathPrimaryCap,Rat.natCast_mul,Rat.natCast_ofNat,Rat.div_def]
  grind only

theorem path_interior_bill {α ρ C : Rat} (a1 : 1≤α) (p : 0<ρ) (chart : C=2+ρ⁻¹) :
    2*(2*α^2+4)*(ρ⁻¹*ρ⁻¹)≤C^5*(α^3*C) := by
  have r := Rat.inv_pos.mpr p
  have x : 2≤C := by grind only
  have y : ρ⁻¹≤C := by grind only
  have z : 0≤C := by grind only
  have aa := Rat.mul_le_mul_of_nonneg_right a1 (show 0≤α by grind only)
  have ab := Rat.mul_le_mul_of_nonneg_right a1 (Rat.pow_nonneg (n:=2) (show 0≤α by grind only))
  have coeff : 2*(2*α^2+4)≤12*α^3 := by grind only
  have xy := Rat.mul_le_mul_of_nonneg_right x z
  have m : 4≤C*C := by grind only
  have h := Rat.mul_le_mul_of_nonneg_right m (Rat.le_of_lt r)
  have k := Rat.mul_le_mul_of_nonneg_left y (Rat.mul_nonneg z z)
  have h₁ : 4*ρ⁻¹≤C*C*C := Rat.le_trans h k
  have g := Rat.mul_le_mul_of_nonneg_right h₁ (Rat.mul_nonneg (by decide : (0:Rat)≤4) (Rat.le_of_lt r))
  have f := Rat.mul_le_mul_of_nonneg_left h₁ (Rat.mul_nonneg (Rat.mul_nonneg z z) z)
  have rr := Rat.mul_nonneg (Rat.le_of_lt r) (Rat.le_of_lt r)
  have e : 12*(ρ⁻¹*ρ⁻¹)≤C^5*C := by grind only
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right coeff rr)
  have last := Rat.mul_le_mul_of_nonneg_left e (Rat.pow_nonneg (n:=3) (show 0≤α by grind only))
  grind only

namespace PathOpening
variable {g n c d h w K k l b : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π δ : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (a0 : 0<a)
    (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G) (l0 : 1≤l) (lv : 16≤Nat.log2 (hostOrder n))
    (allow : Fin g→Fin (hostOrder n)→Bool) (excluded : Fin (hostOrder n)→Fin (hostOrder n)→Bool)
    (rates : Fin g→Rat)
local notation "N" => (hostOrder n)
local notation "D₀" => (2*hubQuota w K N)
local notation "C₀" => (2+(PColorTargets.anchorFloor G)⁻¹)
local notation "α" => (pathAmp c)
local notation "Λ" => (primaryMax c+primaryMin c/2)
local notation "ρ" => G.jointFloor
local notation "W" => (pathSamplerPrice w K c b N a)
include c0 a0 prices in
theorem all_column_prices (b : Nat) :
    ((2*N:Nat):Rat)*pathPrimaryCap N (2*Λ) C₀ ρ≤(pathSamplerPrice w K c b N a:Rat) ∧
    ((2*(D₀+1):Nat):Rat)*(α*((D₀:Nat):Rat)*ρ⁻¹)≤(pathSamplerPrice w K c b N a:Rat) ∧
    ((2*A.X.gateWidth:Nat):Rat)*(24*gateCost C₀ α ρ)≤(pathSamplerPrice w K c b N a:Rat) ∧
    ((D₀:Nat):Rat)*(PColorTargets.anchorFloor G)⁻¹≤(pathSamplerPrice w K c b N a:Rat) ∧
    2*(2*α^2+4)*(ρ⁻¹*ρ⁻¹)≤(pathSamplerPrice w K c b N a:Rat) ∧
    ((D₀:Nat):Rat)*(α^3*ρ⁻¹)≤(pathSamplerPrice w K c b N a:Rat) := by
  have prices₀ := (A.sampler_width c0 a0 b).1
  rw [path_primary_bill N (Nat.succ_pos _),prices.anchor,prices.floor]
  exact ⟨prices₀.primary,prices₀.pair,prices₀.spine,prices₀.link,
    Rat.le_trans (path_interior_bill (amp c).1 (path_floor_pos c0 a0) rfl) prices₀.spoke,
    prices₀.weight⟩

end PathOpening
end BHPT.AtomPrep.Parity
