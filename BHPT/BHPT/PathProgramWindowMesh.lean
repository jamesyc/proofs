module
public import BHPT.PathProgramNativeCuts

@[expose] public section

/-! Fix the bulk window denominator before the thinness width. The
calibration errors may then shrink after fixing the atom bound. -/
namespace BHPT.AtomPrep.Parity
open Coins Nibble PinMerge Decomp.Stage

def windowFactor (α ρ μ : Rat) := (α^3/(ρ^36)+1)/μ

def windowRowSlope (K : Nat) (α ρ : Rat) :=
  3+(bulkCatalogueBound K α ρ:Rat)*((2*K+1:Nat):Rat)

def windowRoleSlope (K : Nat) (α ρ : Rat) :=
  let R := windowRowSlope K α ρ
  R+(ρ^36)⁻¹+(α^3/(ρ^36))*(R+1)

def pathWindowMesh (K : Nat) (α ρ μ target τ : Rat) :=
  min τ (min (quote (1/2) (windowRowSlope K α ρ+1))
             (quote (μ*target) (windowRoleSlope K α ρ)))

structure WindowMeshSpec (K : Nat) (α ρ μ target τ t : Rat) : Prop where
  pos : 0<t
  before : t≤τ
  factor : 0≤windowFactor α ρ μ
  paid : ∀ δ≤t, ∀ e≤t, ∀ εb≤t, 0≤δ → 0≤e → 0≤εb →
    μ+rowError K α ρ δ e+εb≤1 ∧
    roleError K α ρ δ e εb μ≤target ∧
    BulkDemand.publicCap K α ρ δ e μ≤windowFactor α ρ μ

theorem path_window_mesh_spec {K : Nat} {α ρ μ target τ : Rat} (α0 : 0≤α)
    (ρ0 : 0<ρ) (μ0 : 0<μ) (μc : μ≤1/2) (target0 : 0<target) (τ0 : 0<τ) :
    WindowMeshSpec K α ρ μ target τ (pathWindowMesh K α ρ μ target τ) := by
  let R := windowRowSlope K α ρ
  let r := (ρ^36)⁻¹
  let A := α^3/(ρ^36)
  let J := windowRoleSlope K α ρ
  have r0 : 0≤r := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos ρ0))
  have A0 : 0≤A := Rat.mul_nonneg (Rat.pow_nonneg α0) r0
  have M0 : 0≤μ⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr μ0)
  have C0 : (0:Rat)≤(bulkCatalogueBound K α ρ:Rat) := Rat.natCast_nonneg
  have U0 : (0:Rat)≤((2*K+1:Nat):Rat) := Rat.natCast_nonneg
  have R0 : 0≤R := Rat.add_nonneg (by decide) (Rat.mul_nonneg C0 U0)
  have J0 : 0≤J := Rat.add_nonneg (Rat.add_nonneg R0 r0)
    (Rat.mul_nonneg A0 (Rat.add_nonneg R0 (by decide)))
  have p := quote_spec (show 0<(1/2:Rat) by decide +kernel) (Rat.add_nonneg R0 (by decide : (0:Rat)≤1))
  have q := quote_spec (Rat.mul_pos μ0 target0) J0
  obtain ⟨h,small,smaller⟩ := narrow2 p.1 q.1
  obtain ⟨t0,tτ,tq⟩ := narrow2 τ0 h
  have factor0 : 0≤windowFactor α ρ μ := Rat.mul_nonneg (Rat.add_nonneg A0 (by decide)) M0
  refine ⟨t0,tτ,factor0,?_⟩
  intro δ d e f εb b d0 e0 b0
  let t := pathWindowMesh K α ρ μ target τ
  let row := rowError K α ρ δ e
  have db := Rat.mul_le_mul_of_nonneg_left d (by decide : (0:Rat)≤3)
  have eb := Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_left f U0) C0
  have rowB : row≤R*t := by
    change 3*δ+(bulkCatalogueBound K α ρ:Rat)*(((2*K+1:Nat):Rat)*e)≤R*t
    unfold R windowRowSlope
    rw [Rat.add_mul]
    exact rat_add_le db (by simpa only [Rat.mul_assoc] using eb)
  have budget : t*(R+1)≤1/2 := p.2.2 _ (Rat.le_trans tq small)
  have space : row+εb≤1/2 := by
    have x := rat_add_le rowB b
    grind only
  have raw1 : row≤1 := by grind only
  have absorb : row+r*εb+A*(row+εb)≤J*t := by
    have x := rat_add_le rowB (Rat.mul_le_mul_of_nonneg_left b r0)
    have y := Rat.mul_le_mul_of_nonneg_left (rat_add_le rowB b) A0
    change _≤(R+r+A*(R+1))*t
    have z := rat_add_le x y
    grind only
  have budget₂ : J*t≤μ*target := by
    rw [Rat.mul_comm]
    exact q.2.2 _ (Rat.le_trans tq smaller)
  have final : (μ*target)/μ=target := by
    rw [Rat.mul_comm,Rat.div_def,Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt μ0),Rat.mul_one]
  refine ⟨by change μ+row+εb≤1;grind only,?_,?_⟩
  · change (row+r*εb+A*(row+εb))/μ≤target
    rw [←final]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans absorb budget₂) M0
  · change (A+row)/μ≤(A+1)/μ
    exact Rat.mul_le_mul_of_nonneg_right (rat_add_le Rat.le_refl raw1) M0

end BHPT.AtomPrep.Parity
