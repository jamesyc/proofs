module
public import BHPT.PhysicalPrimaryMass

@[expose] public section
namespace BHPT.AtomPrep.Decomp.Stage
open SmallMenu FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion
open TerminalMoments PinMerge.BulkBoard
variable {v g w a D old load gain cap : Nat} {C : SColorScale}
  {τ α ρ ε δ e η fee pinFee p : Rat}
local notation "V" => (v:Rat)
local notation "joint" => C.jointFloor
local notation "stock" => C.stock

theorem degree_mass (v0 : 0<v) (few : g≤2*v) (a0 : 0≤α) (fp : 0<ρ)
    (e0 : 0<ε) (used : (cap:Rat)≤τ*V*V) :
    measuredDegreeCost g v cap α ρ ε/V ≤ V*(ε/10+τ*(2*ρ⁻¹*ρ⁻¹*α)) := by
  have right := Rat.le_of_lt (Rat.natCast_pos.mpr v0)
  have r0 := Rat.le_of_lt (Rat.inv_pos.mpr fp)
  have h := Rat.natCast_le_natCast.mpr few
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at h
  have u := Rat.mul_le_mul_of_nonneg_right h
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt e0)
      (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<20)))) right)
  have z := Rat.mul_le_mul_of_nonneg_left used (Rat.mul_nonneg r0 (Rat.mul_nonneg r0 a0))
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr v0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))]
  unfold measuredDegreeCost
  simp only [Rat.natCast_mul,Rat.natCast_ofNat,Rat.div_def] at u ⊢
  grind only

def residualSlope (a α ρ p : Rat) :=
  3 + (3*a⁻¹+2*a⁻¹+6*a⁻¹+p+1+(3+6*α/ρ)+2*ρ⁻¹*ρ⁻¹*α+1) + 4

private theorem spoke_masses {z : Rat} (v0 : 0<v) (sp : 0<z)
    (ow : (old:Rat)≤τ*V) (sw : (load:Rat)≤τ*V) (host : 1/(w:Rat)≤τ)
    (gu : ((a*D:Nat):Rat)≤τ*V) (ag : 1/(gain:Rat)≤τ) :
    ((old+load+load:Nat):Rat)*z⁻¹+(2*z⁻¹/(w:Rat))*V≤V*τ*(3*z⁻¹+2*z⁻¹) ∧
    (6/z)*((a*D:Nat):Rat)≤V*τ*(6*z⁻¹) ∧ V/(gain:Rat)≤V*τ := by
  have right := Rat.le_of_lt (Rat.natCast_pos.mpr v0)
  have s0 := Rat.le_of_lt (Rat.inv_pos.mpr sp)
  have base := Rat.mul_le_mul_of_nonneg_right (rat_add_le (rat_add_le ow sw) sw) s0
  have l := Rat.mul_le_mul_of_nonneg_left host (Rat.mul_nonneg right s0)
  have k := Rat.mul_le_mul_of_nonneg_right gu s0
  have j := Rat.mul_le_mul_of_nonneg_left ag right
  simp only [Rat.div_def,Rat.natCast_add] at l j ⊢
  grind only

/-- Residual degree invoice. The only pre-bank errors are a fixed
multiple of ε plus one diagonal. The coefficient of the later
tolerance does not see K, the tape length, or host order. -/
theorem residual_mass (v0 : 0<v) (few : g≤2*v) (a0 : 0≤α)
    (ds : δ≤τ) (es : e≤τ) (eta : η≤τ) (pin : pinFee≤τ)
    (ow : (old:Rat)≤τ*V) (sw : (load:Rat)≤τ*V) (host : 1/(w:Rat)≤τ)
    (gu : ((a*D:Nat):Rat)≤τ*V) (ag : 1/(gain:Rat)≤τ)
    (used : (cap:Rat)≤τ*V*V) (sum : fee≤V*(C.ε/2+τ*p)) :
    residualFee g v w a D old load cap gain α δ e η fee pinFee C
      ≤ V*((3/5+2*stock⁻¹)*C.ε+τ*residualSlope stock α joint p)+1 := by
  have right := Rat.le_of_lt (Rat.natCast_pos.mpr v0)
  have de := degree_mass v0 few a0 C.joint_floor.1 C.ε0 used
  have sp : 0<stock := by have e0 := C.ε0; have h := C.term0; have h1 := C.leaf_le;grind only
  obtain ⟨s1,s2,s3⟩ := spoke_masses v0 sp ow sw host gu ag
  have d := Rat.mul_le_mul_of_nonneg_right ds right
  have e₁ := Rat.mul_le_mul_of_nonneg_right es right
  have e₂ := Rat.mul_le_mul_of_nonneg_left e₁
    (Rat.mul_nonneg a0 (Rat.le_of_lt (Rat.inv_pos.mpr C.joint_floor.1)))
  have u := Rat.mul_le_mul_of_nonneg_right eta right
  have q := Rat.mul_le_mul_of_nonneg_right pin right
  unfold residualFee matchedFee TerminalDegreeProbe.fee residualSlope
  simp only [Rat.div_def] at de s1 s2 s3 sum ⊢
  grind only

theorem residual_mono {A z q : Rat} (ap : 0<A) (az : A≤z) (pq : p≤q) :
    (3/5+2*z⁻¹)≤(3/5+2*A⁻¹) ∧
    residualSlope z α ρ p≤residualSlope A α ρ q := by
  have zp : 0<z := by grind only
  have r := Rat.mul_le_mul_of_nonneg_right az (Rat.mul_nonneg
    (Rat.le_of_lt (Rat.inv_pos.mpr ap)) (Rat.le_of_lt (Rat.inv_pos.mpr zp)))
  have u := Rat.mul_inv_cancel A (Rat.ne_of_gt ap)
  have w := Rat.mul_inv_cancel z (Rat.ne_of_gt zp)
  rw [←Rat.mul_assoc,u,Rat.one_mul,Rat.mul_comm (A⁻¹),←Rat.mul_assoc,w,Rat.one_mul] at r
  unfold residualSlope
  grind only

theorem source_mono {x y F chart : Rat} (p : 0<ρ) (c0 : 0≤chart) (xy : x≤y) :
    sourceSlope chart ρ F x≤sourceSlope chart ρ F y := by
  have d := Rat.mul_le_mul_of_nonneg_left xy
    (Rat.mul_nonneg (Rat.mul_nonneg c0 c0) (Rat.le_of_lt (Rat.inv_pos.mpr p)))
  unfold sourceSlope spineSlope Scaffold.Price.linkSlope
  grind only

end BHPT.AtomPrep.Decomp.Stage
