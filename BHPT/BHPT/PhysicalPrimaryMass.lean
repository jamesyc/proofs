module
public import BHPT.PhysicalActiveMass

@[expose] public section
namespace BHPT.AtomPrep.Decomp.Stage
open SmallMenu FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion
open Scaffold Scaffold.Price
variable {v g w s b x r d c t q j m u reject : Nat} {τ α ρ F Δ C ζ ε δ e η : Rat}
local notation "V" => (v:Rat)
local notation "base" => pressureTick C α ρ F ε c
local notation "row" => (pressureTick C α ρ F ε c*rowSlope C)

def spineSlope (C ρ F Δ : Rat) := 6+288*C^4+24*C^3+48*C*C*linkSlope ρ F Δ+1

private theorem spine_reduce (v0 : 0<v) (C : Rat) (y : Nat) :
    spineUnit v C*(y:Rat) = 24*C^3*((y:Rat)/V) := by
  simp only [spineUnit,Rat.natCast_mul,Rat.natCast_ofNat]
  have n := Rat.ne_of_gt (Rat.natCast_pos.mpr v0)
  have nn := Rat.ne_of_gt (Rat.mul_pos (Rat.natCast_pos.mpr v0) (Rat.natCast_pos.mpr v0))
  rw [Rat.div_def,Rat.div_def]
  have z := Rat.inv_mul_cancel _ n
  have h := Rat.inv_mul_cancel _ nn
  grind only

theorem primary_spine_mass (v0 : 0<v) (c0 : 0≤C)
    (p : 0<ρ) (f0 : 0≤F) (depth : 0≤Δ)
    (ds : δ≤τ) (es : e≤τ) (zs : ζ≤τ)
    (quota : (q:Rat)/((2^t:Nat):Rat)≤τ)
    (guard : (j:Rat)/V≤τ) (blocked : (m:Rat)/V≤τ) (wide : ((x*m:Nat):Rat)/V≤τ) :
    predecessorToll v x m C δ e (linkBill v q j m Δ F ζ (1/((2^t:Nat):Rat)) ρ δ e) τ
      ≤ τ*spineSlope C ρ F Δ := by
  have u := link_bound p f0 depth ds es zs quota guard blocked
  have ex := Rat.mul_le_mul_of_nonneg_left es
    (Rat.mul_nonneg (by decide : (0:Rat)≤288) (Rat.pow_nonneg (n:=4) c0))
  have w := Rat.mul_le_mul_of_nonneg_left wide
    (Rat.mul_nonneg (by decide : (0:Rat)≤24) (Rat.pow_nonneg (n:=3) c0))
  have l := Rat.mul_le_mul_of_nonneg_left u (Rat.mul_nonneg c0 c0)
  unfold predecessorToll spineToll spineSlope
  rw [spine_reduce v0]
  grind only

theorem primary_hub_mass (f0 : 0≤F) (depth : 0≤Δ)
    (ds : δ≤τ) (es : e≤τ) (zs : ζ≤τ) (count : 1/(s:Rat)≤τ) :
    V*(2*(V/(s:Rat)))+hubBudget v ζ F Δ δ e
      ≤ V^2*(τ*(2+7+3+48*Δ+48*F)) := by
  have h := Rat.mul_le_mul_of_nonneg_right zs f0
  have u := Rat.mul_le_mul_of_nonneg_left es depth
  have w : 2*(1/(s:Rat))+(7*ζ+3*δ+48*Δ*e+48*ζ*F) ≤ τ*(2+7+3+48*Δ+48*F) := by grind only
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left w (Rat.pow_nonneg Rat.natCast_nonneg))
  unfold hubBudget
  simp only [Rat.div_def]
  grind only

theorem primary_paint_mass (c0 : 0≤C)
    (ds : δ≤τ) (es : e≤τ) (mask : (x:Rat)≤τ*V) :
    primaryPaintFee v x C δ e ≤ V^2*(τ*(3+2*C^2+C)) := by
  have u := Rat.mul_le_mul_of_nonneg_left es (Rat.pow_nonneg (n:=2) c0)
  have b : 3*δ+2*C^2*e≤τ*(3+2*C^2) := by grind only
  have h := Rat.mul_le_mul_of_nonneg_left mask (Rat.mul_nonneg c0 (Rat.natCast_nonneg (a:=v)))
  unfold primaryPaintFee
  exact Rat.le_trans (rat_add_le (Rat.mul_le_mul_of_nonneg_left b
    (Rat.pow_nonneg Rat.natCast_nonneg)) h) (by grind only)

theorem primary_source_mass (w0 : 0<w) (f0 : 0≤F)
    (few : g≤2*v) (host : 1/(w:Rat)≤τ) (rare : (b:Rat)≤τ*V) :
    sourceDebt v g w b F≤V^2*(τ*(4+2+F)) := by
  have h := Rat.natCast_le_natCast.mpr few
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at h
  have x := Rat.mul_le_mul_of_nonneg_right h
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) (Rat.natCast_nonneg (a:=v)))
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr w0))))
  have y := Rat.mul_le_mul_of_nonneg_left host (Rat.pow_nonneg (n:=2) (Rat.natCast_nonneg (a:=v)))
  have z := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right rare (Rat.natCast_nonneg (a:=v)))
    (Rat.add_nonneg (by decide : (0:Rat)≤2) f0)
  unfold sourceDebt
  simp only [Rat.div_def] at y ⊢
  grind only

def sourceSlope (C ρ F Δ : Rat) :=
   (4+2+F) + (3+2*C^2+C) + (2+7+3+48*Δ+48*F) + spineSlope C ρ F Δ + (20*C^4+2)

/- Uniform primary charge on the *original* unweighted degree,
including the signed new-anchor lower exposure. -/
set_option maxHeartbeats 900000 in
theorem primary_total_mass {fresh prior : Rat}
    (v0 : 0<v) (w0 : 0<w) (c0 : 0≤C) (f0 : 0≤F) (depth : 0≤Δ)
    (ds : δ≤τ) (es : e≤τ) (zs : ζ≤τ) (count : 1/(s:Rat)≤τ)
    (mask : (x:Rat)≤τ*V) (few : g≤2*v) (host : 1/(w:Rat)≤τ) (rare : (b:Rat)≤τ*V)
    (direct : prior≤τ*spineSlope C ρ F Δ)
    (active : fresh≤V^2*(ε/2+τ*(20*C^4+2))) :
    sourceFee v g w b x F C δ e (V*(2*(V/(s:Rat)))+hubBudget v ζ F Δ δ e)
      prior fresh ≤ V*(ε/2+τ*sourceSlope C ρ F Δ) := by
  have a := primary_source_mass w0 f0 few host rare
  have p := primary_paint_mass c0 ds es mask
  have h := primary_hub_mass (v:=v) f0 depth ds es zs count
  have u := Rat.mul_le_mul_of_nonneg_left direct (Rat.pow_nonneg (n:=2) (Rat.natCast_nonneg (a:=v)))
  unfold sourceFee sourceSlope
  have pos := Rat.natCast_pos.mpr v0
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  exact Rat.le_trans (rat_add_le (rat_add_le (rat_add_le (rat_add_le a p) h) u) active)
    (by grind only)

end BHPT.AtomPrep.Decomp.Stage
