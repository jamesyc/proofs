module
public import BHPT.PhysicalNativeCapacity

@[expose] public section

/-! Separate fixed structural accuracy from the later K-dependent
sampling accuracy. All quantities are the literal charges of the
actual slot and physical ledgers. -/
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion

variable {v d j m ℓ K A J w : Nat} {C α ρ δ e μ ε ζ z b err : Rat}

/-- Coefficients of the scalar bank receipt before choosing the atom size. -/
def quoteFactor (C α : Rat) : Rat :=
  let x := α^3*C
  (3*x+3)+8*C^5*x+2*(C*x)+2*(2*C^4*x)

theorem quote_expansion :
    let x := α^3*C
    BulkBoard.quoteCost v C α δ e d j m ℓ (2*C^4/(v:Rat)) =
      δ*(3*x+3)+e*(8*C^5*x) +
      ((((j+2*m:Nat):Rat)/(v:Rat))*(C*x)+(((j+3*m:Nat):Rat)/(v:Rat))*(C*x))+
      (((d:Rat)/(v:Rat))*(2*C^4*x)+(((3*ℓ:Nat):Rat)/(v:Rat))*(2*C^4*x)) := by
  intro x
  unfold BulkBoard.quoteCost frame BulkSnapshot.bill fullError unitError registerError
  simp only [x,Rat.div_def]
  grind only

theorem quote_factor_nonneg (c0 : 0≤C) (a0 : 0≤α) :
    0≤quoteFactor C α := by
  let x := α^3*C
  have x0 : 0≤x := Rat.mul_nonneg (Rat.pow_nonneg a0) c0
  have H : 0≤3*x := Rat.mul_nonneg (by decide) x0
  have F : 0≤C^5*x := Rat.mul_nonneg (Rat.pow_nonneg c0) x0
  have R : 0≤C*x := Rat.mul_nonneg c0 x0
  have D : 0≤C^4*x := Rat.mul_nonneg (Rat.pow_nonneg c0) x0
  change 0≤(3*x+3)+8*C^5*x+2*(C*x)+2*(2*C^4*x)
  grind only

variable {τ : Rat}

theorem quote_budget (v0 : 0<v) (c0 : 0≤C) (a0 : 0≤α)
    (δs : δ≤τ) (es : e≤τ)
    (stat : ((j+3*m:Nat):Rat)/(v:Rat)≤τ)
    (rail : (d:Rat)/(v:Rat)≤τ)
    (ban : ((3*ℓ:Nat):Rat)/(v:Rat)≤τ) :
    BulkBoard.quoteCost v C α δ e d j m ℓ (2*C^4/(v:Rat)) ≤ τ*quoteFactor C α := by
  let x := α^3*C
  have x0 : 0≤x := Rat.mul_nonneg (Rat.pow_nonneg a0) c0
  have H : 0≤3*x+3 := Rat.add_nonneg (Rat.mul_nonneg (by decide) x0) (by decide)
  have F : 0≤8*C^5*x := Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.pow_nonneg c0)) x0
  have R : 0≤C*x := Rat.mul_nonneg c0 x0
  have D : 0≤2*C^4*x := Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.pow_nonneg c0)) x0
  have vi := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  have pre := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
    (show j+2*m≤j+3*m by omega)) vi
  have stat' : ((j+2*m:Nat):Rat)/(v:Rat)≤τ := Rat.le_trans pre stat
  rw [quote_expansion]
  have s := rat_add_le (rat_add_le
    (rat_add_le (Rat.mul_le_mul_of_nonneg_right δs H) (Rat.mul_le_mul_of_nonneg_right es F))
    (rat_add_le (Rat.mul_le_mul_of_nonneg_right stat' R) (Rat.mul_le_mul_of_nonneg_right stat R)))
    (rat_add_le (Rat.mul_le_mul_of_nonneg_right rail D) (Rat.mul_le_mul_of_nonneg_right ban D))
  apply Rat.le_trans s
  change _≤τ*((3*x+3)+8*C^5*x+2*(C*x)+2*(2*C^4*x))
  grind only

/-- Bank accuracy fixed before w, l and K. Here ζ is the edge
pressure margin (C.ε in the colour scheme), not pin inflation. -/
def bankTick (C α ρ ζ : Rat) (A : Nat) :=
  slotBankCap (BulkBoard.edgePrecision ζ α ρ A) ρ / (8+6*quoteFactor C α)

/-- Sampling accuracy chosen after K. -/
def drawTick (C α ρ μ ζ : Rat) (A K : Nat) :=
  min (bankTick C α ρ ζ A)
    (slotTolerance K α ρ μ (BulkBoard.edgePrecision ζ α ρ A/2))

theorem bank_tick_pos (c0 : 0≤C) (a1 : 1≤α) (ρ0 : 0<ρ) (ζ0 : 0<ζ) (A : Nat) :
    0<bankTick C α ρ ζ A := by
  have q := doubleFactor_pos a1 ρ0
  have n := Rat.natCast_nonneg (a:=A)
  have P : 0<BulkBoard.edgePrecision ζ α ρ A :=
    Rat.mul_pos ζ0 (Rat.inv_pos.mpr (by grind only))
  have F := quote_factor_nonneg c0 (Rat.le_trans (by decide) a1)
  have d : 0<8+6*quoteFactor C α := by grind only
  exact Rat.mul_pos (Rat.mul_pos (Rat.mul_pos P ρ0) (Rat.inv_pos.mpr (by decide)))
    (Rat.inv_pos.mpr d)

theorem draw_tick_spec (c0 : 0≤C) (a1 : 1≤α) (ρ0 : 0<ρ) (m0 : 0<μ) (ζ0 : 0<ζ) (A K : Nat) :
    0<drawTick C α ρ μ ζ A K ∧ drawTick C α ρ μ ζ A K≤bankTick C α ρ ζ A ∧
    drawTick C α ρ μ ζ A K≤slotTolerance K α ρ μ (BulkBoard.edgePrecision ζ α ρ A/2) := by
  have q := doubleFactor_pos a1 ρ0
  have n := Rat.natCast_nonneg (a:=A)
  have P : 0<BulkBoard.edgePrecision ζ α ρ A :=
    Rat.mul_pos ζ0 (Rat.inv_pos.mpr (by grind only))
  have T := slotTolerance_pos K (Rat.le_trans (by decide) a1) ρ0 m0
    (show 0<BulkBoard.edgePrecision ζ α ρ A/2 from Rat.mul_pos P (Rat.inv_pos.mpr (by decide)))
  have B := bank_tick_pos c0 a1 ρ0 ζ0 A
  rw [drawTick,Rat.min_def]
  split <;> grind only

variable {r D b₀ : Nat}
local notation "cap" => bankTick C α ρ ζ A
local notation "fine" => drawTick C α ρ μ ζ A K
local notation "shadow" => ((D+1)^r+(b₀+2*(D+1)^r))

/-- The sole large geometric width is the rail; the other two
widths come from the skeleton degree and exclusion catalogue.
Neither their threshold nor the limit on the signed bank debit
depends on K. -/
theorem precision_of_ticks (v0 : 0<v) (c0 : 0≤C) (a1 : 1≤α)
    (ρ0 : 0<ρ) (m0 : 0<μ) (ζ0 : 0<ζ)
    (δ0 : 0≤δ) (e0 : 0≤e) (z0 : 0≤z) (b0 : 0≤b) (err0 : 0≤err)
    (w0 : slotStructuralTariff α ρ μ (BulkBoard.edgePrecision ζ α ρ A/2)≤w)
    (δs : δ≤fine) (es : e≤fine) (εs : ε≤fine)
    (zs : z≤cap) (bs : b≤cap) (errs : err≤cap)
    (stat : ((j+3*m:Nat):Rat)/(v:Rat)≤cap)
    (rail : (d:Rat)/(v:Rat)≤cap)
    (ban : ((3*shadow:Nat):Rat)/(v:Rat)≤cap)
    (link : linkFactor α ρ μ*(J:Rat)≤ζ/8*(v:Rat)) :
    BulkBoard.EdgePrecision w v K A J α ρ μ ζ δ e ε
      (signedToll v d j m D b₀ r C α δ e (2*C^4/(v:Rat)) z b err) := by
  have a0 := Rat.le_trans (by decide : (0:Rat)≤1) a1
  have p0 : 0≤2*C^4/(v:Rat) := Rat.mul_nonneg
    (Rat.mul_nonneg (by decide) (Rat.pow_nonneg c0)) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
  have q0 := BulkBoard.quote_nonneg (d:=d) (j:=j) (m:=m) (l:=shadow) v0 c0 a0 δ0 e0 p0
  have E := draw_tick_spec c0 a1 ρ0 m0 ζ0 A K
  have U := quote_budget v0 c0 a0 (Rat.le_trans δs E.2.1) (Rat.le_trans es E.2.1) stat rail ban
  have F := quote_factor_nonneg c0 a0
  have dpos : 0<8+6*quoteFactor C α := by grind only
  have total : cap*(8+6*quoteFactor C α)=slotBankCap (BulkBoard.edgePrecision ζ α ρ A) ρ :=
    Rat.div_mul_cancel (Rat.ne_of_gt dpos)
  refine ⟨ζ0,?_,w0,Rat.le_trans δs E.2.2,Rat.le_trans es E.2.2,Rat.le_trans εs E.2.2,?_,link⟩
  · unfold signedToll
    exact Rat.add_nonneg (Rat.add_nonneg Rat.le_refl
      (Rat.add_nonneg z0 (Rat.mul_nonneg (by decide) b0)))
      (Rat.add_nonneg err0 (Rat.mul_nonneg (by decide) q0))
  unfold signedToll
  grind only

end BHPT.AtomPrep.Decomp.Stage
