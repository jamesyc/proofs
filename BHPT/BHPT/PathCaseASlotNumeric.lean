module
public import BHPT.PathCaseADegreeBankCost

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble PinColor AtomDecomposition
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {L : Fin g→Nat} (B : BulkBoard R v c)

/-- The canonical normal-slot allowance pays one census debit and
both signed role deviations. It requires no new paint event. -/
theorem path_slot_cushion (cost : D.Costed w v L) (i : Fin g) (y : Fin v)
    (q : B.Field Rat) (ok : B.coefficients q) {κ e : Rat}
    (κ0 : 0<κ) (role0 : 0≤B.pathRoleError)
    (role : B.pathRoleError≤κ/240)
    (tariff : slotStructuralTariff B.amp B.floor B.μ ((κ/2)/2)≤w)
    (δsmall : B.δ≤slotTolerance K B.amp B.floor B.μ ((κ/2)/2))
    (esmall : B.error≤slotTolerance K B.amp B.floor B.μ ((κ/2)/2))
    (fenceSmall : B.ε≤slotTolerance K B.amp B.floor B.μ ((κ/2)/2))
    (bankSmall : e≤slotBankCap (κ/2) B.floor)
    (width : Nat) (within : width≤3*v) :
    B.debit (B.census i y q ok) e + 2*B.pathRoleError*(width:Rat)≤(v:Rat)*(κ/20) := by
  have pos := Rat.mul_pos κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<2))
  have b := B.census_debit_independent_bank cost pos tariff δsmall esmall fenceSmall bankSmall i y
  have eq : B.debit (B.census i y q ok) e=B.debit (B.census i y _ B.plain_coeffs) e := rfl
  rw [eq]
  have two := Rat.mul_nonneg (by decide : (0:Rat)≤2) role0
  have u := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr within) two
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at u
  have er := Rat.mul_le_mul_of_nonneg_right role (Rat.natCast_nonneg (a:=v))
  simp only [Rat.div_def] at b er ⊢
  grind only

end BHPT.AtomPrep.PinMerge.BulkBoard
