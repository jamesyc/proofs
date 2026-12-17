module
public import BHPT.AtomDecompAFnumber

@[expose] public section

/-! A single report-independent tolerance dominates every local
receipt. This applies equally to an exact profile, d = 0, and to a
profile that differs from the paid row at exceptional hosts. -/
namespace BHPT.AtomPrep.PinMerge.BulkSelection
open Coins Nibble Binary PinColor
variable {v g c : Nat} {H : List (HubPlacement v g)} {P : BulkPaint v g c}
    {A : BulkHubOffer P H} (M : BulkSelection A)

def limit (Y G W : Nat) (α ρ F e δ d : Rat) :=
  PinToll.total v P.rounds Y G W α ρ F (P.bank.scale*A.upper) M.ζ e δ d

theorem within_limit {Y G W : Nat} {α F e δ d C : Rat}
    (h : {h // h∈H}) (L : BulkLink P) (low : v≤Y*h.val.pins)
    (old : (guardTargets H M.old M.sk M.Z M.radius h.val).length≤G)
    (banned : L.ban.length≤W)
    (z0 : 0≤M.ζ) (f0 : 0≤F) (e0 : 0≤e) (d0 : 0≤d)
    (c0 : 0≤C) (charge : C≤α^3) :
    M.loss h F δ e L C+d*C ≤ M.limit Y G W α L.floor F e δ d := by
  have f := Rat.le_of_lt (Rat.inv_pos.mpr L.floor0)
  have t := Rat.mul_le_mul_of_nonneg_right charge f
  have c := Rat.mul_nonneg c0 f
  have vp := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr A.order))
  have b := Rat.mul_nonneg P.bank.scale_nonneg A.upper0
  apply PinToll.add _ (Rat.mul_le_mul_of_nonneg_left charge d0)
  apply PinToll.add
  · apply PinToll.add
    · apply PinToll.add
      · apply PinToll.add
        · exact PinToll.add Rat.le_refl (Rat.mul_le_mul_of_nonneg_right
            (Rat.mul_le_mul_of_nonneg_right
              (Rat.mul_le_mul_of_nonneg_right t (show (0:Rat)≤2 by decide)) b) e0)
        · exact PinToll.rounding (A.active h.val h.property) low c t
      exact Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right t f0) z0
    exact PinToll.product (Rat.natCast_le_natCast.mpr old)
      (Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right t vp) f0)
      (Rat.mul_nonneg (Rat.mul_nonneg c vp) f0) Rat.natCast_nonneg
  exact PinToll.product (Rat.natCast_le_natCast.mpr banned)
    (Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left charge vp) f0)
    (Rat.mul_nonneg (Rat.mul_nonneg vp c0) f0) Rat.natCast_nonneg

end BHPT.AtomPrep.PinMerge.BulkSelection
