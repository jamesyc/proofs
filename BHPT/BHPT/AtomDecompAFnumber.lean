module
public import BHPT.AtomDecompAEattach

@[expose] public section

/-! Explicit pin prices. Y bounds the ratio v/pins, while G and
W count original guarded positions and role exclusions respectively.
The dyadic rounding terms keep the actual number of layers. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary PinColor
variable {v g c : Nat}

namespace PinToll

theorem add {a b c d : Rat} (h : a≤b) (k : c≤d) : a+c≤b+d := by grind

theorem product {a b c d : Rat} (h : a≤b) (k : c≤d) (l : 0≤c) (m : 0≤b) :
    a*c≤b*d := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h l)
      (Rat.mul_le_mul_of_nonneg_left k m)

theorem reciprocal {t Y : Nat} (pos : 0<t) (h : v≤Y*t) :
    (v:Rat)*(t:Rat)⁻¹≤(Y:Rat) := by
  have p := Rat.natCast_pos.mpr pos
  have a := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_mul] at a
  have b := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt (Rat.inv_pos.mpr p))
  rwa [Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt p),Rat.mul_one] at b

theorem rounding {t Y n : Nat} {cap rate : Rat} (pos : 0<t) (low : v≤Y*t)
    (small : 0≤cap) (up : cap≤rate) :
    (v:Rat)*(((t:Rat)⁻¹*cap)*(1/((2^n:Nat):Rat))) ≤
      ((Y:Rat)*rate)*(1/((2^n:Nat):Rat)) := by
  rw [←Rat.mul_assoc,←Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_right (product (reciprocal pos low) up small Rat.natCast_nonneg)
    (Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr
      (Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0<2))))))

def total (v n Y G W : Nat) (α ρ F β ζ e δ d : Rat) : Rat :=
  let base := α^3
  let cap := base*ρ⁻¹
  ((((3*δ+cap*2*β*e)+((Y:Rat)*cap)*(1/((2^n:Nat):Rat))+ζ*(cap*F))+
    (G:Rat)*(cap*(v:Rat)⁻¹*F))+(W:Rat)*((v:Rat)⁻¹*base*F)) + d*base

end PinToll
end BHPT.AtomPrep.PinMerge
