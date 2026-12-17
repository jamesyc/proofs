module
public import BHPT.AtomDecompAFpass
public import BHPT.AtomRosterJointBook

@[expose] public section

/-! A single deterministic price for the laws repaired on exceptional
partner labels. In particular the price is independent of the sampled
pin and of the crop. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary PinColor
variable {v A : Nat} {M d : Rat}

theorem ProfileNear.flip {w f : Fin v→Rat} (b : ProfileNear w f d) :
    ProfileNear f w d := by
  have t (u : Fin v) : (f u-w u).abs=(w u-f u).abs := by
    rw [show f u-w u=-(w u-f u) by grind,Rat.abs_neg]
  simpa only [ProfileNear,t] using b

namespace PinFill

def base (v A : Nat) (M : Rat) : Rat := (A:Rat)*(1+M)/(v:Rat)

def cost (v A : Nat) (M : Rat) : Rat :=
  let e := base v A M
  2*(e+2*e*M)+(v:Rat)⁻¹*((A:Rat)*(3*M))

theorem base0 (v0 : 0<v) (m0 : 0≤M) : 0≤base v A M :=
  Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (by grind))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))

theorem cost0 (v0 : 0<v) (m0 : 0≤M) : 0≤cost v A M := by
  have b := base0 (A:=A) v0 m0
  exact Rat.add_nonneg (Rat.mul_nonneg (by decide)
      (Rat.add_nonneg b (Rat.mul_nonneg (Rat.mul_nonneg (by decide) b) m0)))
    (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
      (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (by decide) m0)))

theorem base_le {good : Fin v→Bool} (v0 : 0<v) (m0 : 0≤M)
    (cap : anchorReject good≤A) :
    SignedJointLaw.fillError good M≤base v A M :=
  Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr cap)
      (show (0:Rat)≤1+M by grind))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))

theorem compare {j : Nat} (v0 : 0<v) (m0 : 0≤M) (b : d≤base v A M) (a : j≤A) :
    (v:Rat)*(2*(d+2*d*M))+(j:Rat)*(3*M) ≤ (v:Rat)*cost v A M := by
  simp only [cost]
  rw [Rat.mul_add (v:Rat),←Rat.mul_assoc (v:Rat) (v:Rat)⁻¹,Rat.mul_inv_cancel _
    (Rat.ne_of_gt (Rat.natCast_pos.mpr v0)),Rat.one_mul]
  refine PinToll.add (Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_left (PinToll.add b ?_) (by decide)) Rat.natCast_nonneg)
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr a)
        (Rat.mul_nonneg (by decide) m0))
  exact Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left b (by decide)) m0

end PinFill
end BHPT.AtomPrep.PinMerge
