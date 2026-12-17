module
public import BHPT.AtomJointHubAndTags

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {l r : Nat}

theorem normalized_hub_protected_surplus (X : HubOffer l r) (ζ μ E : Rat)
    (error : Box (μ-(1+ζ)*(X.demand:Rat)) E) (margin : X.unit*E≤ζ/2) :
    1+ζ/2≤X.unit*μ := by
  have p := Rat.mul_le_mul_of_nonneg_left error.1 X.unit_nonneg
  let w := (X.demand:Rat)
  let u := w⁻¹
  have ci : u*w=1 := Rat.inv_mul_cancel w (Rat.ne_of_gt (Rat.natCast_pos.mpr X.positive))
  change u*(-E)≤u*(μ-(1+ζ)*w) at p
  change u*E≤ζ/2 at margin
  change 1+ζ/2≤u*μ
  have s : u*(μ-(1+ζ)*w)=u*μ-(1+ζ) := by
    calc
      _ = u*μ-(1+ζ)*(u*w) := by grind
      _ = _ := by rw [ci,Rat.mul_one]
  rw [Rat.mul_neg,s] at p
  grind

/-- The common pin/tag outcome pays the exact hub quota whenever its
explicit outer error and merge loss fit the reserved surplus.
Unspent tips may then be removed or uniformly injected by the
existing exact hub allocation. -/
theorem shared_hub_surplus_pays (X : HubOffer l r) (ζ δ μ F gain : Rat) (W : Nat)
    (ζ0 : 0<ζ) (ζ1 : ζ≤1) (δsmall : δ≤ζ/8)
    (forecast : 1+ζ/2≤X.unit*μ) (outer : Box (X.unit*F-X.unit*μ) δ)
    (survival : 1-ζ/8≤gain)
    (selected : X.unit*(gain*F)-δ≤X.unit*(W:Rat)) :
    X.demand≤W := by
  have f : 1+3*ζ/8≤X.unit*F := by have z := outer.1; grind
  have a : 0≤X.unit*F := by grind
  have b : 0≤1-ζ/8 := by grind
  have p := Rat.mul_le_mul_of_nonneg_right survival a
  have q := Rat.mul_le_mul_of_nonneg_left f b
  have t := Rat.mul_nonneg (Rat.le_of_lt ζ0) (show 0≤1-ζ by grind)
  apply enough_for_actual_injection X W (gain*F) δ _ selected
  grind

end BHPT.AtomPrep.PinMerge
