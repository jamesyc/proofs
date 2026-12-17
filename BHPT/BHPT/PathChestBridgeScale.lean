module
public import BHPT.PathChestCrossDensity

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Linear
variable {b k n u a : Nat} {p w r : Rat} {L K : List (Fin b)} {M : Fin b → Fin b → Bool}
  

/-! The same integer cut certificate as for the guest assignment
also serves for the small pair of wings. Keep the rounding errors
on one side of each inequality throughout. -/

def whole (x : Rat) := x.ceil.toNat

theorem ceil_above (x : Rat) : x ≤ (whole x : Rat) := by
  have h : x.ceil ≤ ((whole x : Nat) : Int) := by unfold whole;omega
  exact Rat.le_trans Rat.le_ceil (by rw [← Rat.intCast_natCast,Rat.intCast_le_intCast];exact h)

theorem ceil_below {x : Rat} (h : 0 ≤ x) : (whole x : Rat) ≤ x+1 := by
  have pos : (0:Int) ≤ x.ceil := by
    apply Rat.intCast_le_intCast.mp
    simpa using Rat.le_trans h Rat.le_ceil
  have eq : ((whole x : Nat) : Int) = x.ceil := by unfold whole;omega
  rw [←Rat.intCast_natCast,eq]
  exact Rat.le_of_lt Rat.ceil_lt

theorem ceil_max {x : Rat} (h : x ≤ (a:Rat)) : whole x ≤ a := by
  rw [←Rat.intCast_natCast,←Rat.ceil_le_iff] at h
  unfold whole
  omega

def low (p w r : Rat) := whole (p*w-r)
def joint (p w r : Rat) := whole (p*p*w+r)

/-- The parameter u is common to *all* outer vertices in one
level. Later we choose it once, without seeing any of the links. -/
structure Tally (p w r : Rat) (k u n : Nat) : Prop where
  density : 0 ≤ p ∧ p ≤ 1
  reciprocal : 1 ≤ (k:Rat)*p
  kpos : 0 < k
  error : 0 ≤ r
  order : 0 ≤ w
  near : Near (n:Rat) w r
  floor : 8000*(k:Rat)*(u:Rat) ≤ (n:Rat)
  upper : (n:Rat) ≤ 16000*(k:Rat)*(u:Rat)
  tolerance : 1000*(k:Rat)*k*(r+1) ≤ (u:Rat)
  coarse : 200*(k:Rat)*k*k ≤ (u:Rat)

set_option maxHeartbeats 500000 in
theorem density_rounding {x z : Rat} (width : 0 ≤ w) (err : 0 ≤ r)
    (legal : 0 ≤ p ∧ p ≤ 1) (nonneg : 0 ≤ x) (close : Near x w r)
    (hz : 0 ≤ z) (base : p*w-r ≤ z) :
    p*x ≤ z + 2*r ∧ x*(joint p w r:Rat) ≤ z*z + 8*x*(r+1) := by
  have a := Rat.mul_le_mul_of_nonneg_left close.up legal.1
  have b := Rat.mul_le_mul_of_nonneg_left close.down legal.1
  have f := Rat.mul_le_mul_of_nonneg_right legal.2 err
  have c := Rat.mul_le_mul_of_nonneg_right legal.2 nonneg
  have d := Rat.mul_le_mul_of_nonneg_left
    (show p*w ≤ p*x+r by grind) legal.1
  have j := ceil_below (x:=p*p*w+r) (Rat.add_nonneg
    (Rat.mul_nonneg (Rat.mul_nonneg legal.1 legal.1) width) err)
  have j' : (joint p w r:Rat) ≤ p*p*x + 2*r+1 := by unfold joint;grind
  have h : p*x ≤ z + 2*r := by grind
  have q : p*x*(p*x) ≤ z*z + 4*x*r := by
    have h1 := Rat.mul_le_mul_of_nonneg_left h (Rat.mul_nonneg legal.1 nonneg)
    have h2 := Rat.mul_le_mul_of_nonneg_right c err
    by_cases below : z ≤ p*x
    · have h3 := Rat.mul_le_mul_of_nonneg_left h hz
      have h4 := Rat.mul_le_mul_of_nonneg_right below err
      grind
    · have l := Rat.mul_le_mul_of_nonneg_left (show p*x ≤ z by grind)
        (Rat.mul_nonneg legal.1 nonneg)
      have l' := Rat.mul_le_mul_of_nonneg_right (show p*x ≤ z by grind)
        hz
      have m := Rat.mul_nonneg nonneg err
      grind
  have t := Rat.mul_le_mul_of_nonneg_left j' nonneg
  have m := Rat.mul_nonneg nonneg err
  constructor <;> grind

end BHPT.PathCase.Engine.Clear
