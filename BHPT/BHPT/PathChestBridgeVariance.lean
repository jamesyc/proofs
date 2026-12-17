module
public import BHPT.PathChestBridgeScale

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Linear
variable {b k n u a : Nat} {p w r : Rat} {L K : List (Fin b)} {M : Fin b → Fin b → Bool}
  

theorem norm_floor (k a m x u : Rat) (k0 : 1 ≤ k)
    (h : m ≤ k*a) (p : a ≤ x+2*r) (w : 8000*k*u ≤ m)
    (t : 1000*k*k*(r+1) ≤ u) (e : 0 ≤ r) :
    3900*u ≤ x := by
  have hk : 0 < k := by grind
  have f := Rat.mul_le_mul_of_nonneg_right k0 (Rat.le_of_lt hk)
  have g := Rat.mul_le_mul_of_nonneg_right (show 1 ≤ k*k by grind)
    (show 0 ≤ r+1 by grind)
  have l := Rat.mul_le_mul_of_nonneg_left p (Rat.le_of_lt hk)
  apply Rat.le_of_mul_le_mul_left _ hk
  have z := Rat.mul_le_mul_of_nonneg_left (show 3900*u ≤ 8000*u-2*r by grind)
    (Rat.le_of_lt hk)
  grind

theorem Tally.low_bound (h : Tally p w r k u n) :
    3900*u ≤ low p w r := by
  have j := density_rounding (x:=(n:Rat)) (z:=(low p w r:Rat)) h.order h.error h.density
    Rat.natCast_nonneg h.near Rat.natCast_nonneg (ceil_above _)
  have a := Rat.mul_le_mul_of_nonneg_right h.reciprocal (Rat.natCast_nonneg (a:=n))
  rw [Rat.one_mul,Rat.mul_assoc] at a
  have l : (1:Rat) ≤ k := by
    have q : ((1:Nat):Rat) ≤ k := Rat.natCast_le_natCast.mpr h.kpos
    exact q
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul,Rat.natCast_ofNat]
  exact norm_floor _ _ _ _ _ l a j.1 h.floor h.tolerance h.error

set_option maxHeartbeats 500000 in
theorem pay_variance (m z j k u r : Rat) (k0 : 0 ≤ k) (z0 : 0 ≤ z)
    (m0 : 0 ≤ m) (u0 : 0 ≤ u) (r0 : 0 ≤ r) (gap : 3900*u ≤ z)
    (upper : m ≤ 16000*k*u)
    (joint : m*j ≤ z*z + 8*m*(r+1))
    (tol : 1000*k*k*(r+1) ≤ u) (coarse : 200*k*k*k ≤ u) :
    100*(m*m)*(j*(1000*u)+3*m)+100*(z*z)*(1000*u)*m ≤
      200*z*m*(1000*u)*z + z*z*(1000*u)*(1000*u) := by
  have x := Rat.mul_le_mul_of_nonneg_left gap k0
  have z1 : m ≤ 5*k*z := by grind
  have a := Rat.mul_le_mul_of_nonneg_left z1 m0
  have b := Rat.mul_le_mul_of_nonneg_right z1 (show 0 ≤ 5*k*z from
    Rat.mul_nonneg (Rat.mul_nonneg (by decide) k0) z0)
  have sq : m*m ≤ 25*k*k*(z*z) := by grind
  have h : 100*25*k*k*(8*(r+1)*(1000*u) + 3*m) ≤ (1000*u)*(1000*u) := by
    have t := Rat.mul_le_mul_of_nonneg_right tol u0
    have c := Rat.mul_le_mul_of_nonneg_right coarse u0
    have d := Rat.mul_le_mul_of_nonneg_left upper (Rat.mul_nonneg k0 k0)
    have e := Rat.mul_nonneg u0 u0
    grind
  have first := Rat.mul_le_mul_of_nonneg_left h (Rat.mul_nonneg z0 z0)
  have y := Rat.mul_le_mul_of_nonneg_right joint (Rat.mul_nonneg m0 u0)
  have w : 0 ≤ 8*(r+1)*(1000*u) + 3*m := by
    have l := Rat.mul_nonneg r0 u0
    grind
  have v := Rat.mul_le_mul_of_nonneg_right sq w
  grind

end BHPT.PathCase.Engine.Clear
