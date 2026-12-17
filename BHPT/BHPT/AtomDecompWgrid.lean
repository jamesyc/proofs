module
public import BHPT.AtomDecompVsource

@[expose] public section

/-! An explicit natural-number cutoff for the polynomial family of
signed observations. No choice of an asymptotic witness is used. -/
namespace BHPT.AtomPrep.PinSample.Meter
open Nibble

def logRate (e : Nat) (z : Rat) := (((e+3:Nat):Rat)/z)

def startExponent (e : Nat) (z A : Rat) :=
  16 + (4*A*logRate e z).ceil.toNat + (16*A*logRate e z*logRate e z).ceil.toNat

def signedCutoff (e : Nat) (z A : Rat) := 2^startExponent e z A

theorem start_price (e : Nat) (z A : Rat) {N : Nat} (large : signedCutoff e z A≤N) :
    16≤N.log2 ∧ 4*A*logRate e z≤(N.log2:Rat) ∧
      16*A*logRate e z*logRate e z≤(N.log2:Rat) := by
  have nz : N≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) large)
  have b := (Nat.le_log2 nz).mpr large
  have step (x : Rat) (h : x.ceil.toNat≤N.log2) : x≤(N.log2:Rat) := by
    apply Rat.le_trans (Rat.le_ceil (x:=x))
    rw [←Rat.intCast_natCast,Rat.intCast_le_intCast]
    omega
  unfold startExponent at b
  exact ⟨by omega,step _ (by omega),step _ (by omega)⟩

theorem at_scale {e N : Nat} {z A : Rat} (z0 : 0<z) (A0 : 0≤A)
    (large : signedCutoff e z A≤N) :
    let a := (dyadicScale N e z z0).scale
    let h := (N.log2:Rat)
    a*(A/h^3)≤1/2 ∧ 2*a*a*(A/h^3)≤1/2 := by
  have h := start_price e z A large
  have r := dyadic_budget N e z A z0 A0 h.1 h.2
  exact ⟨r.1,r.2.1⟩

def bill (j t : Rat) := 4*j+16*j*t

theorem bill_nonneg {j t : Rat} (j0 : 0≤j) (t0 : 0≤t) : 0≤bill j t :=
  Rat.add_nonneg (Rat.mul_nonneg (by decide) j0)
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide) j0) t0)

theorem price_dominates {j t x h : Rat} (j0 : 0≤j) (t0 : 0≤t)
    (h0 : 0<h) (small : x*h^3≤j) : 4*x≤bill j t/h^3 ∧ 16*x*t≤bill j t/h^3 := by
  have pos : 0<h^3 := Rat.pow_pos h0
  have n : 0≤16*j*t := Rat.mul_nonneg (Rat.mul_nonneg (by decide) j0) t0
  have a := Rat.mul_le_mul_of_nonneg_right small t0
  constructor <;> apply Rat.le_of_mul_le_mul_right _ pos <;>
    rw [Rat.div_mul_cancel (Rat.ne_of_gt pos),bill] <;> grind

end BHPT.AtomPrep.PinSample.Meter
