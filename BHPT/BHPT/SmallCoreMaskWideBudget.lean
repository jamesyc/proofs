module
public import BHPT.SmallCoreMaskWideScale

@[expose] public section

namespace BHPT.SmallCore.MaskCoins.Wide
open SafePairs

theorem power_add {v : Rat} (v0 : v≠0) (a c : Nat) : v^(a+c)=v^a*v^c := by
  rw [←Rat.zpow_natCast,Int.natCast_add,Rat.zpow_add v0,Rat.zpow_natCast,Rat.zpow_natCast]

theorem scaled_width_budget (q d k : Nat) (wide : threshold d k≤q) :
    wideScale q*2≤(1:Rat)/2 ∧
      (wideCap q k:Rat)*(2*(wideScale q*2)*(wideScale q*2))≤(1:Rat)/2 := by
  let m := (eighthRoot q:Rat)
  let D := denominator q
  let s := wideScale q
  have μ := eighthLarge wide
  have mN := Rat.natCast_le_natCast.mpr μ.1
  push_cast at mN
  change (2:Rat)^50≤m at mN
  have m1 : 1≤m := Rat.le_trans (by decide +kernel) mN
  have m0 : 0<m := by grind
  have D0 : 0<D := denominator_pos q
  have sD : s*D=1 := scale_ratio q
  have hi := Rat.natCast_le_natCast.mpr (eighthRoom q (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) wide)).2
  push_cast at hi
  change (q:Rat)≤256*m^8 at hi
  have kB := Rat.natCast_le_natCast.mpr (k_room q d k wide)
  push_cast at kB
  change (k:Rat)+1≤m at kB
  have m5 : 1≤m^5 := Rat.le_trans (by decide +kernel) (DiffuseOwner.rat_pow_mono (by decide : (0:Rat)≤1) m1 5)
  have m9 : 0≤m^9 := Rat.le_of_lt (Rat.pow_pos m0)
  have m8 : 0≤m^8 := Rat.le_of_lt (Rat.pow_pos m0)
  have k0 : (0:Rat)≤(k:Rat)+1 := Rat.add_nonneg Rat.natCast_nonneg (by decide)
  have coeff : (wideCap q k:Rat)≤(44*256:Rat)*m^9 := by
    have p := Rat.mul_le_mul_of_nonneg_left hi k0
    have w := Rat.mul_le_mul_of_nonneg_right kB (Rat.mul_nonneg (by decide : (0:Rat)≤256) m8)
    have u := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans p w) (by decide : (0:Rat)≤44)
    unfold wideCap
    push_cast
    rw [show m^9=m*m^8 by rw [Rat.pow_succ,Rat.mul_comm]]
    grind
  constructor
  · change s*2≤(1:Rat)/2
    apply Rat.le_of_mul_le_mul_right _ D0
    change _≤(1:Rat)/2*(65536*m^5)
    grind
  · have eq : (2*(s*2)*(s*2))*(D*D)=8 := by grind
    change (wideCap q k:Rat)*(2*(s*2)*(s*2))≤_
    apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos D0 D0)
    change _≤(1:Rat)/2*(D*D)
    rw [Rat.mul_assoc,eq]
    have h := Rat.mul_le_mul_of_nonneg_right coeff (by decide : (0:Rat)≤8)
    have grow := Rat.mul_le_mul_of_nonneg_left m1 m9
    rw [Rat.mul_one,←Rat.pow_succ] at grow
    have m10 : (0:Rat)≤m^10 := Rat.le_of_lt (Rat.pow_pos m0)
    have scale := Rat.mul_le_mul_of_nonneg_right
      (by decide +kernel : (44*256*8:Rat)≤(1:Rat)/2*65536*65536) m10
    have eq10 : m^10=m^5*m^5 := power_add (Rat.ne_of_gt m0) 5 5
    rw [eq10] at grow scale
    dsimp only [D,denominator]
    grind

theorem wide_cost_floor (q d k : Nat) (wide : threshold d k≤q)
    (e : Rat) (enough : lowMagnitude q≤e) :
    (eighthRoot q:Rat)^(32*(k+1))≤(1+wideScale q*(e/(widePower k:Rat)))^widePower k := by
  let m := (eighthRoot q:Rat)
  let D := denominator q
  let s := wideScale q
  let P := (widePower k:Rat)
  let c : Rat := 1/4194304
  let H := 1+s*(e/P)
  have Q := eighthLarge wide
  have hM := Rat.natCast_le_natCast.mpr Q.1
  push_cast at hM
  change (2:Rat)^50≤m at hM
  have m1 : 1≤m := Rat.le_trans (by decide +kernel) hM
  have m0 : 0<m := by grind
  have D0 : 0<D := denominator_pos q
  have s0 : 0<s := wide_scale_pos q
  have cancel : s*D=1 := scale_ratio q
  have e0 : 0≤e := Rat.le_trans (Rat.le_of_lt (Rat.pow_pos (n:=7) m0)) enough
  have P0 : 0<P := Rat.natCast_pos.mpr (by unfold widePower; omega)
  have c0 : 0≤c := by decide +kernel
  have kB := Rat.natCast_le_natCast.mpr (k_room q d k wide)
  push_cast at kB
  change (k:Rat)+1≤m at kB
  have boundP := Rat.mul_le_mul_of_nonneg_left kB (by decide : (0:Rat)≤64)
  have price : P≤64*m := by
    unfold P widePower
    push_cast
    exact boundP
  have hBase : c*m≤s*(e/P) := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos D0 P0)
    have b₁ := Rat.mul_le_mul_of_nonneg_left price (Rat.le_of_lt D0)
    have b₂ := Rat.mul_le_mul_of_nonneg_left b₁ (Rat.mul_nonneg c0 (Rat.le_of_lt m0))
    have cancel2 : (e/P)*P=e := Rat.div_mul_cancel (Rat.ne_of_gt P0)
    have result : (s*(e/P))*(D*P)=e := by
      calc
        _=(s*D)*((e/P)*P) := by grind
        _=e := by rw [cancel,cancel2,Rat.one_mul]
    have target : c*m*(D*(64*m))=m^7 := by
      dsimp only [D,denominator]
      have cunit : c*65536*64=1 := by decide +kernel
      have h7 : m^7=m^5*m*m := by rw [Rat.pow_succ m 6,Rat.pow_succ m 5]
      calc
        _=(c*65536*64)*(m^5*m*m) := by grind
        _=_ := by rw [cunit,Rat.one_mul,←h7]
    rw [result]
    rw [target] at b₂
    exact Rat.le_trans b₂ enough
  have H0 : 0<H := by
    have d0 : 0≤e/P := Rat.mul_nonneg e0 (Rat.le_of_lt (Rat.inv_pos.mpr P0))
    have b := Rat.mul_nonneg (Rat.le_of_lt s0) d0
    dsimp only [H]
    grind
  have Hlo : c*m≤H := by dsimp only [H]; grind
  have sq1 := RatBounds.square_mono (Rat.mul_nonneg c0 (Rat.le_of_lt m0)) Hlo
  have adjust : (4194304:Rat)^2≤m := Rat.le_trans (by decide +kernel) hM
  have dbl := Rat.mul_le_mul_of_nonneg_right adjust (Rat.le_of_lt m0)
  have compensate := Rat.mul_le_mul_of_nonneg_left dbl (Rat.mul_nonneg c0 c0)
  have cc : c*c*(4194304:Rat)^2=1 := by decide +kernel
  have base : m≤H^2 := by
    have h : m≤(c*m)*(c*m) := by
      calc
        _=(c*c*(4194304:Rat)^2)*m := by rw [cc,Rat.one_mul]
        _=(c*c)*((4194304:Rat)^2*m) := by grind
        _≤(c*c)*(m*m) := compensate
        _=(c*m)*(c*m) := by grind
    rw [Rat.pow_succ,Rat.pow_one]
    exact Rat.le_trans h sq1
  have boosted := DiffuseOwner.rat_pow_mono (Rat.le_of_lt m0) base (32*(k+1))
  rw [←pow_mul_rat (Rat.ne_of_gt H0)] at boosted
  have power : 2*(32*(k+1))=widePower k := by unfold widePower; rw [←Nat.mul_assoc]
  rw [power] at boosted
  exact boosted

end BHPT.SmallCore.MaskCoins.Wide
