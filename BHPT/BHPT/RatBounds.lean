module
public import BHPT.Coins

@[expose] public section

/-! Rational exponential estimates for a finite martingale. No real
exponential, limit, or analysis library is needed for these bounds. -/
namespace BHPT.RatBounds

theorem nat_mul_nonneg (n : Nat) {s : Rat} (hs : 0≤s) : 0≤(n:Rat)*s :=
  Rat.mul_nonneg Rat.natCast_nonneg hs

theorem square_mono {s t : Rat} (hs : 0≤s) (h : s≤t) : s*s≤t*t := by
  have ht := Rat.le_trans hs h
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h hs)
    (Rat.mul_le_mul_of_nonneg_left h ht)

theorem power_lower (n : Nat) {s : Rat} (h : 0≤s) : 1+(n:Rat)*s ≤ (1+s)^n := by
  induction n with
  | zero => simp only [Rat.pow_zero,Rat.natCast_ofNat,Rat.zero_mul,Rat.add_zero]; rfl
  | succ n ih =>
    rw [Rat.pow_succ]
    have q : 0≤1+s := by grind
    have e := Rat.mul_le_mul_of_nonneg_right ih q
    have u : 0 ≤ (n:Rat)*s*s := Rat.mul_nonneg (nat_mul_nonneg n h) h
    have nt : ((n+1:Nat):Rat) = (n:Rat)+1 := Rat.natCast_add n 1
    rw [nt]
    grind

theorem power_upper (n : Nat) {s : Rat} (h : 0≤s) (hn : (n:Rat)*s≤1/2) :
    (1+s)^n ≤ 1+(n:Rat)*s+2*((n:Rat)*s)*((n:Rat)*s) := by
  induction n with
  | zero =>
    simp only [Rat.pow_zero,Rat.natCast_ofNat,Rat.zero_mul,Rat.mul_zero,Rat.add_zero]
    exact Rat.le_refl
  | succ n ih =>
    have nt : ((n+1:Nat):Rat)=(n:Rat)+1 := Rat.natCast_add n 1
    rw [nt] at hn ⊢
    let u := (n:Rat)*s
    have hu : 0≤u := nat_mul_nonneg n h
    have um : u≤1/2 := by dsimp [u]; grind
    have h0 : 0≤1+s := by grind
    have prev := Rat.mul_le_mul_of_nonneg_right (ih um) h0
    have h2 : 0≤3-2*u := by grind
    have extra := Rat.mul_nonneg (Rat.mul_nonneg hu h) h2
    have sq := Rat.mul_nonneg h h
    change 0≤(u*s)*(3-2*u) at extra
    change (1+s)^n*(1+s) ≤ (1+u+2*u*u)*(1+s) at prev
    rw [Rat.pow_succ]
    let t := ((n:Rat)+1)*s
    change (1+s)^n*(1+s) ≤ 1+t+2*t*t
    have expand : (1+t+2*t*t) - ((1+u+2*u*u)*(1+s)) = (u*s)*(3-2*u)+2*(s*s) := by
      dsimp [t,u]
      grind
    have he : 0≤(u*s)*(3-2*u)+2*(s*s) := by grind
    have hm : (1+u+2*u*u)*(1+s) ≤ 1+t+2*t*t :=
      (Rat.le_iff_sub_nonneg _ _).mpr (expand.symm ▸ he)
    exact Rat.le_trans prev hm

theorem power_inverse_upper (n : Nat) {s : Rat} (hs : 0≤s) (hn : (n:Rat)*s≤1/2) :
    ((1+s)^n)⁻¹ ≤ 1-(n:Rat)*s+((n:Rat)*s)*((n:Rat)*s) := by
  let u := (n:Rat)*s
  let a := 1-u+u*u
  let q := (1+s)^n
  have hu : 0≤u := nat_mul_nonneg n hs
  have usq := Rat.mul_nonneg hu hu
  have uc := Rat.mul_nonneg usq hu
  change u≤1/2 at hn
  have a0 : 0≤a := by dsimp [a]; grind
  have q0 : 0<q := Rat.pow_pos (by grind)
  have hq : 1+u≤q := power_lower n hs
  have hqr := Rat.mul_le_mul_of_nonneg_left hq a0
  have one : 1≤a*(1+u) := by
    have eq : a*(1+u)=1+u*u*u := by dsimp [a]; grind
    rw [eq]
    grind
  have qi : q⁻¹*q=1 := Rat.inv_mul_cancel q (Rat.ne_of_gt q0)
  have o := Rat.le_trans one hqr
  rw [←qi] at o
  exact Rat.le_of_mul_le_mul_right o q0

theorem int_power_upper (z : Int) (c : Nat) {s : Rat} (hs : 0≤s) (hz : z.natAbs≤c)
    (hc : (c:Rat)*s≤1/2) :
    (1+s)^z ≤ 1+(z:Rat)*s+2*((c:Rat)*s)*((c:Rat)*s) := by
  cases z with
  | ofNat n =>
    have nz : n≤c := hz
    have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr nz) hs
    have upper := power_upper n hs (Rat.le_trans le hc)
    have qq := square_mono (nat_mul_nonneg n hs) le
    rw [show Int.ofNat n = (n:Int) by rfl,Rat.zpow_natCast,Rat.intCast_natCast]
    grind
  | negSucc n =>
    have nz : n+1≤c := hz
    have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr nz) hs
    have upper := power_inverse_upper (n+1) hs (Rat.le_trans le hc)
    have qq := square_mono (nat_mul_nonneg (n+1) hs) le
    have sq := Rat.mul_nonneg (nat_mul_nonneg c hs) (nat_mul_nonneg c hs)
    rw [show Int.negSucc n = -((n+1:Nat):Int) by omega,Rat.zpow_neg,Rat.zpow_natCast,Rat.intCast_neg,Rat.intCast_natCast]
    grind

end BHPT.RatBounds
