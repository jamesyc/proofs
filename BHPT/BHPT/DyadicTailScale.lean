module
public import BHPT.TailScale
public import BHPT.CoinChoose

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {α β : Type} [DecidableEq α]

def dyadicOrder (N K : Nat) : Nat := (K+3)*(N.log2+1)

def dyadicScale (N K : Nat) (z : Rat) (z0 : 0<z) : TailScale where
  scale := (dyadicOrder N K:Rat)/z
  error := z
  order := dyadicOrder N K
  scale0 := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr z0))
  error0 := Rat.le_of_lt z0
  order0 := Nat.mul_pos (by omega) (by omega)

theorem dyadic_cost (N K : Nat) (z : Rat) (z0 : 0<z) :
    (dyadicScale N K z z0).cost=2^dyadicOrder N K := by
  change (1+((dyadicOrder N K:Rat)/z)*(z/(dyadicOrder N K:Rat)))^_ = _
  let r := (dyadicOrder N K:Rat)
  have h : 0<r := Rat.natCast_pos.mpr (dyadicScale N K z z0).order0
  have inz := Rat.inv_mul_cancel z (Rat.ne_of_gt z0)
  have inr := Rat.mul_inv_cancel r (Rat.ne_of_gt h)
  have g : (r/z)*(z/r)=1 := by
    simp only [Rat.div_def]
    have e : r*z⁻¹*(z*r⁻¹)=(z⁻¹*z)*(r*r⁻¹) := by grind
    rw [e,inz,inr,Rat.one_mul]
  change (1+(r/z)*(z/r))^_ = _
  change (1+(r/z)*(z/r))^dyadicOrder N K = _
  rw [g,show (1:Rat)+1=2 from by grind]

theorem cube_below_binary (k : Nat) : (k+16)^3 ≤ 2^(k+16) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have e : (k+16+1)^3 ≤ 2*(k+16)^3 := by
      apply Rat.natCast_le_natCast.mp
      simp only [Rat.natCast_pow,Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
      let x := (k:Rat)+16
      have x0 : 0≤x := Rat.add_nonneg Rat.natCast_nonneg (by decide)
      have xf : 4≤x := by
        dsimp [x]
        have q : 0≤(k:Rat) := Rat.natCast_nonneg
        grind
      have q := Rat.mul_le_mul_of_nonneg_right xf x0
      have w := Rat.mul_le_mul_of_nonneg_right xf (Rat.mul_nonneg x0 x0)
      change (x+1)^3≤2*x^3
      simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
      grind
    have b : 2*(k+16)^3≤2*2^(k+16) := Nat.mul_le_mul_left 2 ih
    have c : (k+16+1)^3≤2*2^(k+16) := Nat.le_trans e b
    rw [show k+1+16=k+16+1 by omega,Nat.pow_add_one' (m := 2) (n := k+16)]
    exact c

theorem log_cube (N : Nat) (big : 16≤N.log2) : N.log2^3≤N := by
  have N0 : N≠0 := by intro eq; simp [eq,Nat.log2_zero] at big
  have e := cube_below_binary (N.log2-16)
  rw [Nat.sub_add_cancel big] at e
  exact Nat.le_trans e (Nat.log2_self_le N0)

/-- Any fixed rational requirement on the dyadic size parameter holds
at all sufficiently large orders, without real-analysis infrastructure. -/
theorem eventually_bin (A : Rat) : ∃ n₀ : Nat, ∀ N : Nat, N≥n₀ → 16≤N.log2 ∧ A≤(N.log2:Rat) := by
  let J := 16+A.ceil.toNat
  have h : A≤(J:Rat) := by
    have ac := Rat.le_ceil (x := A)
    have ci : A.ceil≤(J:Int) := by dsimp [J]; omega
    exact Rat.le_trans ac (by rw [←Rat.intCast_natCast,Rat.intCast_le_intCast]; exact ci)
  refine ⟨2^J,?_⟩
  intro N H
  have nz : N≠0 := by have q := Nat.pow_pos (n := J) (by decide : 0<2); omega
  have jn := (Nat.le_log2 nz).mpr H
  exact ⟨by dsimp [J] at jn; omega,Rat.le_trans h (Rat.natCast_le_natCast.mpr jn)⟩

theorem scale_budget_fractions (h k m A : Rat) (h1 : 1≤h) (_k0 : 0≤k) (m0 : 0≤m) (A0 : 0≤A)
    (mup : m≤2*k*h) (w : 4*A*k≤h) (v : 16*A*k*k≤h) :
    m*(A/h^3)≤1/2 ∧ 2*m*m*(A/h^3)≤1/2 := by
  have hp : 0<h := by grind
  have h3p : 0<h^3 := Rat.pow_pos hp
  have h0 := Rat.le_of_lt hp
  have den : (A/h^3)*h^3=A := Rat.div_mul_cancel (Rat.ne_of_gt h3p)
  have cube : h^3=h*h*h := by simp [Rat.pow_succ]
  have hp2 := Rat.mul_nonneg h0 h0
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 hp2
  have sq := RatBounds.square_mono m0 mup
  have q := Rat.mul_le_mul_of_nonneg_right mup A0
  have z := Rat.mul_le_mul_of_nonneg_right sq A0
  have a := Rat.mul_le_mul_of_nonneg_right w h0
  have b := Rat.mul_le_mul_of_nonneg_right v hp2
  have w' : m*A≤(1/2)*h^3 := by rw [cube]; grind
  have v' : 2*m*m*A≤(1/2)*h^3 := by rw [cube]; grind
  constructor
  · apply Rat.le_of_mul_le_mul_right _ h3p
    rwa [Rat.mul_assoc,den]
  · apply Rat.le_of_mul_le_mul_right _ h3p
    rw [Rat.mul_assoc (2*m*m),den]
    exact v'

/-- The same dyadic order simultaneously handles inverse-cubic row
fluctuations and physical mixed tests with linear variance. -/
theorem dyadic_budget (N K : Nat) (z A : Rat) (z0 : 0<z) (A0 : 0≤A)
    (big : 16≤N.log2)
    (large : 4*A*(((K+3:Nat):Rat)/z)≤(N.log2:Rat) ∧
      16*A*(((K+3:Nat):Rat)/z)*(((K+3:Nat):Rat)/z)≤(N.log2:Rat)) :
    let h := (N.log2:Rat)
    let m := (dyadicScale N K z z0).scale
    m*(A/h^3)≤1/2 ∧ 2*m*m*(A/h^3)≤1/2 ∧
    m*(A/(N:Rat))≤1/2 ∧ 2*m*m*(A/(N:Rat))≤1/2 := by
  dsimp only [dyadicScale]
  let h := (N.log2:Rat)
  let k := (((K+3:Nat):Rat)/z)
  let r := (dyadicOrder N K:Rat)
  have h1 : 1≤h := by
    change ((1:Nat):Rat)≤(N.log2:Rat)
    exact Rat.natCast_le_natCast.mpr (show 1≤N.log2 by omega)
  have hp : 0<h := by grind
  have kp : 0≤k := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr z0))
  have e : r/z=k*(h+1) := by
    dsimp [r,dyadicOrder,k,h]
    rw [Rat.natCast_mul,Rat.natCast_add]
    grind
  have scale : r/z≤(2*k)*h := by
    rw [e]
    have d := Rat.mul_le_mul_of_nonneg_left (show h+1≤2*h by grind) kp
    grind
  have m0 : 0≤r/z := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr z0))
  have den : h^3≤(N:Rat) := by
    rw [←Rat.natCast_pow]
    exact Rat.natCast_le_natCast.mpr (log_cube N big)
  have h3p : 0<h^3 := Rat.pow_pos hp
  obtain ⟨w,v⟩ := scale_budget_fractions h k (r/z) A h1 kp m0 A0 scale large.1 large.2
  have cmp : A/(N:Rat)≤A/h^3 := by
    have e := Rat.div_mul_cancel (a := A) (Rat.ne_of_gt (by grind : 0<(N:Rat)))
    have f := Rat.div_mul_cancel (a := A) (Rat.ne_of_gt h3p)
    have d0 : 0≤A/(N:Rat) := Rat.mul_nonneg A0 (Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))
    have m := Rat.mul_le_mul_of_nonneg_left den d0
    apply Rat.le_of_mul_le_mul_right _ h3p
    grind
  exact ⟨w,v,Rat.le_trans (Rat.mul_le_mul_of_nonneg_left cmp m0) w,
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left cmp
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) m0) m0)) v⟩

end BHPT.Nibble
