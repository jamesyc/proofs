module
public import BHPT.AtomAnchorWeightedMoment
public import BHPT.MartingaleVariance

@[expose] public section

/-! Closed rational block calibration of the actual host-load
tail. The two block sizes can be chosen with integer divisions;
no analytic exp, unspecified constants or compactness occurs. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun

open Coins Nibble
open BHPT.SmallCore.ForestRun (weightedHits)
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat}
variable {good : D.Sound} {A : NativeAnchorState D v O E} {W : List (Fin g)}

private theorem q_pow_add {q : Rat} (ne : q≠0) (a b : Nat) : q^(a+b)=q^a*q^b := by
  rw [←Rat.zpow_natCast,Int.natCast_add,Rat.zpow_add ne,Rat.zpow_natCast,Rat.zpow_natCast]

private theorem q_pow_mul {q : Rat} (ne : q≠0) (b k : Nat) : q^(b*k)=(q^b)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,q_pow_add ne,ih,Rat.pow_succ]

private theorem q_pow_mono {a b : Rat} (a0 : 0≤a) (ab : a≤b) (k : Nat) :
    a^k≤b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih a0)
      (Rat.mul_le_mul_of_nonneg_left ab (Rat.pow_nonneg (Rat.le_trans a0 ab)))

theorem unit_bernoulli (s : Rat) (s0 : 0≤s) (b : Nat) :
    1+(b:Rat)*s≤(1+s)^b := by
  induction b with
  | zero => simp [Rat.add_zero]
  | succ b ih =>
    rw [Rat.pow_succ,Rat.natCast_add]
    have z : 0≤1+s := by grind
    have step := Rat.mul_le_mul_of_nonneg_right ih z
    have extra := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=b)) s0) s0
    exact Rat.le_trans (by grind) step

theorem unit_quad_abs (s : Rat) (s0 : 0≤s) (b : Nat) (small : (b:Rat)*s≤1/2) :
    (1+s)^b≤1+2*s*(b:Rat) := by
  have q := Martingale.power_exact_quadratic (b:Int) s s0 (by simpa using small)
  rw [Rat.zpow_natCast,Rat.intCast_natCast] at q
  have bs := Rat.mul_nonneg (Rat.natCast_nonneg (a:=b)) s0
  have square := Rat.mul_le_mul_of_nonneg_right small (show 0≤2*((b:Rat)*s) from
    Rat.mul_nonneg (by decide) bs)
  exact Rat.le_trans q (by grind)

private theorem unit_exponent_mono (s : Rat) (s0 : 0≤s) {l j : Nat} (h : l≤j) :
    (1+s)^l≤(1+s)^j := by
  have ne : 1+s≠0 := by grind
  have z : 0≤1+s := by grind
  have B := unit_bernoulli s s0 (j-l)
  have one : 1≤(1+s)^(j-l) := Rat.le_trans
    (by have s1 := Rat.mul_nonneg (Rat.natCast_nonneg (a:=j-l)) s0; grind) B
  have m := Rat.mul_le_mul_of_nonneg_left one (Rat.pow_nonneg z : 0≤(1+s)^l)
  rw [Rat.mul_one,←q_pow_add ne,show l+(j-l)=j by omega] at m
  exact m

theorem weightPrice_linearized (β s : Rat) (β0 : 0≤β) (s0 : 0≤s) (L : List Nat)
    (width : ∀ b∈L,(b:Rat)*s≤1/2) :
    weightPrice β (1+s) L≤(1+2*s*β)^L.sum := by
  let u := 2*s*β
  have u0 : 0≤u := Rat.mul_nonneg (Rat.mul_nonneg (by decide) s0) β0
  have u1 : 0≤1+u := by grind
  have un : 1+u≠0 := by grind
  change _≤(1+u)^L.sum
  induction L with
  | nil => simp [weightPrice]
  | cons b L ih =>
    have step := ih (fun a am => width a (List.mem_cons_of_mem _ am))
    have quad := unit_quad_abs s s0 b (width b List.mem_cons_self)
    have f := Rat.mul_le_mul_of_nonneg_right (show (1+s)^b-1≤2*s*(b:Rat) by grind) β0
    have mag : 1+((1+s)^b-1)*β≤1+(b:Rat)*u := by dsimp [u]; grind
    have fbound := Rat.le_trans mag (unit_bernoulli u u0 b)
    have tailNN := weightPrice_nonneg β0 (show 1≤1+s by grind) L
    change _≤(1+u)^(b+L.sum)
    rw [q_pow_add un]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right fbound tailNN)
      (Rat.mul_le_mul_of_nonneg_left step (Rat.pow_nonneg u1))

/-- This derives a genuine dyadic failure probability for the actual
native run rather than asserting an asymptotic tail. The blocks
are expressed entirely by Nat products and rational inequalities. -/
theorem dyadic_weighted_tail (R : NativeAnchorRun good p A W) (B : List (Fin v))
    (L : List Nat) (len : L.length=W.length) (p0 : 0≤p)
    (s : Rat) (s0 : 0≤s) (width : ∀ b∈L,(b:Rat)*s≤1/2)
    (low high d bits limit : Nat)
    (rise : 1≤(low:Rat)*s)
    (fall : (high:Rat)*(2*s*((B.length:Rat)*p))≤1/2)
    (sumCap : L.sum≤high*d) (target : low*(d+bits)≤limit) :
    (2:Rat)^bits*R.mean (fun _ tr => indicator (decide (limit≤weightedHits B L tr)))≤1 := by
  let β := (B.length:Rat)*p
  let u := 2*s*β
  let bad := R.mean (fun _ tr => indicator (decide (limit≤weightedHits B L tr)))
  have bad0 : 0≤bad := R.mean_nonneg _ (by intro _ _ _; unfold indicator; split <;> decide)
  have β0 : 0≤β := Rat.mul_nonneg Rat.natCast_nonneg p0
  have u0 : 0≤u := Rat.mul_nonneg (Rat.mul_nonneg (by decide) s0) β0
  have q1 : 1≤1+s := by grind
  have qne : 1+s≠0 := by grind
  have une : 1+u≠0 := by grind
  have lower : (2:Rat)≤(1+s)^low := Rat.le_trans (by grind) (unit_bernoulli s s0 low)
  have upper : (1+u)^high≤2 := Rat.le_trans (unit_quad_abs u u0 high fall) (by have ff : (high:Rat)*u≤1/2 := fall; grind)
  have lim := unit_exponent_mono s s0 target
  have cap := unit_exponent_mono u u0 sumCap
  rw [q_pow_mul qne] at lim
  rw [q_pow_mul une] at cap
  have lo : (2:Rat)^(d+bits)≤(1+s)^limit := Rat.le_trans (q_pow_mono (by decide) lower _) lim
  have hi : (1+u)^L.sum≤(2:Rat)^d := Rat.le_trans cap (q_pow_mono (Rat.pow_nonneg (by grind)) upper d)
  have a := Rat.mul_le_mul_of_nonneg_right lo bad0
  have b := R.weighted_tail B L len (1+s) q1 p0 limit
  have c := weightPrice_linearized β s β0 s0 L width
  have all : (2:Rat)^(d+bits)*bad≤(2:Rat)^d :=
    Rat.le_trans a (Rat.le_trans b (Rat.le_trans c hi))
  rw [q_pow_add (by decide : (2:Rat)≠0),Rat.mul_assoc] at all
  have d0 : 0<(2:Rat)^d := Rat.pow_pos (by decide : (0:Rat)<2)
  apply Rat.le_of_mul_le_mul_left _ d0
  rwa [Rat.mul_one]

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
