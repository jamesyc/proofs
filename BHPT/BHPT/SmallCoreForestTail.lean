module
public import BHPT.SmallCoreForestRun
public import BHPT.RatBounds

@[expose] public section

/-! The unsubtracted weighted contact count has an exact finite
adaptive exponential bound. This is valid on an arbitrary choice
tree with verified support sizes, not only independent samples. -/
namespace BHPT.SmallCore
namespace ForestRun

open Coins

def weightedHits (B : List (Fin w)) : List Nat → List (Fin w) → Nat
  | j::W,a::T => (if a∈B then j else 0)+weightedHits B W T
  | _,_ => 0

def contactPrice (B : List (Fin w)) (floor : Nat) (q : Rat) (W : List Nat) : Rat :=
  (W.map fun b => 1+((q^b)-1)*((B.length:Rat)/(floor:Rat))).prod

private theorem rat_pow_add {q : Rat} (nonzero : q≠0) (a b : Nat) :
    q^(a+b)=q^a*q^b := by
  rw [←Rat.zpow_natCast,Int.natCast_add,Rat.zpow_add nonzero,Rat.zpow_natCast,Rat.zpow_natCast]

private theorem rat_pow_ge_one (q : Rat) (one : 1≤q) (j : Nat) :
    (1:Rat)≤q^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Rat.pow_succ]
    have q0 : 0≤q := by grind
    have b := Rat.mul_le_mul_of_nonneg_right ih q0
    rw [Rat.one_mul] at b
    exact Rat.le_trans one b

private theorem rat_pow_mono (q : Rat) (one : 1≤q) {j k : Nat} (le : j≤k) :
    q^j≤q^k := by
  have eq : k=j+(k-j) := by omega
  have nonzero : q≠0 := by grind
  have t := Rat.mul_le_mul_of_nonneg_left (rat_pow_ge_one q one (k-j))
    (Rat.pow_nonneg (by grind : 0≤q) : 0≤q^j)
  calc
    q^j ≤ q^j*q^(k-j) := by simpa only [Rat.mul_one] using t
    _ = q^(j+(k-j)) := (rat_pow_add nonzero _ _).symm
    _ = q^k := congrArg (fun m : Nat => q^m) eq.symm

theorem contactPrice_nonneg (B : List (Fin w)) (floor : Nat) (q : Rat)
    (floorPos : 0<floor) (one : 1≤q) (W : List Nat) :
    0≤contactPrice B floor q W := by
  induction W with
  | nil => change (0:Rat)≤1; decide
  | cons b W ih =>
    have qge := rat_pow_ge_one q one b
    have prob : 0≤(B.length:Rat)/(floor:Rat) := Rat.mul_nonneg Rat.natCast_nonneg
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr floorPos)))
    have factor := Rat.mul_nonneg (show 0≤q^b-1 by grind) prob
    exact Rat.mul_nonneg (by grind) ih

/-- Exact finite product bound, before any asymptotic calibration. -/
theorem weighted_moment (R : ForestRun w n) (B : List (Fin w)) (W : List Nat)
    (weights : W.length=n) (floor : Nat) (floorPos : 0<floor) (size : R.enough floor)
    (q : Rat) (one : 1≤q) :
    R.mean (fun tr => q^(weightedHits B W tr))≤contactPrice B floor q W := by
  induction R generalizing W with
  | finished =>
    have eq : W=[] := List.length_eq_zero_iff.mp weights
    subst W
    simp [mean,weightedHits,contactPrice]
  | @draw n A pos nd next ih =>
    rcases W with _ | ⟨b,L⟩
    · simp at weights
    have len : L.length=n := by simpa only [List.length_cons,Nat.succ.injEq] using weights
    have q0 : 0≤q := by grind
    have qne : q≠0 := by grind
    let price := contactPrice B floor q L
    let head (a : Fin w) := if a∈B then q^b else 1
    have coefficient (a : Fin w) : 0≤head a := by
      unfold head
      split
      · exact Rat.pow_nonneg q0
      · decide
    have expand (a : Fin w) (tr : List (Fin w)) :
        q^(weightedHits B (b::L) (a::tr))=head a*q^(weightedHits B L tr) := by
      change q^((if a∈B then b else 0)+weightedHits B L tr)=_
      rw [rat_pow_add qne]
      have eq : q^(if a∈B then b else 0)=head a := by unfold head; split <;> simp
      rw [eq]
    have swept : (ForestRun.draw A pos nd next).mean (fun tr => q^(weightedHits B (b::L) tr))≤
        forestAverage A.attach (fun a => head a.val*price) := by
      simp only [mean,expand,mean_scale]
      apply forestAverage_mono
      intro a _
      exact Rat.mul_le_mul_of_nonneg_left (ih a L len (size.2 a)) (coefficient a.val)
    have prices : forestAverage A head≤1+(q^b-1)*((B.length:Rat)/(floor:Rat)) := by
      unfold head
      rw [forestAverage_multiplier A B pos]
      have qb := rat_pow_ge_one q one b
      have h := Rat.mul_le_mul_of_nonneg_left (forestHitMass_bound A B nd floor floorPos size.1)
        (show 0≤q^b-1 by grind)
      exact Rat.add_le_add_left.mpr h
    have price0 : 0≤price := contactPrice_nonneg B floor q floorPos one L
    have done := Rat.mul_le_mul_of_nonneg_right prices price0
    have split : forestAverage A.attach (fun a => head a.val*price)=forestAverage A head*price := by
      rw [forestAverage_project A (fun a => head a*price)]
      simp only [Rat.mul_comm _ price,forestAverage_scale]
    rw [split] at swept
    exact Rat.le_trans swept done

/-- Multiply the actual bad-event probability by the desired threshold
power. Simultaneous-test bookkeeping can use this exact rational form. -/
theorem weighted_upper_tail (R : ForestRun w n) (B : List (Fin w)) (W : List Nat)
    (weights : W.length=n) (floor : Nat) (floorPos : 0<floor) (size : R.enough floor)
    (q : Rat) (one : 1≤q) (limit : Nat) :
    q^limit * R.mean (fun tr => indicator (decide (limit≤weightedHits B W tr))) ≤
      contactPrice B floor q W := by
  rw [←mean_scale]
  have comparison := mean_mono R
    (fun tr => q^limit*indicator (decide (limit≤weightedHits B W tr)))
    (fun tr => q^(weightedHits B W tr)) (by
      intro tr _
      by_cases h : limit≤weightedHits B W tr
      · simpa [indicator,h] using rat_pow_mono q one h
      · simpa [indicator,h] using (Rat.pow_nonneg (by grind : 0≤q) :
          0≤q^(weightedHits B W tr)))
  exact Rat.le_trans comparison (weighted_moment R B W weights floor floorPos size q one)

end ForestRun
end BHPT.SmallCore
