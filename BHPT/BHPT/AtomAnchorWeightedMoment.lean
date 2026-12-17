module
public import BHPT.AtomAnchorWeightedRun
public import BHPT.SmallCoreForestTail

@[expose] public section

/-! Per-host and adaptive small-exception-set charge estimates on
the same native law that installs actual original anchors. First
give an exact rational product bound; numerical test calibration
need not introduce any transcendental constants. -/
namespace BHPT.AtomPrep.FamilyAnchorState
open PinMerge Coins Nibble
open BHPT.SmallCore.ForestRun (weightedHits)
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat}

namespace NativeAnchorRun
variable {good : D.Sound} {A : NativeAnchorState D v O E} {W : List (Fin g)}

theorem mean_scale (R : NativeAnchorRun good p A W) (s : Rat) (f : Test D v O E) :
    R.mean (fun a tr => s*f a tr)=s*R.mean f := by
  induction R generalizing f with
  | finish => rfl
  | draw A i W hk row next ih =>
    simp only [mean,anchorSum,←rat_sum_map_scale]
    congr 1
    apply List.map_congr_left
    intro x _
    by_cases h : 0<row.mass x
    · rw [dite_eq_left h,dite_eq_left h,ih x h]
      grind
    · rw [dite_eq_right h,dite_eq_right h,Rat.mul_zero]

theorem mean_add (R : NativeAnchorRun good p A W) (f h : Test D v O E) :
    R.mean (fun a tr => f a tr+h a tr)=R.mean f+R.mean h := by
  induction R generalizing f h with
  | finish => rfl
  | draw A i W hk row next ih =>
    simp only [mean,anchorSum,←rat_sum_map_add]
    congr 1
    apply List.map_congr_left
    intro x _
    by_cases b : 0<row.mass x
    · rw [dite_eq_left b,dite_eq_left b,dite_eq_left b,ih x b]
      grind
    · rw [dite_eq_right b,dite_eq_right b,dite_eq_right b,Rat.add_zero]

private theorem rat_pow_add' {q : Rat} (nonzero : q≠0) (a b : Nat) :
    q^(a+b)=q^a*q^b := by
  rw [←Rat.zpow_natCast,Int.natCast_add,Rat.zpow_add nonzero,Rat.zpow_natCast,Rat.zpow_natCast]

private theorem rat_pow_ge_one' (q : Rat) (one : 1≤q) (j : Nat) : (1:Rat)≤q^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Rat.pow_succ]
    have q0 : 0≤q := by grind
    have b := Rat.mul_le_mul_of_nonneg_right ih q0
    rw [Rat.one_mul] at b
    exact Rat.le_trans one b

private theorem rat_pow_mono' (q : Rat) (one : 1≤q) {j k : Nat} (h : j≤k) :
    q^j≤q^k := by
  have eq : k=j+(k-j) := by omega
  have nonzero : q≠0 := by grind
  have m := Rat.mul_le_mul_of_nonneg_left (rat_pow_ge_one' q one (k-j))
    (Rat.pow_nonneg (by grind : 0≤q) : 0≤q^j)
  rw [Rat.mul_one,←rat_pow_add' nonzero,←eq] at m
  exact m

def hitMass {i hk} (R : A.cur.AnchorRow i hk p) (B : List (Fin v)) :=
  anchorSum fun y => if y∈B then R.mass y else 0

theorem hit_mass_upper {i hk} (R : A.cur.AnchorRow i hk p) (B : List (Fin v)) :
    hitMass R B≤(B.length:Rat)*p := by
  let L := (List.finRange v).filter fun y => decide (y∈B)
  have sub : L⊆B := fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  have len := List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _) sub
  have scale := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr len) (Rat.le_of_lt R.positive_bound)
  have h := rat_sum_map_le L R.mass (fun _ => p) (fun x _ => (R.bounds x).2)
  rw [rat_sum_const] at h
  apply Rat.le_trans _ scale
  unfold hitMass anchorSum
  have eq : (fun y : Fin v => if y∈B then R.mass y else 0)=fun y => if decide (y∈B)=true then R.mass y else 0 := by
    funext y
    simp
  rw [eq,←sum_filter_as_ite]
  exact h

def weightPrice (β q : Rat) (weights : List Nat) : Rat :=
  (weights.map fun b => 1+(q^b-1)*β).prod

theorem weightPrice_nonneg {β q : Rat} (β0 : 0≤β) (q1 : 1≤q) (L : List Nat) :
    0≤weightPrice β q L := by
  induction L with
  | nil => change (0:Rat)≤1; decide
  | cons b L ih =>
    have qb := rat_pow_ge_one' q q1 b
    have z := Rat.mul_nonneg (show 0≤q^b-1 by grind) β0
    exact Rat.mul_nonneg (show 0≤1+(q^b-1)*β by grind) ih

theorem weighted_moment (R : NativeAnchorRun good p A W) (B : List (Fin v))
    (L : List Nat) (len : L.length=W.length) (q : Rat) (one : 1≤q) (p0 : 0≤p) :
    R.mean (fun _ tr => q^(weightedHits B L tr))≤weightPrice ((B.length:Rat)*p) q L := by
  let β := (B.length:Rat)*p
  have β0 : 0≤β := Rat.mul_nonneg Rat.natCast_nonneg p0
  have q0 : 0≤q := by grind
  have qne : q≠0 := by grind
  induction R generalizing L with
  | finish X done =>
    have e : L=[] := List.length_eq_zero_iff.mp len
    subst L
    simp [mean,weightedHits,weightPrice]
  | draw X i W hk row next ih =>
    rcases L with _|⟨b,L⟩
    · simp at len
    have l : L.length=W.length := by simpa only [List.length_cons,Nat.succ.injEq] using len
    let price := weightPrice β q L
    let factor (a : Fin v) := if a∈B then q^b else 1
    have factor0 (a) : 0≤factor a := by
      unfold factor
      split
      · exact Rat.pow_nonneg q0
      · decide
    have expand (a : Fin v) (tr : Trace v) :
        q^(weightedHits B (b::L) (a::tr))=factor a*q^(weightedHits B L tr) := by
      change q^((if a∈B then b else 0)+weightedHits B L tr)=_
      rw [rat_pow_add' qne]
      have eq : q^(if a∈B then b else 0)=factor a := by unfold factor; split <;> simp
      rw [eq]
    have swap : (fun a => row.mass a*(factor a*price))=fun a => price*(row.mass a*factor a) := by
      funext a
      grind
    have core : (NativeAnchorRun.draw X i W hk row next).mean
        (fun _ tr => q^(weightedHits B (b::L) tr)) ≤ anchorSum (fun a => row.mass a*(factor a*price)) := by
      simp only [mean,expand,mean_scale,anchorSum]
      apply rat_sum_map_le
      intro a _
      by_cases h : 0<row.mass a
      · rw [dite_eq_left h]
        exact Rat.mul_le_mul_of_nonneg_left
          (Rat.mul_le_mul_of_nonneg_left (ih a h L l) (factor0 a)) (row.bounds a).1
      · rw [dite_eq_right h]
        have m : row.mass a=0 := Rat.le_antisymm (Rat.not_lt.mp h) (row.bounds a).1
        rw [m,Rat.zero_mul]
        exact Rat.le_refl
    have fact : (fun a => row.mass a*factor a)=fun a =>
        row.mass a+(q^b-1)*(if a∈B then row.mass a else 0) := by
      funext a
      unfold factor
      by_cases h : a∈B
      · simp only [ite_eq_left h]
        grind
      · rw [ite_eq_right h,ite_eq_right h,Rat.mul_one,Rat.mul_zero,Rat.add_zero]
    have factMass : anchorSum (fun a => row.mass a*factor a) =
        1+(q^b-1)*hitMass row B := by
      rw [fact]
      unfold hitMass anchorSum
      rw [rat_sum_map_add,rat_sum_map_scale]
      have norm := row.total
      change ((List.finRange v).map row.mass).sum=1 at norm
      rw [norm]
    have point := Rat.mul_le_mul_of_nonneg_left (hit_mass_upper row B)
      (show 0≤q^b-1 from by have z := rat_pow_ge_one' q one b; grind)
    have sweep : anchorSum (fun a => row.mass a*(factor a*price))≤price*(1+(q^b-1)*β) := by
      rw [swap]
      change ((List.finRange v).map (fun a => price*(row.mass a*factor a))).sum≤_
      rw [rat_sum_map_scale]
      change price*anchorSum (fun a => row.mass a*factor a)≤_
      rw [factMass]
      exact Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.mpr point) (weightPrice_nonneg β0 one L)
    apply Rat.le_trans core
    change _≤(1+(q^b-1)*β)*price
    rwa [Rat.mul_comm _ price]

theorem weighted_tail (R : NativeAnchorRun good p A W) (B : List (Fin v))
    (L : List Nat) (len : L.length=W.length) (q : Rat) (one : 1≤q) (p0 : 0≤p) (limit : Nat) :
    q^limit*R.mean (fun _ tr => indicator (decide (limit≤weightedHits B L tr)))≤
      weightPrice ((B.length:Rat)*p) q L := by
  rw [←mean_scale]
  have cut := R.mean_le (fun _ tr => q^limit*indicator (decide (limit≤weightedHits B L tr)))
    (fun _ tr => q^(weightedHits B L tr)) (by
        intro _ _ tr
        by_cases h : limit≤weightedHits B L tr
        · simpa [indicator,h] using rat_pow_mono' q one h
        · simpa [indicator,h] using (Rat.pow_nonneg (by grind : 0≤q) : 0≤q^(weightedHits B L tr)))
  exact Rat.le_trans cut (R.weighted_moment B L len q one p0)

end NativeAnchorRun
end BHPT.AtomPrep.FamilyAnchorState
