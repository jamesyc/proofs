module
public import BHPT.SharedDyadicSize
public import BHPT.SmallCoreWeightedTail

@[expose] public section

/-! Explicit calibration for the tiny ordinary-site range. A cubic
dyadic threshold is sufficient; the other branch can test the one
log-log mask intersection required by the same block. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted
open SafePairs Coins Nibble

def tinyCutoff (K : Nat) (z : Rat) : Nat :=
  let k := ((K+3:Nat):Rat)/z
  DyadicSize.logCut (max (8*k) (32*k*k))

private theorem tiny_eq (K : Nat) (z : Rat) : tinyCutoff K z = DyadicSize.cutoff K z 2 := by
  unfold DyadicSize.cutoff DyadicSize.cost
  rw [show (4:Rat)*2=8 by grind,show (16:Rat)*2=32 by grind]
  rfl

theorem tiny_threshold_room (N K : Nat) (z : Rat) (large : tinyCutoff K z≤N) :
    16≤N.log2 ∧
      8*(((K+3:Nat):Rat)/z)≤(N.log2:Rat) ∧
      32*(((K+3:Nat):Rat)/z)*(((K+3:Nat):Rat)/z)≤(N.log2:Rat) := by
  rw [tiny_eq] at large
  simpa only [show (4:Rat)*2=8 by grind,show (16:Rat)*2=32 by grind] using
    DyadicSize.ready K z 2 N large

theorem score_range_calibrated {R : Run w n} {B : Rat} (T : Score B R) (B0 : 0≤B)
    (N K : Nat) (z : Rat) (z0 : 0<z) (large : tinyCutoff K z≤N)
    (tiny : B≤1/(N.log2:Rat)^3) (means : ∀ tr,R.Reached tr→(T.observed tr).2≤2) :
    (2:Rat)^dyadicOrder N K*R.mean (fun tr => indicator (decide (z≤(T.observed tr).1)))≤2 ∧
      (2:Rat)^dyadicOrder N K*R.mean (fun tr => indicator (decide (z≤-(T.observed tr).1)))≤2 := by
  rw [tiny_eq] at large
  have h := DyadicSize.ready K z 2 N large
  have q := dyadic_budget N K z 2 z0 (by decide) h.1 h.2
  let s := (dyadicScale N K z z0).scale
  have s0 : 0≤s := (dyadicScale N K z z0).scale0
  have h0 : (0:Rat)<(N.log2:Rat) := Rat.natCast_pos.mpr (by omega : 0<N.log2)
  have half : B*s≤1/2 := by
    have a := Rat.mul_le_mul_of_nonneg_left tiny s0
    have b : (1:Rat)/(N.log2:Rat)^3≤2/(N.log2:Rat)^3 := Rat.mul_le_mul_of_nonneg_right (by decide)
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos h0)))
    have c := Rat.mul_le_mul_of_nonneg_left b s0
    have limit := q.1
    change s*(2/(N.log2:Rat)^3)≤1/2 at limit
    rw [Rat.mul_comm]
    exact Rat.le_trans (Rat.le_trans a c) limit
  have V (tr : List (Fin w)) (live : R.Reached tr) : 2*s*s*B*(T.observed tr).2≤1/2 := by
    have cap0 : 0≤2*s*s*B := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) s0) s0) B0
    have v := Rat.mul_le_mul_of_nonneg_left (means tr live) cap0
    have d := Rat.mul_le_mul_of_nonneg_left tiny (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) s0) s0)
    have e := Rat.mul_le_mul_of_nonneg_right d (by decide : (0:Rat)≤2)
    have k : 2*s*s*(1/(N.log2:Rat)^3)*2≤1/2 := by
      have a := q.2.1
      change 2*s*s*(2/(N.log2:Rat)^3)≤1/2 at a
      simp only [Rat.div_def] at *
      grind
    exact Rat.le_trans v (Rat.le_trans e k)
  exact T.signed_dyadic_tail z z0 N K B0 half V

/-- Simultaneous accuracy over the actual native weighted law. This
is a first-crossing-compatible result: the caller may stop scores at
the first over-cap prefix, prove only the entered budgets, and then
use this theorem to show that the selected path never stopped. -/
theorem tiny_select_trace {R : Run w n} {B : Rat} (B0 : 0≤B)
    (W : List (Score B R × Bool)) (N K : Nat) (z : Rat) (z0 : 0<z) (large : tinyCutoff K z≤N)
    (tiny : B≤1/(N.log2:Rat)^3)
    (means : ∀ e∈W,∀ tr,R.Reached tr→(e.1.observed tr).2≤2)
    (many : (4:Rat)*(W.length:Rat)+1≤(2:Rat)^dyadicOrder N K) :
    ∃ tr,R.Reached tr ∧ ∀ e∈W,
      (if e.2 then -(e.1.observed tr).1 else (e.1.observed tr).1)<z := by
  let q := (2:Rat)^dyadicOrder N K
  let bad (e : Score B R × Bool) (tr : List (Fin w)) : Rat :=
    indicator (decide (z≤if e.2 then -(e.1.observed tr).1 else (e.1.observed tr).1))
  have q0 : 0<q := Rat.pow_pos (by decide)
  have cap (e : Score B R × Bool) (he : e∈W) : R.mean (bad e)≤2/q := by
    have h := score_range_calibrated e.1 B0 N K z z0 large tiny (means e he)
    apply Rat.le_of_mul_le_mul_left _ q0
    have eq : q*(2/q)=2 := by rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt q0)]
    rw [eq]
    cases negative : e.2
    · simpa only [bad,negative,Bool.false_eq_true,ite_false] using h.1
    · simpa only [bad,negative,ite_true] using h.2
  let score (tr : List (Fin w)) := rowMass W (fun e => bad e tr)
  have top := rowMass_le W _ (fun _ => 2/q) cap
  rw [rowMass_const] at top
  have budget : 2/q*(W.length:Rat)<1 := by
    apply (Rat.mul_lt_mul_right q0).mp
    have e : (2/q)*(W.length:Rat)*q=2*(W.length:Rat) := by
      calc
        _=(2/q*q)*(W.length:Rat) := by grind
        _=_ := by rw [Rat.div_mul_cancel (Rat.ne_of_gt q0)]
    rw [e,Rat.one_mul]
    have n0 : 0≤(W.length:Rat) := Rat.natCast_nonneg
    change 4*(W.length:Rat)+1≤q at many
    grind
  have expected : R.mean score<1 := by
    change R.mean (fun tr => rowMass W (fun e => bad e tr))<1
    rw [R.mean_sum]
    grind
  obtain ⟨tr,live,good⟩ := R.exists_below score 1 expected
  refine ⟨tr,live,?_⟩
  intro e em
  apply Rat.not_le.mp
  intro no
  have one := DiffuseOwner.test_not_too_large W (fun e => bad e tr)
    (fun t _ => by
      change 0≤indicator (decide (z≤if t.2 then -(t.1.observed tr).1 else (t.1.observed tr).1))
      unfold indicator
      by_cases hx : z≤if t.2 then -(t.1.observed tr).1 else (t.1.observed tr).1 <;> simp [hx] <;> decide) e em
  change bad e tr≤score tr at one
  simp only [bad,decide_eq_true no,indicator,ite_true] at one
  grind

end BHPT.SmallCore.BlockEligibility.Weighted
