module
public import BHPT.SmallCoreForestSelect

@[expose] public section

/-! One-sided second moment for the weighted forest contacts.
Subtract a deterministic *upper* conditional mean, not the exact
history-dependent mean. The positive-part square is enough. -/
namespace BHPT.SmallCore
namespace ForestRun

open Coins

def positivePart (x : Rat) : Rat := if 0≤x then x else 0
def positiveSquare (x : Rat) : Rat := positivePart x * positivePart x

theorem positivePart_nonneg (x : Rat) : 0≤positivePart x := by
  unfold positivePart
  split <;> grind

theorem positiveSquare_nonneg (x : Rat) : 0≤positiveSquare x :=
  Rat.mul_nonneg (positivePart_nonneg x) (positivePart_nonneg x)

theorem positiveSquare_step (x y : Rat) :
    positiveSquare (x+y)≤positiveSquare x+2*positivePart x*y+y*y := by
  unfold positiveSquare positivePart
  by_cases ux : 0≤x <;> by_cases uxy : 0≤x+y
  · simp only [ite_eq_left ux,ite_eq_left uxy]
    grind
  · have square := Rat.mul_nonneg (show 0≤-(x+y) by grind) (show 0≤-(x+y) by grind)
    simp only [ite_eq_left ux,ite_eq_right uxy]
    grind
  · have e : 0≤y := by grind
    have f : x+y≤y := by grind
    have sq := RatBounds.square_mono uxy f
    simp only [ite_eq_right ux,ite_eq_left uxy,Rat.zero_mul,Rat.mul_zero,Rat.zero_add]
    exact sq
  · have ysq : 0≤y*y := by
      by_cases hy : 0≤y
      · exact Rat.mul_nonneg hy hy
      · have hn := Rat.mul_nonneg (show 0≤-y by grind) (show 0≤-y by grind)
        grind
    simp only [ite_eq_right ux,ite_eq_right uxy,Rat.zero_mul,Rat.mul_zero,Rat.zero_add]
    exact ysq

private theorem average_shift {α : Type} (A : List α) (pos : 0<A.length)
    (Y : α→Rat) (drift : forestAverage A Y≤0) (x : Rat) :
    forestAverage A (fun a => positiveSquare (x+Y a)) ≤
      positiveSquare x+forestAverage A (fun a => Y a * Y a) := by
  have step := forestAverage_mono A _ _ (fun a _ => positiveSquare_step x (Y a))
  rw [forestAverage_add,forestAverage_add,forestAverage_const A pos,forestAverage_scale] at step
  have nonneg := Rat.mul_nonneg (by decide : (0:Rat)≤2) (positivePart_nonneg x)
  have cut := Rat.mul_le_mul_of_nonneg_left drift nonneg
  grind

def oneHit (B : List (Fin w)) (b : Nat) (a : Fin w) : Rat := if a∈B then b else 0

theorem average_hit_drift (A B : List (Fin w)) (b : Nat) (β : Rat)
    (pos : 0<A.length) (p : forestHitMass A B≤β) :
    forestAverage A (fun a => oneHit B b a-β*(b:Rat))≤0 := by
  have hit : forestAverage A (oneHit B b)=(b:Rat)*forestHitMass A B := forestAverage_hit A B _
  have pointwise : (fun a => oneHit B b a-β*(b:Rat)) =
      (fun a => oneHit B b a+ -(β*(b:Rat))) := by funext a; grind
  rw [pointwise,forestAverage_add,forestAverage_const A pos,hit]
  have h := Rat.mul_le_mul_of_nonneg_left p (show 0≤(b:Rat) from Rat.natCast_nonneg)
  grind

theorem average_hit_second (A B : List (Fin w)) (b : Nat) (β : Rat)
    (pos : 0<A.length) (β0 : 0≤β) (β1 : β≤1) (p : forestHitMass A B≤β) :
    forestAverage A (fun a => (oneHit B b a-β*(b:Rat))*(oneHit B b a-β*(b:Rat)))≤
      2*β*(b:Rat)*(b:Rat) := by
  let c := β*(b:Rat)
  have b0 : (0:Rat)≤(b:Rat) := Rat.natCast_nonneg
  have c0 := Rat.mul_nonneg β0 b0
  have hb : c≤(b:Rat) := by
    have h := Rat.mul_le_mul_of_nonneg_right β1 b0
    simpa only [Rat.one_mul] using h
  have hcc : c*c≤β*(b:Rat)*(b:Rat) := Rat.mul_le_mul_of_nonneg_left hb (show 0≤c from c0)
  have over := forestAverage_mono A (fun a => (oneHit B b a-c)*(oneHit B b a-c))
      (fun a => (if a∈B then (b:Rat)*(b:Rat) else 0)+c*c) (fun a _ => by
        unfold oneHit
        split
        · have s := Rat.mul_nonneg b0 (show 0≤c from c0)
          grind
        · grind)
  rw [forestAverage_add,forestAverage_const A pos,forestAverage_hit] at over
  have spend := Rat.mul_le_mul_of_nonneg_left p (Rat.mul_nonneg b0 b0)
  change forestAverage A (fun a => (oneHit B b a-c)*(oneHit B b a-c))≤_
  grind

/-- A history-dependent draw law with a uniform single-contact cap β
has a one-sided second moment controlled by the stock of original
contact weights, each at most M. -/
theorem weighted_positive_second (R : ForestRun w n) (B : List (Fin w)) (W : List Nat)
    (weights : W.length=n) (floor : Nat) (floorPos : 0<floor) (size : R.enough floor)
    (β : Rat) (β0 : 0≤β) (β1 : β≤1) (single : (B.length:Rat)/(floor:Rat)≤β)
    (M : Nat) (top : ∀ b∈W, b≤M) (x : Rat) :
    R.mean (fun tr => positiveSquare (x+(weightedHits B W tr:Rat)-β*(W.sum:Rat)))≤
      positiveSquare x+2*β*(M:Rat)*(W.sum:Rat) := by
  induction R generalizing W x with
  | finished =>
    have e : W=[] := List.length_eq_zero_iff.mp weights
    subst W
    simp [mean,weightedHits,Rat.add_zero,show x-0=x by grind]
  | @draw n A pos nd next ih =>
    rcases W with _ | ⟨b,L⟩
    · simp at weights
    have len : L.length=n := by simpa only [List.length_cons,Nat.succ.injEq] using weights
    let Y (a : Fin w) := oneHit B b a-β*(b:Rat)
    let reserve := 2*β*(M:Rat)*(L.sum:Rat)
    have tailTop : ∀ d∈L,d≤M := fun d hd => top d (List.mem_cons_of_mem _ hd)
    have expand (a : Fin w) (tr : List (Fin w)) :
        x+(weightedHits B (b::L) (a::tr):Rat)-β*((b::L).sum:Rat)=
          (x+Y a)+(weightedHits B L tr:Rat)-β*(L.sum:Rat) := by
      change x+(((if a∈B then b else 0)+weightedHits B L tr:Nat):Rat)-β*((b::L).sum:Rat)=_
      unfold Y oneHit
      simp only [List.sum_cons,Rat.natCast_add]
      by_cases h : a∈B <;> simp [h] <;> grind
    have pass : (ForestRun.draw A pos nd next).mean
        (fun tr => positiveSquare (x+(weightedHits B (b::L) tr:Rat)-β*((b::L).sum:Rat)))≤
        forestAverage A.attach (fun a => positiveSquare (x+Y a.val)+reserve) := by
      simp only [mean,expand]
      exact forestAverage_mono A.attach _ _
        (fun a _ => ih a L len (size.2 a) tailTop (x+Y a.val))
    rw [forestAverage_project A (fun a => positiveSquare (x+Y a)+reserve),
      forestAverage_add,forestAverage_const A pos] at pass
    have rate := Rat.le_trans (forestHitMass_bound A B nd floor floorPos size.1) single
    have drift := average_hit_drift A B b β pos rate
    have step := average_shift A pos Y drift x
    have spread := average_hit_second A B b β pos β0 β1 rate
    have hbm := Rat.natCast_le_natCast.mpr (top b List.mem_cons_self)
    have cost := Rat.mul_le_mul_of_nonneg_right hbm (show 0≤2*β*(b:Rat) from
      Rat.mul_nonneg (Rat.mul_nonneg (by decide) β0) Rat.natCast_nonneg)
    simp only [List.sum_cons,Rat.natCast_add]
    change forestAverage A (fun a => Y a*Y a)≤_ at spread
    dsimp [reserve] at pass
    grind

/-- The bad contact probability is at most the variance budget divided
by the squared excess above the allowed cumulative drift. -/
theorem weighted_second_tail (R : ForestRun w n) (B : List (Fin w)) (W : List Nat)
    (weights : W.length=n) (floor : Nat) (floorPos : 0<floor) (size : R.enough floor)
    (β : Rat) (β0 : 0≤β) (β1 : β≤1) (single : (B.length:Rat)/(floor:Rat)≤β)
    (M : Nat) (top : ∀ b∈W, b≤M) (limit : Nat)
    (slack : 0≤(limit:Rat)-β*(W.sum:Rat)) :
    ((limit:Rat)-β*(W.sum:Rat))*((limit:Rat)-β*(W.sum:Rat)) *
      R.mean (fun tr => indicator (decide (limit≤weightedHits B W tr))) ≤
      2*β*(M:Rat)*(W.sum:Rat) := by
  rw [←mean_scale]
  let t := (limit:Rat)-β*(W.sum:Rat)
  have compare := mean_mono R
    (fun tr => t*t*indicator (decide (limit≤weightedHits B W tr)))
    (fun tr => positiveSquare (0+(weightedHits B W tr:Rat)-β*(W.sum:Rat))) (by
      intro tr _
      by_cases h : limit≤weightedHits B W tr
      · have c := Rat.natCast_le_natCast.mpr h
        have d : t≤(weightedHits B W tr:Rat)-β*(W.sum:Rat) := by dsimp [t]; grind
        have sq := RatBounds.square_mono (show 0≤t from slack) d
        have nn : 0≤(weightedHits B W tr:Rat)-β*(W.sum:Rat) := Rat.le_trans slack d
        rw [show decide (limit≤weightedHits B W tr)=true by exact decide_eq_true h,
          show indicator true=1 by rfl,Rat.mul_one,Rat.zero_add,positiveSquare,positivePart,ite_eq_left nn]
        exact sq
      · simpa [indicator,h] using
          positiveSquare_nonneg (0+(weightedHits B W tr:Rat)-β*(W.sum:Rat)))
  have bound := weighted_positive_second R B W weights floor floorPos size β β0 β1 single M top 0
  have zero : positiveSquare 0=0 := by decide +kernel
  rw [zero,Rat.zero_add] at bound
  exact Rat.le_trans compare bound

end ForestRun
end BHPT.SmallCore
