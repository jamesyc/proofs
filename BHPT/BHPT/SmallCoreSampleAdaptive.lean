module
public import BHPT.SmallCoreSampleFactorial
public import BHPT.SmallCoreForestTail

@[expose] public section

/-! Adaptive ordered factorial bounds over real entered palettes.
Every draw may have a different target set and probability envelope;
no independence across the selected positions is assumed. -/
namespace BHPT.SmallCore.SampleFactorial
open Coins ForestRun

structure SampleRead (w : Nat) where
  targets : List (Fin w)
  weight : Rat
  rate : Rat
  weight0 : 0≤weight
  weight1 : weight≤1
  rate0 : 0≤rate

def SampleRead.hit (g : SampleRead w) (a : Fin w) : Rat :=
  if a∈g.targets then g.weight else 0

theorem SampleRead.hit_range (g : SampleRead w) (a : Fin w) :
    0≤g.hit a ∧ g.hit a≤1 := by
  unfold SampleRead.hit
  split
  · exact ⟨g.weight0,g.weight1⟩
  · decide

def realized : List (SampleRead w)→List (Fin w)→List Rat
  | g::G,a::A => g.hit a::realized G A
  | _,_ => []

def forecast (L : List (SampleRead w)) : List Rat := L.map fun g => g.weight*g.rate

theorem realized_range (L : List (SampleRead w)) (tr : List (Fin w)) :
    ∀ a∈realized L tr,0≤a ∧ a≤1 := by
  induction L generalizing tr with
  | nil => simp [realized]
  | cons g L ih =>
    cases tr with
    | nil => simp [realized]
    | cons x tr =>
      intro a hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact g.hit_range x
      · exact ih _ _ hm

theorem forecast_nonneg (L : List (SampleRead w)) : ∀ x∈forecast L,0≤x := by
  intro x h
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp h
  exact Rat.mul_nonneg g.weight0 g.rate0

/-- Conditional bounds are checked on every actual entered palette,
after reading the earlier choices, and use its own cardinality. -/
def boundedReads : {n : Nat}→ForestRun w n→List (SampleRead w)→Prop
  | _,.finished,[] => True
  | _,.draw A _ _ next,g::L => forestHitMass A g.targets≤g.rate ∧ ∀ a,(boundedReads (next a) L)
  | _,_,_ => False

theorem mean_add (R : ForestRun w n) (f g : List (Fin w)→Rat) :
    R.mean (fun tr => f tr+g tr)=R.mean f+R.mean g := by
  induction R generalizing f g with
  | finished => rfl
  | draw A pos nd next ih =>
    simp only [ForestRun.mean,ih,forestAverage_add]

theorem entered_moment (R : ForestRun w n) (L : List (SampleRead w)) (can : boundedReads R L)
    (k : Nat) : R.mean (fun tr => moment (realized L tr) k)≤moment (forecast L) k := by
  induction R generalizing L k with
  | finished =>
    cases L with
    | nil => exact Rat.le_refl
    | cons g L => exact False.elim can
  | @draw n A pos nd next ih =>
    cases L with
    | nil => exact False.elim can
    | cons g L =>
      change forestHitMass A g.targets≤g.rate ∧ ∀ z,boundedReads (next z) L at can
      cases k with
      | zero => simp only [moment_zero,ForestRun.mean_const]; exact Rat.le_refl
      | succ k =>
        let U := moment (forecast L) (k+1)
        let V := moment (forecast L) k
        let j := ((k+1:Nat):Rat)
        have j0 : 0≤j := Rat.natCast_nonneg
        have V0 := moment_nonneg _ (forecast_nonneg L) k
        have const : 0≤j*V := Rat.mul_nonneg j0 V0
        have each (z : {a : Fin w // a∈A}) :
            (next z).mean (fun tr => moment (realized (g::L) (z.val::tr)) (k+1))≤
              U+(j*V)*g.hit z.val := by
          have expand : (fun tr => moment (realized (g::L) (z.val::tr)) (k+1)) =
              (fun tr => moment (realized L tr) (k+1)+(j*g.hit z.val)*moment (realized L tr) k) :=
            rfl
          rw [expand,mean_add,ForestRun.mean_scale]
          have h := ih z L (can.2 z) (k+1)
          have t := Rat.mul_le_mul_of_nonneg_left (ih z L (can.2 z) k)
            (Rat.mul_nonneg j0 (g.hit_range z.val).1)
          change _≤U+(j*V)*g.hit z.val
          change _≤U at h
          change _≤j*g.hit z.val*V at t
          grind
        have sweep := forestAverage_mono A.attach _ _ (fun z _ => each z)
        have sweep' : (ForestRun.draw A pos nd next).mean (fun tr => moment (realized (g::L) tr) (k+1))≤
            forestAverage A.attach (fun z => U+(j*V)*g.hit z.val) := sweep
        rw [forestAverage_project A (fun z => U+(j*V)*g.hit z),forestAverage_add,
          forestAverage_const A pos,forestAverage_scale] at sweep'
        have hm : forestAverage A g.hit=g.weight*forestHitMass A g.targets :=
          forestAverage_hit _ _ _
        rw [hm] at sweep'
        have fee := Rat.mul_le_mul_of_nonneg_left can.1 (Rat.mul_nonneg const g.weight0)
        change _≤U+j*(g.weight*g.rate)*V
        grind

theorem sample_upper_tail (R : ForestRun w n) (L : List (SampleRead w)) (can : boundedReads R L)
    (k : Nat) (s limit : Rat) (s0 : 0≤s) (threshold : s+(k:Rat)≤limit) :
    s^k * R.mean (fun tr => indicator (decide (limit≤(realized L tr).sum)))≤(forecast L).sum^k := by
  rw [←ForestRun.mean_scale]
  have block := ForestRun.mean_mono R
    (fun tr => s^k*indicator (decide (limit≤(realized L tr).sum)))
    (fun tr => moment (realized L tr) k) (by
      intro tr _
      by_cases h : limit≤(realized L tr).sum
      · simp only [indicator,decide_eq_true h,ite_true,Rat.mul_one]
        exact mass_power_lower _ (realized_range L tr) k s s0 (Rat.le_trans threshold h)
      · simp only [indicator,decide_eq_false h,Bool.false_eq_true,ite_false,Rat.mul_zero]
        exact moment_nonneg _ (fun x hx => (realized_range L tr x hx).1) k)
  exact Rat.le_trans block (Rat.le_trans (entered_moment R L can k) (mass_power_upper _ (forecast_nonneg L) k))

/-- Charge only the actual masked part of the target, not the full
target, at a draw all of whose offered labels lie in that mask. -/
theorem masked_hit_envelope (A Y : List (Fin w)) (M : Fin w→Bool) (ad : A.Nodup)
    (mask : ∀ x∈A,M x=true) (floor : Nat) (floor0 : 0<floor) (atLeast : floor≤A.length) :
    forestHitMass A Y≤(((Y.filter M).length:Nat):Rat)/(floor:Rat) := by
  have filter : A.filter (fun x => decide (x∈Y))=
      A.filter (fun x => decide (x∈Y.filter M)) := by
    apply List.filter_congr
    intro x m
    by_cases h : x∈Y
    · have h' := List.mem_filter.mpr ⟨h,mask x m⟩
      simp [h,h']
    · have h' : x∉Y.filter M := fun yes => h (List.mem_filter.mp yes).1
      simp [h,h']
  have eq : forestHitMass A Y=forestHitMass A (Y.filter M) := by unfold forestHitMass; rw [filter]
  rw [eq]
  exact forestHitMass_bound A (Y.filter M) ad floor floor0 atLeast

end BHPT.SmallCore.SampleFactorial
