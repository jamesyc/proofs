module
public import BHPT.SmallCoreForestPay
public import BHPT.InfluenceCauchy

@[expose] public section

/-! Finite uniform draws over actual distinct offered labels. The
normal form avoids assigning dummy probability to an illegal label. -/
namespace BHPT.SmallCore

open Coins Nibble
variable {α : Type}

def forestAverage (A : List α) (f : α→Rat) : Rat :=
  (A.map f).sum / (A.length:Rat)

theorem forestAverage_const (A : List α) (nonempty : 0<A.length) (c : Rat) :
    forestAverage A (fun _ => c)=c := by
  have ne : (A.length:Rat)≠0 := Rat.ne_of_gt (Rat.natCast_pos.mpr nonempty)
  unfold forestAverage
  rw [rat_sum_const,Rat.div_def]
  calc
    (A.length:Rat)*c*(A.length:Rat)⁻¹ = c*((A.length:Rat)*(A.length:Rat)⁻¹) := by grind
    _=c := by rw [Rat.mul_inv_cancel _ ne,Rat.mul_one]

theorem forestAverage_mono (A : List α) (f g : α→Rat) (h : ∀ x∈A, f x≤g x) :
    forestAverage A f≤forestAverage A g := by
  unfold forestAverage
  rw [Rat.div_def,Rat.div_def]
  have h0 : (0:Rat)≤(A.length:Rat)⁻¹ := by
    cases A with
    | nil => change (0:Rat)≤(0:Rat)⁻¹; decide +kernel
    | cons a A =>
      exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by simp)))
  exact Rat.mul_le_mul_of_nonneg_right (rat_sum_map_le A f g h) h0

theorem forestAverage_scale (A : List α) (f : α→Rat) (c : Rat) :
    forestAverage A (fun x => c*f x)=c*forestAverage A f := by
  unfold forestAverage
  rw [rat_sum_map_scale,Rat.div_def,Rat.div_def,Rat.mul_assoc]

theorem forestAverage_add (A : List α) (f g : α→Rat) :
    forestAverage A (fun x => f x+g x)=forestAverage A f+forestAverage A g := by
  unfold forestAverage
  rw [rat_sum_map_add,Rat.div_def,Rat.div_def,Rat.div_def,Rat.add_mul]

theorem forestAverage_project (A : List α) (f : α→Rat) :
    forestAverage A.attach (fun a => f a.val)=forestAverage A f := by
  unfold forestAverage
  change (A.attach.map (f ∘ Subtype.val)).sum / (A.attach.length:Rat) =
    (A.map f).sum / (A.length:Rat)
  rw [←List.map_map,List.attach_map_subtype_val,List.length_attach]

private theorem inv_nat_mono {a b : Nat} (pos : 0<a) (ab : a≤b) :
    (b:Rat)⁻¹≤(a:Rat)⁻¹ := by
  have ap : (0:Rat)<(a:Rat) := Rat.natCast_pos.mpr pos
  have bp : (0:Rat)<(b:Rat) := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le pos ab)
  have ca := Rat.inv_mul_cancel (a:Rat) (Rat.ne_of_gt ap)
  have cb := Rat.inv_mul_cancel (b:Rat) (Rat.ne_of_gt bp)
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos ap bp)
  have ae : ((b:Rat)⁻¹)*((a:Rat)*(b:Rat))=(a:Rat) := by grind
  have be : ((a:Rat)⁻¹)*((a:Rat)*(b:Rat))=(b:Rat) := by grind
  rw [ae,be]
  exact Rat.natCast_le_natCast.mpr ab

/-- Normalized probability of selecting a member of an absolute list.
The draws themselves are distinct, but the forbidden list may repeat. -/
def forestHitMass (A B : List (Fin w)) : Rat :=
  (((A.filter (fun a => decide (a∈B))).length:Nat):Rat)/(A.length:Rat)

theorem forestHitMass_bound (A B : List (Fin w)) (nd : A.Nodup)
    (floor : Nat) (positive : 0<floor) (size : floor≤A.length) :
    forestHitMass A B ≤ (B.length:Rat)/(floor:Rat) := by
  let L := A.filter (fun a => decide (a∈B))
  have lnd : L.Nodup := nd.filter _
  have b : L.length≤B.length := lnd.length_le_of_subset
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  have inv0 : 0≤(A.length:Rat)⁻¹ :=
    Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le positive size)))
  have cap : (L.length:Rat)≤(B.length:Rat) := Rat.natCast_le_natCast.mpr b
  have rest : 0≤(B.length:Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le B.length)
  unfold forestHitMass
  rw [Rat.div_def,Rat.div_def]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right cap inv0)
    (Rat.mul_le_mul_of_nonneg_left (inv_nat_mono positive size) rest)

theorem forestAverage_hit (A B : List (Fin w)) (c : Rat) :
    forestAverage A (fun a => if a∈B then c else 0)=c*forestHitMass A B := by
  unfold forestAverage forestHitMass
  have hit := sum_filter_as_ite A (fun a => decide (a∈B)) (fun _ => c)
  simp only [decide_eq_true_eq] at hit
  rw [←hit,rat_sum_const,Rat.div_def,Rat.div_def]
  grind

/-- At a weighted step, no independence claim is needed across histories.
This identity is valid separately at each entered choice list. -/
theorem forestAverage_multiplier (A B : List (Fin w)) (pos : 0<A.length) (f : Rat) :
    forestAverage A (fun a => if a∈B then f else 1)=1+(f-1)*forestHitMass A B := by
  have pointwise : (fun a : Fin w => if a∈B then f else 1) =
      (fun a => 1+(if a∈B then f-1 else 0)) := by
    funext a
    split <;> grind
  rw [pointwise,forestAverage_add,forestAverage_const A pos,forestAverage_hit]

/-- A finite draw tree has no probability atoms for invalid choices:
every continuation is indexed by membership in the actual palette. -/
inductive ForestRun (w : Nat) : Nat→Type where
  | finished : ForestRun w 0
  | draw {n} (A : List (Fin w)) (positive : 0<A.length) (nodup : A.Nodup)
      (next : {a : Fin w // a∈A} → ForestRun w n) : ForestRun w (n+1)

namespace ForestRun

def mean : {n : Nat} → ForestRun w n → (List (Fin w) → Rat) → Rat
  | _, .finished, f => f []
  | _, .draw A _ _ next, f =>
    forestAverage A.attach (fun a => (next a).mean (fun trace => f (a.val::trace)))

def enough (floor : Nat) : {n : Nat} → ForestRun w n → Prop
  | _, .finished => True
  | _, .draw A _ _ next => floor≤A.length ∧ ∀ a, (next a).enough floor

theorem mean_const (R : ForestRun w n) (c : Rat) :
    R.mean (fun _ => c)=c := by
  induction R with
  | finished => rfl
  | draw A pos nd next ih =>
    simp only [mean,ih]
    exact forestAverage_const A.attach (by simpa only [List.length_attach] using pos) c

theorem mean_scale (R : ForestRun w n) (f : List (Fin w)→Rat) (c : Rat) :
    R.mean (fun tr => c*f tr)=c*R.mean f := by
  induction R generalizing f with
  | finished => rfl
  | draw A pos nd next ih =>
    simp only [mean,ih,forestAverage_scale]

/-- A tail test is bounded only on genuinely reachable trace branches. -/
inductive Reached : {n : Nat} → ForestRun w n → List (Fin w) → Prop where
  | finish : Reached .finished []
  | step {n : Nat} {A : List (Fin w)} {pos : 0<A.length} {nd : A.Nodup}
      {next : {a : Fin w // a∈A} → ForestRun w n} {a : {a : Fin w // a∈A}}
      {tr : List (Fin w)} : Reached (next a) tr → Reached (.draw A pos nd next) (a.val::tr)

theorem mean_mono (R : ForestRun w n) (f g : List (Fin w)→Rat)
    (h : ∀ tr, Reached R tr → f tr≤g tr) : R.mean f≤R.mean g := by
  induction R generalizing f g with
  | finished => exact h [] .finish
  | draw A pos nd next ih =>
    simp only [mean]
    apply forestAverage_mono
    intro a _
    exact ih a _ _ (fun tr hr => h (a.val::tr) (.step hr))

end ForestRun
end BHPT.SmallCore
