module
public import BHPT.PinMerge
public import BHPT.CoinConditional
public import BHPT.NibblePairCharge

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {m l r : Nat}

private theorem product_constant (A : List α) (s : Rat) :
    (A.map fun _ => s).prod=s^A.length := by
  induction A with
  | nil => simp [Rat.pow_zero]
  | cons a A ih =>
    simp only [List.map_cons,List.prod_cons,ih,List.length_cons,Rat.pow_succ]
    exact Rat.mul_comm _ _

theorem all_survive_mean (A : List (Fin m)) (nd : A.Nodup) (s : Rat) :
    expectation (fun _ => s) (List.finRange m) (fun w => indicator (A.all w))=s^A.length := by
  let W := A.map (fun a => (a,true))
  have proj : W.map Prod.fst=A := by simp [W,List.map_map,Function.comp_def]
  have h := joint_event (fun _ => s) (List.finRange m) W (List.nodup_finRange _) (by rw [proj]; exact nd)
    (fun a _ => List.mem_finRange a)
  have eq : (fun w => indicator (takes W w))=(fun w => indicator (A.all w)) := by
    funext w
    unfold W takes
    rw [List.all_map]
    apply congrArg indicator
    exact List.all_congr rfl (fun a => by
      change validBit (some true) (w a)=w a
      cases w a <;> rfl)
  rw [eq] at h
  rw [h]
  simp only [W,List.map_map,Function.comp_def,prescribedWeight,product_constant]

theorem one_fair_choice (x : Fin m) (b : Bool) :
    expectation (fun _ => (1:Rat)/2) (List.finRange m) (fun w => indicator (w x == b))=(1:Rat)/2 := by
  have h := joint_event (fun _ => (1:Rat)/2) (List.finRange m) [(x,b)] (List.nodup_finRange _)
    (by simp) (fun a _ => List.mem_finRange a)
  have eq : (fun w => indicator (takes [(x,b)] w))=(fun w => indicator (w x == b)) := by
    funext w
    cases b <;> cases h : w x <;> simp [takes,validBit,h]
  rw [eq] at h
  rw [h]
  cases b
  · change (1-1/2)*(1:Rat)=1/2
    rw [Rat.mul_one]
    have c := Rat.mul_inv_cancel (2:Rat) (by decide)
    simp only [Rat.div_def,Rat.one_mul]
    grind
  · change (1/2)*(1:Rat)=1/2
    rw [Rat.mul_one]

theorem bad_run_mean (M : PairedLayers l r m) (s : Rat) (s0 : 0≤s) (s1 : s≤1)
    (x : Fin m) (d : Nat) :
    expectation (fun _ => s) (List.finRange m) (fun w => indicator (badRun M w x d))≤2*s^(d+1) := by
  let R := fixedRuns (List.finRange m) M.clash x d
  have h := union_bound (fun _ => s) (List.finRange m) (fun _ _ => ⟨s0,s1⟩) R (fun A w => A.all w)
  have mean A (a : A∈R) :
      expectation (fun _ => s) (List.finRange m) (fun w => indicator (A.all w))=s^(d+1) := by
    have f := fixed_runs_sound a
    rw [all_survive_mean A (List.nodup_cons.mp f.2.2).2 s,f.1]
  rw [List.map_congr_left mean,rat_sum_const] at h
  change expectation (fun _ => s) (List.finRange m) (fun w => indicator (badRun M w x d))≤_ at h
  have small := fixed_runs_count (List.finRange m) (List.nodup_finRange _) (step := M.clash) M.two_ports x d
  have card : (R.length:Rat)≤2 := Rat.natCast_le_natCast.mpr small
  exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right card (Rat.pow_nonneg s0))

noncomputable def eligibleMean (M : PairedLayers l r m) (s : Rat) (x : Fin m) (d : Nat) : Rat :=
  expectation (fun _ => s) (List.finRange m) (fun w => indicator (eligible M w x d))

theorem eligible_mean_interval (M : PairedLayers l r m) (s : Rat)
    (s0 : 0≤s) (s1 : s≤1) (x : Fin m) (d : Nat) :
    s-2*s^(d+1)≤eligibleMean M s x d ∧ eligibleMean M s x d≤s := by
  have one : expectation (fun _ => s) (List.finRange m) (fun w => indicator (w x))=s := by
    have eq := all_survive_mean [x] (by simp) s
    simpa only [List.all_cons,List.all_nil,Bool.and_true,List.length_singleton,Rat.pow_one] using eq
  have lost := bad_run_mean M s s0 s1 x d
  have before := exp_mono (fun _ => s) (List.finRange m) (fun _ _ => ⟨s0,s1⟩)
    (fun w => indicator (w x)) (fun w => indicator (eligible M w x d)+indicator (badRun M w x d))
    (fun w => by cases h : w x <;> cases J : badRun M w x d <;> simp [eligible,h,J,indicator] <;> grind)
  rw [exp_add,one] at before
  change s≤eligibleMean M s x d+_ at before
  have after := exp_mono (fun _ => s) (List.finRange m) (fun _ _ => ⟨s0,s1⟩)
    (fun w => indicator (eligible M w x d)) (fun w => indicator (w x))
    (fun w => by cases h : w x <;> cases J : badRun M w x d <;> simp [eligible,h,J,indicator] <;> grind)
  rw [one] at after
  exact ⟨by grind,after⟩

/-- The fair class address is allowed to depend on the entire
preceding deletion sample. The fair experiment starts only after that
sample is fixed, so the conditional retention multiplier is exactly 1/2. -/
theorem fixed_fair_selection (M : PairedLayers l r m) (keep : Fin m→Bool) (x : Fin m) (d : Nat) :
    expectation (fun _ => (1:Rat)/2) (List.finRange m) (fun fair => indicator (selected M keep fair x d))=
      ((1:Rat)/2)*indicator (eligible M keep x d) := by
  cases e : eligible M keep x d
  · simp [selected,e,indicator,exp_const]
  · have h := one_fair_choice (rep M keep x) (M.oldClass x)
    simp only [selected,e,Bool.true_and]
    simpa only [indicator,ite_true,Rat.mul_one] using h

noncomputable def mergeProbability (M : PairedLayers l r m) (s : Rat) (x : Fin m) (d : Nat) : Rat :=
  expectation (fun _ => s) (List.finRange m) (fun keep =>
    expectation (fun _ => (1:Rat)/2) (List.finRange m) (fun fair => indicator (selected M keep fair x d)))

theorem actual_merge_interval (M : PairedLayers l r m) (s : Rat)
    (s0 : 0≤s) (s1 : s≤1) (x : Fin m) (d : Nat) :
    ((1:Rat)/2)*(s-2*s^(d+1))≤mergeProbability M s x d ∧
      mergeProbability M s x d≤((1:Rat)/2)*s := by
  have e := funext (fun keep => fixed_fair_selection M keep x d)
  unfold mergeProbability
  rw [e,exp_scale]
  have h := eligible_mean_interval M s s0 s1 x d
  have half : 0≤(1:Rat)/2 := Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (by decide)))
  exact ⟨Rat.mul_le_mul_of_nonneg_left h.1 half,Rat.mul_le_mul_of_nonneg_left h.2 half⟩

end BHPT.AtomPrep.PinMerge
