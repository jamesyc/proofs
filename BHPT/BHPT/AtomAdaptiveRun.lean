module
public import BHPT.AtomAdaptiveStage

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble
variable {v : Nat} {p s : Rat}

/-- Finite expectation over the actual chronology of anchor images.
The sampled continuation is indexed by the newly realized label. -/
def adaptiveMean : List (AnchorStage v p s)→Trace v→(Int→List Rat→Rat)→Rat
  | [],_,F => F 0 []
  | A::L,h,F => anchorSum fun x => A.reveal.mass h x *
      adaptiveMean L (x::h) (fun j U => F (A.jump h x+j) (A.credit h::U))

inductive AdaptiveReach : List (AnchorStage v p s)→Trace v→Int→List Rat→Prop
  | none {h : Trace v} : AdaptiveReach [] h 0 []
  | step {A : AnchorStage v p s} {L : List (AnchorStage v p s)} {h : Trace v} {x : Fin v}
      {j : Int} {U : List Rat} :
      0<A.reveal.mass h x→AdaptiveReach L (x::h) j U→
      AdaptiveReach (A::L) h (A.jump h x+j) (A.credit h::U)

theorem adaptive_credit_nonneg (s0 : 0≤s) {L : List (AnchorStage v p s)} {h : Trace v}
    {j : Int} {U : List Rat} (r : AdaptiveReach L h j U) : ∀ c∈U,0≤c := by
  induction r with
  | none => simp
  | @step A L h x j U prob rest ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact A.credit0 s0 h
    · exact ih c hc

theorem adaptive_mean_scale (A : List (AnchorStage v p s)) (h : Trace v)
    (f : Int→List Rat→Rat) (c : Rat) :
    adaptiveMean A h (fun j U => c*f j U)=c*adaptiveMean A h f := by
  induction A generalizing h f with
  | nil => rfl
  | cons a A ih =>
    simp only [adaptiveMean,ih,anchorSum,←rat_sum_map_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    grind

theorem adaptive_mean_mono (A : List (AnchorStage v p s)) (h : Trace v)
    (f g : Int→List Rat→Rat) (le : ∀ j U,AdaptiveReach A h j U→f j U≤g j U) :
    adaptiveMean A h f≤adaptiveMean A h g := by
  induction A generalizing h f g with
  | nil => exact le 0 [] .none
  | cons a A ih =>
    unfold adaptiveMean anchorSum
    apply rat_sum_map_le
    intro x _
    by_cases z : a.reveal.mass h x=0
    · rw [z,Rat.zero_mul,Rat.zero_mul]
      exact Rat.le_refl
    · have v0 := a.reveal.nonneg h x
      have v1 : 0<a.reveal.mass h x := by grind
      have e := ih (x::h) _ _ (fun j U r => le _ _ (AdaptiveReach.step v1 r))
      exact Rat.mul_le_mul_of_nonneg_left e v0

def creditPrice (U : List Rat) : Rat := (U.map fun c => 1+c).prod

def scaledAnchorMoment (s : Rat) (t : Int) (U : List Rat) : Rat :=
  (1+s)^t/(creditPrice U)

theorem scaled_moment_cons (s : Rat) (s0 : 0≤s) (i j : Int) (f : Rat) (U : List Rat) :
    scaledAnchorMoment s (i+j) (f::U)=
      ((1+s)^i/(1+f))*scaledAnchorMoment s j U := by
  unfold scaledAnchorMoment creditPrice
  have ne : (1+s:Rat)≠0 := by grind
  simp only [Rat.zpow_add ne,List.map_cons,List.prod_cons,Rat.div_def,Rat.inv_mul_rev]
  grind

/-- A single predictable-variance credit along every realized
branch is enough. No deterministic upper bound on the sum of
per-level maximum variances is used. -/
theorem adaptive_scaled_moment (A : List (AnchorStage v p s)) (h : Trace v) (s0 : 0≤s) :
    adaptiveMean A h (scaledAnchorMoment s)≤1 := by
  induction A generalizing h with
  | nil =>
    change (1+s)^(0:Int)/(1:Rat)≤1
    rw [Rat.zpow_zero,Rat.div_def,Rat.mul_inv_cancel _ (by decide : (1:Rat)≠0)]
    exact Rat.le_refl
  | cons a A ih =>
    have s' : 0<(1+s:Rat) := by grind
    let f := a.price h
    have fp := a.price_pos s0 h
    have coefficient (x : Fin v) : 0≤(1+s)^a.jump h x/f :=
      Rat.mul_nonneg (Rat.le_of_lt (Rat.zpow_pos s')) (Rat.le_of_lt (Rat.inv_pos.mpr fp))
    have E (x : Fin v) :
        adaptiveMean A (x::h)
          (fun j U => scaledAnchorMoment s (a.jump h x+j) (a.credit h::U)) =
        ((1+s)^a.jump h x/f)*adaptiveMean A (x::h) (scaledAnchorMoment s) := by
      simp only [scaled_moment_cons s s0,adaptive_mean_scale]
      rfl
    unfold adaptiveMean anchorSum
    have b := rat_sum_map_le (List.finRange v)
      (fun x => a.reveal.mass h x*
        adaptiveMean A (x::h) (fun j U => scaledAnchorMoment s (a.jump h x+j) (a.credit h::U)))
      (fun x => f⁻¹*(a.reveal.mass h x*(1+s)^a.jump h x))
      (fun x _ => by
        rw [E]
        have w := Rat.mul_le_mul_of_nonneg_left (ih (x::h)) (coefficient x)
        rw [Rat.mul_one] at w
        have e := Rat.mul_le_mul_of_nonneg_left w (a.reveal.nonneg h x)
        simp only [Rat.div_def] at e
        exact Rat.le_trans e (by grind))
    rw [rat_sum_map_scale] at b
    have w := Rat.mul_le_mul_of_nonneg_left (a.moment_bound s0 h)
      (Rat.le_of_lt (Rat.inv_pos.mpr fp))
    change f⁻¹*anchorSum (fun x => a.reveal.mass h x*(1+s)^a.jump h x)≤f⁻¹*f at w
    rw [Rat.inv_mul_cancel f (Rat.ne_of_gt fp)] at w
    exact Rat.le_trans b w

theorem credit_price_positive (U : List Rat) (nn : ∀ c∈U,0≤c) : 0<creditPrice U := by
  induction U with
  | nil => change (0:Rat)<1; decide
  | cons c U ih =>
    change 0<(1+c)*creditPrice U
    have p := nn c (by simp)
    exact Rat.mul_pos (by grind) (ih (fun d hd => nn d (List.mem_cons_of_mem _ hd)))

theorem credit_price_bound (U : List Rat) (nn : ∀ c∈U,0≤c) (tiny : U.sum≤1) :
    (1-U.sum)*creditPrice U≤1 := by
  induction U with
  | nil => change ((1:Rat)-0)*1≤1; grind
  | cons c U ih =>
    have c0 := nn c (by simp)
    have u0 := sum_nonneg U id (fun d hd => nn d (List.mem_cons_of_mem _ hd))
    simp only [List.map_id_fun] at u0
    change 0≤U.sum at u0
    change c+U.sum≤1 at tiny
    have e := ih (fun d hd => nn d (List.mem_cons_of_mem _ hd)) (by grind)
    have f : (1-(c+U.sum))*(1+c)≤1-U.sum := by
      have q := Rat.mul_nonneg c0 (Rat.add_nonneg c0 u0)
      have eq : (1-U.sum)-(1-(c+U.sum))*(1+c)=c*(c+U.sum) := by grind
      exact (Rat.le_iff_sub_nonneg _ _).mpr (eq.symm ▸ q)
    change (1-(c+U.sum))*((1+c)*creditPrice U)≤1
    rw [←Rat.mul_assoc]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right f
      (Rat.le_of_lt (credit_price_positive U (fun d hd => nn d (List.mem_cons_of_mem _ hd))))) e

theorem credit_price_two (U : List Rat) (nn : ∀ c∈U,0≤c) (tiny : U.sum≤1/2) :
    creditPrice U≤2 := by
  have e := credit_price_bound U nn (by grind)
  have a : (1:Rat)/2≤1-U.sum := by grind
  have b := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt (credit_price_positive U nn))
  grind

/-- Finite, multiway, predictable-variance tail bound for actual
anchor and predecessor exposure. Only paths of positive mass need
to obey the cumulative allowance, so stopped hazard estimates can
supply it without an independence assumption on images. -/
theorem adaptive_anchor_tail (A : List (AnchorStage v p s)) (h : Trace v) (s0 : 0≤s)
    (budget : ∀ j U,AdaptiveReach A h j U→U.sum≤1/2) (t : Int) :
    (1+s)^t*adaptiveMean A h (fun j _ => indicator (decide (t≤j)))≤2 := by
  let q : Rat := 1+s
  have q0 : 0<q := by dsimp [q]; grind
  have e := adaptive_mean_mono A h
    (fun j _ => q^t*indicator (decide (t≤j)))
    (fun j U => 2*scaledAnchorMoment s j U) (fun j U r => by
      have nn := adaptive_credit_nonneg s0 r
      have pos := credit_price_positive U nn
      by_cases ht : t≤j
      · simp only [indicator,decide_eq_true_eq,ite_eq_left ht,Rat.mul_one]
        have p2 := credit_price_two U nn (budget j U r)
        have a := Martingale.int_power_mono s s0 ht
        have b := Rat.mul_le_mul_of_nonneg_left p2 (Rat.le_of_lt (Rat.zpow_pos (n := t) q0))
        have c := Rat.mul_le_mul_of_nonneg_left a (by decide : (0:Rat)≤2)
        rw [Rat.mul_comm (q^t) 2] at b
        have d := Rat.le_trans b c
        have z := Rat.mul_le_mul_of_nonneg_right d (Rat.le_of_lt (Rat.inv_pos.mpr pos))
        rw [Rat.mul_assoc (q^t) (creditPrice U) _,Rat.mul_inv_cancel _ (Rat.ne_of_gt pos),Rat.mul_one] at z
        simpa only [scaledAnchorMoment,Rat.div_def,Rat.mul_assoc] using z
      · simp only [indicator,decide_eq_true_eq,ite_eq_right ht,Rat.mul_zero]
        exact Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt (Rat.zpow_pos q0))
          (Rat.le_of_lt (Rat.inv_pos.mpr pos))))
  rw [adaptive_mean_scale A h (fun j _ => indicator (decide (t≤j))) (q^t),
    adaptive_mean_scale A h (scaledAnchorMoment s) 2] at e
  exact Rat.le_trans e (by
    have h := Rat.mul_le_mul_of_nonneg_left (adaptive_scaled_moment A h s0) (by decide : (0:Rat)≤2)
    rwa [Rat.mul_one] at h)

end BHPT.AtomPrep
