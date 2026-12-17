module
public import BHPT.PathCaseMultiplicityPaidExperiment
public import BHPT.PathCaseMultiplicityNumeric
public import BHPT.PinMergeScale

@[expose] public section

/-! Collect the finite charts for endpoint orientation and payment
date. A charge bound for one chart cannot be mistaken for a bound
on all ways to obtain the same physical pair. -/
namespace BHPT.PathCase
open Coins Nibble AtomPrep
variable {S A D : Type} [DecidableEq A]

def hitCharts (J k : Nat) :=
  (labelTuples 2 k).flatMap (fun orient=>(labelTuples (J+1) (2*k)).map (Prod.mk orient))

theorem hit_charts_count (J k : Nat) :
    (hitCharts J k).length=2^k*(J+1)^(2*k) := by
  simp only [hitCharts,List.length_flatMap,List.length_map,label_tuple_count,DegreeLedger.sum_map_const]
  rw [Nat.mul_comm]

theorem pair_chart_charge (H : List (S×Rat)) (nn : ∀ h∈H,0≤h.2)
    (J k : Nat) (q : Rat) (_q0 : 0≤q)
    (hit : S→Bool) (chart : (List (Fin 2)×List (Fin (J+1)))→S→Bool)
    (covers : ∀ h∈H,hit h.1=true→∃ v∈hitCharts J k,chart v h.1=true)
    (cap : ∀ v∈hitCharts J k,weightedEvent H (chart v)≤q^(2*k)) :
    weightedEvent H hit≤(2*(((J+1:Nat):Rat)*q)^2)^k := by
  let I := hitCharts J k
  have dom := weighted_event_mono H nn hit (fun h=>I.any (fun q=>chart q h))
    (fun h hh ok=>List.any_eq_true.mpr (covers h hh ok))
  apply Rat.le_trans dom
  apply Rat.le_trans (weighted_event_union H nn I chart)
  have c := rat_sum_map_le I _ (fun _=>q^(2*k)) cap
  rw [rat_sum_const,hit_charts_count,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_pow,
    Rat.natCast_ofNat] at c
  have pow (x : Rat) (a b : Nat) : (x^a)^b=x^(a*b) := by
    induction b with
    | zero => simp
    | succ b ih => rw [Rat.pow_succ,ih,Nat.mul_add,Nat.mul_one,rat_power_add]
  have e : ((2:Rat)^k*((J+1:Nat):Rat)^(2*k))*q^(2*k)=
      (2*(((J+1:Nat):Rat)*q)^2)^k := by
    rw [rat_power_mul,pow,rat_power_mul]
    grind
  rw [e] at c
  exact c

theorem combined_experiment_overload (H : List (S×Rat)) (nn : ∀ h∈H,0≤h.2)
    (W : List A) (nd : W.Nodup) (I : List D)
    (N : Nat) (N0 : 0<N) (w : W.length≤N^2) (i : I.length≤N^2)
    (M : Rat) (M0 : 0≤M) (big : 16*M^12≤(N:Rat))
    (hit : D→S→A→Bool)
    (joint : ∀ d∈I,∀ X,X.Nodup→X⊆W→X.length=12→
      weightedEvent H (fun z=>X.all (hit d z))≤(M/(N:Rat)^2)^12) :
    weightedEvent H (fun z=>I.any (fun a=>decide (fourthUp N+12≤W.countP (hit a z))))≤1/16 := by
  let h := (N:Rat)^2
  let q := M/h
  have h0 : 0<h := Rat.pow_pos (Rat.natCast_pos.mpr N0)
  have q0 : 0≤q := Rat.mul_nonneg M0 (Rat.le_of_lt (Rat.inv_pos.mpr h0))
  apply fourth_moment_budget N N0 M _ M0 big
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (weighted_event_union H nn I _) (Rat.pow_nonneg Rat.natCast_nonneg))
  rw [←rat_sum_map_scale]
  have sum := rat_sum_map_le I
    (fun a=>(fourthUp N:Rat)^12*weightedEvent H (fun z=>decide (fourthUp N+12≤W.countP (hit a z))))
    (fun _=>(W.length:Rat)^12*q^12)
    (fun a ha=>weighted_repeated_tail H nn W nd 12 (fourthUp N) q q0 (hit a) (joint a ha))
  apply Rat.le_trans sum
  rw [rat_sum_const,←rat_power_mul]
  have w' : (W.length:Rat)≤h := by simpa only [Rat.natCast_pow] using (Rat.natCast_le_natCast.mpr w)
  have i' : (I.length:Rat)≤h := by simpa only [Rat.natCast_pow] using (Rat.natCast_le_natCast.mpr i)
  have up := Rat.mul_le_mul_of_nonneg_right w' q0
  change (W.length:Rat)*q≤h*q at up
  have qeq : h*q=M := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (Rat.ne_of_gt h0)
  rw [qeq] at up
  have pow (x y : Rat) (x0 : 0≤x) (le : x≤y) (k : Nat) : x^k≤y^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Rat.pow_succ,Rat.pow_succ]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left le (Rat.pow_nonneg x0))
        (Rat.mul_le_mul_of_nonneg_right ih (Rat.le_trans x0 le))
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (pow _ _ (Rat.mul_nonneg Rat.natCast_nonneg q0) up 12) Rat.natCast_nonneg)
    (Rat.mul_le_mul_of_nonneg_right i' (Rat.pow_nonneg M0))

theorem ordinary_success_more_than_half (N J : Nat) (N0 : 0<N) (room : 2*J≤N) :
    (1/2:Rat)≤(1-1/(N:Rat))^J := by
  have n := Rat.natCast_pos.mpr N0
  have q0 : 0≤(1:Rat)/(N:Rat) := Rat.mul_nonneg (by decide : (0:Rat)≤1) (Rat.le_of_lt (Rat.inv_pos.mpr n))
  have u : (1:Rat)/(N:Rat)≤1 := by
    apply Rat.le_of_mul_le_mul_right _ n
    rw [Rat.div_mul_cancel (Rat.ne_of_gt n),Rat.one_mul]
    exact Rat.natCast_le_natCast.mpr N0
  have paid : (J:Rat)*(1/(N:Rat))≤1/2 := by
    apply Rat.le_of_mul_le_mul_right _ n
    rw [Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt n),Rat.mul_one]
    have e := Rat.natCast_le_natCast.mpr room
    simp only [Rat.natCast_mul,Rat.natCast_ofNat] at e
    grind
  apply Rat.le_trans _ (AtomPrep.PinMerge.unit_pow_bernoulli _ q0 u J)
  grind

theorem combined_experiment_choice (H : List (S×Rat)) (nn : ∀ h∈H,0≤h.2)
    (W : List A) (nd : W.Nodup) (I : List D)
    (N : Nat) (N0 : 0<N) (w : W.length≤N^2) (i : I.length≤N^2)
    (M : Rat) (M0 : 0≤M) (big : 16*M^12≤(N:Rat))
    (hit : D→S→A→Bool) (ok : S→Bool) (good : (1/16:Rat)<weightedEvent H ok)
    (joint : ∀ d∈I,∀ X,X.Nodup→X⊆W→X.length=12→
      weightedEvent H (fun z=>X.all (hit d z))≤(M/(N:Rat)^2)^12) :
    ∃ z∈H,ok z.1=true ∧ ∀ d∈I,W.countP (hit d z.1)<fourthUp N+12 := by
  let bad := fun z=>I.any (fun d=>decide (fourthUp N+12≤W.countP (hit d z)))
  have tail : weightedEvent H bad≤1/16 :=
    combined_experiment_overload H nn W nd I N N0 w i M M0 big hit joint
  apply Classical.byContradiction
  intro no
  have p := weighted_event_mono H nn ok bad (by
    intro z hz pass
    apply List.any_eq_true.mpr
    apply Classical.byContradiction
    intro none
    exact no ⟨z,hz,pass,fun d hd=>Nat.lt_of_not_ge (fun e=>none ⟨d,hd,decide_eq_true e⟩)⟩)
  exact (Rat.not_lt.mpr (Rat.le_trans p tail)) good

end BHPT.PathCase
