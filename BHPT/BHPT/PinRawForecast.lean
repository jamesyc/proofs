module
public import BHPT.PinForecast

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {l r m : Nat}

theorem repeated_test_count (k : Nat) (E : List (Line l r)) (w : Line l r→Rat)
    (test : Line l r→Bool) :
    ((repeated k E w).filter test).length=
      ((E.filter test).map (fun e => copiesAt k (w e))).sum := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    cases t : test e <;>
      simp only [repeated,List.flatMap_cons,List.filter_append,List.length_append,
        List.filter_replicate,List.filter_cons,t,Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.sum_cons,
        List.length_nil,List.length_replicate,Nat.zero_add] at ih ⊢ <;> rw [ih]

theorem protected_plan_size {n : Nat} {E : List (Line l r)} {w : Line l r→Rat}
    (P : ProtectedPlan n E w) (test : Line l r→Bool) :
    (markCopies (fun i : Fin P.colored.length => P.colored[i.val].1) test).length=
      ((E.filter test).map (fun e => copiesAt (2^n) (w e))).sum := by
  have e : (List.finRange P.colored.length).map (fun i => P.colored[i.val].1)=P.colored.map Prod.fst := by
    calc
      _ = List.ofFn (fun i : Fin P.colored.length => P.colored[i.val].1) := by
        rw [List.finRange,List.map_ofFn]
        rfl
      _ = (List.ofFn (fun i : Fin P.colored.length => P.colored[i.val])).map Prod.fst :=
        (List.map_ofFn).symm
      _ = _ := congrArg (List.map Prod.fst) List.ofFn_getElem
  unfold markCopies
  have eq := congrArg List.length
    (List.filter_map (p := test) (f := fun i : Fin P.colored.length => P.colored[i.val].1)
      (l := List.finRange P.colored.length))
  simpa only [List.length_map,Function.comp_def,e,P.exact_copies,repeated_test_count] using eq.symm

theorem half_pow_times_count (n : Nat) : ((1:Rat)/2)^n*((2^n:Nat):Rat)=1 := by
  have c := Rat.div_mul_cancel (a := (1:Rat)) (by decide : (2:Rat)≠0)
  induction n with
  | zero => simp only [Rat.pow_zero,Nat.pow_zero,Rat.natCast_ofNat,Rat.one_mul]
  | succ n ih =>
    rw [Rat.pow_succ,Nat.pow_succ,Rat.natCast_mul,Rat.natCast_ofNat]
    grind

theorem dyadic_upper_ratio (s : Rat) (n : Nat) (s0 : 0≤s) (s1 : s≤1) :
    (((1:Rat)/2)*s)^n≤((1:Rat)/2)^n := by
  have p : 0≤(1:Rat)/2 := Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (by decide)))
  have e := Rat.mul_le_mul_of_nonneg_left s1 p
  rw [Rat.mul_one] at e
  induction n with
  | zero => simp only [Rat.pow_zero]; exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih (Rat.mul_nonneg p s0))
      (Rat.mul_le_mul_of_nonneg_left e (Rat.pow_nonneg p))

noncomputable def chosenPinMean {n : Nat} {E : List (Line l r)} {w : Line l r→Rat}
    (P : ProtectedPlan n E w) (s : Rat) (d : Nat) (test : Line l r→Bool) : Rat :=
  expectation (planProb s) (planAddresses P.colored.length n)
    (groupOccupied P.plan d (markCopies (fun i => P.colored[i.val].1) test))

noncomputable def roundedMean (n : Nat) (E : List (Line l r)) (w : Line l r→Rat)
    (test : Line l r→Bool) : Rat :=
  ((E.filter test).map (fun e => copyFrequency (2^n) (w e))).sum

theorem rounded_mean_formula {n : Nat} {E : List (Line l r)} {w : Line l r→Rat}
    (test : Line l r→Bool) :
    roundedMean n E w test=((((E.filter test).map (fun e => copiesAt (2^n) (w e))).sum):Rat)*
      ((2^n:Nat):Rat)⁻¹ := by
  unfold roundedMean copyFrequency
  rw [cast_sum_nat,List.map_map]
  have e : (fun e => ((copiesAt (2^n) (w e)):Rat)/((2^n:Nat):Rat))=
      fun e => (((2^n:Nat):Rat)⁻¹)*((copiesAt (2^n) (w e)):Rat) := funext (fun _ => Rat.mul_comm _ _)
  rw [e,rat_sum_map_scale,Rat.mul_comm]
  rfl

theorem selected_mean_tracks_forecast {n : Nat} {E : List (Line l r)} {w : Line l r→Rat}
    (P : ProtectedPlan n E w) (test : Line l r→Bool)
    (exclusive : ∀ e f,test e=true→test f=true→Share e f)
    (s : Rat) (s0 : 0≤s) (s1 : s≤1) (d : Nat)
    (lo : Rat) (lo0 : 0≤lo) (low : lo≤((1:Rat)/2)*(s-2*s^(d+1))) :
    ((2^n:Nat):Rat)*lo^n*roundedMean n E w test≤chosenPinMean P s d test ∧
      chosenPinMean P s d test≤roundedMean n E w test := by
  have int := dyadic_occupancy_interval P.plan s s0 s1 d lo lo0 low test exclusive
  change (_:Rat)*lo^n≤chosenPinMean P s d test ∧
      chosenPinMean P s d test≤_ at int
  rw [protected_plan_size P test] at int
  let C := (((E.filter test).map (fun e => copiesAt (2^n) (w e))).sum:Rat)
  let K := ((2^n:Nat):Rat)
  change C*lo^n≤chosenPinMean P s d test ∧
      chosenPinMean P s d test≤C*(((1:Rat)/2)*s)^n at int
  have e : roundedMean n E w test=C*K⁻¹ := rounded_mean_formula test
  have hk : 0<K := Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0<2))
  have C0 : 0≤C := Rat.natCast_nonneg
  have cancel := Rat.mul_inv_cancel K (Rat.ne_of_gt hk)
  have one : ((1:Rat)/2)^n=K⁻¹ := by
    apply Eq.symm
    apply Rat.inv_eq_of_mul_eq_one
    rw [Rat.mul_comm]
    exact half_pow_times_count n
  rw [e]
  constructor
  · have same : K*lo^n*(C*K⁻¹)=C*lo^n := by grind
    rw [same]
    exact int.1
  · exact Rat.le_trans int.2 (Rat.mul_le_mul_of_nonneg_left (one ▸ dyadic_upper_ratio s n s0 s1) C0)

end BHPT.AtomPrep.PinMerge
