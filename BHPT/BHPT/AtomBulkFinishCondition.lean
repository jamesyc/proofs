module
public import BHPT.AtomBulkFinishMarginals

@[expose] public section

/-! # Disintegrating a genuine alternating tree law

The newest label occupies the first entry of the trace. Conditioning
the *oldest* entry to be a specified primary host therefore appends
that host to every earlier history. All the child kernels are kept,
including kernels off the final successful support.
-/
namespace BHPT.AtomPrep
open Binary Coins Nibble BulkPattern

variable {v : Nat} {p : Rat}

def RevealStep.behind (A : RevealStep v p) (u : Fin v) : RevealStep v p where
  mass X := A.mass (X++[u])
  nonneg X := A.nonneg (X++[u])
  total X := A.total (X++[u])
  cap X := A.cap (X++[u])

def behindRoot (R : List (RevealStep v p)) (u : Fin v) : List (RevealStep v p) :=
  R.map fun A => A.behind u

theorem behind_size (R : List (RevealStep v p)) (u : Fin v) :
    (behindRoot R u).length=R.length := List.length_map _

theorem point_behind (R : List (RevealStep v p)) (A : RevealStep v p)
    (u : Fin v) (X : Trace v) (l : X.length=R.length) :
    BulkPrior.point (R++[A]) (X++[u]) = A.mass [] u * BulkPrior.point (behindRoot R u) X := by
  induction R generalizing X with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero l
    change 1*A.mass [] u=A.mass [] u*1
    rw [Rat.one_mul,Rat.mul_one]
  | cons B R ih =>
    cases X with
    | nil => cases l
    | cons y X =>
      rw [List.cons_append,List.cons_append,BulkPrior.point,ih X (Nat.succ.inj l),Rat.mul_assoc]
      rfl

private theorem last_tuple (n : Nat) (F : Trace v→Rat) :
    ((labelTuples v (n+1)).map F).sum =
      ((List.finRange v).map fun u => ((labelTuples v n).map fun X => F (X++[u])).sum).sum := by
  induction n generalizing F with
  | zero =>
    change ((((List.finRange v).flatMap fun u => [[u]])).map F).sum=_
    rw [bulk_sum_flat]
    rfl
  | succ n ih =>
    rw [labelTuples,bulk_sum_flat]
    have eq : (fun y => (((labelTuples v (n+1)).map (List.cons y)).map F).sum) =
        (fun y => ((List.finRange v).map fun u =>
          ((labelTuples v n).map fun X => F (y::(X++[u]))).sum).sum) := by
      funext y
      rw [List.map_map]
      exact ih (fun X => F (y::X))
    rw [eq,rat_sum_map_swap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro u _
    rw [labelTuples,bulk_sum_flat]
    simp only [List.map_map,Function.comp_def,List.cons_append]

private theorem last_mask (H : BulkPattern v) (z : Option (Fin v)) (X : Trace v) (u : Fin v)
    (l : X.length=H.length) :
    fits (H++[z]) (X++[u]) = (fits H X && agrees u z) := by
  unfold fits
  induction H generalizing X with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero l
    rfl
  | cons b H ih =>
    cases X with
    | nil => cases l
    | cons y X =>
      rw [List.cons_append,List.cons_append,restrict,ih X (Nat.succ.inj l),restrict]
      simp only [Bool.and_assoc,Bool.and_comm (agrees u z)]

private theorem last_indicator (b d : Bool) :
    indicator (b && d)=indicator b*indicator d := by
  cases b <;> cases d <;> simp only [Bool.and_true,Bool.and_false,indicator,ite_true,
    Bool.false_eq_true,ite_false,Rat.mul_zero,Rat.mul_one]

theorem price_behind (R : List (RevealStep v p)) (A : RevealStep v p)
    (H : BulkPattern v) (l : H.length=R.length) (z : Option (Fin v)) :
    price (R++[A]) (H++[z]) =
      ((List.finRange v).map fun u => (A.mass [] u*price (behindRoot R u) H)*
        indicator (agrees u z)).sum := by
  unfold price
  rw [List.length_append,List.length_singleton,last_tuple]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  rw [behind_size,←rat_sum_map_scale,Rat.mul_comm _ (indicator _),←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro X m
  have t := label_tuple_length m
  rw [point_behind R A u X t,last_mask _ _ _ _ (t.trans l.symm),last_indicator]
  grind

theorem price_average (R : List (RevealStep v p)) (A : RevealStep v p)
    (H : BulkPattern v) (l : H.length=R.length) :
    ((List.finRange v).map fun u => A.mass [] u*price (behindRoot R u) H).sum =
      price (R++[A]) (H++[none]) := by
  rw [price_behind R A H l none]
  simp only [agrees,indicator,ite_true,Rat.mul_one]

theorem price_specified (R : List (RevealStep v p)) (A : RevealStep v p)
    (H : BulkPattern v) (l : H.length=R.length) (u : Fin v) :
    A.mass [] u*price (behindRoot R u) H = price (R++[A]) (H++[some u]) := by
  rw [price_behind R A H l (some u)]
  exact (observe_single_site (fun w => A.mass [] w*price (behindRoot R w) H) u).symm

namespace BulkPattern

theorem extend_one (n k : Nat) (y : Fin v) (h : k<n) :
    single n k y++[none]=single (n+1) k y := by
  induction n generalizing k with
  | zero => cases h
  | succ n ih =>
    cases k with
    | zero => rw [single,single,List.cons_append,List.replicate_succ']
    | succ k => rw [single,single,List.cons_append,ih k (Nat.lt_of_succ_lt_succ h)]

theorem extend_two (n i k : Nat) (y z : Fin v) (j : i<k) (h : k<n) :
    double n i k y z++[none]=double (n+1) i k y z := by
  induction n generalizing i k with
  | zero => cases h
  | succ n ih =>
    cases k with
    | zero => cases j
    | succ k =>
      cases i with
      | zero => rw [double,double,List.cons_append,extend_one n k z (Nat.lt_of_succ_lt_succ h)]
      | succ i =>
        rw [double,double,List.cons_append,ih i k (Nat.lt_of_succ_lt_succ j)
          (Nat.lt_of_succ_lt_succ h)]

private theorem pinned_last (n : Nat) (u : Fin v) :
    List.replicate n none++[some u]=single (n+1) n u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.cons_append,single,ih]

theorem extend_pinned (n k : Nat) (y u : Fin v) (h : k<n) :
    single n k y++[some u]=double (n+1) k n y u := by
  induction n generalizing k with
  | zero => cases h
  | succ n ih =>
    cases k with
    | zero => rw [single,double,List.cons_append,pinned_last]
    | succ k => rw [single,double,List.cons_append,ih k (Nat.lt_of_succ_lt_succ h)]

end BulkPattern
end BHPT.AtomPrep
