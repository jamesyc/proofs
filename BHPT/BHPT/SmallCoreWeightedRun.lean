module
public import BHPT.SmallCoreBlockPressureApply
public import BHPT.MartingaleVariance
public import BHPT.CoinDoob

@[expose] public section

/-! A finite weighted physical choice tree. Its support consists
of actual eligible labels, and each continuation follows the actual
positive edge. Only the row weights need not be uniform. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted
open SafePairs Coins

structure Law (A : List (Fin w)) where
  mass : {a : Fin w // a∈A}→Rat
  positive : ∀ a,0<mass a
  total : rowMass A.attach mass=1

def Law.average {A : List (Fin w)} (R : Law A) (f : {a : Fin w // a∈A}→Rat) : Rat :=
  rowMass A.attach (fun a => R.mass a*f a)

theorem Law.average_mono {A : List (Fin w)} (R : Law A) (f g : {a : Fin w // a∈A}→Rat)
    (P : ∀ a,f a≤g a) : R.average f≤R.average g :=
  rowMass_le _ _ _ (fun a _ => Rat.mul_le_mul_of_nonneg_left (P a) (Rat.le_of_lt (R.positive a)))

theorem Law.average_eq {A : List (Fin w)} (R : Law A) (f g : {a : Fin w // a∈A}→Rat)
    (P : ∀ a,f a=g a) : R.average f=R.average g :=
  rowMass_congr _ _ _ (fun a _ => congrArg (fun u => R.mass a*u) (P a))

theorem Law.average_const {A : List (Fin w)} (R : Law A) (c : Rat) :
    R.average (fun _ => c)=c := by
  unfold Law.average
  rw [rowMass_congr _ _ _ (fun a _ => Rat.mul_comm (R.mass a) c),rowMass_scale,R.total,Rat.mul_one]

theorem Law.average_scale {A : List (Fin w)} (R : Law A) (c : Rat) (f : {a : Fin w // a∈A}→Rat) :
    R.average (fun a => c*f a)=c*R.average f := by
  unfold Law.average
  have eq (a : {a : Fin w // a∈A}) : R.mass a*(c*f a)=c*(R.mass a*f a) := by grind
  rw [rowMass_congr _ _ _ (fun a _ => eq a),rowMass_scale]

theorem Law.average_add {A : List (Fin w)} (R : Law A) (f g : {a : Fin w // a∈A}→Rat) :
    R.average (fun a => f a+g a)=R.average f+R.average g := by
  unfold Law.average
  rw [rowMass_congr _ _ _ (fun a _ => Rat.mul_add _ _ _),rowMass_add]

inductive Run (w : Nat) : Nat→Type where
  | finish : Run w 0
  | draw {n : Nat} (A : List (Fin w)) (nd : A.Nodup) (row : Law A)
      (next : {a : Fin w // a∈A}→Run w n) : Run w (n+1)

namespace Run

def mean : {n : Nat}→Run w n→(List (Fin w)→Rat)→Rat
  | _,.finish,f => f []
  | _,.draw _ _ row next,f => row.average (fun a => (next a).mean (fun tr => f (a.val::tr)))

inductive Reached : {n : Nat}→Run w n→List (Fin w)→Prop where
  | finish : Reached .finish []
  | step {n : Nat} {A : List (Fin w)} {nd : A.Nodup} {row : Law A}
      {next : {a : Fin w // a∈A}→Run w n} {a : {a : Fin w // a∈A}} {tr : List (Fin w)} :
      Reached (next a) tr→Reached (.draw A nd row next) (a.val::tr)

theorem mean_mono (R : Run w n) (f g : List (Fin w)→Rat)
    (cap : ∀ tr,R.Reached tr→f tr≤g tr) : R.mean f≤R.mean g := by
  induction R generalizing f g with
  | finish => exact cap [] .finish
  | draw A nd row next ih =>
    apply row.average_mono
    intro a
    exact ih a _ _ (fun tr h => cap (a.val::tr) (.step h))

theorem mean_const (R : Run w n) (c : Rat) : R.mean (fun _ => c)=c := by
  induction R with
  | finish => rfl
  | draw A nd row next ih => simp only [mean,ih,row.average_const]

theorem mean_scale (R : Run w n) (f : List (Fin w)→Rat) (c : Rat) :
    R.mean (fun tr => c*f tr)=c*R.mean f := by
  induction R generalizing f with
  | finish => rfl
  | draw A nd row next ih => simp only [mean,ih,row.average_scale]

theorem mean_add (R : Run w n) (f g : List (Fin w)→Rat) :
    R.mean (fun tr => f tr+g tr)=R.mean f+R.mean g := by
  induction R generalizing f g with
  | finish => rfl
  | draw A nd row next ih => simp only [mean,ih,row.average_add]

theorem mean_sum (R : Run w n) (A : List α) (f : α→List (Fin w)→Rat) :
    R.mean (fun tr => rowMass A (fun a => f a tr))=rowMass A (fun a => R.mean (f a)) := by
  induction A with
  | nil => exact R.mean_const 0
  | cons a A ih =>
    change R.mean (fun tr => f a tr+rowMass A (fun e => f e tr))=
      R.mean (f a)+rowMass A (fun e => R.mean (f e))
    rw [mean_add,ih]

theorem exists_below (R : Run w n) (f : List (Fin w)→Rat) (target : Rat)
    (avg : R.mean f<target) : ∃ tr,R.Reached tr ∧ f tr<target := by
  apply Classical.byContradiction
  intro failure
  have every (tr : List (Fin w)) (live : R.Reached tr) : target≤f tr := by
    by_cases h : f tr<target
    · exact False.elim (failure ⟨tr,live,h⟩)
    · grind
  have out := R.mean_mono (fun _ => target) f every
  rw [R.mean_const] at out
  grind

end Run
end BHPT.SmallCore.BlockEligibility.Weighted
