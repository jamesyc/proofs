module
public import BHPT.PathCaseMultiplicityDates

@[expose] public section

/-! A single adaptive probability law for all date/orientation
choices. The number of schedules enters the bound, never the
number of independently generated inputs. -/
namespace BHPT.PathCase
open AtomPrep Coins Nibble
variable {S : Type}

theorem rat_power_add (r : Rat) (a b : Nat) : r^(a+b)=r^a*r^b := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ,Rat.mul_assoc]

theorem rat_power_mul (a b : Rat) (n : Nat) : (a*b)^n=a^n*b^n := by
  induction n with
  | zero => simp
  | succ k ih => simp only [Rat.pow_succ,ih]; grind

theorem history_mono (T : List (S→List (S×Rat))) (s : S)
    (nn : ∀ t∈T,∀ z a,a∈t z→0≤a.2)
    (u v : List S→Bool) (h : ∀ z∈histories T s,u z.1=true→v z.1=true) :
    manyHistory T s u≤manyHistory T s v := by
  unfold manyHistory
  apply rat_sum_map_le
  intro z hz
  apply Rat.mul_le_mul_of_nonneg_left _ (histories_nonnegative T s nn z hz)
  by_cases yes : u z.1=true
  · rw [yes,h z hz yes]
    exact Rat.le_refl
  · have no := Bool.eq_false_iff.mpr yes
    rw [no]
    cases v z.1 <;> decide

theorem dated_joint_cap (T : List (S→List (S×Rat))) (s : S)
    (nn : ∀ t∈T,∀ z a,a∈t z→0≤a.2)
    (J k : Nat) (q : Rat)
    (schedule : List (Fin J)→List (BoundedStep S))
    (same : ∀ D∈labelTuples J k,(schedule D).map BoundedStep.trial=T)
    (charge : ∀ D∈labelTuples J k,((schedule D).map BoundedStep.limit).prod≤q^k)
    (hit : List S→Bool)
    (cover : ∀ z∈histories T s,hit z.1=true→∃ D∈labelTuples J k,
      passes ((schedule D).map BoundedStep.guard) z.1=true) :
    manyHistory T s hit≤((J:Rat)*q)^k := by
  let observe := fun H => (labelTuples J k).any (fun D=>passes ((schedule D).map BoundedStep.guard) H)
  apply Rat.le_trans (history_mono T s nn hit observe (fun z hz h=>
    List.any_eq_true.mpr (cover z hz h)))
  apply Rat.le_trans (scheduled_union_bound T s nn (labelTuples J k) schedule same)
  have e := rat_sum_map_le (labelTuples J k) _ (fun _=>q^k) charge
  simpa only [rat_sum_const,label_tuple_count,Rat.natCast_pow,rat_power_mul] using e

end BHPT.PathCase
