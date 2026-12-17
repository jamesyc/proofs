module
public import BHPT.PathChestOpeningPrice

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {c d k b : Nat}


variable {ι : Type} {A : List ι}

/-- Deterministic inventory estimate. It does not use the existence
of any particular allocation of the host labels to these guests. -/
theorem broad_sum (r : ι → Nat) {D N : Nat} (upper : ∀ i∈A, r i ≤ N) :
    (A.map r).sum ≤ A.length*D + (A.filter fun i => decide (D ≤ r i)).length*N := by
  induction A with
  | nil => simp
  | cons a L ih =>
    have h := upper a (by simp)
    have z := ih (fun i m => upper i (List.mem_cons_of_mem _ m))
    by_cases p : D ≤ r a
    · simp only [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons,
        decide_eq_true p,ite_true,Nat.succ_mul];omega
    · simp only [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons,
        decide_eq_false p,Bool.false_eq_true,ite_false,Nat.succ_mul];omega

def fertile (U : Orders c d k) (b : Nat) (r : ι → Nat) (A : List ι) :=
  A.filter fun i => decide (4*U.slack b ≤ r i)

theorem fertile_count (U : Orders c d k) (large : U.threshold ≤ b)
    (sz : A.length ≤ 2*hostOrder b) (r : ι → Nat) (upper : ∀ i∈A, r i ≤ hostOrder b)
    (stock : hostBudget b ≤ 162*c*(A.map r).sum) :
    4*U.slack b < (fertile U b r A).length := by
  apply Nat.lt_of_not_ge
  intro bound
  have q := broad_sum (D := 4*U.slack b) r upper
  have p : (A.map r).sum ≤ 12*U.slack b*hostOrder b := by
    apply Nat.le_trans q
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ sz)
      (Nat.mul_le_mul_right _ bound))
    rw [show 2*hostOrder b*(4*U.slack b)=8*U.slack b*hostOrder b by
      rw [show (8:Nat)=2*4 by decide];ac_rfl]
    rw [Nat.mul_assoc 8,Nat.mul_assoc 4,Nat.mul_assoc 12]
    omega
  have w := Nat.le_trans stock (Nat.mul_le_mul_left _ p)
  rw [show 162*c*(12*U.slack b*hostOrder b)=1944*c*U.slack b*hostOrder b by
    rw [show (1944:Nat)=162*12 by decide];ac_rfl] at w
  exact Nat.not_lt.mpr w (Nat.mul_lt_mul_of_pos_right (U.plentiful large)
    (by unfold hostOrder;omega))

end BHPT.PathCase.StageG
