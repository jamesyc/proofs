module
public import BHPT.AtomDecompIroles

@[expose] public section

/-! The stage-B census pays by real removed-edge inventory, not by the
number of merged guest rows. It works when the paper has up to 2N rows. -/
namespace BHPT.AtomPrep.Parity
open Decomp PathCase
variable {g : Nat} {F : Family g} {B : (i : Fin g)→BarePacking (F i)} (C : Plans B)

theorem actual_ticket_inventory : (tickets C).length≤totalEdges F := by
  rw [ticket_count]
  apply series_le
  intro i
  have h : (C i).removed.length≤(F i).size :=
    (C i).removed_distinct.length_le_of_subset (C i).removed_sub
  apply Nat.le_trans _ h
  rw [(C i).removed_length]
  have c (m : Nat) : Series (fun _ : Fin m=>1)=m := by
    unfold Series
    induction m with
    | zero => rfl
    | succ m ih => rw [List.ofFn_succ,List.sum_cons,ih]; omega
  apply Nat.le_trans (Nat.le_of_eq (c _).symm)
  apply series_le
  intro a
  cases (C i).kind a <;> decide

theorem actual_ticket_budget {n : Nat} (fit : Fits n F) :
    (tickets C).length≤(hostOrder n)^2 := by
  apply Nat.le_trans (actual_ticket_inventory C)
  apply Nat.le_trans fit.2
  unfold hostBudget
  rw [Nat.pow_two]
  apply Nat.mul_le_mul_right
  unfold hostOrder
  omega

end BHPT.AtomPrep.Parity
