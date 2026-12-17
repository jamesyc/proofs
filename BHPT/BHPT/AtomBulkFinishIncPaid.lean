module
public import BHPT.AtomBulkFinishIncPrices

@[expose] public section

/-! # Regroup the literal paid tuple list, not a fractional ledger -/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition
variable {v g c j K w : Nat} {S : AtomTemplate v g} {F : Family g}
    {D : AtomDecomposition F K} {R : D.Expansion} {limit : Fin g → Nat}

theorem measured_incidence {G : Fin j→AtomTemplate v g}
    (A : PaidOrdinaryAtoms G) (z : Fin v) :
    (count (A.choices.flatMap AtomChoice.edges) (fun e => backupTouches e z):Rat)=
      ((List.finRange j).map fun a =>
        (count (A.pick a).edges (fun e => backupTouches e z):Rat)).sum := by
  have fold (P : List (AtomChoice G)) :
      (count (P.flatMap AtomChoice.edges) (fun e => backupTouches e z):Rat)=
        (P.map fun t => (count t.2.edges (fun e => backupTouches e z):Rat)).sum := by
    induction P with
    | nil => rfl
    | cons t P ih =>
      rw [List.flatMap_cons,count_append,Rat.natCast_add,List.map_cons,List.sum_cons,ih]
      rfl
  rw [fold,←rat_sum_perm A.allJobs,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨a,T⟩ m
  dsimp only [Function.comp_def]
  rw [A.pick_eq a T m]

namespace BulkBoard
variable (B : BulkBoard R v c)

theorem degree_paid (P : PaidOrdinaryAtoms B.job) (z : Fin v) :
    (count (P.choices.flatMap AtomChoice.edges) (fun e => backupTouches e z):Rat)=
      B.scorePaid P (B.incidence z)+(B.contacts z:Rat) := by
  rw [measured_incidence,scorePaid,contacts,PinColor.cast_sum_nat,List.map_map,
    ←rat_sum_map_add]
  exact congrArg List.sum (List.map_congr_left fun a _ =>
    tuple_degree (P.pick a) (B.cell a).root (B.cell a).incident z)

theorem native_paid (P : PaidOrdinaryAtoms B.job) (z : Fin v) :
    count ((R.pay P).choices.flatMap AtomChoice.edges) (fun e => backupTouches e z)=
      count (P.choices.flatMap AtomChoice.edges) (fun e => backupTouches e z) := by
  have perm : ((R.pay P).choices.flatMap AtomChoice.edges).Perm
      (P.choices.flatMap AtomChoice.edges) := R.rows_edges P.choices
  exact (perm.filter _).length_eq

end BulkBoard
end BHPT.AtomPrep.PinMerge
