module
public import BHPT.AtomBulkFinishDoorBoard

@[expose] public section

/-! # Reassemble both orientations at the literal matching token -/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

namespace BulkBoard
variable (B : BulkBoard R v c)


open AtomDecomposition

theorem all_guests (f : Fin D.jobs.length→Rat) :
    ((List.finRange g).map fun i => ((D.atGuest i).map f).sum).sum=
      ((List.finRange D.jobs.length).map f).sum := by
  classical
  simp only [atGuest,vertices,sum_filter_as_ite,decide_eq_true_eq]
  rw [rat_sum_map_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  have h := Lens.one_site _ (List.nodup_finRange g) (List.mem_finRange (D.job a).1)
    (fun _ => f a)
  apply Eq.trans _ h
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  exact ite_congr (propext (show D.here i a ↔ i=(D.job a).1 from eq_comm)) (fun _ => rfl) (fun _ => rfl)

variable (M : B.Changes)

noncomputable def wholeAt (f : Edge v) :=
  ((List.finRange D.jobs.length).map fun a =>
    ((B.policyAt M false).menu a).atPhysical B.status B.tape f).sum

theorem split_at (f : Edge v) :
    B.wholeAt M f=
      ((List.finRange g).map fun i =>
        B.inward M i f.low f.high+B.inward M i f.high f.low).sum+
      (B.externalLoad M f.low f.high+B.externalLoad M f.high f.low) := by
  unfold wholeAt inward externalLoad
  rw [rat_sum_map_add,all_guests,all_guests,←rat_sum_map_add,←rat_sum_map_add,←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [BulkMenu.atPhysical,(B.cell a).root.full_sum,rat_sum_map_add,rat_sum_map_add]
  rfl

noncomputable def door (y z : Fin v) :=
  B.spread y z*B.arrivals y z+B.hostDebt z

noncomputable def balance (f : Edge v) (inside : Fin g→Rat) :=
  ((List.finRange g).map inside).sum+
    (v:Rat)*(B.door f.low f.high+B.door f.high f.low)

theorem full_bill (cost : D.Costed w v limit) (live : B.Current M) (f : Edge v)
    (charges : Fin g→Rat)
    (h : ∀ i,(v:Rat)^2*(B.inward M i f.low f.high+B.inward M i f.high f.low)≤charges i) :
    (v:Rat)^2*B.wholeAt M f≤B.balance f charges := by
  have ext (y z : Fin v) : (v:Rat)*B.externalLoad M y z ≤ B.door y z :=
    Rat.le_trans (B.external_bill M live y z)
      (sum_le Rat.le_refl (B.actual_contacts cost z))
  have pair := sum_le (ext f.low f.high) (ext f.high f.low)
  rw [←Rat.mul_add] at pair
  rw [B.split_at,balance,Rat.mul_add]
  apply sum_le
  · rw [←rat_sum_map_scale]
    exact rat_sum_map_le _ _ _ (fun i _ => h i)
  rw [show ∀ a : Rat,a^2=a*a by intro a;rw [Rat.pow_succ,Rat.pow_one],Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_left pair Rat.natCast_nonneg

theorem capacity_of_bill (cost : D.Costed w v limit) (live : B.Current M)
    (large : 0<v) (f : Edge v) (charges : Fin g→Rat)
    (h : ∀ i,(v:Rat)^2*(B.inward M i f.low f.high+B.inward M i f.high f.low)≤charges i)
    (fits : B.balance f charges≤(v:Rat)^2) : B.wholeAt M f≤1 := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n:=2) (Rat.natCast_pos.mpr large))
  rw [Rat.one_mul,Rat.mul_comm]
  exact Rat.le_trans (B.full_bill M cost live f charges h) fits

end BulkBoard
end BHPT.AtomPrep.PinMerge
