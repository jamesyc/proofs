module
public import BHPT.AtomBulkFinishDoorCount

@[expose] public section

/-! # The exterior load on the actual sorted job table

The leading contribution is the sum of prescribed, posted arms;
excluded hosts do not enter even nominally. The integer remainders
are expressed exactly in terms of the original fixed lists. -/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

namespace BulkBoard
variable (B : BulkBoard R v c)

abbrev Changes := (a : Fin D.jobs.length) → SpurChain (B.cell a).root

variable (M : B.Changes)

def Current : Prop := ∀ a,B.bank.Active B.status B.tape ((B.cell a).menu (M a) false)

noncomputable def noChanges : B.Changes := fun a => .plain (B.cell a).root

theorem current_plain : B.Current B.noChanges := by
  intro a
  unfold noChanges
  rw [BulkLocal.plain_menu]
  exact B.admitted a

noncomputable def spread (y z : Fin v) :=
  postedEdge B.paint B.ink.ordinaryEdge B.ground B.status B.tape y z

noncomputable def externalLoad (y z : Fin v) :=
  ((List.finRange D.jobs.length).map fun a =>
    ((List.finRange (B.job a).fixed).map fun j =>
      ((B.cell a).menu (M a) false).arc B.status B.tape ((B.cell a).root.exterior j) y z).sum).sum

noncomputable def arrivals (y z : Fin v) :=
  ((List.finRange D.jobs.length).map fun a =>
    ((List.finRange (B.job a).fixed).map fun j =>
      (B.cell a).arm B.status B.tape B.ground j y z).sum).sum

noncomputable def contacts (z : Fin v) :=
  ((List.finRange D.jobs.length).map fun a =>
    ((List.finRange (B.job a).fixed).map fun j => contact (B.job a) j z).sum).sum

noncomputable def duals (z : Fin v) :=
  ((List.finRange D.jobs.length).map fun a =>
    ((List.finRange (B.job a).fixed).map fun j => dualContact (B.job a) j z).sum).sum

theorem contacts_original (z : Fin v) :
    B.contacts z=((List.finRange D.jobs.length).map fun a =>
      ((List.finRange (D.job a).2.fixed.length).map fun t =>
        if B.label (D.job a).1 ((D.job a).2.fixed.get t)=z then 1 else 0).sum).sum := rfl

theorem duals_original (z : Fin v) :
    B.duals z=((List.finRange D.jobs.length).map fun a =>
      ((List.finRange (D.job a).2.fixed.length).map fun t =>
        if 2≤(D.job a).2.fixed.length ∧
          B.label (D.job a).1 ((D.job a).2.fixed.get t)=z then 1 else 0).sum).sum := rfl

noncomputable def externalLoss (z : Fin v) :=
  roleError K B.amp B.floor B.δ B.error B.ε B.μ*(B.contacts z:Rat) +
    BulkDemand.publicCap K B.amp B.floor B.δ B.error B.μ*(B.duals z:Rat)

theorem external_bill (live : B.Current M) (y z : Fin v) :
    (v:Rat)*B.externalLoad M y z ≤ B.spread y z*B.arrivals y z+B.externalLoss z := by
  have h := rat_sum_map_le (List.finRange D.jobs.length) _ _ (fun a _ =>
    rat_sum_map_le (List.finRange (B.job a).fixed) _ _ (fun j _ =>
      (B.cell a).exterior_paid (M a) B.window (live a) B.rate B.supply (B.prior a)
        (B.space a) j y z))
  simp only [rat_sum_map_add,rat_sum_map_scale] at h
  unfold externalLoad spread arrivals externalLoss contacts duals
  simp only [PinColor.cast_sum_nat,List.map_map,Function.comp_def,←Rat.add_assoc]
  exact h

end BulkBoard
end BHPT.AtomPrep.PinMerge
