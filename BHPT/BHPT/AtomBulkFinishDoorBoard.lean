module
public import BHPT.AtomBulkFinishDoorFull
public import BHPT.AtomDecompAVhost

@[expose] public section

/-! # Price the exterior remainders by original anchor charges

The contact multiplier is paid against old nonhub degrees. Only a
two-port job pays the absolute point ceiling; that multiplier is
charged instead to the considerably smaller original link degree.
No bound for a candidate chosen after the exposure is presumed. -/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

namespace BulkBoard
variable (B : BulkBoard R v c)


theorem sum_le {a b c d : Rat} (h : a≤b) (g : c≤d) : a+c≤b+d := by grind

noncomputable def hostLedger (z : Fin v) (price : (i : Fin g)→Fin (F i).order→Nat) :=
  ((List.finRange g).map fun i => ((D i).anchors.map fun p =>
    if B.label i p=z ∧ p∉(D i).hubs then price i p else 0).sum).sum

noncomputable def hostDebt (z : Fin v) :=
  roleError K B.amp B.floor B.δ B.error B.ε B.μ*
    (B.hostLedger z (fun i => (F i).graph.degree):Rat) +
  BulkDemand.publicCap K B.amp B.floor B.δ B.error B.μ*
    (B.hostLedger z (fun i => (D i).linkDegree):Rat)

theorem publicCap_nonneg :
    0≤BulkDemand.publicCap K B.amp B.floor B.δ B.error B.μ := by
  have a := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n:=36) B.bank.positive))
  have x := Rat.mul_nonneg (Rat.pow_nonneg (n:=3)
    (Rat.le_trans (by decide : (0:Rat)≤1) B.window.constant)) a
  unfold BulkDemand.publicCap
  rw [Rat.div_def,Rat.div_def]
  exact Rat.mul_nonneg (Rat.add_nonneg x B.window.raw)
    (Rat.le_of_lt (Rat.inv_pos.mpr B.window.min))

theorem actual_contacts (cost : D.Costed w v limit) (z : Fin v) :
    B.externalLoss z ≤ B.hostDebt z := by
  unfold externalLoss hostDebt
  rw [B.contacts_original,B.duals_original]
  exact sum_le
    (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr
      (cost.every_port B.label z)) B.window.err0)
    (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr
      (R.dual_ports cost B.label z)) B.publicCap_nonneg)

variable (M : B.Changes)

noncomputable def policyAt (aux : Bool) := policy B.cell M aux

noncomputable def inward (i : Fin g) (y z : Fin v) : Rat :=
  ((D.atGuest i).map fun a => ((B.job a).inside.map fun t =>
    ((B.policyAt M false).menu a).arc B.status B.tape t y z).sum).sum

theorem basic (aux : Bool) : B.policyAt B.noChanges aux=localBook B.cell aux :=
  no_spurs _ _

theorem inward_plain (i : Fin g) (y z : Fin v) :
    B.inward B.noChanges i y z=B.directed i y z := by
  rw [inward,B.basic]
  rfl

end BulkBoard
end BHPT.AtomPrep.PinMerge
