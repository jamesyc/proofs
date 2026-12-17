module
public import BHPT.AtomDecompBAactual

@[expose] public section

/-! Measured slot columns and physical neighbor rows are attached
to the very same paid layout as the pin and ordinary exposures. -/
namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Binary Coins Nibble PinMerge TerminalMoments PinColor
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (I : D.Installed v) {Z : List (Fin v)} {r : Nat}
    (O : ActualHubAllocation A.hub (A.actualPinPool Z r))
    (W : PaidOrdinaryAtoms (R.table I.label I.slotOK I.edgeOK))
    {a p b e δ : Rat}

namespace Tape

theorem paid_dir (a0 : 0<a) (small : a≤C.leaf)
    (agree : ∀ i,∀ x∈(U i).old,I.label i x=A.oldLabel O i x)
    {M allow : Fin g×Fin v→Bool} (y z : Fin v)
    (damage : ∀ i,z∉A.occupied i→allow (i,z)=M (i,z))
    (main : J.TwoReads I O W (T.dTask a M y z) (T.dMean a y z) e)
    (space : (A.columnCap:Rat)+2*e*(v:Rat)≤δ*(v:Rat)) :
    Box ((T.rows a).dirObs (I.ledger (R.pay W)) allow y z-
      J.goal (T.dMean a y z)) (δ*(v:Rat)) := by
  have h := main.combine agree
  rw [dTask,column_identity _ rfl] at h
  have k := permission_change (I.ledger (R.pay W)) z y
    (fun u => (T.rows a).weight u y z) (fun u => T.boxed a0 small u y z)
    allow M (A.occupiedBy z) (fun i hi => damage i (fun m =>
      hi (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true m⟩)))
  exact debit (k.enlarge (Rat.natCast_le_natCast.mpr (A.occupied_at z))) h space

theorem paid_slot (a0 : 0<a) (small : a≤C.leaf)
    (agree : ∀ i,∀ x∈(U i).old,I.label i x=A.oldLabel O i x)
    {G P : Graph v} (i : Fin g) (z : Fin v)
    (main : J.TwoReads I O W (T.sTask a P i z) (T.sMean a i z) e)
    (space : ((changedNeighbors G P z).length:Rat)+2*e*(v:Rat)≤δ*(v:Rat)) :
    Box ((T.rows a).slotObs (I.ledger (R.pay W)) G i z-
      J.goal (T.sMean a i z)) (δ*(v:Rat)) := by
  have h := main.combine agree
  rw [sTask,lane_identity _ rfl] at h
  have k := slot_repair_bound (T.rows a) (I.ledger (R.pay W)) G P 1 (by decide)
    i z (fun u y => T.boxed a0 small u y z)
  rw [Rat.mul_one] at k
  exact debit k h space

end Tape
end BHPT.AtomPrep.AtomDecomposition.TipBook
