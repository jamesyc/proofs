module
public import BHPT.AtomDecompAEfit

@[expose] public section

/-! Every nonzero signed entry of an active report has its needed
column in this one survey. The owner is identified from the original
pin, not by looking for a convenient physical witness. -/
namespace BHPT.AtomPrep.PinMerge.BulkReport
open Coins Nibble Binary PinColor BulkPattern
variable {v g c K : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {B : BulkBoard R v c} (T : BulkReport B i)
    (A : U.Scaffold v) {X : BulkHubOffer B.paint A.hub}
    (M : BulkSelection X) (δ e : Rat)

theorem owner_guest {h j t} (owner : A.pinSite h j=⟨i,t⟩) : h.val.guest=i :=
  (A.hub_guest h).trans (congrArg Sigma.fst owner)

theorem pivot_free (active : T.factor≠0) (h : A.HostHub) (j t)
    (owner : A.pinSite h j=⟨i,t⟩) {a} (m : a∈D.atGuest i)
    {x} (w : T.width a x≠0) :
    B.legalPivot (T.item a x) h.val := by
  have eq := T.equal a m x w
  rw [BulkDemand.multiplier] at eq
  unfold BulkBoard.legalPivot
  have id : h.val.guest=(B.job a).guest := (owner_guest A owner).trans (B.here m).symm
  rw [id]
  split at eq
  next common => exact common.1 _ (T.item a x).hit
  next => exact False.elim (active eq.symm)

theorem column_read {S : PinSurvey R B.paint} (stat : B.survey=S)
    (menu : ∀ q∈S.columns X,q.Read B.paint M.d M.k M.ω M.σ δ e)
    (active : T.factor≠0) (h : A.HostHub) (j t)
    (owner : A.pinSite h j=⟨i,t⟩) {a} (m : a∈D.atGuest i)
    {x} (w : T.width a x≠0) :
    M.receipt h δ e ((T.item a x).probe B.supply B.bank.probability h B.amp
      (Rat.le_trans (by decide) B.window.constant) B.rate) := by
  apply menu
  rw [←stat]
  exact B.surveyed_mem h _ X (T.pivot_free A active h j t owner m w)

end BHPT.AtomPrep.PinMerge.BulkReport
