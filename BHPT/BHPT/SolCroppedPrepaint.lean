module
public import BHPT.AtomOldPinProtected
public import BHPT.AtomAnchorProtected
public import BHPT.TerminalPaidResidual

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge Coins Nibble
variable {v g K : Nat} {F : Family g} {D U : AtomDecomposition F K}
variable (A : U.Scaffold v) {Z : List (Fin v)} {r : Nat}
variable (O : ActualHubAllocation A.hub (A.actualPinPool Z r))

/-- The original prepaint physical and slot receipts are the entire
damage budget for the S reserve, regardless of how many actual
paid pins, fresh anchors or ordinary atoms there are. -/
noncomputable def cropped_only_prepaint_damage (k : NativePort v g→Bool) (pins : O.Kept k)
    (X : FamilyAnchorState.NativeAnchorState D v (A.oldSlots O) (A.oldEdges O))
    (new : FamilyAnchorState.KeepsNew k X) (good : D.Sound) (done : X.cur.done)
    (P : PaidOrdinaryAtoms (X.install good done).templates)
    (edge : ∀ e∈P.choices.flatMap AtomChoice.edges,k (physicalPort e)=true)
    (slot : ∀ a∈P.choices.flatMap AtomChoice.slots,k (guestSlotPort a.1 a.2)=true) :
    TerminalMoments.ProtectedSurvival k (Leaf.paidResidual ((X.install good done).layout.frame P))
      (Leaf.unpaidSeats ((X.install good done).layout.frame P)) := by
  let I := X.install good done
  apply I.payment.protected_residual P k A.skeletonEdges A.occupied _ edge _ slot
  · intro a m prot
    change a∈I.receipts at m
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
    have h := I.reserved _ (D.mem_prior.mp p.property) _ (I.receipt_exact p)
    change decide ((I.receipt p).paid∉A.oldEdges O++X.cur.S.liveDirect)=false at h
    have l : (I.receipt p).paid∈A.oldEdges O++X.cur.S.liveDirect := by
      simpa only [decide_eq_false_iff_not,Decidable.not_not] using h
    change (I.receipt p).paid∈(A.skeletonEdges++O.physicalEdges)++X.cur.S.liveDirect at l
    rcases List.mem_append.mp l with pre|now
    · rcases List.mem_append.mp pre with skeleton|pin
      · exact skeleton
      · have yes := pins.edges _ pin
        rw [prot] at yes
        cases yes
    · have yes := new.edges _ now
      rw [prot] at yes
      cases yes
  · intro i x old prot
    have h := I.old.mp old
    have m := X.cur.label_in_book i x ((X.cur.full_placed done i).symm ▸ h)
    change X.cur.label i x∈(A.occupied i++O.paidSites i)++X.cur.S.newSlots i at m
    change k (guestSlotPort i (X.cur.label i x))=false at prot
    change X.cur.label i x∈A.occupied i
    rcases List.mem_append.mp m with previous|now
    · rcases List.mem_append.mp previous with initial|inc
      · exact initial
      · have yes := pins.slots i _ inc
        rw [prot] at yes
        cases yes
    · have yes := new.slots i _ now
      rw [prot] at yes
      cases yes

end BHPT.AtomPrep.AtomDecomposition.Scaffold
