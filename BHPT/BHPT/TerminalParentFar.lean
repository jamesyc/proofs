module
public import BHPT.TerminalTailClip
public import BHPT.AtomDecompAUimage

@[expose] public section

namespace BHPT.AtomPrep
open Binary Nibble Coins PinMerge TerminalMoments
variable {v g j : Nat} {S : Fin j→AtomTemplate v g}

theorem PaidOrdinaryAtoms.free_site_receipt (W : PaidOrdinaryAtoms S) (a : Fin j) (t : Fin (S a).free) :
    ((S a).guest,(W.pick a).atFree t)∈W.choices.flatMap AtomChoice.slots :=
  List.mem_flatMap.mpr ⟨⟨a,W.pick a⟩,W.pick_mem a,List.mem_map.mpr ⟨_,List.mem_map.mpr
    ⟨t,List.mem_finRange t,rfl⟩,rfl⟩⟩

namespace AtomDecomposition.Routing
variable {g v K : Nat} {F : Family g} {D U : AtomDecomposition F K}
variable {A : U.Scaffold v} (J : D.Routing A) (R : D.Expansion) (I : D.Installed v)
variable {Z : List (Fin v)} {r : Nat} (O : ActualHubAllocation A.hub (A.actualPinPool Z r))
variable (W : PaidOrdinaryAtoms (R.table I.label I.slotOK I.edgeOK))

/- Every true terminal parent has a paid nonhub address. The
far proof examines its actual selected copy or actual purchased
ordinary slot, not an unlabelled representative of the site. -/
include J in
theorem paid_parent_far (recrop : D.Recrop U)
    (same : ∀ i,∀ x∈(U i).old,I.label i x=A.oldLabel O i x)
    (k : Nat) (less : k≤r)
    (ordinary : ∀ {i y},(i,y)∈(R.pay W).choices.flatMap AtomChoice.slots→
      ¬Within (hubIncidence (rosterHome A.hub)) k (.inr i) (.inl y))
    (u : D.LeafID) :
    ¬Within (hubIncidence (rosterHome A.hub)) k (.inl ((I.ledger (R.pay W)).image u))
      (.inr ((I.ledger (R.pay W)).guest u)) := by
  have eq := J.image R I O W recrop same u
  have wg := J.owner_guest u
  change (D.payerSite A (J.owner u)).1=(I.ledger (R.pay W)).guest u at wg
  rw [eq]
  intro wrong
  have back := radius_reverse (hub_incidence_symm _) wrong
  revert back
  revert wg
  rcases J.owner u with ⟨h,j⟩|⟨a,t⟩
  · intro wg mv
    change (A.pinSite h j).1=(I.ledger (R.pay W)).guest u at wg
    have owner := (O.guest h j).symm.trans (A.pin_site_guest O h j)
    have far := (O.guard_safe A.skeletonEdges A.occupied Z r h j).2.2
    have e : (I.ledger (R.pay W)).guest u=h.val.guest := wg.symm.trans owner.symm
    change Within (hubIncidence (rosterHome A.hub)) k
      (.inr ((I.ledger (R.pay W)).guest u)) (.inl ((O.assigned h j).tip)) at mv
    rw [e] at mv
    exact far (radius_widen less mv)
  · intro wg mv
    change (I.templates a).guest=(I.ledger (R.pay W)).guest u at wg
    have m := (R.pay W).free_site_receipt a t
    change ((I.templates a).guest,((R.pay W).pick a).atFree t)∈_ at m
    rw [wg,R.actual W a t] at m
    exact ordinary m mv

end AtomDecomposition.Routing
end BHPT.AtomPrep
