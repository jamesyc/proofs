module
public import BHPT.AtomDecompAXpost

@[expose] public section

/-! The exact observed sums, including the parent-image gate, split
along the real host-hub allocations and the reverse-ordered atom
rows. We keep the two sources distinct throughout. -/
namespace BHPT.AtomPrep.AtomDecomposition.Routing
open Binary Coins Nibble PinMerge TerminalMoments
variable {g v K : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {A : U.Scaffold v} (H : D.Routing A)
    (R : D.Expansion) (I : D.Installed v)
    {Z : List (Fin v)} {r : Nat}
    (O : ActualHubAllocation A.hub (A.actualPinPool Z r))
    (W : PaidOrdinaryAtoms (R.table I.label I.slotOK I.edgeOK))
    (q : D.LeafID→Fin v→Rat)

noncomputable def pinPart (h : A.HostHub) (j : Fin h.val.pins) :=
  H.weight q (.inl ⟨h,j⟩)

noncomputable def atomPart (a : Fin D.jobs.length) (x : SortedIndex R a) :=
  H.weight q (sortedPayer R A a x)

noncomputable def pinned :=
  (A.hub.attach.map fun h => ((List.finRange h.val.pins).map
    fun j => H.pinPart q h j (O.assigned h j).tip).sum).sum

noncomputable def matched :=
  ((List.finRange D.jobs.length).map fun a => ((List.finRange _).map
    fun x => H.atomPart R q a x ((W.pick a).atFree x)).sum).sum

def tally (P : TerminalRoster D.idList.length v g) :=
  ((List.finRange D.idList.length).map fun u => q u (P.image u)).sum

theorem transfer (same : D.Recrop U) (agree : ∀ i,∀ x∈(U i).old,
    I.label i x=A.oldLabel O i x) :
    tally q (I.ledger (R.pay W))= H.pinned O q + H.matched R I W q := by
  rw [tally,H.sent_sum R I.valid]
  let f := fun s => H.weight q s (read R I O W s)
  have changeRow (s) : H.sent (fun u => q u ((I.ledger (R.pay W)).image u)) s=f s := by
    unfold f weight sent
    split
    next h =>
      exact congrArg (q (Classical.choose h)) ((H.image R I O W same agree _).trans
        (congrArg (read R I O W) (Classical.choose_spec h)))
    rfl
  rw [funext changeRow,upstream_sum]
  unfold f read
  simp only [sortedPayer,OriginalAtom.Origin.up_down]
  rfl

end BHPT.AtomPrep.AtomDecomposition.Routing
