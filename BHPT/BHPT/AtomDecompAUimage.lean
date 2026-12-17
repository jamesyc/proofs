module
public import BHPT.AtomDecompAUsource

@[expose] public section

/-! A terminal row is evaluated at the actual bank injection
or at the corresponding sorted free coordinate of the paid job.
Only the original labels on fixed old sites are required to agree. -/
namespace BHPT.AtomPrep.AtomDecomposition.Routing
open PinMerge
variable {g v K : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {A : U.Scaffold v} (H : D.Routing A)
    (R : D.Expansion) (I : D.Installed v)
    {Z : List (Fin v)} {r : Nat}
    (O : ActualHubAllocation A.hub (A.actualPinPool Z r))
    (W : PaidOrdinaryAtoms (R.table I.label I.slotOK I.edgeOK))

noncomputable def read : D.Payer A → Fin v
  | .inl p => (O.assigned p.1 p.2).tip
  | .inr q => (W.pick q.1).atFree ((R.origin q.1).up q.2)

theorem image (recrop : D.Recrop U) (same : ∀ i,∀ x∈(U i).old,
    I.label i x=A.oldLabel O i x) (u : D.LeafID) :
    (I.ledger (R.pay W)).image u=read R I O W (H.owner u) := by
  let f := fun s : Site F => I.layout.placed (R.pay W) s.1 s.2
  change f (D.stemID u)=_
  rw [←H.actual]
  rcases H.owner u with ⟨h,j⟩|⟨a,t⟩
  · let q := A.pinSite h j
    have o : q.2∈(U q.1).old := List.mem_append_right _ (A.pin_site_original h j)
    have e : I.layout.phase q.1 q.2=.old := by
      apply I.old.mpr
      rw [recrop.anchors]
      exact List.mem_append_left _ o
    exact (I.layout.placed_old (R.pay W) e).trans
      ((same _ _ o).trans (A.pin_site_label O h j))
  · exact (I.layout.placed_ordinary (R.pay W) (I.at_free a t)).trans (R.actual W a t)

end BHPT.AtomPrep.AtomDecomposition.Routing
