module
public import BHPT.AtomDecompAUroute

@[expose] public section

/-! Read the source type at every named stem without disclosing
the subsequent label. A bad host disqualifies its whole guest
from the terminal crop, so that every used law is unclipped. -/
namespace BHPT.AtomPrep.AtomDecomposition
open PinMerge Binary Coins Nibble
variable {g v n a K : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (R : D.Expansion) (A : U.Scaffold v)

noncomputable def sourceAt : D.Payer A → Option (Fin v)
  | .inl p => some p.1.val.site
  | .inr c => R.pinType A c.1

noncomputable def turnAt (S : SeatPlan R v) : D.Payer A → Bool
  | .inl _ => true
  | .inr c => S.side c.1 ((R.origin c.1).up c.2)

theorem origin_key (h : A.HostHub) (j : Fin h.val.pins) :
    h.val.guest=(A.pinSite h j).1 := by
  have e := A.hostHub_guest (A.originalHub h)
  rw [A.original_hub_host] at e
  exact e

theorem source_guest (s : D.Payer A) :
    sourceAt R A s=none ∨ ∃ h : A.HostHub, sourceAt R A s=some h.val.site ∧
      h.val.guest=(D.payerSite A s).1 := by
  rcases s with ⟨h,j⟩|⟨a,k⟩
  · exact .inr ⟨h,rfl,origin_key A h j⟩
  by_cases q : ∃ h,R.Held A a h
  · obtain ⟨h,m⟩ := q
    refine .inr ⟨h,R.has_type A m,?_⟩
    obtain ⟨j,f,_⟩ := m
    exact (origin_key A _ _).trans f
  · exact .inl (R.none_type A (fun h p => q ⟨h,p⟩))

namespace Routing
variable {A} (H : D.Routing A)
    {b M : Rat} {P : LoadProfile v} (L : RosterJointBook A.hub n a b M P)
    (skip : ∀ i∈L.badGuests,(D i).terminal=[])

include skip in
theorem active_guest (u : D.LeafID) : D.treeOf u∉L.badGuests := by
  intro m
  have h := D.chosen u
  rw [skip _ m] at h
  contradiction

include skip in
theorem unclipped (regular : L.RegularSources) (u : D.LeafID) :
    ∀ y,L.allowed (sourceAt R A (H.owner u)) y=true := by
  rcases source_guest R A (H.owner u) with q|⟨h,q,e⟩
  · rw [q]
    exact L.normal_all
  rw [q]
  exact L.healthy regular h.property (D.treeOf u) (e.trans (H.owner_guest u))
    (active_guest L skip u)

end Routing
end BHPT.AtomPrep.AtomDecomposition
