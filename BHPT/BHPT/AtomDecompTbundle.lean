module
public import BHPT.AtomDecompTscaffold

@[expose] public section

/-! The test array at the elected original sites has the stated
absolute envelope, on the *same* pin names used for the pin draw.
It applies to arbitrary queries within a row without requiring the
weighted function to be constant across sites of the row. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Nibble
variable {g K w N v : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {L : Fin g→Nat}

structure Dominated (b : Scaffold.Coefficient F v) (width : ChargeRow F) (C : Rat) : Prop where
  column : ∀ i z y,Box (b i z y) ((width i z:Rat)*C)

namespace Expansion
variable (R : D.Expansion) (label : (i : Fin g)→Fin (F i).order→Fin v)
    (s : Fin g→Fin v→Bool) (e : Edge v→Bool)

noncomputable def bothSides (p : List Hop) (f : (i : Fin g)→Face→R.SiteArray label s e i) :
    Scaffold.Coefficient F v := fun i z y =>
  R.sitePost label s e i .primary p (f i .primary) z y+
  R.sitePost label s e i .secondary p (f i .secondary) z y

theorem priced_sides (p : List Hop) (f : (i : Fin g)→Face→R.SiteArray label s e i)
    (B : D.Costed w N L) (H : D.Recrop U) (C : Rat) (c : 0≤C)
    (cap : ∀ i u,R.Priced label s e i u p (f i u) C) :
    Dominated (R.bothSides label s e p f) (U.tariff p) C :=
  ⟨fun i => H.sitePost_joint B R label s e i p (f i) C c (cap i)⟩

end Expansion

namespace Dominated
open PinMerge
variable {b : Scaffold.Coefficient F v} {width : ChargeRow F} {C : Rat}
    (charged : Dominated b width C)
include charged

theorem hubs (z : U.offHubs width) : ∀ i,∀ x∈(U i).hubs,∀ y,b i x y=0 := by
  intro i x a y
  have p := charged.column i x y
  rw [z i x a,show ((0:Nat):Rat)=0 by rfl,Rat.zero_mul] at p
  exact Rat.le_antisymm p.2 (by simpa only [Rat.neg_zero] using p.1)

theorem hub_row (A : U.Scaffold v) (h : A.HostHub) (tip : Fin h.val.pins→Fin v) :
    Box ((List.finRange h.val.pins).map fun j =>
      b (A.pinSite h j).1 (A.pinSite h j).2 (tip j)).sum
      ((Series (A.pinRow width h):Rat)*C) := by
  rw [Orientation.series_map]
  exact Tariff.signed_sum _ (A.pinRow width h) _ _ (fun j _ => charged.column (A.pinSite h j).1 (A.pinSite h j).2 (tip j))

theorem at_labels {r : Nat} {Z : List (Fin v)} (A : U.Scaffold v)
    (O : ActualHubAllocation A.hub (A.actualPinPool Z r)) (z : U.offHubs width)
    {label : (i : Fin g)→Fin (F i).order→Fin v} (keep : A.extendsOld O label) :
    ((List.finRange g).map fun i => ((U i).anchors.map fun x => b i x (label i x)).sum).sum=
      A.skelScore b+A.paidScore O b+Scaffold.newScore U b label :=
  A.signed_labels O keep b (charged.hubs z)

theorem near_labels {label : (i : Fin g)→Fin (F i).order→Fin v}
    (Y : List (Fin v)) :
    Box ((List.finRange g).map fun i => ((U i).anchors.map fun x =>
      if label i x∈Y then b i x (label i x) else 0).sum).sum
      ((U.mass (onSet width label Y):Rat)*C) := by
  rw [mass,Orientation.series_map]
  apply Tariff.signed_sum
  intro i _
  apply Tariff.signed_sum
  intro x _
  by_cases m : label i x∈Y
  · rw [ite_eq_left m]
    simpa only [onSet,ite_eq_left m] using charged.column i x (label i x)
  · simp [Box,onSet,m]

end Dominated
end BHPT.AtomPrep.AtomDecomposition
