module
public import BHPT.AtomDecompSsets

@[expose] public section

/-! Transfer all three real phase tests into the crop-independent
capture condition, using only the labels actually preserved by the
new draw chronology. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge
variable {g K w N v k : Nat} {F : Family g} {D : AtomDecomposition F K}
    {L : Fin g→Nat} (A : D.Scaffold v)
variable {Z : List (Fin v)} {r : Nat} (O : ActualHubAllocation A.hub (A.actualPinPool Z r))

theorem menu_width (B : D.Costed w N L) (fit : ∀ i,(F i).order≤N)
    (t : List Hop × List (Fin v)) (ad : t∈SmallMenu.tests v k)
    (h : A.HostHub) : Series (A.pinRow (D.tariff t.1) h)≤24*N :=
  A.pin_width (modest_short B A.valid.no_hub fit t.1 (SmallMenu.tested.mp ad).1) h

theorem measured_all {f : (i : Fin g)→Fin (F i).order→Fin v}
    (keep : A.extendsOld O f) (B : D.Costed w N L)
    (skel pin fresh : Nat)
    (h₁ : ∀ t∈SmallMenu.tests v k,A.oldPaid (D.tariff t.1) t.2≤skel)
    (h₂ : ∀ t∈SmallMenu.tests v k,A.pinPaid O (D.tariff t.1) t.2≤pin)
    (h₃ : ∀ t∈SmallMenu.tests v k,newPaid D (D.tariff t.1) f t.2≤fresh) :
    D.SmallCapture k (skel+pin+fresh) f := by
  intro t m
  have z : D.offHubs (D.tariff t.1) :=
    fun i x a => fixed_zero B A.valid.no_hub i _ x (.inr a)
  rw [A.measured_split O keep z]
  exact Nat.add_le_add (Nat.add_le_add (h₁ t m) (h₂ t m)) (h₃ t m)

end BHPT.AtomPrep.AtomDecomposition.Scaffold
