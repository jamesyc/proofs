module
public import BHPT.AtomDecompAGbook

@[expose] public section

/-! Assigning the law on the *original* ancestry identifies each
actual cell, before the pin scores are centered at bank profiles. -/
namespace BHPT.AtomPrep.PinMerge.BulkReport
open Coins Nibble Binary PinColor BulkPattern AtomDecomposition
variable {v g c K n a : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {B : BulkBoard R v c} (A : U.Scaffold v)
    (X : BulkHubOffer B.paint A.hub)
    {b M : Rat} {P : LoadProfile v} (L : RosterJointBook A.hub n a b M P)
    (b0 : 0<b) (b1 : b≤1) (m1 : 1≤M)

def Typed : Prop := X.profile=L.pin.O ∧ ∀ t,(B.cell t).source=
  L.cutLaw X.order b0 b1 m1 (R.pinType A t)

theorem align_book (laws : Typed (B:=B) A X L b0 b1 m1)
    (small : PinFill.base v a M≤1/4) :
    Aligned (B:=B) A X (PinFill.cost v a M) := by
  intro t x eq
  rw [laws.1,laws.2 t,eq]
  exact L.pin_near X.order b0 b1 m1 x small

theorem align_normal (laws : Typed (B:=B) A X L b0 b1 m1)
    (good : ∀ t x,R.pinType A t=some x → ∀ y,L.allowed (some x) y=true) :
    Aligned (B:=B) A X 0 := by
  intro t x eq
  rw [laws.1,laws.2 t,eq]
  exact L.pin_regular X.order b0 b1 m1 x (good t x eq)

theorem unheld (laws : Typed (B:=B) A X L b0 b1 m1)
    (t : Fin D.jobs.length) (empty : ∀ h,¬R.Held A t h) :
    (B.cell t).source.first=(L.law none).first ∧
    (B.cell t).source.second=(L.law none).second ∧
    (B.cell t).source.joint=(L.law none).joint := by
  rw [laws.2 t,R.none_type A empty]
  exact L.normal_unchanged X.order b0 b1 m1

end BHPT.AtomPrep.PinMerge.BulkReport
