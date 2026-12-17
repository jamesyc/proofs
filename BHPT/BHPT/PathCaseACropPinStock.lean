module
public import BHPT.PathCaseACropStock
public import BHPT.PathCaseAPinStock
public import BHPT.TerminalPhysicalStock

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Trim
open Coins Nibble Binary Decomp PathCase PinMerge PinColor Parity
variable {g K c n r : Nat} {Z : List (Fin (hostOrder n))} {F : Family g} {D : AtomDecomposition F K}
    (Q : D.Trim) (I : D.Installed (hostOrder n))
    {P : (i : Fin g)→BarePacking (F i)} (C : Plans P) (ok : Q.Agrees C)
    {R : Q.body.Expansion} (B : BulkBoard R (hostOrder n) c)

include I ok in
theorem crop_paid_pin_volume (X : D.Scaffold (hostOrder n))
    (O : ActualHubAllocation X.hub (X.actualPinPool Z r))
    (stock : Fits n F) (U : Parity.Volume C n)
    (unpinned : U.unpinned=hostBudget n-D.pinMass) :
    B.ordinaryEdges≤(U.ordinary:Rat)+(tipsDue C:Rat) := by
  have original : D.Recrop D := ⟨fun _=>rfl,fun _=>rfl,fun _=>rfl,
    fun _ A m=>⟨A,m,List.Subset.refl _,List.Subset.refl _⟩⟩
  have u := X.old_book_le_prior O original
  rw [X.pin_roster_exact] at u
  exact Q.crop_volume_upper I C ok B stock U unpinned (by omega)

end BHPT.AtomPrep.AtomDecomposition.Trim
