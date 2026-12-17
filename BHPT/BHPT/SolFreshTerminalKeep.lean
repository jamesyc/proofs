module
public import BHPT.SolTerminalDiagonal
public import BHPT.PhysicalStart

@[expose] public section

namespace BHPT.AtomPrep.Decomp.Stage
open PinMerge FamilyAnchorState AtomDecomposition
variable {v g K w l : Nat} {F : Family g}
    (S : Stage F K w l v) (crop : S.Crops) (X : S.uncut.Scaffold v)

theorem fresh_keeps_terminal {Z : List (Fin v)} {r pair cap : Nat}
    (O : ActualHubAllocation X.hub (X.actualPinPool Z r)) (ok : NativePort v g→Bool) :
    KeepsNew ok (S.freshStart crop X O pair cap) :=
  ⟨fun _ _ m => False.elim (List.not_mem_nil m),fun _ m => False.elim (List.not_mem_nil m)⟩

end BHPT.AtomPrep.Decomp.Stage
