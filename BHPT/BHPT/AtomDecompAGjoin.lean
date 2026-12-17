module
public import BHPT.AtomDecompAGlaw

@[expose] public section

/-! Bank profile forecast using only original source laws, literal
spatial bounds and a uniform tolerance. Does not assume an L1 or a
per-entry conditional expectation certificate. -/
namespace BHPT.AtomPrep.PinMerge.BulkReport
open Coins Nibble Binary PinColor BulkPattern AtomDecomposition
variable {v g c K n a : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {B : BulkBoard R v c} {i : Fin g} (T : BulkReport B i)
    (A : U.Scaffold v) {X : BulkHubOffer B.paint A.hub} (W : BulkSelection X)
    {b M : Rat} {P : LoadProfile v} (L : RosterJointBook A.hub n a b M P)
    (b0 : 0<b) (b1 : b≤1) (m1 : 1≤M)

theorem test_book {Y Q D₀ s : Nat} {r e δ ε : Rat}
    (laws : Typed (B:=B) A X L b0 b1 m1)
    (small : PinFill.base v a M≤1/4)
    (read : T.Observed A W δ e)
    (thin : B.Sparse)
    (low : ∀ h : A.HostHub,v≤Y*h.val.pins)
    (inc : ∀ x,(rosterIncidence A.hub x).length≤Q)
    (degree : ∀ h∈A.hub,(oldNeighbors W.old h.site).length≤D₀)
    (skel : ∀ j,(W.sk j).length≤s)
    (z0 : 0≤W.ζ) (r0 : 0≤r) (e0 : 0≤e)
    (price : W.limit Y (W.guardCap Q D₀ s) (3*B.radius)
      B.amp B.floor r e δ (PinFill.cost v a M)≤ε) :
    T.Tested A W r δ e ε :=
  T.passed A W δ e (align_book A X L b0 b1 m1 laws small) read thin low
    (W.guard_limit inc degree skel) z0 r0 e0
    (PinFill.cost0 X.order (by grind)) price

end BHPT.AtomPrep.PinMerge.BulkReport
