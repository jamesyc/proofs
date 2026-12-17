module
public import BHPT.AtomDecompABcolumn

@[expose] public section

/-! Read out a labelled report from an unlabelled pretest. The
first tolerance is the simultaneous injection tolerance, the second
is the full comparison of its conditional mean to the ideal law. -/
namespace BHPT.AtomPrep.PinMerge.BulkReport
open Coins Nibble Binary PinSample AtomDecomposition
variable {v g c K w N r k : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {limit L : Fin g→Nat} {C z : Rat}
    {i : Fin g} {B : BulkBoard R v c} (T : BulkReport B i)
    (A : U.Scaffold v) {X : BulkHubOffer B.paint A.hub}
    (M : BulkSelection X) {Z : List (Fin v)} (eq : X.mask=A.actualPinPool Z r)

theorem read_pin (hs : B.status=BulkGauge.state B.paint M.d M.k M.ω)
    (ht : B.tape=M.σ) (P δ e ε : Rat)
    (p0 : 0≤P) (profile : ∀ h : A.HostHub,∀ u,Box (X.profile h.val.site u) P)
    (e0 : 0≤e) (eps : 0≤ε)
    (ready : U.Ready L w N k z C) (cost : D.Costed w N limit) (crop : D.Recrop U)
    (bound : T.peak≤C) (test : T.Prototype A M P δ e ε)
    (raw : Fin (F i).order→Fin v→Rat) (same : T.Matches A (M.namedStock eq) raw)
    {J : List (List (M.namedStock eq).Copy)} (paid : Joint (M.namedStock eq).stock J)
    (frozen : A.Reviewed (M.namedStock eq) paid N z C ⟨i,raw⟩) :
    Box (A.paidScore ((M.namedStock eq).allocation paid) (T.scaledRow N)) (z+6*ε) := by
  have first := T.against_frozen A (M.namedStock eq) raw ready cost crop bound same paid frozen
  have second := T.assigned_bias A M eq hs ht P δ e ε p0 profile e0 eps ready cost crop test
  have joint := first.add second
  rwa [Rat.sub_add_cancel] at joint

end BHPT.AtomPrep.PinMerge.BulkReport
