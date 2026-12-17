module
public import BHPT.AtomDecompADprice

@[expose] public section

/-! Signed activation is only needed if the known common multiplier
is nonzero. A forbidden underlying slot or physical address removes
its entire contribution, not just the approximation term. -/
namespace BHPT.AtomPrep.PinMerge.BulkReport
open Coins Nibble Binary PinSample AtomDecomposition
variable {v g c K w N r k : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit L : Fin g→Nat} {C z : Rat}
    {B : BulkBoard R v c} (T : BulkReport B i)
    (A : U.Scaffold v) {X : BulkHubOffer B.paint A.hub}
    (M : BulkSelection X) {Z : List (Fin v)} (eq : X.mask=A.actualPinPool Z r)

theorem paid_if_live (hs : B.status=BulkGauge.state B.paint M.d M.k M.ω)
    (ht : B.tape=M.σ) (P δ e ε : Rat) (p0 : 0≤P)
    (profile : ∀ h : A.HostHub,∀ u,Box (X.profile h.val.site u) P)
    (e0 : 0≤e) (eps : 0≤ε) (ready : U.Ready L w N k z C)
    (cost : D.Costed w N limit) (crop : D.Recrop U)
    (tests : T.factor≠0 → T.Tested A M P δ e ε)
    {J : List (List (M.namedStock eq).Copy)} (paid : Joint (M.namedStock eq).stock J)
    (centered : Box (B.pinDeviation A (M.namedStock eq) paid N T) z)
    (active : T.factor≠0) :
    Box (A.paidScore ((M.namedStock eq).allocation paid) (T.scaledRow N)) (z+6*ε) := by
  have q := T.forecast_test A M eq hs ht P δ e ε p0 profile e0 eps ready cost crop (tests active)
  unfold BulkBoard.pinDeviation at centered
  have b := centered.add q
  rwa [Rat.sub_add_cancel] at b

theorem final_ticket (O : ActualHubAllocation A.hub (A.actualPinPool Z r))
    (ready : U.Ready L w N k z C) (cost : D.Costed w N limit)
    (crop : D.Recrop U) (bound : T.peak≤C) (keep : A.extendsOld O B.label)
    {s p n : Rat}
    (sk : T.factor≠0 → Box (A.skelScore (T.scaledRow N)) s)
    (pin : T.factor≠0 → Box (A.paidScore O (T.scaledRow N)) p)
    (newer : T.factor≠0 → Box (Scaffold.newScore U (T.scaledRow N) B.label) n) :
    Box (T.factor*((N:Rat)⁻¹*T.delivered)) (T.factor.abs*(s+p+n)) := by
  by_cases active : T.factor≠0
  · exact (Box.abs_self T.factor).mul (T.assembled A O ready cost crop bound keep
      (sk active) (pin active) (newer active))
  rw [show T.factor=0 from by grind]
  simp [Box,Rat.abs_of_nonneg]

end BHPT.AtomPrep.PinMerge.BulkReport
