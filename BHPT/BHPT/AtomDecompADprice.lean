module
public import BHPT.AtomDecompADlift

@[expose] public section

/-! Sum only those altered-law costs charged to a true original
owner. The deterministic width budget is unchanged by these costs. -/
namespace BHPT.AtomPrep.PinMerge.BulkReport
open Coins Nibble Binary BulkPattern AtomDecomposition
variable {v g c K w N r k : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit L : Fin g→Nat} {C z : Rat}
    {B : BulkBoard R v c} (T : BulkReport B i)
    (A : U.Scaffold v) {X : BulkHubOffer B.paint A.hub}
    (M : BulkSelection X) {Z : List (Fin v)} (eq : X.mask=A.actualPinPool Z r)

theorem forecast_test (hs : B.status=BulkGauge.state B.paint M.d M.k M.ω)
    (ht : B.tape=M.σ) (P δ e ε : Rat) (p0 : 0≤P)
    (profile : ∀ h : A.HostHub,∀ u,Box (X.profile h.val.site u) P)
    (e0 : 0≤e) (eps : 0≤ε) (ready : U.Ready L w N k z C)
    (cost : D.Costed w N limit) (crop : D.Recrop U)
    (tests : T.Tested A M P δ e ε) :
    Box (A.forecast (M.namedStock eq) (T.scaledRow N)) (6*ε) := by
  apply A.bank_bias_capped M eq (T.scaledRow N) (actual_rate (i:=i) ready) ε eps
  intro h j
  suffices gen : ∀ (u : Fin g) (a : Fin (F u).order),A.pinSite h j=⟨u,a⟩ →
      Box (M.mean h (T.scaledRow N u a)) ((atOne i (U.tariff []) u a:Rat)*(ε/(N:Rat))) from
    gen _ _ rfl
  intro u a id
  by_cases hit : u=i
  · subst u
    rw [T.own_rate,M.mean_scale,atOne,ite_eq_left (Eq.refl i)]
    exact scale_box ready.pos
      (T.measured_test A M hs ht P δ e ε p0 profile e0 eps cost crop tests h j a id) Rat.le_refl
  rw [T.other_rate _ hit,M.mean_const,atOne,ite_eq_right hit]
  simp [Box]

end BHPT.AtomPrep.PinMerge.BulkReport
