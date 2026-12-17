module
public import BHPT.AtomDecompAAretag

@[expose] public section

/-! A local conditional bias per original ticket controls the entire
bank-centred signed sum. The total is measured *before* selecting any
ordering or injection. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Nibble PinMerge Coins
variable {g v K c r : Nat} {F : Family g} {U : AtomDecomposition F K}
    (A : U.Scaffold v) {P : BulkPaint v g c} {X : BulkHubOffer P A.hub}
    (M : BulkSelection X) {Z : List (Fin v)} (eq : X.mask=A.actualPinPool Z r)

theorem bank_bias (b : Coefficient F v) (w : ChargeRow F)
    (s : Rat) (local_bound : ∀ h j,
      Box (M.mean h (b (A.pinSite h j).1 (A.pinSite h j).2))
        ((A.pinRow w h j:Rat)*s)) :
    Box (A.forecast (M.namedStock eq) b) ((A.hubSum w:Rat)*s) := by
  unfold forecast hubSum
  apply Tariff.signed_sum
  intro h _
  rw [Orientation.series_map]
  apply Tariff.signed_sum
  intro j _
  rw [M.price_on_bank eq h (b (A.pinSite h j).1 (A.pinSite h j).2)]
  exact local_bound h j

theorem bank_bias_capped {N unit base budget : Nat} (b : Coefficient F v)
    {w : ChargeRow F} (cap : U.RowPrice w N unit base budget)
    (ε : Rat) (e0 : 0≤ε) (local_bound : ∀ h j,
      Box (M.mean h (b (A.pinSite h j).1 (A.pinSite h j).2))
        ((A.pinRow w h j:Rat)*(ε/(unit:Rat)))) :
    Box (A.forecast (M.namedStock eq) b) ((budget:Rat)*ε) := by
  have pay := A.bank_bias M eq b w _ local_bound
  have sum := cap.sum
  rw [A.sources_split cap.off] at sum
  have p : A.hubSum w*1≤budget*unit := by omega
  have r := divide_price cap.unit_pos p e0
  rw [Rat.natCast_ofNat,Rat.mul_one] at r
  exact pay.weaken r

end BHPT.AtomPrep.AtomDecomposition.Scaffold
