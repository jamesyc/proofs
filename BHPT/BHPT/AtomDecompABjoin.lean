module
public import BHPT.AtomDecompABclose

@[expose] public section

/-! The anchor sum used by the bulk pressure ledger splits into the
old nonhub contribution, the ordered pin observations, and the later
charges. All three are evaluated on the same immutable guest. -/
namespace BHPT.AtomPrep.PinMerge.BulkReport
open Coins Nibble Binary PinSample AtomDecomposition
variable {v g c K w N r k : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {limit L : Fin g→Nat} {C z : Rat}
    {i : Fin g} {B : BulkBoard R v c} (T : BulkReport B i)
    (A : U.Scaffold v) {Z : List (Fin v)}
    (O : ActualHubAllocation A.hub (A.actualPinPool Z r))

theorem invoice (crop : D.Recrop U) (n : Nat) :
    ((List.finRange g).map fun j =>
      ((U j).anchors.map fun a => T.scaledRow n j a (B.label j a)).sum).sum =
        (n:Rat)⁻¹*T.delivered := by
  have q := Lens.regroup (.guest i) U (T.scaledRow n) B.label
  rw [Lens.observe,T.one_guest,Lens.places,List.map_singleton,List.sum_singleton] at q
  rw [q,←crop.anchors]
  simp only [T.own_rate,delivered,rat_sum_map_scale]

theorem split_bill (ready : U.Ready L w N k z C) (cost : D.Costed w N limit)
    (crop : D.Recrop U) (bound : T.peak≤C) (keep : A.extendsOld O B.label) :
    (N:Rat)⁻¹*T.delivered = A.skelScore (T.scaledRow N)+A.paidScore O (T.scaledRow N)+
      Scaffold.newScore U (T.scaledRow N) B.label := by
  rw [←T.invoice crop]
  exact (T.rated ready cost crop bound).at_labels A O
    (tariff_modest ready.original ready.nohub ready.fits []).none keep

theorem assembled (ready : U.Ready L w N k z C) (cost : D.Costed w N limit)
    (crop : D.Recrop U) (bound : T.peak≤C) (keep : A.extendsOld O B.label)
    {s p n : Rat} (sk : Box (A.skelScore (T.scaledRow N)) s)
    (pin : Box (A.paidScore O (T.scaledRow N)) p)
    (newer : Box (Scaffold.newScore U (T.scaledRow N) B.label) n) :
    Box ((N:Rat)⁻¹*T.delivered) (s+p+n) := by
  rw [T.split_bill A O ready cost crop bound keep]
  exact (sk.add pin).add newer

end BHPT.AtomPrep.PinMerge.BulkReport
