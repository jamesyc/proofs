module
public import BHPT.AtomDecompVeval

@[expose] public section

/-! A signed test specifies *which pin position* is charged
as well as the physical destination. Its domain is the original
hub list, and no additional independent copies are introduced. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinSample PinSample.Meter
variable {v g : Nat}

structure PinArray (H : List (HubPlacement v g)) where
  read : (h : {h // h∈H})→Fin h.val.pins→Fin v→Rat
  width : (h : {h // h∈H})→Fin h.val.pins→Rat
  positive : ∀ h j,0≤width h j
  credit : ∀ h j y,Box (read h j y) (width h j)

variable {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}

namespace PinArray

def squareCost (P : PinArray H) := (H.attach.map fun h =>
  ((List.finRange h.val.pins).map fun j => P.width h j*P.width h j).sum).sum

def debit (P : PinArray H) (O : ActualHubAllocation H M) := (H.attach.map fun h =>
  ((List.finRange h.val.pins).map fun j => P.read h j (O.assigned h j).tip).sum).sum

structure Safe (P : PinArray H) (q : TailScale) : Prop where
  jump : ∀ h j,q.scale*(4*P.width h j)≤1/2
  burn : 32*q.scale*q.scale*P.squareCost≤1/2

end PinArray

namespace FrozenHubCopies
variable (B : FrozenHubCopies H M)

noncomputable def signedCard (P : PinArray H) (h : {h // h∈H}) (j : Fin h.val.pins) :
    Card B.Copy :=
  Card.priced (P.width h j) (fun k => P.read h j (B.copyName k).tip)
    (P.positive h j) (fun _ => P.credit _ _ _)

noncomputable def signedRows (P : PinArray H) : List (Block B.Copy) :=
  H.attach.map fun h => Block.indexed (B.fibre h) (B.signedCard P h)

noncomputable def factual (P : PinArray H) := Block.sample (B.signedRows P)

noncomputable def conditioned (P : PinArray H) := (H.attach.map fun h =>
  ((List.finRange h.val.pins).map fun j =>
    ((B.fibre h).bank.map (fun k => P.read h j (B.copyName k).tip)).sum*
      ((B.fibre h).bank.length:Rat)⁻¹).sum).sum

theorem source_signed (P : PinArray H) : Block.source (B.signedRows P)=B.stock := by
  rw [Block.source,signedRows,List.map_map]
  rfl

theorem reserve_signed (P : PinArray H) : Block.reserve (B.signedRows P)=P.squareCost := by
  simp only [Block.reserve,signedRows,Block.indexed,power,List.map_map,Function.comp_def,
    PinArray.squareCost,signedCard,Card.priced,fibre]

theorem small_signed {P : PinArray H} {q : TailScale} (good : P.Safe q) :
    Block.Small (B.signedRows P) q.scale :=
  Block.small_map B.fibre (B.signedCard P) H.attach q.scale good.jump

theorem predicted_signed (P : PinArray H) : Block.predicted (B.signedRows P)=B.conditioned P := by
  rw [Block.predicted,signedRows,List.map_map,conditioned]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  have a := Card.center_position (B.signedCard P h) _ (B.fibre h).distinct (B.fibre h).enough
  simp only [signedCard,Card.value_priced] at a
  exact a

theorem conditional_mean (P : PinArray H) :
    jointMean B.stock (B.factual P)=B.conditioned P := by
  have a := Block.center_exact (B.signedRows P)
  rwa [B.source_signed,B.predicted_signed] at a

end FrozenHubCopies
end BHPT.AtomPrep.PinMerge
