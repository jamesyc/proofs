module
public import BHPT.AtomPathJointBook
public import BHPT.AtomDecompAGprice
public import BHPT.AtomDecompAJactual

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary PinColor Decomp AtomDecomposition PathCase.PTilt
variable {v g n a : Nat} {H : List (HubPlacement v g)} {δ M : Rat} {P : LoadProfile v}
    {W : RosterJointBook H n a δ M P} {I : Input v} (Q : PathJointBook W I)
    (δ0 : 0<δ/2) (δ1 : δ/2≤1) (M1 : 1≤M+δ/2)

theorem PathJointBook.path_pin_near (x : Fin v)
    (small : PinFill.base v a (M+δ/2)≤1/4) :
    ProfileNear (W.pin.O x) (Q.cutLaw I.positive δ0 δ1 M1 (some x)).first (PinFill.cost v a (M+δ/2)) := by
  have m0 : 0≤M+δ/2 := by grind
  have cap := W.exceptional_partner_count (some x)
  have u := PinFill.base_le I.positive m0 cap
  exact ProfileNear.flip (Rat.le_trans
    (Q.clipped_primary_l1 I.positive δ0 δ1 M1 x (Rat.le_trans u small))
    (PinFill.compare I.positive m0 u cap))

namespace BulkReport
variable {c K : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
    {B : BulkBoard R v c} (X : U.Scaffold v)
    {W' : RosterJointBook X.hub n a δ M P} (Q' : PathJointBook W' I)
    (offer : BulkHubOffer B.paint X.hub)

theorem path_align_cutlaws (profile : offer.profile=W'.pin.O)
    (laws : ∀ t,(B.cell t).source=Q'.cutLaw I.positive δ0 δ1 M1 (R.pinType X t))
    (small : PinFill.base v a (M+δ/2)≤1/4) :
    Aligned (B:=B) X offer (PinFill.cost v a (M+δ/2)) := by
  intro t x e
  rw [profile,laws t,e]
  exact Q'.path_pin_near δ0 δ1 M1 x small

end BulkReport
end BHPT.AtomPrep.PinMerge
