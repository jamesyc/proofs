module
public import BHPT.AtomDecompZreport

@[expose] public section

/-! The color ledger and injection ledger share the very same
physical winner bank. Changing the proof of the old mask equality
changes neither its order nor the actual addresses. -/
namespace BHPT.AtomPrep.PinMerge.BulkSelection
open Coins Nibble Binary PinColor
variable {g v c : Nat} {P : BulkPaint v g c} {H : List (HubPlacement v g)}
    {X : BulkHubOffer P H} (M : BulkSelection X)
    {mask : HubPlacement v g→Fin v→Bool} (eq : X.mask=mask)

noncomputable def namedStock : FrozenHubCopies H mask where
  unique := M.stock.unique
  bank := M.stock.bank
  named := M.stock.named
  lines := eq ▸ M.stock.lines
  n := M.stock.n
  d := M.stock.d
  keep := M.stock.keep
  tape := M.stock.tape
  enough := M.stock.enough

theorem same_fibre (h : {h // h∈H}) :
    ((M.namedStock eq).fibre h).bank=(M.stock.fibre h).bank := rfl

theorem same_tip (j : M.stock.Copy) :
    ((M.namedStock eq).copyName j).tip=(M.stock.copyName j).tip := rfl

theorem price_on_bank (h : {h // h∈H}) (f : Fin v→Rat) :
    (((M.namedStock eq).fibre h).bank.map fun j => f (((M.namedStock eq).copyName j).tip)).sum *
      (((M.namedStock eq).fibre h).bank.length:Rat)⁻¹ = M.mean h f :=
  Rat.mul_comm _ _

end BHPT.AtomPrep.PinMerge.BulkSelection

namespace BHPT.AtomPrep.AnchorTopology.Sound
variable {T : Tree} {K : Nat} {D : AnchorTopology T K} (s : D.Sound)
include s

theorem no_old_direct {z : Fin T.order} (h : z∈D.old) : D.direct z=[] :=
  List.eq_nil_iff_forall_not_mem.mpr fun a m =>
    s.new_not_old ((s.directExact z a).mp m).1 h

theorem no_old_bridge {z : Fin T.order} (h : z∈D.old) : D.bridge z=[] :=
  List.eq_nil_iff_forall_not_mem.mpr fun a m =>
    s.new_not_old ((s.bridgeExact z a).mp m).1 h

end BHPT.AtomPrep.AnchorTopology.Sound
