module
public import BHPT.AtomPinJoint
public import BHPT.AtomAnchorSourceFar

@[expose] public section

/-! Rejoin any genuine joint draw, not just the first entries of
the matching. Every draw preserves exact original free-pin provenance. -/
namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor Binary
variable {v g : Nat}

structure FrozenHubCopies (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool) where
  unique : (H.map hubKey).Nodup
  bank : NativeBank v g
  named : bank.named (rosterHome H)
  lines : bank.lines=(rosterPins H M).map RosterPin.line
  n : Nat
  d : Nat
  keep : NativePort v g→Bool
  tape : PlanAddress (bank.prepared n keep).colored.length→Bool
  enough : ∀ h∈H,h.pins≤bank.selectedHubCount n d keep (rosterHubTest h) tape

namespace FrozenHubCopies

variable {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
variable (B : FrozenHubCopies H M)

abbrev Copy := Fin (B.bank.prepared B.n B.keep).colored.length

noncomputable def fibre (h : {h : HubPlacement v g // h∈H}) : PinSample.Fibre B.Copy :=
  ⟨nativeHubSelectedCopies B.bank B.n B.d B.keep B.tape h.val,h.val.pins,
    native_hub_selected_copies_nodup B.bank B.n B.d B.keep B.tape h.val,by
      rw [native_hub_selected_copies_length]; exact B.enough h.val h.property⟩

noncomputable def stock := H.attach.map B.fibre

theorem stock_length : B.stock.length=H.length := by simp [stock]

noncomputable def hubIndex (h : {h : HubPlacement v g // h∈H}) : Fin B.stock.length :=
  Fin.cast B.stock_length.symm (Classical.choose (List.mem_iff_get.mp h.property))

theorem stock_at (h : {h : HubPlacement v g // h∈H}) :
    B.stock.get (B.hubIndex h)=B.fibre h := by
  let j := Classical.choose (List.mem_iff_get.mp h.property)
  have k : H.get j=h.val := Classical.choose_spec (List.mem_iff_get.mp h.property)
  change (H.attach.map B.fibre)[j.val]=B.fibre h
  rw [List.getElem_map]
  apply congrArg B.fibre
  apply Subtype.ext
  rw [List.getElem_attach]
  exact k

theorem row_legal {L : List (List B.Copy)} (paid : PinSample.Joint B.stock L)
    (h : {h : HubPlacement v g // h∈H}) :
    (B.fibre h).Legal (L.get (Fin.cast paid.length.symm (B.hubIndex h))) := by
  have exactRow := paid.index (B.hubIndex h).val (B.hubIndex h).isLt
  change (B.stock.get (B.hubIndex h)).Legal _ at exactRow
  rwa [B.stock_at h] at exactRow

noncomputable def choice {L : List (List B.Copy)} (paid : PinSample.Joint B.stock L)
    (h : {h : HubPlacement v g // h∈H}) (j : Fin h.val.pins) : B.Copy :=
  let row := L.get (Fin.cast paid.length.symm (B.hubIndex h))
  row.get (Fin.cast (B.row_legal paid h).1.symm j)

theorem choice_mem {L : List (List B.Copy)} (paid : PinSample.Joint B.stock L)
    (h : {h : HubPlacement v g // h∈H}) (j : Fin h.val.pins) :
    B.choice paid h j∈(B.fibre h).bank := (B.row_legal paid h).2.2 (List.get_mem _ _)

theorem choice_inj {L : List (List B.Copy)} (paid : PinSample.Joint B.stock L)
    (h : {h : HubPlacement v g // h∈H}) {j k : Fin h.val.pins}
    (e : B.choice paid h j=B.choice paid h k) : j=k := by
  have idx := (B.row_legal paid h).2.1.getElem_inj.mp e
  exact Fin.ext idx

noncomputable def allocation {L : List (List B.Copy)} (paid : PinSample.Joint B.stock L) :
    ActualHubAllocation H M :=
  rejoin_chosen_hub_copies H M B.unique B.bank B.named B.lines B.n B.d B.keep B.tape
    (B.choice paid) (B.choice_mem paid) (B.choice_inj paid)

theorem allocated_provenance {L : List (List B.Copy)} (paid : PinSample.Joint B.stock L)
    (h : {h : HubPlacement v g // h∈H}) (j : Fin h.val.pins) :
    ∃ k∈nativeHubSelectedCopies B.bank B.n B.d B.keep B.tape h.val,
      (B.allocation paid).assigned h j=B.bank.fiberName (rosterHome H) B.named B.n B.keep k :=
  ⟨B.choice paid h j,B.choice_mem paid h j,rfl⟩

theorem allocated_one_fibre (h : {h : HubPlacement v g // h∈H}) (j : Fin h.val.pins)
    (f : B.Copy→Rat) :
    PinSample.jointMean B.stock (fun L =>
        (L[(B.hubIndex h).val]?).elim 0 (PinSample.valueAt j.val f))=
      (((B.fibre h).bank.map f).sum)*((B.fibre h).bank.length:Rat)⁻¹ := by
  rw [PinSample.joint_observes_one _ _ _ (B.hubIndex h).isLt]
  change PinSample.takeMean (B.stock.get (B.hubIndex h)).bank (B.stock.get (B.hubIndex h)).need
    (PinSample.valueAt j.val f)=_
  rw [B.stock_at]
  exact PinSample.uniform_slot_observable (B.fibre h).bank h.val.pins j.val
    (B.fibre h).distinct (B.fibre h).enough j.isLt f

theorem realized_one_fibre {L : List (List B.Copy)} (paid : PinSample.Joint B.stock L)
    (h : {h : HubPlacement v g // h∈H}) (j : Fin h.val.pins)
    (f : PinName v g→Rat) :
    (L[(B.hubIndex h).val]?).elim 0
      (PinSample.valueAt j.val (f ∘ B.bank.fiberName (rosterHome H) B.named B.n B.keep))=
        f ((B.allocation paid).assigned h j) := by
  have place : (B.hubIndex h).val<L.length := paid.length.symm ▸ (B.hubIndex h).isLt
  rw [List.getElem?_eq_getElem place]
  simp only [Option.elim_some,PinSample.valueAt,allocation,rejoin_chosen_hub_copies]
  have hc : j.val<L[(B.hubIndex h).val].length :=
    (B.row_legal paid h).1.symm ▸ j.isLt
  rw [List.getElem?_eq_getElem hc]
  rfl

end FrozenHubCopies
end BHPT.AtomPrep.PinMerge
