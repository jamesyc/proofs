module
public import BHPT.AtomOldPinBook
public import BHPT.AtomAnchorChargedStart

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}

structure ActualHubAllocation.Kept (A : ActualHubAllocation H M) (k : NativePort v g→Bool) : Prop where
  slots : ∀ i y,y∈A.paidSites i→k (guestSlotPort i y)=true
  edges : ∀ e,e∈A.physicalEdges→k (physicalPort e)=true

/-- Every paid hub edge and tip shares one genuine selected bank
copy. Such copies exist only when both input ports were kept. -/
theorem ActualHubAllocation.kept_of_fibres (A : ActualHubAllocation H M) (B : NativeBank v g)
    (names : B.named (rosterHome H)) (n d : Nat) (keep : NativePort v g→Bool)
    (ω : PlanAddress (B.prepared n keep).colored.length→Bool)
    (chosen : ∀ h j,∃ q∈nativeHubSelectedCopies B n d keep ω h.val,
      A.assigned h j=B.fiberName (rosterHome H) names n keep q) :
    A.Kept keep := by
  have one (h : {h : HubPlacement v g // h∈H}) (j : Fin h.val.pins) :
      keep (physicalPort (A.assigned h j).edge)=true ∧
        keep (guestSlotPort (A.assigned h j).guest (A.assigned h j).tip)=true := by
    obtain ⟨q,_,eq⟩ := chosen h j
    have w := B.colored_ports_available n keep q
    dsimp only at w
    rw [B.fiber_name_line (rosterHome H) names n keep q,←eq,pin_native_edges,pin_native_slots] at w
    exact w
  constructor
  · intro i y m
    obtain ⟨h,j,gg,yy⟩ := A.paid_sites_back i y m
    exact gg ▸ yy ▸ (one h j).2
  · intro e m
    obtain ⟨h,_,l⟩ := List.mem_flatMap.mp m
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp l
    exact (one h j).1

end BHPT.AtomPrep.PinMerge
