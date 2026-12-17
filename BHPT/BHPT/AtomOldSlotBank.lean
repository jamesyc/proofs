module
public import BHPT.AtomOldPinsOwnership

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

variable {g v : Nat} {H : List (HubPlacement v g)}
variable {Z : List (Fin v)} {r : Nat} {S : Fin g→List (Fin v)} {E : List (Edge v)}

variable (O : ActualHubAllocation H (actualPinMask H E S Z r))

theorem ActualHubAllocation.paid_sites_mem (i : Fin g)
    (h : {h : HubPlacement v g // h∈H}) (j : Fin h.val.pins) (guest : h.val.guest=i) :
    (O.assigned h j).tip∈O.paidSites i :=
  List.mem_flatMap.mpr ⟨h,List.mem_filter.mpr ⟨List.mem_attach _ _,decide_eq_true guest⟩,
    List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩

theorem ActualHubAllocation.paid_sites_distinct (i : Fin g) (nd : (H.map hubKey).Nodup) :
    (O.paidSites i).Nodup := by
  let G := H.attach.filter fun h => decide (h.val.guest=i)
  have hnd : G.Nodup := (Decomp.attach_nd
    (List.Pairwise.of_map hubKey (fun _ _ ne e => ne (congrArg hubKey e)) nd)).filter _
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro h _
    exact List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun {j k} ne e =>
      O.slot_free h h j k (.inr (fun p => ne (Fin.ext p))) ⟨(O.guest h j).trans (O.guest h k).symm,e⟩))
  · apply hnd.imp_of_mem
    intro h k hm km hk u um w wm same
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp um
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp wm
    have hG := of_decide_eq_true (List.mem_filter.mp hm).2
    have kG := of_decide_eq_true (List.mem_filter.mp km).2
    have g : (O.assigned h a).guest=(O.assigned k b).guest :=
      ((O.guest h a).trans hG).trans ((O.guest k b).trans kG).symm
    exact O.slot_free h k a b (.inl (fun e => hk (Subtype.ext e))) ⟨g,same⟩

theorem ActualHubAllocation.combined_slots_distinct (i : Fin g)
    (nd : (H.map hubKey).Nodup) (skel : (S i).Nodup) : (S i++O.paidSites i).Nodup := by
  refine List.nodup_append.mpr ⟨skel,O.paid_sites_distinct i nd,?_⟩
  intro x xm y ym h
  obtain ⟨g,gm,py⟩ := List.mem_flatMap.mp ym
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp py
  have gi := of_decide_eq_true (List.mem_filter.mp gm).2
  exact (O.guard_safe E S Z r g j).1 (by rw [gi,←h]; exact xm)

end PinMerge

namespace AtomDecomposition.Scaffold
open PinMerge
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K} (A : D.Scaffold v)
variable {Z : List (Fin v)} {r : Nat} (O : ActualHubAllocation A.hub (A.actualPinPool Z r))

def oldSlots (i : Fin g) := A.occupied i++O.paidSites i
def oldEdges := A.skeletonEdges++O.physicalEdges

theorem old_slots_nd (i : Fin g) : (A.oldSlots O i).Nodup :=
  O.combined_slots_distinct i A.hub_key_nd (A.occupied_nd i)

theorem old_edges_nd : (A.oldEdges O).Nodup :=
  (O.adds_exact_physical_stock A.skeletonEdges A.occupied Z r A.hub_key_nd A.skeleton_edges_nd).1

theorem old_slot_cover (i : Fin g) (x : Fin (F i).order) (m : x∈(D i).old) :
    A.oldLabel O i x∈A.oldSlots O i := by
  by_cases h : x∈(D i).skeleton
  · rw [A.label_keeps_scaffold O h]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨x,h,rfl⟩)
  · obtain ⟨y,p⟩ := A.old_is_pin m h
    rw [A.label_pin O p]
    exact List.mem_append_right _ (O.paid_sites_mem i _ (A.pinIndex p) (A.hostHub_guest (A.hubOf p)))

end AtomDecomposition.Scaffold
end BHPT.AtomPrep
