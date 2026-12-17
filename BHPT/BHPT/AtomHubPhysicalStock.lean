module
public import BHPT.AtomHubCopyRejoin

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g : Nat}

theorem copies_at_zero (k : Nat) : copiesAt k 0=0 := by
  unfold copiesAt
  rw [Rat.mul_zero,show (0:Rat).floor=0 from Rat.floor_intCast 0]
  rfl

theorem NativeBank.colored_ports_available (B : NativeBank v g) (n : Nat) (keep : NativePort v g→Bool)
    (k : Fin (B.prepared n keep).colored.length) :
    let e := (B.prepared n keep).colored[k.val].1
    keep (left e)=true ∧ keep (right e)=true := by
  let P := B.prepared n keep
  have m : P.colored[k.val].1∈P.colored.map Prod.fst :=
    List.mem_map.mpr ⟨P.colored[k.val],List.getElem_mem _,rfl⟩
  rw [P.exact_copies] at m
  obtain ⟨e,_,hm⟩ := List.mem_flatMap.mp m
  have rel := List.mem_replicate.mp hm
  rw [rel.2]
  by_cases p : (keep (left e) && keep (right e))=true
  · simpa only [Bool.and_eq_true] using p
  · have z : B.liveWeight keep e=0 := by unfold PinBank.liveWeight restricted; simp [p]
    have h := rel.1
    rw [z,copies_at_zero] at h
    omega

theorem ActualHubAllocation.guard_safe {H : List (HubPlacement v g)}
    (old : List (Edge v)) (skeleton : Fin g→List (Fin v)) (Z : List (Fin v)) (r : Nat)
    (A : ActualHubAllocation H (actualPinMask H old skeleton Z r))
    (h : {h : HubPlacement v g // h∈H}) (j : Fin h.val.pins) :
    (A.assigned h j).tip∉skeleton h.val.guest ∧ (A.assigned h j).edge∉old ∧
      ¬Within (hubIncidence (rosterHome H)) r (.inr h.val.guest) (.inl (A.assigned h j).tip) := by
  obtain ⟨ne,h₁,h₂,h₃,_⟩ := actual_pin_mask_properties H old skeleton Z r h.val _ (A.guard h j)
  refine ⟨h₁,?_,h₃⟩
  have e : (A.assigned h j).edge=Edge.ofDistinct h.val.site (A.assigned h j).tip ne := by
    unfold PinName.edge
    apply Subtype.ext
    have a := A.host h j
    unfold Edge.ofDistinct
    simp only [a]
  rw [e]
  exact h₂

def ActualHubAllocation.physicalEdges {H : List (HubPlacement v g)}
    {M : HubPlacement v g→Fin v→Bool} (A : ActualHubAllocation H M) : List (Edge v) :=
  H.attach.flatMap (fun h => (List.finRange h.val.pins).map (fun j => (A.assigned h j).edge))

theorem ActualHubAllocation.physical_count {H : List (HubPlacement v g)}
    {M : HubPlacement v g→Fin v→Bool} (A : ActualHubAllocation H M) :
    A.physicalEdges.length=(H.map HubPlacement.pins).sum := by
  unfold ActualHubAllocation.physicalEdges
  rw [List.length_flatMap]
  simp only [List.length_map,List.length_finRange]
  have p := congrArg (List.map HubPlacement.pins) (List.attach_map_subtype_val H)
  exact congrArg List.sum (by simpa only [List.map_map,Function.comp_def] using p)

theorem ActualHubAllocation.physical_distinct {H : List (HubPlacement v g)}
    {M : HubPlacement v g→Fin v→Bool} (A : ActualHubAllocation H M)
    (nd : (H.map hubKey).Nodup) : A.physicalEdges.Nodup := by
  unfold ActualHubAllocation.physicalEdges
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro h _
    apply List.pairwise_map.mpr
    apply (List.nodup_finRange h.val.pins).imp
    intro a b e
    exact A.edge_free h h a b (.inr (fun d => e (Fin.ext d)))
  · have b : H.Nodup :=
      List.Pairwise.of_map hubKey (fun _ _ ne eq => ne (congrArg hubKey eq)) nd
    have hb : (H.attach.map Subtype.val).Nodup := by simpa only [List.attach_map_subtype_val] using b
    have c : H.attach.Nodup :=
      List.Pairwise.of_map Subtype.val (fun _ _ ne eq => ne (congrArg Subtype.val eq)) hb
    apply c.imp
    intro h₁ h₂ ne e em f fm eq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp em
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp fm
    exact A.edge_free h₁ h₂ j k (.inl (fun h => ne (Subtype.ext h))) eq

theorem ActualHubAllocation.adds_exact_physical_stock {H : List (HubPlacement v g)}
    (old : List (Edge v)) (skeleton : Fin g→List (Fin v)) (Z : List (Fin v)) (r : Nat)
    (A : ActualHubAllocation H (actualPinMask H old skeleton Z r))
    (nd : (H.map hubKey).Nodup) (oldDistinct : old.Nodup) :
    (old++A.physicalEdges).Nodup ∧ (old++A.physicalEdges).length=old.length+(H.map HubPlacement.pins).sum := by
  refine ⟨List.nodup_append.mpr ⟨oldDistinct,A.physical_distinct nd,?_⟩,?_⟩
  · intro e em f fm ef
    obtain ⟨h,_,ph⟩ := List.mem_flatMap.mp fm
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ph
    exact (A.guard_safe old skeleton Z r h j).2.1 (ef ▸ em)
  · rw [List.length_append,A.physical_count]

end BHPT.AtomPrep.PinMerge
