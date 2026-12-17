module
public import BHPT.PathCaseAPairBanked

@[expose] public section

/-! Rejoin both orientations into one common physical price and two
slot prices. This is an exact identity, not two unsigned budgets. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern PinColor Decomp AtomDecomposition
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g→Nat} (B : BulkBoard R v c) (M : B.Changes)

theorem path_spur_edge_price (i : Fin g) (y z : Fin v) :
    leafPrice B.paint B.ink B.ground B.status B.tape i y z*B.slotPrice i z=B.edgePrice i y z := by
  classical
  unfold leafPrice slotPrice edgePrice
  by_cases h : B.ground.common i [y,z]
  · have zgood : B.ground.common i [z] := ⟨fun u hu=>h.1 u (List.mem_cons_of_mem _ hu),by simp⟩
    change (if B.ground.common i [y,z] then _ else _)*(if B.ground.common i [z] then _ else _)=
      if B.ground.common i [y,z] then _ else _
    rw [ite_eq_left h,ite_eq_left zgood,ite_eq_left h,Rat.mul_assoc]
  · change (if B.ground.common i [y,z] then _ else _)*_=(if B.ground.common i [y,z] then _ else _)
    rw [ite_eq_right h,ite_eq_right h,Rat.zero_mul]

noncomputable def pathInteriorPredicted (i : Fin g) (y z : Fin v) :=
  (B.ordinaryInner M i y z).goal+B.ideal i z (B.spurParents M)

theorem path_directed_lead_exact (i : Fin g) (y z : Fin v) :
    B.ordinaryPathLead M i y z=B.edgePrice i y z*B.pathInteriorPredicted M i y z := by
  unfold ordinaryPathLead pathInteriorPredicted
  rw [←Rat.mul_assoc,B.path_spur_edge_price i y z,Rat.mul_add]

theorem path_same_edge_price (i : Fin g) (f : Edge v) :
    B.edgePrice i f.high f.low=B.edgePrice i f.low f.high := by
  classical
  have price : edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge f.high f.low=
      edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge f.low f.high := by
    rw [edgeFactor_of_ne _ _ _ _ _ _ f.low_ne_high.symm,edgeFactor_of_ne _ _ _ _ _ _ f.low_ne_high,
      f.canonical_low_high,f.canonical_high_low]
  have swap (y z : Fin v) (h : B.ground.common i [y,z]) : B.ground.common i [z,y] := by
    refine ⟨?_,List.pairwise_cons.mpr ⟨?_,List.pairwise_singleton _ _⟩⟩
    · intro u m
      exact h.1 u ((List.Perm.swap y z []).mem_iff.mp m)
    · intro u m q
      have a := (List.mem_singleton.mp m)
      subst u
      exact (List.pairwise_cons.mp h.2).1 z (by simp) (B.ground.flip z y q)
  have mask :
      B.ground.common i [f.high,f.low]↔B.ground.common i [f.low,f.high] :=
    ⟨swap f.high f.low,swap f.low f.high⟩
  unfold edgePrice
  change (if B.ground.common i [f.high,f.low] then _ else _)=
    if B.ground.common i [f.low,f.high] then _ else _
  by_cases h : B.ground.common i [f.low,f.high]
  · rw [ite_eq_left (mask.mpr h),ite_eq_left h,price,Rat.mul_comm
      (slotFactor B.paint B.status B.tape B.ink.ordinarySlot i f.high)]
  · rw [ite_eq_right (fun m=>h (mask.mp m)),ite_eq_right h]

theorem path_both_reports (live : B.Current M) (loose : ∀ a,(B.cell a).Loose (M a))
    (early : B.Earlier) (cost : D.Costed w v limit) (within : ∀ i,(F i).order≤v)
    (f : Edge v) (err : Rat)
    (ordinary : ∀ i y z,(B.ordinaryInner M i y z).Banked err)
    (parents : ∀ i z,(B.census i z (B.spurParents M) (B.spur_parents_coeffs M)).Banked err) :
    (v:Rat)^2*B.wholeAt M f ≤ B.balance f (fun i=>B.edgePrice i f.low f.high*
      (B.pathInteriorPredicted M i f.low f.high+B.pathInteriorPredicted M i f.high f.low)+
      (B.ordinaryPathFee M i f.low f.high err+B.ordinaryPathFee M i f.high f.low err)) := by
  apply B.full_bill M cost live f
  intro i
  have a := B.path_inward_banked_upper M live loose early cost i f.low f.high (within i) err
    (ordinary i f.low f.high) (parents i f.high)
  have b := B.path_inward_banked_upper M live loose early cost i f.high f.low (within i) err
    (ordinary i f.high f.low) (parents i f.low)
  rw [B.path_directed_lead_exact] at a b
  rw [B.path_same_edge_price i f] at b
  grind

end BHPT.AtomPrep.PinMerge.BulkBoard
