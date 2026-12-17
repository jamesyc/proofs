module
public import BHPT.PathCaseAPairUpper
public import BHPT.PathCaseAPairAlarm

@[expose] public section

/-! The native directed bound has precisely two banked source
receipts: the unmarked double read and the marked parent count.
Omission costs are not needed for this one-sided comparison. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern PinColor Decomp AtomDecomposition
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g→Nat} (B : BulkBoard R v c) (M : B.Changes)

noncomputable def ordinaryPathLead (i : Fin g) (y z : Fin v) :=
  B.edgePrice i y z*(B.ordinaryInner M i y z).goal+
    leafPrice B.paint B.ink B.ground B.status B.tape i y z*
      (B.slotPrice i z*B.ideal i z (B.spurParents M))

noncomputable def ordinaryPathFee (i : Fin g) (y z : Fin v) (err : Rat) :=
  B.debit (B.inner i y z) err+
    leafPrice B.paint B.ink B.ground B.status B.tape i y z*
      B.debit (B.census i z (B.spurParents M) (B.spur_parents_coeffs M)) err+
    B.pathEdgeRoleFee*B.pathInWidth i

theorem path_leaf_price_nonneg (i : Fin g) (y z : Fin v) :
    0≤leafPrice B.paint B.ink B.ground B.status B.tape i y z := by
  unfold leafPrice
  split
  · rename_i h
    have yz : y≠z := by
      rintro rfl
      exact (List.pairwise_cons.mp h.2).1 y (by simp)
        (B.ground.inside _ _ (radius_self _ _ _))
    have slot := B.supply.fresh i y (h.1 y (by simp)) B.ink.ordinarySlot (.inl rfl)
    have edge := B.supply.edge y z ((List.pairwise_cons.mp h.2).1 z (by simp)) yz
      B.ink.ordinaryEdge (.inl rfl)
    rw [edgeFactor_of_ne _ _ _ _ _ _ yz,slotFactor,rawFactor,rawFactor,Rat.div_def,Rat.div_def]
    apply Rat.mul_nonneg
    · exact Rat.mul_nonneg (finite_color_term_unit _ _ _ _).1
        (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.not_le.mp (fun x=>Rat.not_le.mpr B.bank.positive
          (Rat.le_trans edge x)))))
    · exact Rat.mul_nonneg (finite_color_term_unit _ _ _ _).1
        (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.not_le.mp (fun x=>Rat.not_le.mpr B.bank.positive
          (Rat.le_trans slot x)))))
  · exact Rat.le_refl

theorem path_inward_banked_upper (live : B.Current M) (loose : ∀ a,(B.cell a).Loose (M a))
    (early : B.Earlier) (cost : D.Costed w v limit) (i : Fin g) (y z : Fin v)
    (within : (F i).order≤v) (err : Rat)
    (ordinary : (B.ordinaryInner M i y z).Banked err)
    (parents : (B.census i z (B.spurParents M) (B.spur_parents_coeffs M)).Banked err) :
    (v:Rat)^2*B.inward M i y z≤B.ordinaryPathLead M i y z+B.ordinaryPathFee M i y z err := by
  have a := B.path_inward_two_reports M live loose i y z
  have b := B.ordinary_inner_price M cost i y z within err ordinary
  have c := (B.slot_bill early cost within z (B.spurParents M) (B.spur_parents_coeffs M) parents).upper
    (fun a _ x=>B.spur_parents_nonneg M a x)
  have F := B.path_leaf_price_nonneg i y z
  have r := Rat.mul_le_mul_of_nonneg_left c F
  unfold ordinaryPathLead ordinaryPathFee
  grind

end BHPT.AtomPrep.PinMerge.BulkBoard
