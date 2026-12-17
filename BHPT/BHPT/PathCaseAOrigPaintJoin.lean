module
public import BHPT.PathCaseAOrigPrimaryPaint
public import BHPT.PathCaseAAnchorSnapshot

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble PinColor AtomDecomposition FamilyAnchorState FamilyAnchorState.NativeAnchorRun BulkSnapshot
variable {v g c K w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (G : BulkBoard R v c)
    {L : Fin g→Nat} {a C s : Rat} {ink : Fin c} (P : NativeAnchorPaint v g c)
    (S : BulkSnapshot G.paint P ink s C a)
    (cost : D.Costed w v L) (disj : ∀ i x,x∈(D i).newOrder→x∉(D i).old)
    (fit : ∀ i,(F i).order≤v)

/-- Frozen weighted source column for every host. Its labels are the
P3 ports, independent of the later chronological anchor draws. -/
noncomputable def pathRawSourceColumns : List (BulkColumn v g c) :=
  (List.finRange v).map (fun z=>R.originalPrimarySlotColumn P z S cost disj fit)

theorem path_raw_source_columns_calibrated
    (few : g≤2*v) (H : List (HubPlacement v g)) (cap : Nat) (room : 2*C^2≤(cap:Rat)) :
    ∀ J∈G.pathRawSourceColumns P S cost disj fit,
      J.Calibrated cap ∧
      (∀ q,J.Far (rosterHome H) q) ∧ J.arity=1 ∧ J.cost G.paint≤(cap:Rat) := by
  intro J h
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
  have p0 := ratio_nonneg (Rat.pow_nonneg (n:=2) S.rate.C0) (Nat.zero_lt_of_lt z.isLt)
  have v0 := Rat.natCast_nonneg (a:=v)
  have vInv := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr
    (Nat.zero_lt_of_lt z.isLt)))
  have vb : (v:Rat)*(C^2/(v:Rat))=C^2 := by
    rw [Rat.div_def,show (v:Rat)*(C^2*(v:Rat)⁻¹)=C^2*((v:Rat)*(v:Rat)⁻¹) by grind only,vInv,Rat.mul_one]
  have gb := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr few) p0
  rw [Rat.natCast_mul,Rat.natCast_ofNat,Rat.mul_assoc,vb] at gb
  refine ⟨⟨by change 0<1; decide,?_,?_⟩,fun q=>R.original_primary_column_far P z S cost disj fit _ q,
    rfl,Rat.le_trans (R.original_primary_column_cost P z S cost disj fit few) room⟩
  · change (v:Rat)*(C^2/(v:Rat))≤(cap:Rat)
    rw [vb]
    have q := Rat.pow_nonneg (n:=2) S.rate.C0
    grind only
  · exact Rat.le_trans gb room

theorem path_raw_source_same_p3
    (order : ∀ i,(D i).newOrder=(U i).newOrder)
    (few : g≤2*v) {d : Nat} {k : BulkKeep v g}
    (ω : PlanAddress (bulkPlanSize G.paint k)→Bool)
    (status : G.status=BulkGauge.state G.paint d k ω)
    (Y : List (BulkColumn v g c)) (registered : G.pathRawSourceColumns P S cost disj fit⊆Y)
    {δ e : Rat} (e0 : 0≤e)
    (read : ∀ A∈Y,A.Read G.paint d k ω G.tape δ e)
    {m : Nat} (z : Fin v) (dark : (Expansion.dark P z).length≤m) :
    R.rawPrimary (P.base z) ≤
      newBill U (baseFare ((aux P).tags G.status G.tape) z (asFare R.primaryWeight))+
        Expansion.primaryPaintFee v m C δ e := by
  let X := R.originalPrimarySlotColumn P z S cost disj fit
  have mem : X∈Y := registered (List.mem_map_of_mem (List.mem_finRange z))
  have h := R.original_primary_raw_lower P z S cost disj fit few e0 (read X mem) dark
  rw [status]
  have eq (f : SourceFare F) : newBill D f=newBill U f := by
    unfold newBill
    simp only [order]
  rwa [eq] at h

end BHPT.AtomPrep.PinMerge.BulkBoard
