module
public import BHPT.PathCaseASlotEnrollment
public import BHPT.PathCaseASlotNumeric
public import BHPT.PathCaseADegreePreDraw

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary Decomp PinColor AtomDecomposition
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g→Nat}

namespace SeatPlan

/-- The pre-draw row target changes only the original marked positions,
not their finally drawn images. -/
noncomputable def pathIdealDensity (S : SeatPlan R v) (mark : Fin D.jobs.length→Nat→Bool)
    (i : Fin g) (y : Fin v) : Rat :=
  (((D.atGuest i).map fun a => ((List.finRange _).map fun x : S.Seat a =>
    if mark a x.val then 1 else (S.profile a x).first y).sum).sum)/(v:Rat)

end SeatPlan

namespace BulkBoard
variable (B : BulkBoard R v c) (M : B.Changes)

private theorem width_cast (i : Fin g) :
    B.pathSlotWidth i=(B.volume i (fun _ _=>1):Rat) := by
  unfold pathSlotWidth volume
  simp only [PinColor.cast_sum_nat,List.map_map,Function.comp_def,DegreeLedger.sum_map_const,
    List.length_finRange,Nat.one_mul]

theorem path_width_le (cost : D.Costed w v limit) (i : Fin g) (within : (F i).order≤v) :
    B.pathSlotWidth i≤3*(v:Rat) := by
  have h := B.volume_cap cost within (fun _ _=>1)
    (fun a x=>Nat.le_add_right 1 (localDegree (B.job a) x))
  rw [B.width_cast i]
  simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr h

theorem path_debit_eq_plain (i : Fin g) (y : Fin v) (e : Rat) :
    B.debit (B.census i y (B.ordinaryCoefficient M) (B.ordinary_coefficient_good M)) e=
      B.debit (B.census i y _ B.plain_coeffs) e := rfl

theorem path_slot_independent_precision (cost : D.Costed w v limit) {κ err : Rat}
    (κ0 : 0<κ)
    (tariff : slotStructuralTariff B.amp B.floor B.μ (κ/2/2)≤w)
    (δsmall : B.δ≤slotTolerance K B.amp B.floor B.μ (κ/2/2))
    (esmall : B.error≤slotTolerance K B.amp B.floor B.μ (κ/2/2))
    (fenceSmall : B.ε≤slotTolerance K B.amp B.floor B.μ (κ/2/2))
    (bankSmall : err≤slotBankCap (κ/2) B.floor)
    (roleSmall : B.pathRoleError≤κ/240)
    (i : Fin g) (y : Fin v) (within : (F i).order≤v) :
    B.debit (B.census i y (B.ordinaryCoefficient M) (B.ordinary_coefficient_good M)) err+
      2*B.pathRoleError*B.pathSlotWidth i≤(v:Rat)*(κ/20) := by
  rw [B.width_cast i]
  exact B.path_slot_cushion cost i y (B.ordinaryCoefficient M) (B.ordinary_coefficient_good M)
    κ0 B.window.err0 roleSmall tariff δsmall esmall fenceSmall bankSmall
    (B.volume i (fun _ _=>1))
    (B.volume_cap cost within (fun _ _=>1)
      (fun a x=>Nat.le_add_right 1 (localDegree (B.job a) x)))

theorem path_slot_target_exact (S : SeatPlan R v) (rate : B.p=S.p)
    (laws : ∀ a,(B.cell a).source=S.law a)
    (mark : Fin D.jobs.length→Nat→Bool) (same : ∀ a x,B.tagged M a x=mark a x.val)
    (v0 : 0<v) (i : Fin g) (y : Fin v) :
    B.pathIdealRow M i y=(v:Rat)*S.pathIdealDensity mark i y := by
  have h := B.read_seat_eq S rate laws
  rw [←h]
  unfold SeatPlan.pathIdealDensity
  have rat0 := Rat.ne_of_gt (Rat.natCast_pos.mpr v0)
  have nv (m : Rat) : (v:Rat)*(m/(v:Rat))=m := by
    rw [Rat.div_def,←Rat.mul_assoc,Rat.mul_comm (v:Rat) m,Rat.mul_assoc,Rat.mul_inv_cancel _ rat0,Rat.mul_one]
  rw [nv]
  unfold pathIdealRow ideal total
  rw [←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  change B.ordinaryCoefficient M a x*((B.cell a).source.orient ((B.cell a).root.polarity (B.cell a).trials x.val)).first y+
    B.spurSlotCoefficient M a x =
    (if mark a x.val then 1 else (B.readSeat.profile a x).first y)
  have loc : ((B.cell a).source.orient ((B.cell a).root.polarity (B.cell a).trials x.val)).first y =
      (B.readSeat.profile a x).first y := by
    unfold SeatPlan.profile SeatPlan.side
    dsimp only [readSeat]
    rw [B.shape a]
    rfl
  rw [loc]
  have u := same a x
  change (M a).marked x.val=mark a x.val at u
  unfold ordinaryCoefficient spurSlotCoefficient
  rw [u]
  split <;> grind

end BulkBoard
end BHPT.AtomPrep.PinMerge
