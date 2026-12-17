module
public import BHPT.PathCaseASlotScalar
public import BHPT.PathCaseAActualSeatArea

@[expose] public section

/-! Before M is sampled the ordinary slot target must be the corrected
P seat invoice, not the unmarked S demand. A uniform spur charges 1,
which retains the same 2-κ genuine seat cap. -/
namespace BHPT.AtomPrep.PinMerge.SeatPlan
open Coins Nibble Binary Decomp PinColor AtomDecomposition
variable {v g K : Nat} {F : Family g} {D : AtomDecomposition F K} {R : D.Expansion}
    (S : SeatPlan R v) (mark : Fin D.jobs.length→Nat→Bool)

theorem path_density_nonneg (i : Fin g) (y : Fin v) : 0≤S.pathIdealDensity mark i y := by
  unfold pathIdealDensity
  rw [Rat.div_def]
  apply Rat.mul_nonneg _ (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt))))
  apply sum_nonneg
  intro a _
  apply sum_nonneg
  intro x _
  split
  · decide
  · exact Rat.le_of_lt ((S.profile a x).first_pos y)

theorem path_density_area {κ M : Rat} (κ1 : κ≤1) (limits : ∀ a,(S.law a).Envelope κ M)
    (i : Fin g) (y : Fin v) :
    S.pathIdealDensity mark i y≤SSeat.unit v κ*((D.seats i).length:Rat) := by
  let f (a : Fin D.jobs.length) := ((List.finRange _).map fun x : S.Seat a=>
    if mark a x.val then 1 else (S.profile a x).first y).sum
  have e := rat_sum_map_le (D.atGuest i) f (fun a=>(2-κ)*((D.chamber i a).length:Rat))
    (fun a m=>by
      have h := rat_sum_map_le (List.finRange _) (fun x : S.Seat a=>
        if mark a x.val then 1 else (S.profile a x).first y) (fun _=>2-κ)
        (fun x _=>by split; exact (by grind); exact (((limits a).turn (S.side a x)).left y).2)
      rw [rat_sum_const,S.charged i m,Rat.mul_comm] at h
      exact h)
  have a := Rat.mul_le_mul_of_nonneg_right e
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt))))
  rw [rat_sum_map_scale] at a
  refine Rat.le_trans a ?_
  simp only [seats,List.length_flatMap,SSeat.unit,PinColor.cast_sum_nat,List.map_map,Function.comp_def]
  grind

end BHPT.AtomPrep.PinMerge.SeatPlan

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold.PathSourceBank
open Decomp Coins Nibble PinMerge PinColor Binary
variable {v g K n E : Nat} {F : Family g} {U : AtomDecomposition F K}
    {X : U.Scaffold v} {D H : Rat} (v0 : 0<v)
    {J : RosterJointBook X.hub n E D H (rosterLoadProfile X.hub n v0)}
    {G : PColorScale} (B : X.PathSourceBank J G)

theorem path_prepaid_marked_slot_area (C : U.Trim) (R : C.body.Expansion) (seat : SeatPlan R v)
    (mark : Fin C.body.jobs.length→Nat→Bool)
    (order : v=2*n+1) (size : ∀ i,(F i).order≤n+1)
    (κ : Rat) (κ0 : 0<κ) (κD : κ≤D) (D1 : D≤1)
    (limits : ∀ a,(seat.law a).Envelope κ H)
    (pay : 2≤(κ-G.κ)*(v:Rat)) (i : Fin g) (y : Fin v) :
    nativePinMass B.bank (guestSlotPort i y)+seat.pathIdealDensity mark i y≤1-G.κ/2 := by
  have κ1 := Rat.le_trans κD D1
  have h := SSeat.paid order κ0 κ1 (C.path_seat_capacity X size i) pay
  rw [Rat.natCast_add,Rat.mul_add] at h
  exact Rat.le_trans (PinToll.add (J.pin_slot_bound X.skeletonEdges X.occupied X.bound.radius B.bank
    B.lines B.mass κD D1 i y) (seat.path_density_area mark κ1 limits i y)) h

noncomputable def path_marked_targets_from_trim (C : U.Trim) (R : C.body.Expansion) (seat : SeatPlan R v)
    (mark : Fin C.body.jobs.length→Nat→Bool)
    (order : v=2*n+1) (n0 : 0<n) (size : ∀ i,(F i).order≤n+1)
    (D0 : 0<D) (D1 : D≤1) (rem : G.δ≤D)
    (κ : Rat) (κ0 : 0<κ) (κD : κ≤D)
    (limits : ∀ a,(seat.law a).Envelope κ H)
    (pay : 2≤(κ-G.κ)*(v:Rat)) :
    PColorTargets B.bank G :=
  PColorTargets.fromRoster order v0 n0 D0 J X.skeletonEdges X.occupied X.bound.radius B.bank
    B.lines B.mass G rem (seat.pathIdealDensity mark) (seat.path_density_nonneg mark)
      (B.path_prepaid_marked_slot_area v0 C R seat mark order size κ κ0 κD D1 limits pay)

end BHPT.AtomPrep.AtomDecomposition.Scaffold.PathSourceBank
