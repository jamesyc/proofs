module
public import BHPT.PathCaseAMarkedSeatStock

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold.PathSourceBank
open Decomp Coins Nibble PinMerge PinColor Binary
variable {v g K n E : Nat} {F : Family g} {U : AtomDecomposition F K}
    {X : U.Scaffold v} {D H H' : Rat} (v0 : 0<v)
    {J : RosterJointBook X.hub n E D H (rosterLoadProfile X.hub n v0)}
    {G : PColorScale} (B : X.PathSourceBank J G)

theorem path_prepaid_marked_slot_area_with_envelope (C : U.Trim) (R : C.body.Expansion) (seat : SeatPlan R v)
    (mark : Fin C.body.jobs.length→Nat→Bool)
    (order : v=2*n+1) (size : ∀ i,(F i).order≤n+1)
    (κ : Rat) (κ0 : 0<κ) (κD : κ≤D) (D1 : D≤1)
    (limits : ∀ a,(seat.law a).Envelope κ H')
    (pay : 2≤(κ-G.κ)*(v:Rat)) (i : Fin g) (y : Fin v) :
    nativePinMass B.bank (guestSlotPort i y)+seat.pathIdealDensity mark i y≤1-G.κ/2 := by
  have κ1 := Rat.le_trans κD D1
  have h := SSeat.paid order κ0 κ1 (C.path_seat_capacity X size i) pay
  rw [Rat.natCast_add,Rat.mul_add] at h
  exact Rat.le_trans (PinToll.add (J.pin_slot_bound X.skeletonEdges X.occupied X.bound.radius B.bank
    B.lines B.mass κD D1 i y) (seat.path_density_area mark κ1 limits i y)) h

noncomputable def path_marked_targets_from_trim_with_envelope (C : U.Trim) (R : C.body.Expansion) (seat : SeatPlan R v)
    (mark : Fin C.body.jobs.length→Nat→Bool)
    (order : v=2*n+1) (n0 : 0<n) (size : ∀ i,(F i).order≤n+1)
    (D0 : 0<D) (D1 : D≤1) (rem : G.δ≤D)
    (κ : Rat) (κ0 : 0<κ) (κD : κ≤D)
    (limits : ∀ a,(seat.law a).Envelope κ H')
    (pay : 2≤(κ-G.κ)*(v:Rat)) :
    PColorTargets B.bank G :=
  PColorTargets.fromRoster order v0 n0 D0 J X.skeletonEdges X.occupied X.bound.radius B.bank
    B.lines B.mass G rem (seat.pathIdealDensity mark) (seat.path_density_nonneg mark)
      (B.path_prepaid_marked_slot_area_with_envelope v0 C R seat mark order size κ κ0 κD D1 limits pay)

end BHPT.AtomPrep.AtomDecomposition.Scaffold.PathSourceBank
