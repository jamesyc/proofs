module
public import BHPT.PhysicalHubInvoice
public import BHPT.PathCaseAPinShoreLower
public import BHPT.PhysicalPrimaryWidth

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble PinMerge PinColor FamilyAnchorState NativeAnchorRun
variable {v g K c w n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (X : U.Scaffold v) (R : D.Expansion)
    {L L' : Fin g→Nat} (base : U.Costed w v L) (cost : D.Costed w v L')
    (dom : D.Recrop U) (v0 : 0<v)

private theorem volume_cap {m s : Rat} (v0 : 0<v)
    (m0 : 0≤m) (price : s≤48*(v:Rat)*(v:Rat)) :
    (v:Rat)⁻¹*(m/(v:Rat)*s)≤48*m := by
  have p := Rat.natCast_pos.mpr v0
  have o := Rat.mul_inv_cancel _ (Rat.ne_of_gt p)
  have a := Rat.le_of_lt (Rat.inv_pos.mpr p)
  have r := Rat.mul_le_mul_of_nonneg_left price (Rat.mul_nonneg m0 a)
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left r a)
  rw [show (v:Rat)⁻¹*(m*(v:Rat)⁻¹*(48*(v:Rat)*(v:Rat)))=48*m*
       ((v:Rat)*(v:Rat)⁻¹)*((v:Rat)*(v:Rat)⁻¹) by grind only,o,Rat.mul_one,Rat.mul_one]
  exact Rat.le_refl

variable (fee : U.Modest R.primaryWeight (24*v))
    {P : BulkPaint v g c} (A : BulkHubOffer P X.hub)
    (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀) (tag : Fin c)
    (M : BulkSelection A)

theorem path_primary_hub_paid {mask : HubPlacement v g→Fin v→Bool} (same : A.mask=mask)
    {a A₀ : Nat} {d H : Rat} {V : LoadProfile v}
    (J : RosterJointBook X.hub a A₀ d H V) (H0 : 0≤H) (guests : g≤2*v) (profile : A.profile=J.pin.O)
    (z0 : 0≤M.ζ) {δ e : Rat} (δ0 : 0≤δ) (e0 : 0≤e)
    (read : ∀ u∈X.wideColumns fee A Q low D₀ degree tag,
      u.Read P M.d M.k M.ω M.σ δ e) (y : Fin v) :
    X.primaryHubGoal R J.pin.O y ≤ (v:Rat)*(M.namedStock same).fixedDrift
      (X.pinRow R.primaryWeight) y + X.hubFee R fee A Q low D₀ M H δ e y := by
  have col := read _ (List.mem_map_of_mem (a:=y) (List.mem_finRange _))
  have sum := X.wide_mass fee guests
  have L0 : 0≤24*(v:Rat) := Rat.mul_nonneg (by decide) Rat.natCast_nonneg
  have G0 : 0≤H := H0
  have scale0 := Rat.mul_nonneg P.bank.scale_nonneg A.upper0
  have e1 := Rat.mul_nonneg (show (0:Rat)≤48 by decide) scale0
  have p : 0≤(v:Rat) := Rat.natCast_nonneg
  have i1 := Rat.mul_nonneg G0
    (Rat.mul_nonneg (Rat.mul_nonneg (show (0:Rat)≤48 by decide) p) p)
  rw [←profile]
  apply (X.widePrice fee A Q low).weighted_shore_lower A D₀ degree tag y M
    (X.wideRates R.primaryWeight) rfl same L0 G0 e1 i1 _ (X.wide_box fee)
    (volume_cap A.order scale0 sum) (Rat.mul_le_mul_of_nonneg_left sum G0) z0 δ0 e0 col
  rw [profile]
  exact J.pin.absolute


theorem path_old_pin_lower {S : List (Fin v)} {r : Nat}
    (B : FrozenHubCopies X.hub (X.actualPinPool S r))
    {q : List (List B.Copy)} (paid : PinSample.Joint B.stock q)
    (off : U.offHubs R.primaryWeight)
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    (start : NativeAnchorState U v O E) (empty : ∀ i,(start.cur.A i).1=0)
    (stay : X.extendsOld (B.allocation paid) start.cur.label) (y : Fin v) :
    PinSample.fibreSum ((B.fixedScores (X.pinRow R.primaryWeight) y).map Prod.snd) q ≤
      start.cur.measuredWeight R.primaryWeight [y] := by
  rw [B.real_fixed_score paid,measuredWeight]
  have old := X.old_target (B.allocation paid) off y
  apply Nat.le_trans (Nat.le_add_left _ _)
  rw [←old]
  apply Nat.le_of_eq
  apply congrArg Series
  funext i
  rw [measuredRow,empty i,AnchorTopology.placedIDs,List.take_zero,List.append_nil]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x m
  rw [stay i x m]
  simp only [List.mem_singleton,eq_comm (a:=y)]

section ActualWeightedPins
variable {m s' Q₀ : Nat}
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v)) (big : 16≤v.log2)
    {Z : List (Fin v)} {r : Nat}

variable (B : FrozenHubCopies X.hub (X.actualPinPool Z r)) in
noncomputable def originalPrimaryPinAlarms (m0 : 0<m) :=
  B.weightedFloorAlarms (X.pinRow R.primaryWeight) (Nat.succ_pos _) m0
    (X.primary_chord_width R cost dom price big)

theorem original_primary_pin_few (large : 6≤v) (m0 : 0<m) :
    ((X.originalPrimaryPinAlarms R cost dom price big B m0).map PinSample.Alarm.cost).sum < 1/128 :=
  B.weighted_floor_price _ _ _ _ large

variable (fee : U.Modest R.primaryWeight (24*v))
    {P : BulkPaint v g c} (A : BulkHubOffer P X.hub)
    (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀) (tag : Fin c)
    (M : BulkSelection A) (same : A.mask=X.actualPinPool Z r)
    {a A₀ : Nat} {d H : Rat} {V : LoadProfile v}
    (J : RosterJointBook X.hub a A₀ d H V) (H0 : 0≤H) (guests : g≤2*v) (profile : A.profile=J.pin.O)
    (z0 : 0≤M.ζ) {δ e : Rat} (δ0 : 0≤δ) (e0 : 0≤e)
    (e1 : e≤1) (d1 : δ≤1) (mark : 3+96*(P.bank.scale*A.upper)≤(Q₀:Rat))
    (read : ∀ u∈X.wideColumns fee A Q low D₀ degree tag,u.Read P M.d M.k M.ω M.σ δ e)

include H0 guests profile z0 δ0 e0 e1 d1 mark read in
theorem original_primary_pin_floor (m0 : 0<m) (s0 : 0<s') (tilt : Q₀*s'≤m)
    (room : (5*K+1)*(14*m+2)*s'≤v.log2^2)
    {q : List (List (M.namedStock same).Copy)} (paid : PinSample.Joint (M.namedStock same).stock q)
    (pin : ∀ a∈X.originalPrimaryPinAlarms R cost dom price big (M.namedStock same) m0,a.signal q=false)
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    (start : NativeAnchorState U v O E) (empty : ∀ i,(start.cur.A i).1=0)
    (stay : X.extendsOld ((M.namedStock same).allocation paid) start.cur.label) (y : Fin v) :
    X.primaryHubGoal R J.pin.O y ≤
      (v:Rat)*(start.cur.measuredWeight
        R.primaryWeight [y]:Rat) +
      ((v:Rat)*(2*((v:Rat)/(s':Rat)))+X.hubFee R fee A Q low D₀ M H δ e y) := by
  have h := X.path_primary_hub_paid R fee A Q low D₀ degree tag M same J H0 guests profile z0 δ0 e0 read y
  have drift := X.wide_drift fee A Q low D₀ degree tag M same guests e0 e1 d1 mark read y
  have pay := (M.namedStock same).weighted_floor_paid (X.pinRow R.primaryWeight) (Nat.succ_pos _) m0
    (X.primary_chord_width R cost dom price big) pin y drift
  have obs := Rat.natCast_le_natCast.mpr (X.path_old_pin_lower R _ paid fee.none start empty stay y)
  have extra := Scaffold.chord_afford big K m s' Q₀ s0 tilt room
  have T := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans pay (Rat.le_trans (Rat.add_le_add_right.mpr obs) (Rat.add_le_add_left.mpr extra)))
    (Rat.natCast_nonneg (a:=v))
  grind only

end ActualWeightedPins

end BHPT.AtomPrep.AtomDecomposition.Scaffold
