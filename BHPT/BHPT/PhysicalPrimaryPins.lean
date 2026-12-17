module
public import BHPT.PhysicalPrimaryWidth

@[expose] public section

/-! A single pre-registered host winner column pays both the coarse drift cap
and the lower score. The accompanying weighted alarm is read on the
very injection used by the actual first layout. -/
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion SmallMenu
variable {v g K w l n m s Q₀ c : Nat} {F : Family g}
    (S : Stage F K w l v) (crop : S.Crops) (X : S.uncut.Scaffold v)
    (R : (S.result crop).Expansion)
    {L : Fin g→Nat} (cost : (S.result crop).Costed w v L)
    (dom : (S.result crop).Recrop S.uncut)
    (price : S.uncut.RowPrice (S.uncut.tariff []) v v (5*K) (12*v))
    (big : 16≤v.log2)
    {Z : List (Fin v)} {r : Nat}
    (B : FrozenHubCopies X.hub (X.actualPinPool Z r))

theorem old_pin_lower {q : List (List B.Copy)} (paid : PinSample.Joint B.stock q)
    (off : S.uncut.offHubs R.primaryWeight)
    (pair cap : Nat) (y : Fin v) :
    PinSample.fibreSum ((B.fixedScores (X.pinRow R.primaryWeight) y).map Prod.snd) q ≤
      (S.freshStart crop X (B.allocation paid) pair cap).cur.measuredWeight R.primaryWeight [y] := by
  rw [B.real_fixed_score paid,measuredWeight]
  have old := X.old_target (B.allocation paid) off y
  apply Nat.le_trans (Nat.le_add_left _ _)
  rw [←old]
  apply Nat.le_of_eq
  apply congrArg Series
  funext i
  rw [measuredRow,S.fresh_empty,AnchorTopology.placedIDs,List.take_zero,List.append_nil]
  change _ = (((S.uncut i).old).map fun a=>
    if X.oldLabel (B.allocation paid) i a∈[y] then R.primaryWeight i a else 0).sum
  simp only [List.mem_singleton,eq_comm (a:=y)]

noncomputable def primaryPinAlarms (m0 : 0<m) :=
  B.weightedFloorAlarms (X.pinRow R.primaryWeight) (Nat.succ_pos _) m0
    (X.primary_chord_width R cost dom price big)

theorem primary_pin_few (large : 6≤v) (m0 : 0<m) :
    ((S.primaryPinAlarms crop X R cost dom price big B m0).map PinSample.Alarm.cost).sum < 1/128 :=
  B.weighted_floor_price _ _ _ _ large

variable (fee : S.uncut.Modest R.primaryWeight (24*v))
    {P : BulkPaint v g c} (A : BulkHubOffer P X.hub)
    (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀) (tag : Fin c)
    (M : BulkSelection A) (same : A.mask=X.actualPinPool Z r)
    (J : TipBook R X n) (guests : g≤2*v) (profile : A.profile=J.book.pin.O)
    (aligned : M.p=M.q) (z0 : 0≤M.ζ) {δ e : Rat} (δ0 : 0≤δ) (e0 : 0≤e)
    (e1 : e≤1) (d1 : δ≤1) (mark : 3+96*(P.bank.scale*A.upper)≤(Q₀:Rat))
    (read : ∀ u∈X.wideColumns fee A Q low D₀ degree tag,u.Read P M.d M.k M.ω M.σ δ e)

include guests profile aligned z0 δ0 e0 e1 d1 mark read in
theorem primary_pin_floor (m0 : 0<m) (s0 : 0<s) (tilt : Q₀*s≤m)
    (room : (5*K+1)*(14*m+2)*s≤v.log2^2)
    {q : List (List (M.namedStock same).Copy)} (paid : PinSample.Joint (M.namedStock same).stock q)
    (pin : ∀ a∈S.primaryPinAlarms crop X R cost dom price big (M.namedStock same) m0,a.signal q=false)
    (pair cap : Nat) (y : Fin v) :
    X.primaryHubGoal R J.book.pin.O y ≤
      (v:Rat)*((S.freshStart crop X ((M.namedStock same).allocation paid) pair cap).cur.measuredWeight
        R.primaryWeight [y]:Rat) +
      ((v:Rat)*(2*((v:Rat)/(s:Rat)))+X.hubFee R fee A Q low D₀ M J.M δ e y) := by
  have h := X.primary_hub_paid R fee A Q low D₀ degree tag M same J guests profile aligned z0 δ0 e0 read y
  have drift := X.wide_drift fee A Q low D₀ degree tag M same guests e0 e1 d1 mark read y
  have pay := (M.namedStock same).weighted_floor_paid (X.pinRow R.primaryWeight) (Nat.succ_pos _) m0
    (X.primary_chord_width R cost dom price big) pin y drift
  have obs := Rat.natCast_le_natCast.mpr (S.old_pin_lower crop X R _ paid fee.none pair cap y)
  have extra := Scaffold.chord_afford big K m s Q₀ s0 tilt room
  have T := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans pay (Rat.le_trans (Rat.add_le_add_right.mpr obs) (Rat.add_le_add_left.mpr extra)))
    (Rat.natCast_nonneg (a:=v))
  grind only

end BHPT.AtomPrep.Decomp.Stage
