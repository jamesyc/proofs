module
public import BHPT.PathCaseAPrePinIncoming
public import BHPT.TerminalNativePinScore

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble PinMerge PinColor FamilyAnchorState NativeAnchorRun BulkSnapshot TerminalMoments
variable {v g c K w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (X : U.Scaffold v) (R : D.Expansion)
    {L L' : Fin g→Nat} (cost : D.Costed w v L) (base : U.Costed w v L') (dom : D.Recrop U)
    {P : BulkPaint v g c} (A : BulkHubOffer P X.hub) (M : BulkSelection A)
    {Z : List (Fin v)} {r : Nat} (same : A.mask=X.actualPinPool Z r)
    {T : AnchorTags v g} {C τ : Rat} (bound : T.Bounded C)

/-- This seed changes neither paint, merge result, nor color tape. Its laws
and ink are fixed by the original marked/plain catalogue, before any pin. -/
noncomputable def pathPriorSeed (ink : BulkInk c) (reach : Nat)
    (p : Rat) (law : Fin D.jobs.length→EdgeLaw v) (trials : ∀ i,TrialBounds (law i) p) :
    BulkSeed R v c :=
  ⟨P,ink,BulkGauge.state P M.d M.k M.ω,M.σ,X.hub,reach,X.scaffoldPalette,p,law,trials⟩

/-- Old primary pins, old direct links, and physical incoming degree are
cleared by one choice from the color-produced, genuinely two-shore bank.
Extra observers must be present on this very old-pin tape. -/
theorem select_original_prior_pins_with_room (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (direct : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    (v6 : 6≤v) (logs : 16≤v.log2) {m : Nat} (m0 : 0<m) (τ0 : 0<τ)
    (gateTime : priceLimit 4 24 48 τ (C^3)≤v)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (tag : Fin c) (δ e η I : Fin v→Rat) (G ε : Rat) (G0 : 0≤G) (e0 : 0<ε)
    (z0 : 0≤M.ζ) (face : ∀ x z,Box (A.profile x z) G)
    (pinCap : ∀ h∈X.hub,h.pins≤v)
    (columns : ∀ y,(A.incomingColumn D₀ degree tag y).Read P M.d M.k M.ω M.σ (δ y) (e y))
    (precision : ∀ y,3*δ y+(A.incomingColumn D₀ degree tag y).cost P*e y≤η y)
    (upper : ∀ y,A.incomingIdeal y≤I y) (fee0 : ∀ y,0≤M.pathIncomingFee D₀ y (η y) G (I y))
    (cap : Fin v→Nat)
    (margin : ∀ y,0<cap y→(cap y:Rat)+ε*(v:Rat)+M.pathIncomingFee D₀ y (η y) G (I y)≤A.incomingIdeal y)
    (ink : BulkInk c) (reach : Nat)
    (p : Rat) (law : Fin D.jobs.length→EdgeLaw v) (trials : ∀ i,TrialBounds (law i) p)
    (V : BulkSeed.Tests R v) (k : Nat) (err roomCap : Rat)
    (ready : U.Ready L' w v (k+5) err roomCap) (width : ∀ y,(V y).length≤v^k)
    (err0 : 0<err)
    (large : ((PinSample.retentionScale (2*(D₀+1)) ε*dyadicOrder v (k+5):Nat):Rat)≤ε*(v:Rat)/2)
    (other : List (PinSample.Alarm (M.namedStock same).stock))
    (room : (other.map PinSample.Alarm.cost).sum≤2/3) :
    let B := M.namedStock same
    let Seed := X.pathPriorSeed R A M ink reach p law trials
    ∃ q,∃ paid : PinSample.Joint B.stock q,
      Seed.Passed X B V v err roomCap paid ∧
      (∀ a∈X.originalPrimaryPinAlarms R cost dom price logs B m0,a.signal q=false) ∧
      (∀ a∈X.plainGateAlarms base dom bound R cost B direct τ0 gateTime,a.signal q=false) ∧
      (∀ y,cap y≤(B.allocation paid).incomingDegree y) ∧
      (∀ a∈other,a.signal q=false) ∧
      (∀ h j,∃ u∈nativeHubSelectedCopies B.bank B.n B.d B.keep B.tape h.val,
        (B.allocation paid).assigned h j=B.copyName u) := by
  intro B Seed
  have gap (y) (p : 0<cap y) : (cap y:Rat)+ε*(v:Rat)≤B.fixedDrift (fun _ _=>1) y := by
    have low := M.path_incoming_true_drift D₀ degree tag same y (η y) G (I y) G0 z0
      face pinCap ((columns y).weaken (precision y)) (upper y) (fee0 y)
    have h := margin y p
    change _≤(M.namedStock same).fixedDrift (fun _ _=>1) y
    grind only
  let first := X.originalPrimaryPinAlarms R cost dom price logs B m0
  let second := X.plainGateAlarms base dom bound R cost B direct τ0 gateTime
  have firstCost := X.original_primary_pin_few R cost dom price logs (B:=B) v6 m0
  have secondCost := X.plain_gate_cost base dom bound R cost B direct τ0 gateTime logs (by omega)
  change (first.map PinSample.Alarm.cost).sum<1/128 at firstCost
  change (second.map PinSample.Alarm.cost).sum<1/128 at secondCost
  have costAll : (((first++second)++other).map PinSample.Alarm.cost).sum<3/4 := by
    simp only [List.map_append,List.sum_append]
    apply Rat.not_le.mp
    intro h
    exact (by decide +kernel : ¬ (3/4:Rat)≤1/128+1/128+2/3)
      (Rat.le_trans h (rat_add_le (rat_add_le (Rat.le_of_lt firstCost) (Rat.le_of_lt secondCost)) room))
  obtain ⟨q,paid,passes,counts,yes,prov⟩ := Seed.take_all_with_incoming X B V ready (by omega)
    width err0 cap D₀ degree ε e0 gap large _ costAll
  exact ⟨q,paid,passes,fun a m=>yes a (List.mem_append_left _ (List.mem_append_left _ m)),
    fun a m=>yes a (List.mem_append_left _ (List.mem_append_right _ m)),counts,
    fun a m=>yes a (List.mem_append_right _ m),prov⟩

/-- Old primary pins, old direct links, and physical incoming degree are
cleared by one choice from the color-produced, genuinely two-shore bank.
Extra observers must be present on this very old-pin tape. -/
theorem select_original_prior_pins (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (direct : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    (v6 : 6≤v) (logs : 16≤v.log2) {m : Nat} (m0 : 0<m) (τ0 : 0<τ)
    (gateTime : priceLimit 4 24 48 τ (C^3)≤v)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (tag : Fin c) (δ e η I : Fin v→Rat) (G ε : Rat) (G0 : 0≤G) (e0 : 0<ε)
    (z0 : 0≤M.ζ) (face : ∀ x z,Box (A.profile x z) G)
    (pinCap : ∀ h∈X.hub,h.pins≤v)
    (columns : ∀ y,(A.incomingColumn D₀ degree tag y).Read P M.d M.k M.ω M.σ (δ y) (e y))
    (precision : ∀ y,3*δ y+(A.incomingColumn D₀ degree tag y).cost P*e y≤η y)
    (upper : ∀ y,A.incomingIdeal y≤I y) (fee0 : ∀ y,0≤M.pathIncomingFee D₀ y (η y) G (I y))
    (cap : Fin v→Nat)
    (margin : ∀ y,0<cap y→(cap y:Rat)+ε*(v:Rat)+M.pathIncomingFee D₀ y (η y) G (I y)≤A.incomingIdeal y)
    (ink : BulkInk c) (reach : Nat)
    (p : Rat) (law : Fin D.jobs.length→EdgeLaw v) (trials : ∀ i,TrialBounds (law i) p)
    (V : BulkSeed.Tests R v) (k : Nat) (err roomCap : Rat)
    (ready : U.Ready L' w v (k+5) err roomCap) (width : ∀ y,(V y).length≤v^k)
    (err0 : 0<err)
    (large : ((PinSample.retentionScale (2*(D₀+1)) ε*dyadicOrder v (k+5):Nat):Rat)≤ε*(v:Rat)/2)
    (other : List (PinSample.Alarm (M.namedStock same).stock))
    (room : (other.map PinSample.Alarm.cost).sum≤1/2) :
    let B := M.namedStock same
    let Seed := X.pathPriorSeed R A M ink reach p law trials
    ∃ q,∃ paid : PinSample.Joint B.stock q,
      Seed.Passed X B V v err roomCap paid ∧
      (∀ a∈X.originalPrimaryPinAlarms R cost dom price logs B m0,a.signal q=false) ∧
      (∀ a∈X.plainGateAlarms base dom bound R cost B direct τ0 gateTime,a.signal q=false) ∧
      (∀ y,cap y≤(B.allocation paid).incomingDegree y) ∧
      (∀ a∈other,a.signal q=false) ∧
      (∀ h j,∃ u∈nativeHubSelectedCopies B.bank B.n B.d B.keep B.tape h.val,
        (B.allocation paid).assigned h j=B.copyName u) := by
  exact X.select_original_prior_pins_with_room R cost base dom A M same bound price direct v6 logs m0 τ0
    gateTime D₀ degree tag δ e η I G ε G0 e0 z0 face pinCap columns precision upper fee0 cap margin
    ink reach p law trials V k err roomCap ready width err0 large other (Rat.le_trans room (by decide +kernel))

end BHPT.AtomPrep.AtomDecomposition.Scaffold
