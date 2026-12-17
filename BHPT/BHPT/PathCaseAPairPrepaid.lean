module
public import BHPT.PathCaseAPairPaidBank

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble PinColor Decomp AtomDecomposition FamilyAnchorState NativeAnchorRun BulkSnapshot
open PinSample FrozenHubCopies
variable {v g c K w t q : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    (H : BulkBoard R v c) (P : NativeAnchorPaint v g c)
    {α ρ C τ₀ τ₁ : Rat} {L M : Fin g→Nat}
    (base : U.Costed t v L) (dom : D.Recrop U) (cost : D.Costed w v M)
    (supply : InkSupply H.paint H.ink H.ground ρ) (pos : 0<ρ) (α0 : 0≤α) (rate : (v:Rat)*H.before.p≤α)
    (X : U.Scaffold v) {Z : List (Fin v)} {r₀ : Nat}
    (B : FrozenHubCopies X.hub (X.actualPinPool Z r₀))
    (low : B.DriftBasis (X.pinRow (U.tariff [])) q)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (τ0 : 0<τ₀) (large : sparseCut 4 (5*K) q τ₀ (ρ⁻¹*α)≤v)
    (bound : ((aux P).tags H.status H.tape).Bounded C)
    (fit : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    (τ1 : 0<τ₁) (large' : priceLimit 4 24 48 τ₁ (2*(ρ⁻¹*α*C^3))≤v)
    (A : NativeAnchorState U v O E) (empty : ∀ i,(A.cur.A i).1=0)
    {L' : List (List B.Copy)} (paid : Joint B.stock L')
    (stay : X.extendsOld (B.allocation paid) A.cur.label)
    (order : ∀ i,(D i).newOrder=(U i).newOrder)

noncomputable def pathPaidProjection (f : Edge v) : Rat :=
  H.before.oldEstimate H.ground H.paint H.ink H.status H.tape ((aux P).tags H.status H.tape) X B f

include empty stay order in
theorem path_paid_arrival_projection
    (pins : ∀ a∈H.before.pairPinMenu H.ground H.paint H.ink H.status H.tape cost dom
      supply pos α0 rate X B low price τ0 large,a.signal L'=false)
    (direct : ∀ a∈H.before.oldGateMenu H.ground H.paint H.ink H.status H.tape cost base dom
      supply pos α0 rate _ bound X B fit τ1 large',a.signal L'=false)
    (f : Edge v) :
    H.pathPaidArrivalBank P A f ≤
      H.pathPaidProjection P X B f+(v:Rat)^2*(X.skelScore (H.before.pairProbe H.ground H.paint H.ink
      H.status H.tape f)+τ₀+τ₁) := by
  let S := H.before
  let T := (aux P).tags H.status H.tape
  let a := preAnchorArrivalFare H.ground H.paint H.ink H.status H.tape S f.low f.high
  let b := preAnchorArrivalFare H.ground H.paint H.ink H.status H.tape S f.high f.low
  have K := H.path_pair_pin_paid cost dom supply pos α0 rate X B low price τ0 large A empty paid stay pins f
  have al := direct _ (List.mem_map_of_mem (f:=S.oldGateAlarm H.ground H.paint H.ink H.status H.tape cost
    base dom supply pos α0 rate T bound X B fit τ1 large') (Edge.mem_complete f))
  have J := X.path_pair_watch_paid base dom bound (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pos)) α0)
    (S.pin_under H.ground H.paint H.ink H.status H.tape cost dom supply pos α0 rate f.low f.high)
    (S.pin_under H.ground H.paint H.ink H.status H.tape cost dom supply pos α0 rate f.high f.low)
    B fit τ1 large' paid A empty stay order f al
  unfold pathPaidArrivalBank pathPaidProjection SeatPlan.oldEstimate SeatPlan.gateProbe banked
  dsimp only at K ⊢
  rw [H.measured_fare_preanchor S rfl,H.measured_fare_preanchor S rfl] at K ⊢
  have eq (c : SourceFare F) : newBill U c=newBill D c := by
    unfold newBill
    simp only [order]
  rw [eq,eq]
  change oldDirect A T f.high a+oldDirect A T f.low b≤_ at J
  grind

end BHPT.AtomPrep.PinMerge.BulkBoard
