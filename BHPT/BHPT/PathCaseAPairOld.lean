module
public import BHPT.PathCaseAPairPredicted
public import BHPT.EdgePinsForecast

@[expose] public section

/-! The initial pin-payment part of the P fixed-edge compensator.
The same native weighted tip-pair tests from the frozen pin draw apply
even though the two fare arrays are built from the actual crop. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open PinColor Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition Decomp
open PinSample FrozenHubCopies BulkSnapshot
variable {v g K c w q : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
    (H : BulkBoard R v c) {α ρ τ : Rat} {limit : Fin g→Nat}
    (cost : D.Costed w v limit) (dom : D.Recrop U)
    (supply : InkSupply H.paint H.ink H.ground ρ) (pos : 0<ρ) (α0 : 0≤α) (rate : (v:Rat)*H.before.p≤α)
    (X : U.Scaffold v) {Z : List (Fin v)} {r₀ : Nat}
    (B : FrozenHubCopies X.hub (X.actualPinPool Z r₀))
    (low : BHPT.AtomPrep.PinMerge.FrozenHubCopies.DriftBasis B (X.pinRow (U.tariff [])) q)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (τ0 : 0<τ) (large : sparseCut 4 (5*K) q τ (ρ⁻¹*α)≤v)
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    (A : NativeAnchorState U v O E)
    (empty : ∀ i,(A.cur.A i).1=0)
    {L : List (List B.Copy)} (paid : Joint B.stock L)
    (stay : X.extendsOld (B.allocation paid) A.cur.label)
    (pass : ∀ a∈H.before.pairPinMenu H.ground H.paint H.ink H.status H.tape cost dom
      supply pos α0 rate X B low price τ0 large,a.signal L=false)

include empty stay pass in
theorem path_pair_pin_paid (f : Edge v) :
    let a := H.measuredArrivalFare f.low f.high
    let b := H.measuredArrivalFare f.high f.low
    (v:Rat)*(A.cur.realizedFare a f.high+A.cur.realizedFare b f.low)≤
      (v:Rat)^2*(X.skelScore (H.before.pairProbe H.ground H.paint H.ink H.status H.tape f)+
        X.forecast B (H.before.pairProbe H.ground H.paint H.ink H.status H.tape f)+τ) := by
  let a := preAnchorArrivalFare H.ground H.paint H.ink H.status H.tape H.before f.low f.high
  let b := preAnchorArrivalFare H.ground H.paint H.ink H.status H.tape H.before f.high f.low
  have notice := pass _ (List.mem_map_of_mem (f:=H.before.pairPinAlarm H.ground H.paint H.ink H.status
    H.tape cost dom supply pos α0 rate X B low price τ0 large) (Edge.mem_complete f))
  have h := Scaffold.pair_at_old_upper f X A.cur empty (fun _=>rfl) B low price
    (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pos)) α0)
    (H.before.pin_under H.ground H.paint H.ink H.status H.tape cost dom supply pos α0 rate f.low f.high)
    (H.before.pin_under H.ground H.paint H.ink H.status H.tape cost dom supply pos α0 rate f.high f.low)
    τ0 large paid stay notice
  have v0 := Rat.natCast_pos.mpr price.unit_pos
  have c := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h) (Rat.pow_nonneg (n:=2) (Rat.le_of_lt v0))
  rw [Rat.pow_succ,Rat.pow_one,Rat.mul_assoc (v:Rat) (v:Rat),←Rat.mul_assoc (v:Rat) (v:Rat)⁻¹,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt v0),Rat.one_mul] at c
  dsimp only
  rw [H.measured_fare_preanchor H.before rfl,H.measured_fare_preanchor H.before rfl,Rat.pow_succ,Rat.pow_one]
  exact c

end BHPT.AtomPrep.PinMerge.BulkBoard
