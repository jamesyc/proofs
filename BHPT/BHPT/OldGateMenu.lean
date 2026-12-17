module
public import BHPT.OldGatePrice

@[expose] public section

/-! The ordered-injection menu for (F), sharing the bank, colours,
and original donor names of the primary (E) charges. -/
namespace BHPT.AtomPrep.PinMerge.SeatPlan
open PinColor Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition Decomp PinSample
variable {v g K c t w : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
    (S : SeatPlan R v) {home : List (HubPlacement v g)} {r : Nat}
    (Q : BulkGround (rosterHome home) r) (P : BulkPaint v g c) (I : BulkInk c)
    (st : BulkStatus v g) (σ : BulkTape v g c)
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {C α ρ τ : Rat}
    {limit L : Fin g→Nat} (cost : D.Costed w v limit) (base : U.Costed t v L) (dom : D.Recrop U)
    (supply : InkSupply P I Q ρ) (pos : 0<ρ) (α0 : 0≤α) (rate : (v:Rat)*S.p≤α)
    (T : AnchorTags v g) (bound : T.Bounded C)
    (X : U.Scaffold v) {Z : List (Fin v)} {r₀ : Nat}
    (B : FrozenHubCopies X.hub (X.actualPinPool Z r₀))
    (fit : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48) (τ0 : 0<τ)
    (big : priceLimit 4 24 48 τ (2*(ρ⁻¹*α*C^3))≤v)

noncomputable def oldGateAlarm (e : Edge v) : PinSample.Alarm B.stock :=
  Scaffold.pairedWatch base dom bound (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pos)) α0)
    (S.pin_under Q P I st σ cost dom supply pos α0 rate e.low e.high)
    (S.pin_under Q P I st σ cost dom supply pos α0 rate e.high e.low) X B fit τ0 big e

noncomputable def oldGateMenu : List (PinSample.Alarm B.stock) :=
  (Edge.complete v).map (S.oldGateAlarm Q P I st σ cost base dom supply pos α0 rate T bound X B fit τ0 big)

theorem old_gate_fee (min : 16≤v.log2) :
    ((S.oldGateMenu Q P I st σ cost base dom supply pos α0 rate T bound X B fit τ0 big).map
      PinSample.Alarm.cost).sum≤1/8 := by
  have k : Edge.capacity v≤v^4 := by
    have cap := Edge.twice_capacity v
    have a := Nat.mul_le_mul_left v (Nat.sub_le v 1)
    have pv := fit.unit_pos
    have v0 : 0<v := by
      apply Nat.lt_of_not_ge; intro h
      have q : v=0 := by omega
      rw [q,Nat.zero_mul] at pv
      omega
    apply Nat.le_trans _ (Nat.pow_le_pow_right v0 (by decide : 2≤4))
    rw [Nat.pow_two]
    omega
  simp only [oldGateMenu,oldGateAlarm,Scaffold.pairedWatch,FrozenHubCopies.signedWatch,
    List.map_map,Function.comp_def,rat_sum_const,Edge.length_complete]
  exact Meter.poly_price min k τ0

noncomputable def gateProbe (e : Edge v) :=
  Scaffold.pairRead D T e (BulkBoard.preAnchorArrivalFare Q P I st σ S e.low e.high)
    (BulkBoard.preAnchorArrivalFare Q P I st σ S e.high e.low)

noncomputable def oldEstimate (e : Edge v) : Rat :=
  let a := BulkBoard.preAnchorArrivalFare Q P I st σ S e.low e.high
  let b := BulkBoard.preAnchorArrivalFare Q P I st σ S e.high e.low
  (v:Rat)^2*X.forecast B (S.pairProbe Q P I st σ e)+
    (newBill D (baseFare T e.high a)+newBill D (baseFare T e.low b))+
    (v:Rat)^2*(X.skelScore (S.gateProbe Q P I st σ T e)+X.forecast B (S.gateProbe Q P I st σ T e))

theorem pair_bank_before {L' : List (List B.Copy)} (paid : PinSample.Joint B.stock L')
    (A : NativeAnchorState D v O E) (empty : ∀ i,(A.cur.A i).1=0)
    (same : ∀ i,(D i).old=(U i).old) (stay : X.extendsOld (B.allocation paid) A.cur.label)
    (pass : ∀ m∈S.oldGateMenu Q P I st σ cost base dom supply pos α0 rate T bound X B fit τ0 big,
      m.signal L'=false)
    (e : Edge v) {b : Rat}
    (estimate : S.pairTagged Q P I st σ A A T e≤S.pairForecast Q P I st σ X B A T e+(v:Rat)^2*b) :
    S.pairBank Q P I st σ A T e ≤ S.oldEstimate Q P I st σ T X B e+(v:Rat)^2*(b+τ) := by
  have event := pass _ (List.mem_map_of_mem (f:=S.oldGateAlarm Q P I st σ cost base dom supply
    pos α0 rate T bound X B fit τ0 big) (Edge.mem_complete e))
  have direct := Scaffold.paired_watch_paid base dom bound
    (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pos)) α0)
    (S.pin_under Q P I st σ cost dom supply pos α0 rate e.low e.high)
    (S.pin_under Q P I st σ cost dom supply pos α0 rate e.high e.low)
    X B fit τ0 big paid A empty same stay e event
  dsimp only [pairTagged,pairForecast] at estimate
  dsimp only [pairBank,oldEstimate,banked,gateProbe]
  grind

end BHPT.AtomPrep.PinMerge.SeatPlan
