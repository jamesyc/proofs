module
public import BHPT.EdgePinsMenu
public import BHPT.DyadicUnion

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.SeatPlan
open PinColor Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition Decomp
open PinSample FrozenHubCopies
variable {v g K c w q : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
    (S : SeatPlan R v) {home : List (HubPlacement v g)} {r : Nat}
    (Q : BulkGround (rosterHome home) r) (P : BulkPaint v g c) (I : BulkInk c)
    (st : BulkStatus v g) (σ : BulkTape v g c)
    {α ρ τ : Rat}
    {limit : Fin g→Nat} (cost : D.Costed w v limit) (dom : D.Recrop U)
    (supply : InkSupply P I Q ρ) (pos : 0<ρ) (α0 : 0≤α) (rate : (v:Rat)*S.p≤α)

variable (X : U.Scaffold v) {Z : List (Fin v)} {r₀ : Nat}
    (B : FrozenHubCopies X.hub (X.actualPinPool Z r₀))
    (low : B.DriftBasis (X.pinRow (U.tariff [])) q)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (τ0 : 0<τ) (large : sparseCut 4 (5*K) q τ (ρ⁻¹*α)≤v)


/-- Stronger toll for adjoining the native marked-ordinary pair census.
There is one alarm per *unordered* pair, not an order-sensitive row bank. -/
theorem path_pair_pin_toll (v2 : 2≤v) :
    ((S.pairPinMenu Q P I st σ cost dom supply pos α0 rate X B low price τ0 large).map
      PinSample.Alarm.cost).sum≤1/8 := by
  have c := Edge.twice_capacity v
  have b := Nat.mul_le_mul_left v (Nat.sub_le v 1)
  have n : 2*Edge.capacity v≤v^4 := by
    rw [show 4=2+2 from rfl,Nat.pow_add,Nat.pow_two]
    have h : 1≤v*v := Nat.le_trans (by decide : 1≤2*2) (Nat.mul_le_mul v2 v2)
    exact Nat.le_trans (show 2*Edge.capacity v≤v*v by omega)
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (v*v) h)
  have h := dyadic_union_budget v 4 (2*Edge.capacity v) v2 n
  rw [Rat.natCast_mul,Rat.natCast_ofNat,dyadicLoss] at h
  simp only [pairPinMenu,pairPinAlarm,Scaffold.tipAlarm,List.map_map,Function.comp_def,
    rat_sum_const,Edge.length_complete,BulkPulse.fee,Rat.div_def]
  simp only [Rat.div_def] at h
  grind

end BHPT.AtomPrep.PinMerge.SeatPlan
