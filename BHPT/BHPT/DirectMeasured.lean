module
public import BHPT.DirectMenu

@[expose] public section

/-! The physical compensator, with both original directional weights, has
been reduced to the pre-draw old bank. No adaptive label remains on the
right and the prefix constraints are exactly the posted path's. -/
namespace BHPT.AtomPrep.PinMerge.SeatPlan
open PinColor Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition Decomp BulkSnapshot
variable {v g K c t w c₀ pair cap b d k : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (S : SeatPlan R v)
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p C α ρ τ η : Rat} {good : D.Sound} {A Z : NativeAnchorState D v O E}
    {W : List (Fin g)} {tr : Trace v}
    (H : BulkBoard R v c) (P : NativeAnchorPaint v g c)
    (N : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (ok : H.Posted P pair cap b N) (reach : N.Reaches Z tr) (empty : ∀ i,(A.cur.A i).1=0)
    {limit L : Fin g→Nat} (cost : D.Costed w v limit) (base : U.Costed t v L) (dom : D.Recrop U)
    (w0 : 0<w) (few : g≤2*v)
    (supply : InkSupply H.paint H.ink H.ground ρ) (pos : 0<ρ) (α0 : 0≤α) (rate : (v:Rat)*S.p≤α)
    (bound : ((aux P).tags H.status H.tape).Bounded C)
    (path : ∀ i,H.Rails k pair cap b d i)
    (full : ThreeRows H P k η) (room : rowLoss v d C η≤(v:Rat)/2) (e0 : 0≤η)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (fit : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    (terms : DegreeTerms D v c₀ p)
    (τ0 : 0<τ) (large : nativeSignedCutoff 4 τ (BulkPulse.levy 24 48 (2*(ρ⁻¹*α*C^3)))≤v)
    (pass : ∀ a∈S.predecessorMenu H.ground H.paint H.ink H.status H.tape N bal
      cost base dom supply pos α0 rate _ bound k fit τ0 large,a.fail Z tr=false)

include w0 few ok reach empty path full room e0 price terms pass in
theorem pair_mean_to_bank (f : Edge v) :
    (v:Rat)*S.pairCompensator H.ground H.paint H.ink H.status H.tape N f tr ≤
    S.pairBank H.ground H.paint H.ink H.status H.tape A ((aux P).tags H.status H.tape) f+
      (v:Rat)^2*τ + 2*driftBill v d w c₀ (ρ⁻¹*α) C η := by
  have m0 := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pos)) α0
  have one (y z) := mean_to_bank H P cost w0 few base dom bound m0 z
    (S.pin_under H.ground H.paint H.ink H.status H.tape cost dom supply pos α0 rate y z)
    path full room e0 N bal ok reach empty price fit terms.lawful terms.rate
  have h := rat_add_le (one f.low f.high) (one f.high f.low)
  have m := S.predecessor_menu_paid H.ground H.paint H.ink H.status H.tape N bal
    cost base dom supply pos α0 rate _ bound k fit τ0 large pass f
  have q := Rat.mul_le_mul_of_nonneg_left m (Rat.pow_nonneg (n:=2) (Rat.natCast_nonneg (a:=v)))
  unfold pairCompensator pairBank
  dsimp only
  grind

include w0 few ok reach empty path full room e0 price terms pass in
theorem pair_mean_of_bank {ξ ν : Rat}
    (test : ∀ f : Edge v, f.low∉H.ground.banned (.inl f.high) →
      S.pairBank H.ground H.paint H.ink H.status H.tape A ((aux P).tags H.status H.tape) f -
      S.pairTarget f + ((v:Rat)^2*τ+2*driftBill v d w c₀ (ρ⁻¹*α) C η) ≤
      (v:Rat)^2*ξ-(v:Rat)*ν) :
    ∀ f : Edge v, f.low∉H.ground.banned (.inl f.high) →
      (v:Rat)*S.pairCompensator H.ground H.paint H.ink H.status H.tape N f tr -
      S.pairTarget f ≤ (v:Rat)^2*ξ-(v:Rat)*ν := by
  intro f clear
  have h := S.pair_mean_to_bank H P N bal ok reach empty cost base dom w0 few supply pos α0 rate
    bound path full room e0 price fit terms τ0 large pass f
  have q := test f clear
  grind

end BHPT.AtomPrep.PinMerge.SeatPlan
