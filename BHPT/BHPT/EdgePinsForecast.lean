module
public import BHPT.EdgePinsMenu

@[expose] public section

/-! Removing initial-label randomness in (E): the remaining pin
term is the conditional forecast on the painted stock, not a
post-injection test. Keep the two physical orientations together. -/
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
    (X : U.Scaffold v) {Z : List (Fin v)} {r₀ : Nat}
    (B : FrozenHubCopies X.hub (X.actualPinPool Z r₀))
    (low : B.DriftBasis (X.pinRow (U.tariff [])) q)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (τ0 : 0<τ) (large : sparseCut 4 (5*K) q τ (ρ⁻¹*α)≤v)
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    (A : NativeAnchorState D v O E)
    (empty : ∀ i,(A.cur.A i).1=0) (same : ∀ i,(D i).old=(U i).old)
    {L : List (List B.Copy)} (paid : Joint B.stock L)
    (stay : X.extendsOld (B.allocation paid) A.cur.label)
    (pass : ∀ a∈S.pairPinMenu Q P I st σ cost dom supply pos α0 rate X B low price τ0 large,
      a.signal L=false)

noncomputable def pairForecast (Y : NativeAnchorState D v O E)
    (T : AnchorTags v g) (f : Edge v) : Rat :=
  let a := BulkBoard.preAnchorArrivalFare Q P I st σ S f.low f.high
  let b := BulkBoard.preAnchorArrivalFare Q P I st σ S f.high f.low
  (v:Rat)^2*X.forecast B (S.pairProbe Q P I st σ f)+
    (newBill D (tagFare D Y.cur.label T a f.high)+
     newBill D (tagFare D Y.cur.label T b f.low))

private theorem rescale {n a b h x c t : Rat} (n0 : 0<n) (slack : b≤h)
    (q : n⁻¹*a<b+c+t) :
    n*a+x≤n^2*c+x+n^2*(h+t) := by
  have d := Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans (Rat.le_of_lt q) (rat_add_le (rat_add_le slack Rat.le_refl) Rat.le_refl))
    (Rat.mul_nonneg (Rat.le_of_lt n0) (Rat.le_of_lt n0))
  rw [Rat.mul_assoc n n,←Rat.mul_assoc n n⁻¹,Rat.mul_inv_cancel n (Rat.ne_of_gt n0),
    Rat.one_mul] at d
  rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
  grind

include empty same stay pass in
theorem pair_tagged_forecast (Y : NativeAnchorState D v O E)
    (T : AnchorTags v g) (f : Edge v) {h : Rat}
    (skel : X.skelScore (S.pairProbe Q P I st σ f)≤h) :
    S.pairTagged Q P I st σ A Y T f≤
      S.pairForecast Q P I st σ X B Y T f+(v:Rat)^2*(h+τ) :=
  rescale (Rat.natCast_pos.mpr price.unit_pos) skel
    (S.pair_pin_paid Q P I st σ cost dom supply pos α0 rate X B low price τ0 large
      A empty same paid stay pass f)

end BHPT.AtomPrep.PinMerge.SeatPlan
