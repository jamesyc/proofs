module
public import BHPT.PathCaseAPairOldSkeleton

@[expose] public section

namespace BHPT.AtomPrep.Parity.Program
open Decomp.Stage PinMerge Coins Nibble PinColor Decomp AtomDecomposition FamilyAnchorState NativeAnchorRun BulkSnapshot
open PinSample PinMerge.FrozenHubCopies
variable {v g c K w t q l : Nat} {F : Family g} {W₀ : Batch F} (S : Program W₀ K t l v)
    (D₀ : S.D.Trim) {R : D₀.body.Expansion}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    (H : BulkBoard R v c) (P : NativeAnchorPaint v g c)
    {α ρ C τ₀ τ₁ : Rat} {L M : Fin g→Nat}
    (base : S.D.Costed t v L) (dom : D₀.body.Recrop S.D) (cost : D₀.body.Costed w v M)
    (supply : InkSupply H.paint H.ink H.ground ρ) (pos : 0<ρ) (α0 : 0≤α) (rate : (v:Rat)*H.before.p≤α)
    (X : S.D.Scaffold v) {Z : List (Fin v)} {r₀ : Nat}
    (B : FrozenHubCopies X.hub (X.actualPinPool Z r₀))
    (low : B.DriftBasis (X.pinRow (S.D.tariff [])) q)
    (price : S.D.RowPrice (S.D.tariff []) v v (5*K) (12*v))
    (τ0 : 0<τ₀) (large : sparseCut 4 (5*K) q τ₀ (ρ⁻¹*α)≤v)
    (bound : ((aux P).tags H.status H.tape).Bounded C)
    (fit : S.D.RowPrice (S.D.tariff [.direct]) v (v*v) 24 48)
    (τ1 : 0<τ₁) (large' : priceLimit 4 24 48 τ₁ (2*(ρ⁻¹*α*C^3))≤v)
    (A : NativeAnchorState S.D v O E) (empty : ∀ i,(A.cur.A i).1=0)
    {L' : List (List B.Copy)} (paid : Joint B.stock L')
    (stay : X.extendsOld (B.allocation paid) A.cur.label)

include empty stay in
theorem path_old_arrival_payment (l0 : 1≤l) (v0 : 0<v)
    (weight : ∀ y,(X.oldPaid (fun i x=>K*(W₀.family i).graph.degree x) [y]:Rat)≤
      (7/(t:Rat))*(v:Rat)+1)
    (pins : ∀ a∈H.before.pairPinMenu H.ground H.paint H.ink H.status H.tape cost dom
      supply pos α0 rate X B low price τ0 large,a.signal L'=false)
    (direct : ∀ a∈H.before.oldGateMenu H.ground H.paint H.ink H.status H.tape cost base dom
      supply pos α0 rate _ bound X B fit τ1 large',a.signal L'=false)
    (f : Edge v) :
    H.pathPaidArrivalBank P A f ≤ H.pathPaidProjection P X B f+
      (v:Rat)^2*(skeletonFee v t (ρ⁻¹*α)+τ₀+τ₁) := by
  have h := H.path_paid_arrival_projection P base dom cost supply pos α0 rate X B low price τ0 large
    bound fit τ1 large' A empty paid stay (fun _=>rfl) pins direct f
  have bb := H.before.pin_under H.ground H.paint H.ink H.status H.tape cost dom supply pos α0 rate f.low f.high
  have cc := H.before.pin_under H.ground H.paint H.ink H.status H.tape cost dom supply pos α0 rate f.high f.low
  have k := S.path_skeleton_pair_fee X l0 v0 weight
    (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pos)) α0) f bb cc
  have add := rat_add_le (rat_add_le k (Rat.le_refl (a:=τ₀))) (Rat.le_refl (a:=τ₁))
  exact Rat.le_trans h (Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left add
    (Rat.pow_nonneg Rat.natCast_nonneg)))

end BHPT.AtomPrep.Parity.Program
