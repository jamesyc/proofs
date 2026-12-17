module
public import BHPT.PathCaseAPairCompensatorBank

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble PinColor AtomDecomposition Decomp FamilyAnchorState NativeAnchorRun BulkSnapshot
variable {v g c K w t r pair cap b d c₀ : Nat} {F : Family g}
    {D U : AtomDecomposition F K} {R : D.Expansion}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p C η α ρ τ : Rat} {good : U.Sound} {A Z : NativeAnchorState U v O E}
    {W : List (Fin g)} {tr : Trace v}
    (H : BulkBoard R v c) (P : NativeAnchorPaint v g c)

noncomputable def pathPaidArrivalBank (A : NativeAnchorState U v O E) (f : Edge v) :=
  let T := (aux P).tags H.status H.tape
  let a := H.measuredArrivalFare f.low f.high
  let b := H.measuredArrivalFare f.high f.low
  (v:Rat)*(A.cur.realizedFare a f.high+A.cur.realizedFare b f.low)+
    (banked A T f.high a+banked A T f.low b)

variable (order : ∀ i,(D i).newOrder=(U i).newOrder)
    (N : NativeAnchorRun good p A W) (reach : N.Reaches Z tr)
    {L M : Fin g→Nat} (base : U.Costed t v L) (dom : D.Recrop U)
    (cost : D.Costed w v M) (w0 : 0<t) (few : g≤2*v)
    (supply : InkSupply H.paint H.ink H.ground ρ) (pos : 0<ρ) (α0 : 0≤α) (rate : (v:Rat)*H.before.p≤α)
    (bound : ((aux P).tags H.status H.tape).Bounded C)
    (path : ∀ i,H.OriginalRails U r pair cap b d i)
    (full : ThreeRows H P r η) (room : rowLoss v d C η≤(v:Rat)/2) (e0 : 0≤η)
    (bal : A.cur.todoBalance W) (ok : H.OriginalPosted P pair cap b N)
    (empty : ∀ i,(A.cur.A i).1=0)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (direct : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    (p0 : 0≤p) (r0 : (v:Rat)*p≤(c₀:Rat))
    (τ0 : 0<τ) (large : nativeSignedCutoff 4 τ (BulkPulse.levy 24 48 (2*(ρ⁻¹*α*C^3)))≤v)

include order reach w0 few path full room e0 ok empty price p0 r0 in
theorem path_pair_compensator_banked
    (pass : ∀ a∈H.before.pathPredMenu H.ground H.paint H.ink H.status H.tape N bal cost base dom
      supply pos α0 rate _ bound r direct τ0 large,a.fail Z tr=false)
    (f : Edge v) :
    (v:Rat)*H.pathArrivalMean N f tr ≤
      H.pathPaidArrivalBank P A f+(v:Rat)^2*τ+2*driftBill v d t c₀ (ρ⁻¹*α) C η := by
  have nonneg := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pos)) α0
  have quoted (y z : Fin v) : Scaffold.Under (H.measuredArrivalFare y z) (U.tariff []) (ρ⁻¹*α) := by
    rw [H.measured_fare_preanchor H.before rfl]
    exact H.before.pin_under H.ground H.paint H.ink H.status H.tape cost dom supply pos α0 rate y z
  have q (y z : Fin v) := path_mean_to_bank H P order N reach base dom w0 few bound nonneg z
    (quoted y z) path full room e0 bal ok empty price direct p0 r0
  have k := rat_add_le (q f.low f.high) (q f.high f.low)
  have A := H.before.path_pred_menu_paid H.ground H.paint H.ink H.status H.tape N bal cost base dom
    supply pos α0 rate _ bound r direct τ0 large pass f
  rw [←H.measured_fare_preanchor H.before rfl,←H.measured_fare_preanchor H.before rfl] at A
  have tail := Rat.mul_le_mul_of_nonneg_left A (Rat.pow_nonneg (n:=2) (Rat.natCast_nonneg (a:=v)))
  unfold pathArrivalMean pathPaidArrivalBank
  dsimp only
  grind

end BHPT.AtomPrep.PinMerge.BulkBoard
