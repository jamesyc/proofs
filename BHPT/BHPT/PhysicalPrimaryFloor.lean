module
public import BHPT.PhysicalPrimaryForecast
public import BHPT.PhysicalDirectFloor

@[expose] public section

/-! The lower half of §6(E): compare the actual labels against the
old direct-tag bank, retaining the exact signed errors of the primary
and predecessor exposures and the final weighted rejection ledger. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open Coins Nibble PinMerge AtomDecomposition BulkSnapshot
variable {g K v c r pair cap b d w c₀ : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p C η a : Rat} {good : D.Sound} {A Z : NativeAnchorState D v O E}
    {W : List (Fin g)} {tr : Trace v}
    (H : BulkBoard R v c) (P : NativeAnchorPaint v g c)

variable {t : Nat} {L M : Fin g→Nat}
    (cost : D.Costed w v M) (w0 : 0<w) (few : g≤2*v)
    (base : U.Costed t v L) (dom : D.Recrop U)
    (bound : ((aux P).tags H.status H.tape).Bounded C)
    (a0 : 0≤a) (z : Fin v) {f : SourceFare F} (under : Scaffold.Under f (U.tariff []) a)
    (path : ∀ i,H.Rails r pair cap b d i)
    (full : ThreeRows H P r η) (room : rowLoss v d C η≤(v:Rat)/2) (e0 : 0≤η)
    (N : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (ok : H.Posted P pair cap b N) (reach : N.Reaches Z tr) (empty : ∀ i,(A.cur.A i).1=0)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (direct : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    (p0 : 0≤p) (rate : (v:Rat)*p≤(c₀:Rat))


include H cost dom in
theorem primary_dom (i x) : R.primaryWeight i x≤U.tariff [] i x :=
  dom.single cost R i .primary [] (fun _=>1) (fun _ m=>H.unit_allowance m) x

include H cost dom in
theorem primary_under : Scaffold.Under (asFare R.primaryWeight) (U.tariff []) 1 := by
  intro i x
  rw [Rat.one_mul]
  exact ⟨Rat.natCast_nonneg,Rat.natCast_le_natCast.mpr (primary_dom H cost dom i x)⟩

include H cost dom N bal price in
theorem primary_schedule :
    (scheduledWeights D R.primaryWeight W).sum≤12*v*v := by
  apply Nat.le_trans (BulkPulse.scheduled_total N bal dom R.primaryWeight)
  apply Nat.le_trans _ price.sum
  rw [mass,mass,Orientation.series_map,Orientation.series_map]
  exact DegreeLedger.sum_map_le _ _ _ (fun i _=> DegreeLedger.sum_map_le _ _ _
    (fun x _=>primary_dom H cost dom i x))

private theorem den_over {w v d c₀ : Nat} (h : w≤12*v*v)
    (rate : (v:Rat)*p≤(c₀:Rat)) (p0 : 0≤p) (e0 : 0≤η) (c0 : 0≤C) :
    (w:Rat)*(η*(v:Rat)*p)≤singleLoss v d c₀ C η 1 := by
  have a := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at a
  have l := row_loss_nonneg v d c0 e0
  have b := Rat.mul_le_mul_of_nonneg_right a (Rat.mul_nonneg (Rat.mul_nonneg e0 (Rat.natCast_nonneg (a:=v))) p0)
  have j := Rat.mul_nonneg (Rat.natCast_nonneg (a:=d)) (Rat.pow_nonneg (n:=4) c0)
  have n1 := Rat.mul_le_mul_of_nonneg_left (show η*(v:Rat)≤rowLoss v d C η from by unfold rowLoss;grind only)
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=12*v*v)) p0)
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at n1
  have n := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤12) (Rat.natCast_nonneg (a:=v))) l
  have t := Rat.mul_le_mul_of_nonneg_right rate n
  unfold singleLoss
  grind


include cost w0 few base dom bound path full room e0 bal ok reach empty price direct p0 rate in
theorem primary_new_floor (label : H.label=Z.cur.label) :
    (v:Rat)*(A.cur.measuredWeight R.primaryWeight [z]:Rat)+
      banked A ((aux P).tags H.status H.tape) z (asFare R.primaryWeight)+
      ((v:Rat)*rawResidual (primaryHostValue R.primaryWeight z) N tr+
        (v:Rat)^2*rawResidual (pricedPulse D H.bank.roster ((aux P).tags H.status H.tape) r z
          (asFare R.primaryWeight)) N tr) ≤
    (v:Rat)*H.primaryCount z+driftBill v d w c₀ 1 C η+
      C^4*newBill D (lostFare Z z R.primaryWeight) := by
  have m := forecast_blocked H P path bound (fun i Y two => full i Y (by omega))
    e0 p0 N bal ok reach z R.primaryWeight
  rw [future_all empty,future_all empty] at m
  have under1 := primary_under H cost dom
  have q := grouped_lower z Z.cur.label (activeGuard H r z Z.cur.label)
    cost base bound under1 (by decide) few w0
  rw [direct_split H P _ reach] at q
  have b' := direct_new_floor H P base dom bound (by decide) z under1 path full room e0 N bal ok reach empty direct
  rw [pulse_eq H P] at b'
  have t := den_over (d:=d) (primary_schedule H cost dom N bal price) rate p0 e0
    (Rat.le_trans (by decide) bound.one)
  rw [H.primary_reached_exact N reach label]
  unfold banked driftBill
  grind only

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
