module
public import BHPT.PathCaseAOrigDirectFloor
public import BHPT.PathCaseAPrimaryIdeal
public import BHPT.PhysicalPrimaryFloor

@[expose] public section

/-! The lower half of §6(E): compare the actual labels against the
old direct-tag bank, retaining the exact signed errors of the primary
and predecessor exposures and the final weighted rejection ledger. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open Coins Nibble PinMerge AtomDecomposition BulkSnapshot
variable {g K v c r pair cap b d w c₀ : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p C η a : Rat} {good : U.Sound} {A Z : NativeAnchorState U v O E}
    {W : List (Fin g)} {tr : Trace v}
    (H : BulkBoard R v c) (P : NativeAnchorPaint v g c)

variable {t : Nat} {L M : Fin g→Nat}
    (cost : D.Costed w v M) (w0 : 0<t) (few : g≤2*v)
    (base : U.Costed t v L) (dom : D.Recrop U)
    (bound : ((aux P).tags H.status H.tape).Bounded C)
    (a0 : 0≤a) (z : Fin v) {f : SourceFare F} (under : Scaffold.Under f (U.tariff []) a)
    (path : ∀ i,H.OriginalRails U r pair cap b d i)
    (order : ∀ i,(D i).newOrder=(U i).newOrder)
    (full : ThreeRows H P r η) (room : rowLoss v d C η≤(v:Rat)/2) (e0 : 0≤η)
    (N : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (ok : H.OriginalPosted P pair cap b N) (reach : N.Reaches Z tr) (empty : ∀ i,(A.cur.A i).1=0)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (direct : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    (p0 : 0≤p) (rate : (v:Rat)*p≤(c₀:Rat))


include H cost dom N bal price in
theorem original_primary_schedule :
    (scheduledWeights U R.primaryWeight W).sum≤12*v*v := by
  apply Nat.le_trans (BulkPulse.scheduled_total N bal (path_recrop_refl U) R.primaryWeight)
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


include cost w0 few base dom bound path order full room e0 bal ok reach empty price direct p0 rate in
theorem original_primary_new_floor (label : H.label=Z.cur.label) :
    (v:Rat)*(A.cur.measuredWeight R.primaryWeight [z]:Rat)+
      banked A ((aux P).tags H.status H.tape) z (asFare R.primaryWeight)+
      ((v:Rat)*rawResidual (primaryHostValue R.primaryWeight z) N tr+
        (v:Rat)^2*rawResidual (pricedPulse U H.bank.roster ((aux P).tags H.status H.tape) r z
          (asFare R.primaryWeight)) N tr) ≤
    (v:Rat)*H.primaryCount z+driftBill v d t c₀ 1 C η+
      C^4*newBill U (lostFare Z z R.primaryWeight) := by
  have m := forecast_on_original H P path dom bound (fun i Y two => full i Y (by omega))
    e0 p0 N bal ok reach z R.primaryWeight
  rw [future_all empty,future_all empty] at m
  have under1 := primary_under H cost dom
  have q := grouped_lower z Z.cur.label (activeGuard H r z Z.cur.label)
    base base bound under1 (by decide) few w0
  have splitBank : anchorBill U (filterFare (directFareRead U ((aux P).tags H.status H.tape) z (asFare R.primaryWeight))
      (activeGuard H r z Z.cur.label)) Z.cur.label =
      oldDirect A ((aux P).tags H.status H.tape) z (asFare R.primaryWeight)+
      newBill U (postedOriginal (U:=U) H P r z (asFare R.primaryWeight) Z.cur.label) := by
    rw [anchorBill,oldDirect,newBill,←rat_sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    rw [AnchorTopology.anchors,List.map_append,List.sum_append]
    apply congrArg (·+_)
    apply congrArg List.sum
    apply List.map_congr_left
    intro y old
    have no : y∉(D i).newOrder := fun m=>
      (List.nodup_append.mp (good i).anchorsDistinct).2.2 y old y (order i ▸ m) rfl
    rw [filterFare,activeGuard,ite_eq_right no,ite_eq_left rfl,
      BulkPulse.retained _ reach (List.mem_append_left _ old)]
  rw [splitBank] at q
  have b' := original_new_floor H P base dom bound (by decide) z under1 path order full room e0 N bal ok reach empty direct
  have t := den_over (d:=d) (original_primary_schedule H cost dom N bal price) rate p0 e0
    (Rat.le_trans (by decide) bound.one)
  rw [H.path_primary_reached_exact dom N reach label z]
  unfold banked driftBill
  grind only

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
