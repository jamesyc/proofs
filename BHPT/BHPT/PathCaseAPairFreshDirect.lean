module
public import BHPT.PathCaseAOrigDirectFloor

@[expose] public section

namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open Coins Nibble PinMerge AtomDecomposition BulkSnapshot
variable {g K v c r pair cap b d : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p C η a : Rat} {good : U.Sound} {A Z : NativeAnchorState U v O E}
    {W : List (Fin g)} {tr : Trace v} {i : Fin g}
    (H : BulkBoard R v c) (P : NativeAnchorPaint v g c)

variable {t : Nat} {L : Fin g→Nat}
    (base : U.Costed t v L) (dom : D.Recrop U)
    (bound : ((aux P).tags H.status H.tape).Bounded C)
    (a0 : 0≤a) (z : Fin v) {f : SourceFare F} (under : Scaffold.Under f (U.tariff []) a)
    (path : ∀ i,H.OriginalRails U r pair cap b d i) (order : ∀ i,(D i).newOrder=(U i).newOrder)
    (full : ThreeRows H P r η) (room : rowLoss v d C η≤(v:Rat)/2) (e0 : 0≤η)
    (N : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (ok : H.OriginalPosted P pair cap b N) (reach : N.Reaches Z tr)

include base bound under a0 in
theorem path_entry_ceiling (path : H.OriginalRails U r pair cap b d i)
    (ready : A.ShortReady H.bank.roster H.reach pair cap b)
    (sound : U.Sound) {hk} (row : A.cur.AnchorRow i hk p)
    (same : row.tags=(aux P).tags H.status H.tape)
    (full : ThreeRows H P r η) (room : rowLoss v d C η≤(v:Rat)/2) (e0 : 0≤η) :
    ((v*v:Nat):Rat)*rowMean row (pricedPulse U H.bank.roster ((aux P).tags H.status H.tape) r z f A i)≤
      (U.tariff [.direct] i ((U i).current (A.cur.A i).1 hk):Rat)*(a*C*C*directLoss v d C η) := by
  let T := (aux P).tags H.status H.tape
  let x := (U i).current (A.cur.A i).1 hk
  let w := directFare U T z f i x
  have v0 := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
  let sc : Rat := (v*v:Nat)
  have inv : sc*sc⁻¹=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.mul_pos v0 v0)))
  by_cases on : watching H r z i ((A.cur.A i).2.directLabels hk)=true
  · have e : pricedPulse U H.bank.roster T r z f A i=(fun y=>sc⁻¹*(w*(T.direct y z-1))) := by
      funext y
      unfold watching at on
      rw [pricedPulse,dite_eq_left hk,ite_eq_left on,directFareRead]
      congr 1
      exact Rat.mul_comm _ _
    have drift := original_parent_drift H P path ready sound row same bound full room z on
    have pay := ((direct_fare_box z base (path_recrop_refl U) bound under a0 i x).mul drift).2
    rw [Rat.mul_assoc (U.tariff [.direct] i x:Rat)] at pay
    change sc*rowMean row (pricedPulse U H.bank.roster T r z f A i)≤_
    rw [e,rowMean,reveal_average_scale,reveal_average_scale,reveal_average_sub,reveal_average_const]
    rw [←Rat.mul_assoc,←Rat.mul_assoc,inv,Rat.one_mul]
    exact pay
  have e : pricedPulse U H.bank.roster T r z f A i=fun _=>0 := by
    funext y
    unfold watching at on
    rw [pricedPulse,dite_eq_left hk,ite_eq_right on,Rat.mul_zero]
  change sc*rowMean row (pricedPulse U H.bank.roster T r z f A i)≤_
  rw [e,rowMean,reveal_average_const,Rat.mul_zero]
  have c0 := Rat.le_trans (by decide : (0:Rat)≤1) bound.one
  exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
    (Rat.mul_nonneg a0 c0) c0) (direct_loss_nonneg _ _ c0 e0 (Nat.lt_of_le_of_lt
      (Nat.zero_le _) z.isLt)))

include base dom bound under a0 path order full room e0 bal ok reach in
theorem path_run_ceiling :
    futureBill A (postedOriginal (U:=U) H P r z f Z.cur.label)≤
    ((v*v:Nat):Rat)*rawResidual (pricedPulse U H.bank.roster ((aux P).tags H.status H.tape) r z f) N tr+
      ((scheduledWeights U (U.tariff [.direct]) W).sum:Rat)*(a*C*C*directLoss v d C η) := by
  induction N generalizing tr with
  | finish Q done =>
    rw [bill_empty done,rawResidual,Rat.mul_zero]
    change 0≤0+((0:Nat):Rat)*_
    rw [Rat.natCast_ofNat,Rat.zero_mul,Rat.add_zero]
    exact Rat.le_refl
  | draw Q i W hk row next ih =>
    cases tr with
    | nil => exact False.elim reach
    | cons u tail =>
      obtain ⟨pos,rest⟩ := reach
      have suf := ih u pos (Q.cur.todo_balance_step good i bal (row.paid u pos).val)
        (ok.2.2 u pos) rest
      have drift := path_entry_ceiling H P base bound a0 z under (path i)
        ok.1 good row ok.2.1.1 full room e0
      have v0 := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
      rw [bill_draw (good:=good) i row pos,original_entry_paid H P order dom r z f row next pos rest,
          rawResidual,dite_eq_left pos,Q.cur.scheduled_weights_step _ i W bal hk,List.sum_cons,
          Rat.natCast_add]
      grind only

include base dom bound under a0 path order full room e0 bal ok reach in
theorem path_new_ceiling (empty : ∀ i,(A.cur.A i).1=0)
    (price : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48) :
    newBill U (postedOriginal (U:=U) H P r z f Z.cur.label)≤
      (v:Rat)^2*rawResidual (pricedPulse U H.bank.roster ((aux P).tags H.status H.tape) r z f) N tr+
      (v:Rat)^2*(48*(a*C*C*directLoss v d C η)) := by
  have h := path_run_ceiling H P base dom bound a0 z under path order full room e0 N bal ok reach
  rw [future_all empty] at h
  have lim := Nat.le_trans (BulkPulse.scheduled_total N bal (path_recrop_refl U) (U.tariff [.direct])) price.sum
  have c0 := Rat.le_trans (by decide : (0:Rat)≤1) bound.one
  have p0 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg a0 c0) c0)
    (direct_loss_nonneg v d c0 e0 (Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt))
  have r0 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr lim) p0
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at r0
  rw [Rat.natCast_mul] at h
  rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
  grind only

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
