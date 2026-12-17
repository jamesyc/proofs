module
public import BHPT.PathCaseAOrigPrimaryForecast
public import BHPT.PhysicalDirectFloor

@[expose] public section

namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open Coins Nibble PinMerge AtomDecomposition BulkSnapshot
variable {g K v c r pair cap b d : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p C η a : Rat} {good : U.Sound} {A Z : NativeAnchorState U v O E}
    {W : List (Fin g)} {tr : Trace v} {i : Fin g}
    (H : BulkBoard R v c) (P : NativeAnchorPaint v g c)

noncomputable def postedOriginal (r : Nat) (z : Fin v) (f : SourceFare F)
    (label : (i : Fin g)→Fin (F i).order→Fin v) : SourceFare F :=
  fun j x => filterFare (directFareRead U ((aux P).tags H.status H.tape) z f)
    (activeGuard H r z label) j x (label j x)

theorem original_entry_paid (order : ∀ i,(D i).newOrder=(U i).newOrder)
    (dom : D.Recrop U) (r : Nat) (z : Fin v) (f : SourceFare F) {hk}
    (row : A.cur.AnchorRow i hk p)
    (next : ∀ u,∀ h : 0<row.mass u,NativeAnchorRun good p (A.next good i row u h) W)
    {u} (pos : 0<row.mass u) (hit : (next u pos).Reaches Z tr) :
    postedOriginal (U:=U) H P r z f Z.cur.label i ((U i).current (A.cur.A i).1 hk) =
      (((v*v:Nat):Rat))*pricedPulse U H.bank.roster ((aux P).tags H.status H.tape) r z f A i u := by
  have m : (NativeAnchorRun.draw A i W hk row next).Reaches Z (u::tr) := ⟨pos,hit⟩
  have v0 := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
  have nz : (((v*v:Nat):Rat))≠0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.mul_pos v0 v0))
  unfold postedOriginal filterFare activeGuard
  rw [ite_eq_left (show (U i).current (A.cur.A i).1 hk∈(D i).newOrder from order i ▸ List.getElem_mem hk)]
  unfold watching directIndex
  rw [dom.direct i]
  change (if watchAt H.bank.roster r z i (directIndex U Z.cur.label i ((U i).current (A.cur.A i).1 hk)) then _ else _) = _
  rw [direct_read _ m i hk,BulkPulse.written row pos _ hit,pricedPulse,dite_eq_left hk,←Rat.mul_assoc,
    Rat.mul_inv_cancel _ nz,Rat.one_mul]

theorem original_parent_drift (path : H.OriginalRails U r pair cap b d i)
    (state : A.ShortReady H.bank.roster H.reach pair cap b)
    (sound : U.Sound) {hk} (row : A.cur.AnchorRow i hk p)
    (same : row.tags=(aux P).tags H.status H.tape)
    (bound : ((aux P).tags H.status H.tape).Bounded C)
    (full : ThreeRows H P r η) (room : rowLoss v d C η≤(v:Rat)/2)
    (z : Fin v) (on : watching H r z i ((A.cur.A i).2.directLabels hk)=true) :
    Box (rowMean row (fun y=>((aux P).tags H.status H.tape).direct y z)-1)
      (directLoss v d C η) := by
  obtain ⟨far,paid⟩ := path.support sound state hk
  have j := (sound i).earlierSmall ((U i).current (A.cur.A i).1 hk)
  simp only [AnchorTopology.earlier,List.length_append] at j
  have two : ((A.cur.A i).2.directLabels hk).length≤2 := by
    change (((U i).direct ((U i).current (A.cur.A i).1 hk)).map (A.cur.A i).2.label).length≤2
    rw [List.length_map]
    omega
  have far' := watch_extends H far on
  rw [row_mean_is_native_observation,same]
  exact direct_observation bound ((aux P).direct_symmetric H.status H.tape)
    _ two _ paid room z (full i _ (by omega) far)
      (full i _ (by rw [List.length_append,List.length_singleton];omega) far')

private theorem overspend {n x m b w s t e : Rat} (n0 : 0<n)
    (h : -m≤w*e) (k : n*t≤b+s*e) :
    n*(n⁻¹*x-n⁻¹*m+t)≤x+b+(w+s)*e := by
  have q := Rat.mul_inv_cancel n (Rat.ne_of_gt n0)
  rw [show n*(n⁻¹*x-n⁻¹*m+t)=(n*n⁻¹)*x-(n*n⁻¹)*m+n*t by grind,q,Rat.one_mul,Rat.one_mul]
  grind

variable {t : Nat} {L : Fin g→Nat}
    (base : U.Costed t v L) (dom : D.Recrop U)
    (bound : ((aux P).tags H.status H.tape).Bounded C)
    (a0 : 0≤a) (z : Fin v) {f : SourceFare F} (under : Scaffold.Under f (U.tariff []) a)
    (path : ∀ i,H.OriginalRails U r pair cap b d i) (order : ∀ i,(D i).newOrder=(U i).newOrder)
    (full : ThreeRows H P r η) (room : rowLoss v d C η≤(v:Rat)/2) (e0 : 0≤η)
    (N : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (ok : H.OriginalPosted P pair cap b N) (reach : N.Reaches Z tr)

include base bound under a0 in
theorem original_entry_floor (path : H.OriginalRails U r pair cap b d i)
    (ready : A.ShortReady H.bank.roster H.reach pair cap b)
    (sound : U.Sound) {hk} (row : A.cur.AnchorRow i hk p)
    (same : row.tags=(aux P).tags H.status H.tape)
    (full : ThreeRows H P r η) (room : rowLoss v d C η≤(v:Rat)/2) (e0 : 0≤η) :
    -((v*v:Nat):Rat)*rowMean row (pricedPulse U H.bank.roster ((aux P).tags H.status H.tape) r z f A i)≤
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
    have pay := ((direct_fare_box z base (path_recrop_refl U) bound under a0 i x).mul drift).1
    rw [Rat.mul_assoc (U.tariff [.direct] i x:Rat)] at pay
    change -sc*rowMean row (pricedPulse U H.bank.roster T r z f A i)≤_
    rw [e,rowMean,reveal_average_scale,reveal_average_scale,reveal_average_sub,reveal_average_const]
    have cancel : -sc*sc⁻¹ = -1 := by rw [Rat.neg_mul,inv]
    rw [←Rat.mul_assoc,←Rat.mul_assoc,cancel]
    rw [Rat.neg_mul,Rat.one_mul,Rat.neg_mul]
    change -(w*(rowMean row (fun y=>T.direct y z)-1))≤
      (U.tariff [.direct] i x:Rat)*(a*C*C*directLoss v d C η)
    change -((U.tariff [.direct] i x:Rat)*(a*C*C*directLoss v d C η))≤
      w*(rowMean row (fun y=>T.direct y z)-1) at pay
    grind only
  have e : pricedPulse U H.bank.roster T r z f A i=fun _=>0 := by
    funext y
    unfold watching at on
    rw [pricedPulse,dite_eq_left hk,ite_eq_right on,Rat.mul_zero]
  change -sc*rowMean row (pricedPulse U H.bank.roster T r z f A i)≤_
  rw [e,rowMean,reveal_average_const,Rat.mul_zero]
  have c0 := Rat.le_trans (by decide : (0:Rat)≤1) bound.one
  exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
    (Rat.mul_nonneg a0 c0) c0) (direct_loss_nonneg _ _ c0 e0 (Nat.lt_of_le_of_lt
      (Nat.zero_le _) z.isLt)))

include base dom bound under a0 path order full room e0 bal ok reach in
theorem original_run_floor :
    ((v*v:Nat):Rat)*rawResidual (pricedPulse U H.bank.roster ((aux P).tags H.status H.tape) r z f) N tr≤
    futureBill A (postedOriginal (U:=U) H P r z f Z.cur.label)+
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
      have drift := original_entry_floor H P base bound a0 z under (path i)
        ok.1 good row ok.2.1.1 full room e0
      have v0 := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
      rw [bill_draw (good:=good) i row pos,original_entry_paid H P order dom r z f row next pos rest,
          rawResidual,dite_eq_left pos,Q.cur.scheduled_weights_step _ i W bal hk,List.sum_cons,
          Rat.natCast_add]
      grind only

include base dom bound under a0 path order full room e0 bal ok reach in
theorem original_new_floor (empty : ∀ i,(A.cur.A i).1=0)
    (price : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48) :
    (v:Rat)^2*rawResidual (pricedPulse U H.bank.roster ((aux P).tags H.status H.tape) r z f) N tr≤
      newBill U (postedOriginal (U:=U) H P r z f Z.cur.label)+(v:Rat)^2*(48*(a*C*C*directLoss v d C η)) := by
  have h := original_run_floor H P base dom bound a0 z under path order full room e0 N bal ok reach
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
