module
public import BHPT.DirectBank

@[expose] public section

/-! The quadratic term need not be positive. The same original meeting
bill that limits its upside also pays the downside. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open Coins Nibble PinMerge AtomDecomposition
variable {g K v w t : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {T : AnchorTags v g} {a C : Rat} {b : SourceFare F}
    (z : Fin v) (label : (i : Fin g)→Fin (F i).order→Fin v) (vis : Active F)
    {L M : Fin g→Nat} (cost : D.Costed w v L) (base : U.Costed t v M)
    (bound : T.Bounded C) (under : Scaffold.Under b (U.tariff []) a) (a0 : 0≤a)

include cost base bound under a0 in
theorem cross_neg_charged (i : Fin g) :
    (16*(w:Rat))*(-((D i).newOrder.map (crossFee D T z b label vis i)).sum) ≤
      (v:Rat)*(5*(a*C^4)) := by
  rw [cross_paid_only]
  have p := (Tariff.signed_sum (D i).meetings (F i).graph.degree _
    (5*(K:Rat)*(a*C^4)) (fun x _ => cross_unit z label vis base bound under a0 i x (D:=D))).1
  have total := cost.primary i
  rw [AnchorTopology.exceptionalCharge,AnchorTopology.exceptions,List.map_append,List.sum_append] at total
  have n : 16*w*(K*((D i).meetings.map (F i).graph.degree).sum)≤v :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))) total
  have r := Rat.natCast_le_natCast.mpr n
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at r
  have c0 := bound.one
  have t := Rat.mul_le_mul_of_nonneg_right r
    (Rat.mul_nonneg (by decide : (0:Rat)≤5) (Rat.mul_nonneg a0
      (Rat.pow_nonneg (by grind : 0≤C) (n:=4))))
  have k := Rat.mul_le_mul_of_nonneg_left p
    (Rat.mul_nonneg (by decide : (0:Rat)≤16) (Rat.natCast_nonneg (a:=w)))
  grind

include cost base bound under a0 in
theorem cross_neg_total (few : g≤2*v) (w0 : 0<w) :
    -newBill D (crossFee D T z b label vis)≤crossBudget v w a C := by
  have k := rat_sum_map_le (List.finRange g)
    (fun i => (16*(w:Rat))*(-((D i).newOrder.map (crossFee D T z b label vis i)).sum))
    (fun _ => (v:Rat)*(5*(a*C^4))) (fun i _ => cross_neg_charged z label vis cost base bound under a0 i)
  rw [rat_sum_map_scale,rat_sum_const,List.length_finRange] at k
  have neg (u : List (Fin g)) (q : Fin g → Rat) : (u.map (fun i=> -q i)).sum= -(u.map q).sum := by
    induction u with
    | nil => change (0:Rat)= -0;decide
    | cons i u ih => rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih];grind only
  rw [neg _ (fun i=>((D i).newOrder.map (crossFee D T z b label vis i)).sum)] at k
  have deg := Rat.natCast_le_natCast.mpr few
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at deg
  have c1 := bound.one
  have p := Rat.mul_le_mul_of_nonneg_right deg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=v))
    (Rat.mul_nonneg (by decide : (0:Rat)≤5) (Rat.mul_nonneg a0
      (Rat.pow_nonneg (by grind : 0≤C) (n:=4)))))
  have wp := Rat.mul_pos (by decide : (0:Rat)<16) (Rat.natCast_pos.mpr w0)
  apply Rat.le_of_mul_le_mul_right _ wp
  rw [crossBudget,Rat.mul_assoc ((v:Rat)^2),Rat.div_mul_cancel (Rat.ne_of_gt wp),
    Rat.pow_succ,Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.mul_comm (-newBill ..)]
  refine Rat.le_trans k (Rat.le_trans p ?_)
  grind

include cost base bound under a0 in
theorem grouped_lower (few : g≤2*v) (w0 : 0<w) :
    newBill D (baseFare T z b)+anchorBill D (filterFare (directFareRead D T z b) vis) label≤
    newBill D (maskedFare D T z b label vis)+crossBudget v w a C := by
  rw [direct_bill_exact D T z b label vis cost]
  have h := cross_neg_total z label vis cost base bound under a0 few w0
  grind only

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun

namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open Coins Nibble PinMerge AtomDecomposition BulkSnapshot
variable {g K v c r pair cap b d : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p C η a : Rat} {good : D.Sound} {A Z : NativeAnchorState D v O E}
    {W : List (Fin g)} {tr : Trace v} {i : Fin g}
    (H : BulkBoard R v c) (P : NativeAnchorPaint v g c)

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
    (path : ∀ i,H.Rails r pair cap b d i)
    (full : ThreeRows H P r η) (room : rowLoss v d C η≤(v:Rat)/2) (e0 : 0≤η)
    (N : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (ok : H.Posted P pair cap b N) (reach : N.Reaches Z tr)

include base dom bound under a0 in
theorem direct_entry_floor (path : H.Rails r pair cap b d i)
    (ready : A.ShortReady H.bank.roster H.reach pair cap b)
    (sound : D.Sound) {hk} (row : A.cur.AnchorRow i hk p)
    (same : row.tags=(aux P).tags H.status H.tape)
    (full : ThreeRows H P r η) (room : rowLoss v d C η≤(v:Rat)/2) (e0 : 0≤η) :
    -rowMean row (directEntry H P r z f A i)≤
      (U.tariff [.direct] i ((D i).current (A.cur.A i).1 hk):Rat)*(a*C*C*directLoss v d C η) := by
  let T := (aux P).tags H.status H.tape
  let x := (D i).current (A.cur.A i).1 hk
  let w := directFare D T z f i x
  by_cases on : watching H r z i ((A.cur.A i).2.directLabels hk)=true
  · have e : directEntry H P r z f A i=(fun y=>w*(T.direct y z-1)) := by
      funext y
      rw [directEntry,dite_eq_left hk,ite_eq_left on,directFareRead,Rat.mul_comm]
    have drift := direct_parent_drift H P path ready sound row same bound full room z on
    have pay := ((direct_fare_box z base dom bound under a0 i x).mul drift).1
    rw [Rat.mul_assoc (U.tariff [.direct] i x:Rat)] at pay
    rw [e,rowMean,reveal_average_scale,reveal_average_sub,reveal_average_const]
    have flip {u v : Rat} (h : -u≤v) : -v≤u := by grind only
    exact flip pay
  have e : directEntry H P r z f A i=fun _=>0 := by
    funext y
    rw [directEntry,dite_eq_left hk,ite_eq_right on]
  rw [e,rowMean,reveal_average_const,Rat.neg_zero]
  have c0 := Rat.le_trans (by decide : (0:Rat)≤1) bound.one
  exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
    (Rat.mul_nonneg a0 c0) c0) (direct_loss_nonneg _ _ c0 e0 (Nat.lt_of_le_of_lt
      (Nat.zero_le _) z.isLt)))

include base dom bound under a0 path full room e0 bal ok reach in
theorem direct_run_floor :
    ((v*v:Nat):Rat)*rawResidual (pulse H P r z f) N tr≤
    futureBill A (postedDirect H P r z f Z.cur.label)+
      ((scheduledWeights D (U.tariff [.direct]) W).sum:Rat)*(a*C*C*directLoss v d C η) := by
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
      have drift := direct_entry_floor H P base dom bound a0 z under (path i)
        ok.1 good row ok.2.1.1 full room e0
      have v0 := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
      rw [bill_draw (good:=good) i row pos,entry_paid H P r z f row next pos rest,
          rawResidual,dite_eq_left pos,Q.cur.scheduled_weights_step _ i W bal hk,List.sum_cons,
          Rat.natCast_add]
      have m : rowMean row (pulse H P r z f Q i) =
          (((v*v:Nat):Rat))⁻¹*rowMean row (directEntry H P r z f Q i) :=
        reveal_average_scale _ [] (directEntry H P r z f Q i) _
      rw [m]
      exact overspend (Rat.natCast_pos.mpr (Nat.mul_pos v0 v0)) drift suf

include base dom bound under a0 path full room e0 bal ok reach in
theorem direct_new_floor (empty : ∀ i,(A.cur.A i).1=0)
    (price : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48) :
    (v:Rat)^2*rawResidual (pulse H P r z f) N tr≤
      newBill D (postedDirect H P r z f Z.cur.label)+(v:Rat)^2*(48*(a*C*C*directLoss v d C η)) := by
  have h := direct_run_floor H P base dom bound a0 z under path full room e0 N bal ok reach
  rw [future_all empty] at h
  have lim := Nat.le_trans (BulkPulse.scheduled_total N bal dom (U.tariff [.direct])) price.sum
  have c0 := Rat.le_trans (by decide : (0:Rat)≤1) bound.one
  have p0 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg a0 c0) c0)
    (direct_loss_nonneg v d c0 e0 (Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt))
  have r0 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr lim) p0
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at r0
  rw [Rat.natCast_mul] at h
  rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
  grind only

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
