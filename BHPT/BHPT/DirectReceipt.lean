module
public import BHPT.DirectPulse

@[expose] public section

/-! Sum the one-step comparisons on one charged path. The predictable
drift is priced by the total one-hop source tariff; the residual is a
single realised martingale test in the path's original order. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open Coins Nibble PinMerge AtomDecomposition BulkSnapshot
variable {g K v c r pair cap b d : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p C η a : Rat} {good : D.Sound} {A Z : NativeAnchorState D v O E}
    {W : List (Fin g)} {tr : Trace v} {i : Fin g}
    (H : BulkBoard R v c) (P : NativeAnchorPaint v g c)

private theorem spend {n x m b w s t e : Rat} (n0 : 0<n)
    (h : m≤w*e) (k : b≤n*t+s*e) :
    x+b≤n*(n⁻¹*x-n⁻¹*m+t)+(w+s)*e := by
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

include base dom bound under a0 path full room e0 bal ok reach in
theorem direct_run :
    futureBill A (postedDirect H P r z f Z.cur.label) ≤
    ((v*v:Nat):Rat)*rawResidual (pulse H P r z f) N tr+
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
      have drift := direct_entry_mean H P base dom bound a0 z under (path i)
        ok.1 good row ok.2.1.1 full room e0
      have v0 := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
      rw [bill_draw (good:=good) i row pos,entry_paid H P r z f row next pos rest,
          rawResidual,dite_eq_left pos,Q.cur.scheduled_weights_step _ i W bal hk,List.sum_cons,
          Rat.natCast_add]
      have m : rowMean row (pulse H P r z f Q i) =
          (((v*v:Nat):Rat))⁻¹*rowMean row (directEntry H P r z f Q i) :=
        reveal_average_scale _ [] (directEntry H P r z f Q i) _
      rw [m]
      exact spend (Rat.natCast_pos.mpr (Nat.mul_pos v0 v0)) drift suf

include base dom bound under a0 path full room e0 bal ok reach in
theorem direct_new (empty : ∀ i,(A.cur.A i).1=0)
    (price : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48) :
    newBill D (postedDirect H P r z f Z.cur.label) ≤
      (v:Rat)^2*(rawResidual (pulse H P r z f) N tr+48*(a*C*C*directLoss v d C η)) := by
  have h := direct_run H P base dom bound a0 z under path full room e0 N bal ok reach
  rw [future_all empty] at h
  have lim := Nat.le_trans (BulkPulse.scheduled_total N bal dom (U.tariff [.direct])) price.sum
  have c0 := Rat.le_trans (by decide : (0:Rat)≤1) bound.one
  have p0 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg a0 c0) c0)
    (direct_loss_nonneg v d c0 e0 (Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt))
  have r0 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr lim) p0
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at r0
  refine Rat.le_trans h (Rat.le_trans (rat_add_le Rat.le_refl r0) ?_)
  rw [Rat.natCast_mul,Rat.pow_succ,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
  grind

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
