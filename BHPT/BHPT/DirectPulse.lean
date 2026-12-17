module
public import BHPT.DirectDrift

@[expose] public section

/-! One scalar reading per *predecessor*, payable on the original
adaptive path. Its price depends on the grouped structural tariff,
not on the number of children. The score is centred at 1 (not at 0)
and is never read at a post hoc choice of contributing labels. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open Coins Nibble PinMerge AtomDecomposition BulkSnapshot
variable {g K v c r pair cap b d : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p C η a : Rat} {good : D.Sound} {A Z : NativeAnchorState D v O E}
    {W : List (Fin g)} {tr : Trace v} {i : Fin g}
    (H : BulkBoard R v c) (P : NativeAnchorPaint v g c)

noncomputable def directEntry (r : Nat) (z : Fin v) (f : SourceFare F) : RawValue D v O E :=
  fun Q j y =>
    if hk : (Q.cur.A j).1<(D j).newOrder.length then
      if watching H r z j ((Q.cur.A j).2.directLabels hk) then
        directFareRead D ((aux P).tags H.status H.tape) z f j
          ((D j).current (Q.cur.A j).1 hk) y
      else 0
    else 0

noncomputable def pulse (r : Nat) (z : Fin v) (f : SourceFare F) : RawValue D v O E :=
  fun Q j y => (((v*v:Nat):Rat))⁻¹*directEntry H P r z f Q j y

noncomputable def postedDirect (r : Nat) (z : Fin v) (f : SourceFare F)
    (label : (i : Fin g)→Fin (F i).order→Fin v) : SourceFare F :=
  fun j x => filterFare (directFareRead D ((aux P).tags H.status H.tape) z f)
    (activeGuard H r z label) j x (label j x)

theorem entry_paid (r : Nat) (z : Fin v) (f : SourceFare F) {hk}
    (row : A.cur.AnchorRow i hk p)
    (next : ∀ u,∀ h : 0<row.mass u,NativeAnchorRun good p (A.next good i row u h) W)
    {u} (pos : 0<row.mass u) (hit : (next u pos).Reaches Z tr) :
    postedDirect H P r z f Z.cur.label i ((D i).current (A.cur.A i).1 hk) =
      directEntry H P r z f A i u := by
  have m : (NativeAnchorRun.draw A i W hk row next).Reaches Z (u::tr) := ⟨pos,hit⟩
  rw [postedDirect,filterFare,active_at_parent H _ m _ hk,
    BulkPulse.written row pos _ hit,directEntry,dite_eq_left hk]

variable {t : Nat} {L : Fin g→Nat}
    (base : U.Costed t v L) (dom : D.Recrop U)
    (bound : ((aux P).tags H.status H.tape).Bounded C)
    (a0 : 0≤a) (z : Fin v) {f : SourceFare F} (under : Scaffold.Under f (U.tariff []) a)

include base dom bound under a0 in
theorem direct_entry_mean (path : H.Rails r pair cap b d i)
    (ready : A.ShortReady H.bank.roster H.reach pair cap b)
    (sound : D.Sound) {hk} (row : A.cur.AnchorRow i hk p)
    (same : row.tags=(aux P).tags H.status H.tape)
    (full : ThreeRows H P r η) (room : rowLoss v d C η≤(v:Rat)/2) (e0 : 0≤η) :
    rowMean row (directEntry H P r z f A i)≤
      (U.tariff [.direct] i ((D i).current (A.cur.A i).1 hk):Rat)*(a*C*C*directLoss v d C η) := by
  let T := (aux P).tags H.status H.tape
  let x := (D i).current (A.cur.A i).1 hk
  let w := directFare D T z f i x
  by_cases on : watching H r z i ((A.cur.A i).2.directLabels hk)=true
  · have e : directEntry H P r z f A i=(fun y=>w*(T.direct y z-1)) := by
      funext y
      rw [directEntry,dite_eq_left hk,ite_eq_left on,directFareRead,Rat.mul_comm]
    have drift := direct_parent_drift H P path ready sound row same bound full room z on
    have pay := ((direct_fare_box z base dom bound under a0 i x).mul drift).2
    rw [Rat.mul_assoc (U.tariff [.direct] i x:Rat)] at pay
    rw [e,rowMean,reveal_average_scale,reveal_average_sub,reveal_average_const]
    exact pay
  have e : directEntry H P r z f A i=fun _=>0 := by
    funext y
    rw [directEntry,dite_eq_left hk,ite_eq_right on]
  rw [e,rowMean,reveal_average_const]
  have c0 := Rat.le_trans (by decide : (0:Rat)≤1) bound.one
  exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
    (Rat.mul_nonneg a0 c0) c0) (direct_loss_nonneg _ _ c0 e0 (Nat.lt_of_le_of_lt
      (Nat.zero_le _) z.isLt)))

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
