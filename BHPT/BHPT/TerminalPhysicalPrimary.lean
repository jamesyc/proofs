module
public import BHPT.TerminalPhysicalMeasure
public import BHPT.AtomBulkFinishGateWage
public import BHPT.AtomAnchorScorePrices
public import BHPT.AtomAnchorJointRun
public import BHPT.AtomDecompAPgoal

@[expose] public section

/-! The actual weighted primary arrival score uses the same chosen
anchor chronology. Its predictable compensator is a masked weighted
sum, not the unweighted primary-degree statistic. -/
namespace BHPT.AtomPrep.FamilyAnchorState
open Coins Nibble Binary PinMerge PinColor AtomDecomposition
variable {v g K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}

abbrev SourceFare (F : Family g) := (i : Fin g)→Fin (F i).order→Rat

open scoped Classical in
noncomputable def realizedFare (A : FamilyAnchorState D v O E) (fare : SourceFare F) (z : Fin v) : Rat :=
  ((List.finRange g).map fun i => (((D i).placedIDs (A.A i).1).map fun a =>
    if A.label i a=z then fare i a else 0).sum).sum

open scoped Classical in
theorem fare_advance (A : FamilyAnchorState D v O E) (good : D.Sound)
    (i : Fin g) {tag : AnchorTags v g} {hk : (A.A i).1<(D i).newOrder.length} {charge}
    (P : OriginalAnchorReceipt (A.A i).2 A.S i tag hk (O i) E charge)
    (fare : SourceFare F) (z : Fin v) :
    (A.advance good i P).realizedFare fare z=A.realizedFare fare z+
       (if P.site=z then fare i ((D i).current (A.A i).1 hk) else 0) := by
  let q := if P.site=z then fare i ((D i).current (A.A i).1 hk) else 0
  let f (S : FamilyAnchorState D v O E) (j : Fin g) :=
    (((D j).placedIDs (S.A j).1).map fun a => if S.label j a=z then fare j a else 0).sum
  have eq (j : Fin g) : f (A.advance good i P) j=f A j+(if j=i then q else 0) := by
    have d := congrFun (A.slot_depth_step good i P) j
    have e (a : Fin (F j).order) (h : a∈(D j).placedIDs (A.A j).1) :
        (if (A.advance good i P).label j a=z then fare j a else 0)=
        (if A.label j a=z then fare j a else 0) := by
      have q : (A.advance good i P).label j a=A.label j a := A.previous_label good i j P h
      rw [q]
    by_cases j0 : j=i
    · subst j
      have n : ((A.advance good i P).A i).1=(A.A i).1+1 := by
        simpa only [SmallCore.bump,ite_true] using d
      unfold f
      have loc : (A.advance good i P).label i ((D i).current (A.A i).1 hk)=P.site :=
        A.next_label good i P
      rw [n,(D i).placed_succ _ hk,List.map_append,List.sum_append,
        List.map_congr_left e,List.map_singleton,List.sum_singleton,
        loc,ite_eq_left rfl]
    · have ne : ¬i=j := Ne.symm j0
      have n : ((A.advance good i P).A j).1=(A.A j).1 := by
        simpa only [SmallCore.bump,ite_eq_right ne,Nat.add_zero] using d
      unfold f
      rw [n,List.map_congr_left e,ite_eq_right j0,Rat.add_zero]
  change ((List.finRange g).map (f (A.advance good i P))).sum=((List.finRange g).map (f A)).sum+q
  rw [List.map_congr_left (fun j _=>eq j),rat_sum_map_add,
    Lens.one_site _ (List.nodup_finRange g) (List.mem_finRange i) (fun _=>q)]

namespace NativeAnchorRun
variable {p : Rat} {good : D.Sound} {A P : NativeAnchorState D v O E} {W : List (Fin g)}

noncomputable def nextFare (w : SourceFare F) : PastValue D v O E :=
  fun P i => if h : (P.cur.A i).1<(D i).newOrder.length then w i ((D i).current (P.cur.A i).1 h) else 0

noncomputable def fareMean (w : SourceFare F) (z : Fin v) :
    ∀ {A : NativeAnchorState D v O E} {W : List (Fin g)},NativeAnchorRun good p A W→Trace v→Rat
  | _,_,.finish _ _,_ => 0
  | _,_,.draw _ _ _ _ _ _,[] => 0
  | _,_,.draw P i _ _ row next,u::tr =>
      if a : 0<row.mass u then row.mass z*nextFare w P i+fareMean w z (next u a) tr else 0

/-- Exact telescoping on reached chronological traces; both the
sampled guest multiplier and the directional fare are fixed before
the anchor-placement run. -/
theorem fare_reached (N : NativeAnchorRun good p A W) (w : SourceFare F)
    (z : Fin v) {tr : Trace v} (reached : N.Reaches P tr) :
    P.cur.realizedFare w z=A.cur.realizedFare w z+fareMean w z N tr+
      rawResidual (fixedHostValue z (nextFare w)) N tr := by
  induction N generalizing tr with
  | finish Q _ =>
    cases tr with
    | nil =>
      have eq : P=Q := reached
      subst P
      simp only [fareMean,rawResidual,Rat.add_zero]
    | cons _ _ => exact False.elim reached
  | draw Q i tail hk row next ih =>
    cases tr with
    | nil => exact False.elim reached
    | cons u tr =>
      obtain ⟨h,reached⟩ := reached
      have eq := ih u h reached
      have advance := Q.cur.fare_advance good i (row.paid u h).val w z
      change (Q.next good i row u h).cur.realizedFare w z=_ at advance
      rw [(row.paid u h).property] at advance
      rw [eq,advance,fareMean,rawResidual,dite_eq_left h]
      have due : (if u=z then w i ((D i).current (Q.cur.A i).1 hk) else 0)=
          fixedHostValue z (nextFare w) Q i u := by
        classical
        simp only [nextFare,dite_eq_left hk,fixedHostValue,givenHostWeight]
      have μ : rowMean row (fixedHostValue z (nextFare w) Q i)=row.mass z*nextFare w Q i :=
        given_host_expectation (fixedRow row) [] z _
      rw [due,μ]
      grind

end NativeAnchorRun
end BHPT.AtomPrep.FamilyAnchorState

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary PinColor AtomDecomposition Decomp FamilyAnchorState NativeAnchorRun
variable {v g c K w : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
    {O : Fin g→List (Fin v)} {E : List (Edge v)} (H : BulkBoard R v c)
    {p : Rat} {good : D.Sound} {A P : NativeAnchorState D v O E} {W : List (Fin g)}
    {limit : Fin g→Nat}

noncomputable def measuredArrivalFare (y z : Fin v) : SourceFare F :=
  fun i x => H.slotPrice i y*priceAt R (H.firstFare z y) i x

/-- Reusable pre-anchor source fare. The required slot probe is
already available on the common drawn paint. No actual anchor label
or reached-job guard is an input. -/
noncomputable def preAnchorArrivalFare {home : List (HubPlacement v g)} {r : Nat}
    (Q : BulkGround (rosterHome home) r) (P : BulkPaint v g c) (I : BulkInk c)
    (st : BulkStatus v g) (σ : BulkTape v g c) (S : SeatPlan R v)
    (y z : Fin v) : SourceFare F :=
  fun i x => postedSlot P I.ordinarySlot Q st σ i y *
    priceAt R (fun a => (v:Rat)*(S.law a).forward z y) i x

theorem measured_fare_preanchor (S : SeatPlan R v) (eq : H.before=S) (y z : Fin v) :
    H.measuredArrivalFare y z=
      preAnchorArrivalFare H.ground H.paint H.ink H.status H.tape S y z := by
  rw [←eq]
  rfl

theorem arrival_measured (cost : D.Costed w v limit) (A : FamilyAnchorState D v O E)
    (done : A.done) (label : H.label=A.label) (y z : Fin v) :
    H.arrivals y z=A.realizedFare (H.measuredArrivalFare y z) z := by
  classical
  rw [H.arrivals_at_source cost,atSource,realizedFare]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [←rat_sum_map_scale,A.full_placed done,label]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  unfold measuredArrivalFare
  split
  · rfl
  exact Rat.mul_zero _

theorem arrivals_reached (cost : D.Costed w v limit)
    (N : NativeAnchorRun good p A W) {tr : Trace v} (reach : N.Reaches P tr)
    (label : H.label=P.cur.label) (y z : Fin v) :
    H.arrivals y z=A.cur.realizedFare (H.measuredArrivalFare y z) z+
      fareMean (H.measuredArrivalFare y z) z N tr+
      rawResidual (fixedHostValue z (nextFare (H.measuredArrivalFare y z))) N tr := by
  rw [H.arrival_measured cost P.cur (reach.length_done N).2 label,N.fare_reached _ _ reach]

theorem slot_price_envelope (i : Fin g) (y : Fin v) :
    0≤H.slotPrice i y ∧ H.slotPrice i y≤H.floor⁻¹ := by
  classical
  unfold slotPrice
  split
  · rename_i h
    have f := H.supply.fresh i y (h.1 y (by simp)) _ (.inl rfl)
    have d : 0<H.paint.density (guestSlotPort i y,H.ink.ordinarySlot) := by
      have r := H.bank.positive
      grind
    have read := finite_color_term_unit H.paint.stock H.status
      (guestSlotPort i y,H.ink.ordinarySlot) H.tape
    change 0≤BulkSlice.BulkPaintRead H.status H.tape H.paint _ ∧
      BulkSlice.BulkPaintRead H.status H.tape H.paint (guestSlotPort i y,H.ink.ordinarySlot)≤1 at read
    unfold slotFactor rawFactor
    refine ⟨Rat.mul_nonneg read.1 (Rat.le_of_lt (Rat.inv_pos.mpr d)),?_⟩
    apply Rat.le_of_mul_le_mul_right _ d
    rw [Rat.div_mul_cancel (Rat.ne_of_gt d)]
    have b := Rat.mul_le_mul_of_nonneg_left f (Rat.le_of_lt (Rat.inv_pos.mpr H.bank.positive))
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt H.bank.positive)] at b
    exact Rat.le_trans read.2 b
  exact ⟨Rat.le_refl,Rat.le_of_lt (Rat.inv_pos.mpr H.bank.positive)⟩

theorem original_arrival_price (recrop : D.Recrop U) (cost : D.Costed w v limit)
    (y z : Fin v) (i : Fin g) (x : Fin (F i).order) :
    0≤H.measuredArrivalFare y z i x ∧
      H.measuredArrivalFare y z i x≤(H.floor⁻¹*H.amp)*(U.fixedTest i [] x:Rat) := by
  have a := H.slot_price_envelope i y
  have b := H.price_edge recrop cost z y i x
  unfold measuredArrivalFare
  refine ⟨Rat.mul_nonneg a.1 b.1,?_⟩
  have s := Rat.mul_le_mul_of_nonneg_right a.2 b.1
  have t := Rat.mul_le_mul_of_nonneg_left b.2 (Rat.le_trans a.1 a.2)
  exact Rat.le_trans s (Rat.le_trans t (show _≤_ by grind))

end BHPT.AtomPrep.PinMerge.BulkBoard
