module
public import BHPT.PathCaseARebaseCensus
public import BHPT.AtomBulkFinishDrift

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

open FamilyAnchorState FamilyAnchorState.NativeAnchorRun
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : U.Sound}
variable {A Z : NativeAnchorState U v O E} {W : List (Fin g)} {tr : Trace v}

open AtomDecomposition
variable {C err : Rat} {L : Fin g→Nat} {exp : Nat} {price : Rat}

variable {B : BulkBoard R v c} {hk : (A.cur.A i).1<(U i).newOrder.length}


namespace BulkReport
variable (T : BulkReport B i) (row : A.cur.AnchorRow i hk p)

private theorem through {X : Type} (s : List X) (f : Fin v→X→Rat) :
    rowMean row (fun u => (s.map (f u)).sum) =
    (s.map (fun x => rowMean row (fun u => f u x))).sum := by
  induction s with
  | nil => exact reveal_average_const _ _ 0
  | cons x s ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (reveal_average_add (fixedRow row) [] (fun u => f u x) (fun u => (s.map (f u)).sum)).trans
      (congrArg (rowMean row (fun u => f u x)+·) ih)

/-- The payload at all sites having current primary `z`, integrated in
the genuine next-reveal law, not the initial prior. -/
noncomputable def thenPayOriginal (z : Fin (F i).order) : R.SiteArray B.label B.slots B.edges i :=
  fun a x t _ => if z=t then rowMean row (T.correction a x) else 0

theorem then_post_original (z : Fin (F i).order) (u) :
    rowMean row (T.post z) =
    R.sitePost B.label B.slots B.edges i .primary [] (T.thenPayOriginal row z) z u := by
  unfold post Expansion.sitePost
  simp only [R.post_at]
  rw [through]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [through]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  by_cases h : z=t
  · simp only [h,decide_eq_true_eq,ite_true]
    unfold Expansion.period AtomTemplate.siteSum
    simp only [thenPayOriginal,payload,ite_true]
    exact through row _ _
  simp only [h,decide_eq_true_eq,ite_false]
  exact reveal_average_const _ _ 0

theorem at_row_original (dom : D.Recrop U) (early : B.Earlier) (M : NativeAnchorRun good p A W) (hit : M.Reaches Z tr)
    (names : B.label=Z.cur.label) (u) :
    rowMean row ((T.pulse.onOriginal U).entry A i) =
    R.sitePost B.label B.slots B.edges i .primary [] (T.thenPayOriginal row ((U i).current (A.cur.A i).1 hk))
      ((U i).current (A.cur.A i).1 hk) u := by
  rw [←T.then_post_original]
  apply congrArg (rowMean row)
  funext y
  rw [T.at_prefix early,←T.pulse.on_original_read dom,BulkPulse.entry,ite_eq_left (Eq.refl i),dite_eq_left hk]
  rw [names]
  exact ((T.pulse.onOriginal U).causal M hit hk y).symm

theorem average_pay_original (a) (x : B.Idx a) (live : T.payable a x) :
    rowMean row (T.correction a x) =
      T.weight a x*(rowMean row (T.item a x).source-(T.item a x).target) := by
  have same : T.correction a x =
      fun u => T.weight a x*((T.item a x).source u+(- (T.item a x).target)) := by
    funext u
    unfold payable at live
    rw [correction,BulkDemand.increment,ite_eq_left live,Rat.sub_eq_add_neg]
  rw [same,rowMean,reveal_average_scale,reveal_average_add,reveal_average_const]
  rw [Rat.sub_eq_add_neg]
  rfl

theorem price_now_original (z : Fin (F i).order) {e : Rat} (e0 : 0≤e)
    (supply : ∀ a∈D.atGuest i,z∈R.roster i .primary [] a→
      ∀ x,T.width a x≠0→T.payable a x→
      Box (rowMean row (T.item a x).source-(T.item a x).target) e) :
    R.Priced B.label B.slots B.edges i .primary [] (T.thenPayOriginal row z) e := by
  intro a m t w x u
  have q := Rat.mul_nonneg (Rat.natCast_nonneg (a:=(B.job a).siteWeight x)) e0
  have nil : Box 0 (((B.job a).siteWeight x:Rat)*e) := ⟨by grind,q⟩
  by_cases same : z=t
  · subst t
    rw [thenPayOriginal,ite_eq_left (Eq.refl z)]
    by_cases hw : T.width a x=0
    · have h : T.correction a x=(fun _ => 0) := by funext; rw [correction,T.zero hw,Rat.zero_mul]
      rw [h,rowMean,reveal_average_const]
      exact nil
    by_cases live : T.payable a x
    · rw [T.average_pay_original row a x live]
      exact ((T.bounded a x).mul (supply a m w x hw live)).weaken
        (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (T.small a x)) e0)
    have h : T.correction a x=(fun _ => 0) := by
      funext
      unfold payable at live
      rw [correction,BulkDemand.increment,ite_eq_right live,Rat.mul_zero]
    rw [h,rowMean,reveal_average_const]
    exact nil
  rw [thenPayOriginal,ite_eq_right same]
  exact nil

end BulkReport
namespace BulkBoard
variable (B : BulkBoard R v c)
theorem present_original (dom : D.Recrop U) (early : B.Earlier) (M : NativeAnchorRun good p A W) (hit : M.Reaches Z tr)
    (names : B.label=Z.cur.label) {a} (m : a∈D.atGuest i)
    (hz : (U i).current (A.cur.A i).1 hk∈R.roster i .primary [] a) (u : Fin v) :
    u∈B.prior a ↔ u∈(A.cur.A i).2.directLabels hk := by
  have same : (((U i).direct ((U i).current (A.cur.A i).1 hk)).map (Z.cur.label i)) =
      (((U i).direct ((U i).current (A.cur.A i).1 hk)).map (A.cur.label i)) :=
    List.map_congr_left fun _ m => BulkPulse.retained M hit
      ((U i).all_earlier_placed (good i) _ hk (List.mem_append_left _ m))
  rw [B.primary_list early m hz,dom.direct,names,same]
  rfl

end BulkBoard

namespace BulkReport
variable (T : BulkReport B i)

theorem extended_original (dom : D.Recrop U) {r : Nat} (rad : 2*r≤B.reach) (pay : T.factor≠0)
    (early : B.Earlier) (M : NativeAnchorRun good p A W) (hit : M.Reaches Z tr)
    (names : B.label=Z.cur.label) {a} (m : a∈D.atGuest i)
    (hz : (U i).current (A.cur.A i).1 hk∈R.roster i .primary [] a)
    (old : FixedQueryGood B.geometry r i ((A.cur.A i).2.directLabels hk))
    (x : B.Idx a) (hw : T.width a x≠0) (live : T.payable a x) :
    FixedQueryGood B.geometry r i (((A.cur.A i).2.directLabels hk)++[(T.item a x).pivot]) := by
  have common : B.gate.common (B.job a).guest (pins (T.item a x).shape) := by
    classical
    apply Classical.byContradiction
    intro h
    have e := T.equal a m x hw
    rw [BulkDemand.multiplier,ite_eq_right h] at e
    exact pay e.symm
  refine fixed_spoke_extend (hub_incidence_symm _) old ?_ ?_
  · intro h
    refine common.1 _ (T.item a x).hit ?_
    rw [B.here m]
    exact B.gate.inside _ _ (radius_widen rad h)
  intro u l h
  exact live.2.2 u ((B.present_original dom early M hit names m hz u).mpr l) _
    (T.item a x).hit (radius_widen rad h)

end BulkReport
end BHPT.AtomPrep.PinMerge
