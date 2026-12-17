module
public import BHPT.AtomBulkFinishTarget
public import BHPT.AtomBulkFinishUpdates

@[expose] public section

/-! # A signed post at the exact reveal that pays its primary

The precomputed card has no future label arguments. For a *fixed*
paid run, we move its current law through the sums of sites attached to
the current original source. Other sources incur no price here, including
other anchors of the same guest. No conditioning on successful continuation
is used in this identity.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

open FamilyAnchorState FamilyAnchorState.NativeAnchorRun
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
variable {A Z : NativeAnchorState D v O E} {W : List (Fin g)} {tr : Trace v}

open AtomDecomposition
variable {C err : Rat} {L : Fin g→Nat} {exp : Nat} {price : Rat}

variable {B : BulkBoard R v c} {hk : (A.cur.A i).1<(D i).newOrder.length}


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
noncomputable def thenPay (z : Fin (F i).order) : R.SiteArray B.label B.slots B.edges i :=
  fun a x t _ => if z=t then rowMean row (T.correction a x) else 0

theorem then_post (z : Fin (F i).order) (u) :
    rowMean row (T.post z) =
    R.sitePost B.label B.slots B.edges i .primary [] (T.thenPay row z) z u := by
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
    simp only [thenPay,payload,ite_true]
    exact through row _ _
  simp only [h,decide_eq_true_eq,ite_false]
  exact reveal_average_const _ _ 0

theorem at_row (early : B.Earlier) (M : NativeAnchorRun good p A W) (hit : M.Reaches Z tr)
    (names : B.label=Z.cur.label) (u) :
    rowMean row (T.pulse.entry A i) =
    R.sitePost B.label B.slots B.edges i .primary [] (T.thenPay row ((D i).current (A.cur.A i).1 hk))
      ((D i).current (A.cur.A i).1 hk) u := by
  rw [←T.then_post]
  apply congrArg (rowMean row)
  funext y
  rw [T.at_prefix early,BulkPulse.entry,ite_eq_left (Eq.refl i),dite_eq_left hk]
  rw [names]
  exact (T.pulse.causal M hit hk y).symm

def payable (a) (x : B.Idx a) :=
  (T.item a x).live (R.ExceptionalPrimary a) ∧
  0<(B.job a).fixed ∧ (T.item a x).past (B.prior a)

theorem average_pay (a) (x : B.Idx a) (live : T.payable a x) :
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

theorem price_now (z : Fin (F i).order) {e : Rat} (e0 : 0≤e)
    (supply : ∀ a∈D.atGuest i,z∈R.roster i .primary [] a→
      ∀ x,T.width a x≠0→T.payable a x→
      Box (rowMean row (T.item a x).source-(T.item a x).target) e) :
    R.Priced B.label B.slots B.edges i .primary [] (T.thenPay row z) e := by
  intro a m t w x u
  have q := Rat.mul_nonneg (Rat.natCast_nonneg (a:=(B.job a).siteWeight x)) e0
  have nil : Box 0 (((B.job a).siteWeight x:Rat)*e) := ⟨by grind,q⟩
  by_cases same : z=t
  · subst t
    rw [thenPay,ite_eq_left (Eq.refl z)]
    by_cases hw : T.width a x=0
    · have h : T.correction a x=(fun _ => 0) := by funext; rw [correction,T.zero hw,Rat.zero_mul]
      rw [h,rowMean,reveal_average_const]
      exact nil
    by_cases live : T.payable a x
    · rw [T.average_pay row a x live]
      exact ((T.bounded a x).mul (supply a m w x hw live)).weaken
        (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (T.small a x)) e0)
    have h : T.correction a x=(fun _ => 0) := by
      funext
      unfold payable at live
      rw [correction,BulkDemand.increment,ite_eq_right live,Rat.mul_zero]
    rw [h,rowMean,reveal_average_const]
    exact nil
  rw [thenPay,ite_eq_right same]
  exact nil

end BulkReport
end BHPT.AtomPrep.PinMerge
