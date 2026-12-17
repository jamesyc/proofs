module
public import BHPT.DirectMeeting

@[expose] public section

/-! The grouping is by original predecessor ID. Its total width is
charged to the one-hop structural tariff, not to the sum of separate
per-child martingale budgets. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open Coins Nibble PinMerge AtomDecomposition
variable {g K v w t : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {T : AnchorTags v g} {a C : Rat} {b : SourceFare F}
    (z : Fin v) (label : (i : Fin g)→Fin (F i).order→Fin v) (vis : Active F)
    {L M : Fin g→Nat} (cost : D.Costed w v L) (base : U.Costed t v M)
    (dom : D.Recrop U) (bound : T.Bounded C)
    (under : Scaffold.Under b (U.tariff []) a) (a0 : 0≤a)

include dom base in
theorem direct_subissue (i : Fin g) (p : Fin (F i).order) :
    Tariff.issue (D i).newOrder (U.tariff [] i) (D i).direct p≤U.tariff [.direct] i p := by
  have eq : (U i).follow [.direct]=(D i).direct := by
    rw [dom.direct i]
    exact funext ((U i).follow_one .direct)
  rw [tariff,fixed_here base,tariff,fixedTest,route,eq,←dom.anchors i,
    AnchorTopology.anchors,Tariff.issue,Tariff.issue,List.map_append,List.sum_append]
  exact Nat.le_add_left _ _

include dom base bound under a0 in
theorem direct_fare_box (i : Fin g) (p : Fin (F i).order) :
    Box (directFare D T z b i p) ((U.tariff [.direct] i p:Rat)*(a*C*C)) := by
  have h := Tariff.signed_box (D i).newOrder (D i).direct (fun x _ => baseFare T z b i x)
    (U.tariff [] i) (a*C*C) (fun x _ _ _ => base_under z bound under i x) p
  have u := bound.one
  have c0 : 0≤C := by grind
  have m := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (direct_subissue base dom i p))
    (Rat.mul_nonneg (Rat.mul_nonneg a0 c0) c0)
  unfold Box at h
  unfold directFare
  constructor <;> grind

include dom base bound under a0 in
theorem direct_fare_price :
    Dominated (directFareRead D T z b) (U.tariff [.direct]) (a*C^3) := by
  constructor
  intro i p y
  have m := (direct_deviation z bound y).mul (direct_fare_box z base dom bound under a0 i p)
  rw [show C*((U.tariff [.direct] i p:Rat)*(a*C*C))=(U.tariff [.direct] i p:Rat)*(a*C^3)
      by simp only [Rat.pow_succ,Rat.pow_zero];grind] at m
  exact m

def crossBudget (v w : Nat) (a C : Rat) : Rat :=
  (v:Rat)^2*(10*(a*C^4)/(16*(w:Rat)))

include cost base bound under a0 in
theorem cross_total (few : g≤2*v) (w0 : 0<w) :
    newBill D (crossFee D T z b label vis)≤crossBudget v w a C := by
  have k := rat_sum_map_le (List.finRange g)
    (fun i => (16*(w:Rat))*((D i).newOrder.map (crossFee D T z b label vis i)).sum)
    (fun _ => (v:Rat)*(5*(a*C^4))) (fun i _ => cross_charged z label vis cost base bound under a0 i)
  rw [rat_sum_map_scale,rat_sum_const,List.length_finRange] at k
  have deg := Rat.natCast_le_natCast.mpr few
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at deg
  have c1 := bound.one
  have p := Rat.mul_le_mul_of_nonneg_right deg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=v))
    (Rat.mul_nonneg (by decide : (0:Rat)≤5) (Rat.mul_nonneg a0
      (Rat.pow_nonneg (by grind : 0≤C) (n:=4)))))
  have wp := Rat.mul_pos (by decide : (0:Rat)<16) (Rat.natCast_pos.mpr w0)
  apply Rat.le_of_mul_le_mul_right _ wp
  rw [crossBudget,Rat.mul_assoc ((v:Rat)^2),Rat.div_mul_cancel (Rat.ne_of_gt wp),
    Rat.pow_succ,Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.mul_comm (newBill ..)]
  refine Rat.le_trans k (Rat.le_trans p ?_)
  grind

include cost base bound under a0 in
theorem direct_grouped (few : g≤2*v) (w0 : 0<w) :
    newBill D (maskedFare D T z b label vis)≤
    newBill D (baseFare T z b)+anchorBill D (filterFare (directFareRead D T z b) vis) label+
      crossBudget v w a C := by
  rw [direct_bill_exact D T z b label vis cost]
  exact rat_add_le Rat.le_refl (cross_total z label vis cost base bound under a0 few w0)

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
