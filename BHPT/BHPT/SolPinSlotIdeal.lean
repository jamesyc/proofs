module
public import BHPT.SolPinSlotPaint
public import BHPT.AtomBulkFinishNative

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinMerge PinColor PinSample Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (a : Rat) (i : Fin g) (z : Fin v)

theorem slot_pin_ideal_hub :
    J.pinGoal (T.sMean a i z)=
    (A.hub.attach.map fun h=>anchorSum (fun y=>T.slotPinAverage a i z h y*
      TipPlan.density T.colors (y,z)*rosterBase J.book.pin.O h.val y)).sum := by
  unfold pinGoal
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  unfold testMean
  rw [rat_sum_map_swap]
  unfold anchorSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  have row (j : Fin h.val.pins) :
      J.book.pin.O h.val.site y*J.route.pinPart (T.sMean a i z) h j y/(v:Rat)=
      (J.book.pin.O h.val.site y*TipPlan.density T.colors (y,z)/(v:Rat))*T.slotPinWeight a i z h j y := by
    change J.book.pin.O h.val.site y*
      J.route.pinPart (lane (D:=D) i (fun u y=>(T.rows a).weight u y z) (fun y=>TipPlan.density T.colors (y,z))) h j y/(v:Rat)=_
    rw [T.slot_pin_weight_factor a i z]
    simp only [Rat.div_def]
    grind
  rw [funext row,rat_sum_map_scale]
  unfold slotPinAverage rosterBase
  by_cases e : h.val.pins=0
  · have zsum : ∀ f : Fin h.val.pins→Rat, ((List.finRange h.val.pins).map f).sum=0 := by
      revert e
      generalize h.val.pins=d
      intro ee; subst d; intro f; rfl
    simp only [zsum,Rat.mul_zero,Rat.zero_mul]
  · have inv := Rat.inv_mul_cancel (h.val.pins:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero e)))
    simp only [Rat.div_def]
    grind

theorem slot_pin_ideal :
    J.pinGoal (T.sMean a i z)=
    ((slotPinPairs A i).map fun (h,y)=>T.slotPinAverage a i z h y*
      TipPlan.density T.colors (y,z)*rosterBase J.book.pin.O h.val y).sum := by
  rw [T.slot_pin_ideal_hub]
  unfold slotPinPairs
  rw [bulk_sum_flat]
  simp only [List.map_map,Function.comp_def]
  unfold slotPinHubs
  rw [sum_filter_as_ite]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  by_cases hit : h.val.guest=i
  · simp only [hit,decide_true,ite_true,anchorSum]
  · simp only [hit,decide_false,Bool.false_eq_true,ite_false,anchorSum,
      T.slot_pin_average_support a i z h _ hit,Rat.zero_mul,rat_sum_const,Rat.mul_zero]

theorem slot_pin_hubs_load :
    ((slotPinHubs A i).map fun h=>(h.val.pins:Rat)).sum=(guestPinLoad A.hub i:Rat) := by
  unfold slotPinHubs guestPinLoad
  rw [sum_filter_as_ite,cast_sum_nat,List.map_map]
  simp only [Function.comp_def]
  rw [←List.attach_map_val (l:=A.hub)
    (f:=fun h=>((if h.guest=i then h.pins else 0:Nat):Rat))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  by_cases e : h.val.guest=i <;> simp only [e,decide_true,decide_false,Bool.false_eq_true,
    ite_true,ite_false,Rat.natCast_ofNat]

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
