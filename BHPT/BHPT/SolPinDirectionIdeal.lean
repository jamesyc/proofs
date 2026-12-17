module
public import BHPT.SolPinDirectionCalibration
public import BHPT.TerminalPinLowerForecast

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinMerge PinColor PinSample Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (a : Rat) (y z : Fin v)

theorem direction_pin_mean_factor (h : A.HostHub) (j : Fin h.val.pins) (x : Fin v) :
    J.route.pinPart (T.dMean a y z) h j x=
      if x=y then TipPlan.gate T.colors h.val.guest z*T.directionPinWeight (fun _=>true) y z a h j else 0 := by
  unfold directionPinWeight Routing.pinPart Routing.weight Routing.sent
  dsimp only
  split
  next asg =>
    let u := Classical.choose asg
    have eq := J.route.owner_guest u
    rw [Classical.choose_spec asg] at eq
    change (A.pinSite h j).1=D.treeOf u at eq
    have e := (A.hub_guest h).trans eq
    unfold dTask dMean column
    rw [←e]
    by_cases hit : x=y <;> simp only [hit,ite_true,ite_false,permitted,Rat.one_mul]
  · split <;> simp only [Rat.mul_zero]

theorem direction_pin_ideal :
    J.pinGoal (T.dMean a y z)=
    (A.hub.attach.map fun h=>T.directionPinAverage a y z h*
      TipPlan.gate T.colors h.val.guest z*rosterBase J.book.pin.O h.val y).sum := by
  unfold pinGoal
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  have row (j : Fin h.val.pins) :
      testMean (J.book.pin.O h.val.site) (J.route.pinPart (T.dMean a y z) h j)=
        (J.book.pin.O h.val.site y*TipPlan.gate T.colors h.val.guest z/(v:Rat))*
          T.directionPinWeight (fun _=>true) y z a h j := by
    unfold testMean
    have eq (x : Fin v) :
      J.book.pin.O h.val.site x*J.route.pinPart (T.dMean a y z) h j x/(v:Rat)=
        if x=y then (J.book.pin.O h.val.site x*TipPlan.gate T.colors h.val.guest z/(v:Rat))*
          T.directionPinWeight (fun _=>true) y z a h j else 0 := by
      rw [T.direction_pin_mean_factor a y z]
      by_cases hit : x=y
      · simp only [hit,ite_true,Rat.div_def]; grind
      · simp only [hit,ite_false,Rat.mul_zero,Rat.div_def,Rat.zero_mul]
    rw [funext eq,Lens.one_site _ (List.nodup_finRange _) (List.mem_finRange y)]
  rw [funext row,rat_sum_map_scale]
  unfold directionPinAverage directionPinWeight rosterBase
  by_cases e : h.val.pins=0
  · have zsum : ∀ f : Fin h.val.pins→Rat, ((List.finRange h.val.pins).map f).sum=0 := by
      revert e
      generalize h.val.pins=d
      intro ee; subst d; intro f; rfl
    simp only [zsum,Rat.mul_zero,Rat.zero_mul]
  · have inv := Rat.inv_mul_cancel (h.val.pins:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero e)))
    simp only [Rat.div_def]
    grind

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
