module
public import BHPT.SolPinNominalMean

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies
open Coins Nibble PinColor Binary PinSample
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
    (B : FrozenHubCopies H M)

theorem fixed_numerator (w : (h : {h // h∈H})→Fin h.val.pins→Rat)
    (y : Fin v) (h : {h // h∈H}) :
    B.numerator (fun h j z=>if z=y then w h j else 0) h=
      ((List.finRange h.val.pins).map (w h)).sum*
        indicator ((B.fibre h).bank.any (fun k=>decide ((B.copyName k).tip=y))) := by
  unfold numerator
  rw [rat_sum_map_swap]
  let P := fun k : B.Copy=>decide ((B.copyName k).tip=y)
  have e (j : Fin h.val.pins) :
      (((B.fibre h).bank.map fun k=>if (B.copyName k).tip=y then w h j else 0)).sum=
        indicator ((B.fibre h).bank.any P)*w h j := by
    have eq (k : B.Copy) : (if (B.copyName k).tip=y then w h j else 0)=(if P k then w h j else 0) := by
      by_cases d : (B.copyName k).tip=y <;> simp [P,d]
    rw [funext eq,←sum_filter_as_ite,rat_sum_const,←List.countP_eq_length_filter,B.fibre_tip_count]
    change (↑(if (B.fibre h).bank.any P then (1:Nat) else 0):Rat)*w h j=_
    cases (B.fibre h).bank.any P <;> rfl
  rw [funext e,rat_sum_map_scale,Rat.mul_comm]

end BHPT.AtomPrep.PinMerge.FrozenHubCopies

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinMerge PinColor PinSample Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (a : Rat) (y z : Fin v) (mask : Fin g×Fin v→Bool)

theorem direction_pin_mask_factor (h : A.HostHub) (j : Fin h.val.pins) (x : Fin v) :
    J.route.pinPart (T.dTask a mask y z) h j x=
      if x=y then permitted mask z h.val.guest*T.directionPinWeight (fun _=>true) y z a h j else 0 := by
  by_cases ne : x=y
  · subst x
    rw [ite_eq_left rfl]
    unfold directionPinWeight Routing.pinPart Routing.weight Routing.sent
    dsimp only
    split
    next asg =>
      let u := Classical.choose asg
      have eq := J.route.owner_guest u
      rw [Classical.choose_spec asg] at eq
      change (A.pinSite h j).1=D.treeOf u at eq
      have e := (A.hub_guest h).trans eq
      unfold dTask column
      simp only [ite_true]
      rw [←e]
      simp only [permitted,ite_true,Rat.one_mul]
    · simp only [Rat.mul_zero]
  · rw [ite_eq_right ne,T.directionPinWeight_supported]
    exact ite_eq_right ne

variable {Z : List (Fin v)} {r : Nat} (W : FrozenHubCopies A.hub (A.actualPinPool Z r))

theorem direction_pin_nominal :
    W.nominalMean (fun h j x=>J.route.pinPart (T.dTask a mask y z) h j x)=
      (A.hub.attach.map fun h=>T.directionPinAverage a y z h*permitted mask z h.val.guest*
        indicator ((W.fibre h).bank.any (fun k=>decide ((W.copyName k).tip=y)))).sum := by
  unfold FrozenHubCopies.nominalMean
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  rw [show (fun h j x=>J.route.pinPart (T.dTask a mask y z) h j x)=
      (fun h j x=>if x=y then permitted mask z h.val.guest*T.directionPinWeight (fun _=>true) y z a h j else 0) from
      funext fun h=>funext fun j=>funext fun x=>T.direction_pin_mask_factor a y z mask h j x]
  rw [W.fixed_numerator,rat_sum_map_scale]
  unfold directionPinAverage directionPinWeight
  simp only [Rat.div_def]
  grind

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
