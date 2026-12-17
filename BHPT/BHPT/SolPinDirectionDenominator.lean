module
public import BHPT.SolPinWinnerCount
public import BHPT.SolPinPaintTransfer

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinMerge PinColor PinSample Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (a : Rat) (a0 : 0<a) (a1 : a≤C.leaf)
    (y z : Fin v) (mask : Fin g×Fin v→Bool)
    {Z : List (Fin v)} {r : Nat} (W : FrozenHubCopies A.hub (A.actualPinPool Z r))

include a0 a1 in
theorem direction_pin_denominator (ζ : Rat) (z0 : 0≤ζ) (z1 : ζ≤1/2)
    (pins : ∀ h : A.HostHub,0<h.val.pins)
    (ceiling : ∀ h : A.HostHub,((W.fibre h).bank.length:Rat)≤(1+2*ζ)*(h.val.pins:Rat)) :
    let q := fun h j x=>J.route.pinPart (T.dTask a mask y z) h j x
    Box (W.signedSourceMean q-(1+ζ)⁻¹*W.nominalMean q) (2*ζ*(g:Rat)) := by
  intro q
  let amp := fun h : A.HostHub=>(h.val.pins:Rat)*indicator (W.hasTip h y)
  have bound (h : A.HostHub) : Box (W.numerator q h) (amp h) := by
    have eq : q=fun h j x=>if x=y then T.directionPinWeight mask y z a h j else 0 := by
      funext h j x
      exact T.directionPinWeight_supported (a:=a) mask y z h j x
    rw [eq,W.fixed_numerator]
    have hw := sum_box (List.finRange h.val.pins) _ _
      (fun j _=>T.directionPinWeight_unit (a:=a) a0 a1 mask y z h j)
    rw [rat_sum_const,List.length_finRange,Rat.mul_one] at hw
    let b := W.hasTip h y
    have coef : Box (indicator b) (indicator b) := by cases b <;> exact ⟨by decide,by decide⟩
    exact hw.mul coef
  have denom := W.signed_mean_from_nominal q ζ ζ z0 z0 z1 pins
    (W.pin_count_nominal_box ζ z0 ceiling) amp bound
  apply denom.weaken
  have ζ0 : 0<1+ζ := by grind
  have denomOne (h : A.HostHub) : (1+ζ)*(h.val.pins:Rat)≠0 :=
    Rat.ne_of_gt (Rat.mul_pos ζ0 (Rat.natCast_pos.mpr (pins h)))
  have row (h : A.HostHub) (_ : h∈A.hub.attach) :
      amp h / ((1+ζ)*(h.val.pins:Rat))≤indicator (W.hasTip h y) := by
    have le : (h.val.pins:Rat)≤(1+ζ)*(h.val.pins:Rat) := by
      have e := Rat.mul_nonneg z0 (Rat.natCast_nonneg (a:=h.val.pins))
      grind
    have be : 0≤indicator (W.hasTip h y) := by cases W.hasTip h y <;> decide
    apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos ζ0 (Rat.natCast_pos.mpr (pins h)))
    have e := Rat.inv_mul_cancel _ (denomOne h)
    simp only [Rat.div_def,Rat.mul_assoc,e,Rat.mul_one,amp]
    have p := Rat.mul_le_mul_of_nonneg_right le be
    grind
  have lp := rat_sum_map_le A.hub.attach _ _ row
  have count : (A.hub.attach.map fun h=>indicator (W.hasTip h y)).sum=
      ((A.hub.attach.filter fun h=>W.hasTip h y).length:Rat) := by
    unfold indicator
    rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_one]
  rw [count] at lp
  exact Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans lp (Rat.natCast_le_natCast.mpr (W.winner_count y)))
    (Rat.mul_nonneg (by decide) z0)

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
