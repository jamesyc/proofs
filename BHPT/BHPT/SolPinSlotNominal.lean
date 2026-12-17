module
public import BHPT.SolPinNominalMean
public import BHPT.AtomPinSetSum

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinMerge PinColor PinSample Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (a : Rat) (i : Fin g) (z : Fin v)

noncomputable def slotPinWeight (h : A.HostHub) (j : Fin h.val.pins) (y : Fin v) :=
  J.route.pinPart (lane (D:=D) i (fun u c=>(T.rows a).weight u c z) (fun _=>1)) h j y

noncomputable def slotPinAverage (h : A.HostHub) (y : Fin v) : Rat :=
  ((List.finRange h.val.pins).map fun j=>T.slotPinWeight a i z h j y).sum*(h.val.pins:Rat)⁻¹

theorem slot_pin_weight_factor (c : Fin v→Rat) (h : A.HostHub) (j : Fin h.val.pins) (x : Fin v) :
    J.route.pinPart (lane (D:=D) i (fun u y=>(T.rows a).weight u y z) c) h j x=
      c x*T.slotPinWeight a i z h j x := by
  unfold slotPinWeight Routing.pinPart Routing.weight Routing.sent
  dsimp only
  split
  · unfold lane
    split <;> simp only [Rat.one_mul,Rat.mul_zero]
  · simp only [Rat.mul_zero]

theorem slot_pin_weight_support (h : A.HostHub) (j : Fin h.val.pins) (y : Fin v)
    (other : h.val.guest≠i) :
    T.slotPinWeight a i z h j y=0 := by
  unfold slotPinWeight Routing.pinPart Routing.weight Routing.sent
  dsimp only
  split
  next asg =>
    let u := Classical.choose asg
    have eq := J.route.owner_guest u
    rw [Classical.choose_spec asg] at eq
    change (A.pinSite h j).1=D.treeOf u at eq
    have e : D.treeOf u≠i := fun b=>other ((A.hub_guest h).trans (eq.trans b))
    exact ite_eq_right e
  · rfl

theorem slot_pin_weight_unit (a0 : 0<a) (a1 : a≤C.leaf) (h : A.HostHub) (j : Fin h.val.pins) (y : Fin v) :
    Box (T.slotPinWeight a i z h j y) 1 := by
  apply J.route.weight_box _ (by decide)
  intro u y
  unfold lane
  split
  · rw [Rat.one_mul]
    exact T.boxed a0 a1 u y z
  · exact ⟨by decide,by decide⟩

theorem slot_pin_average_unit (a0 : 0<a) (a1 : a≤C.leaf) (h : A.HostHub) (y : Fin v) :
    Box (T.slotPinAverage a i z h y) 1 := by
  unfold slotPinAverage
  let inv := (h.val.pins:Rat)⁻¹
  have ui : 0≤inv := by
    by_cases h0 : h.val.pins=0
    · change 0≤(h.val.pins:Rat)⁻¹
      rw [h0,Rat.natCast_ofNat]; decide +kernel
    · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero h0)))
  have l := sum_box (List.finRange h.val.pins) _ _
    (fun j _=>T.slot_pin_weight_unit a i z a0 a1 h j y)
  rw [rat_sum_const,List.length_finRange,Rat.mul_one] at l
  have q := l.mul (show Box inv inv from ⟨by grind,Rat.le_refl⟩)
  change Box _ ((h.val.pins:Rat)*(h.val.pins:Rat)⁻¹) at q
  apply q.weaken
  by_cases e : h.val.pins=0
  · rw [e,Rat.natCast_ofNat,Rat.zero_mul]
    decide
  · rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero e)))]
    exact Rat.le_refl

theorem slot_pin_average_support (h : A.HostHub) (y : Fin v) (other : h.val.guest≠i) :
    T.slotPinAverage a i z h y=0 := by
  simp only [slotPinAverage,T.slot_pin_weight_support a i z h _ _ other,
    rat_sum_const,Rat.mul_zero,Rat.zero_mul]

variable {Z : List (Fin v)} {r : Nat} (W : FrozenHubCopies A.hub (A.actualPinPool Z r))

theorem slot_pin_nominal_term (c : Fin v→Rat) (h : A.HostHub) :
    W.numerator (fun h j x=>J.route.pinPart (lane (D:=D) i (fun u y=>(T.rows a).weight u y z) c) h j x) h /
      (h.val.pins:Rat)=
      anchorSum (fun y=>T.slotPinAverage a i z h y*c y*indicator
        ((W.fibre h).bank.any (fun k=>decide ((W.copyName k).tip=y)))) := by
  rw [W.selected_tip_sum]
  unfold FrozenHubCopies.numerator
  simp only [T.slot_pin_weight_factor,rat_sum_map_scale,Rat.div_def,slotPinAverage]
  rw [Rat.mul_comm _ ((h.val.pins:Rat)⁻¹),←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  grind

theorem slot_pin_nominal (G : Graph v) :
    W.nominalMean (fun h j x=>J.route.pinPart (T.sTask a G i z) h j x)=
      ((A.hub.attach.filter fun h=>decide (h.val.guest=i)).map fun h=>
        anchorSum (fun y=>T.slotPinAverage a i z h y*adjacent G z y*indicator
          ((W.fibre h).bank.any (fun k=>decide ((W.copyName k).tip=y))))).sum := by
  unfold FrozenHubCopies.nominalMean sTask
  rw [sum_filter_as_ite]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  rw [T.slot_pin_nominal_term]
  by_cases hit : h.val.guest=i
  · simp only [hit,decide_true,ite_true]
  · simp only [hit,decide_false,Bool.false_eq_true,ite_false,
      T.slot_pin_average_support a i z h _ hit,Rat.zero_mul,anchorSum,rat_sum_const,Rat.mul_zero]

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
