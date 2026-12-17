module
public import BHPT.SolPinSlotNominal
public import BHPT.SolPinPaintTransfer

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinMerge PinColor PinSample Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (a : Rat) (a0 : 0<a) (a1 : a≤C.leaf)
    (i : Fin g) (z : Fin v) (G : Graph v)
    {Z : List (Fin v)} {r : Nat} (W : FrozenHubCopies A.hub (A.actualPinPool Z r))

include a0 a1 in
theorem slot_pin_denominator (ζ : Rat) (z0 : 0≤ζ) (z1 : ζ≤1/2)
    (pins : ∀ h : A.HostHub,0<h.val.pins)
    (ceiling : ∀ h : A.HostHub,((W.fibre h).bank.length:Rat)≤(1+2*ζ)*(h.val.pins:Rat)) :
    let q := fun h j x=>J.route.pinPart (T.sTask a G i z) h j x
    Box (W.signedSourceMean q-(1+ζ)⁻¹*W.nominalMean q) (4*ζ*(v:Rat)) := by
  intro q
  let amp := fun h : A.HostHub=>if h.val.guest=i then (h.val.pins:Rat)*((W.fibre h).bank.length:Rat) else 0
  have eq (h : A.HostHub) (j : Fin h.val.pins) (x : Fin v) :
      q h j x=adjacent G z x*T.slotPinWeight a i z h j x :=
    T.slot_pin_weight_factor a i z _ h j x
  have bound (h : A.HostHub) : Box (W.numerator q h) (amp h) := by
    unfold FrozenHubCopies.numerator
    by_cases e : h.val.guest=i
    · simp only [amp,e,ite_true]
      have hc (k : W.Copy) (_ : k∈(W.fibre h).bank) :
          Box (((List.finRange h.val.pins).map fun j=>q h j (W.copyName k).tip).sum) (h.val.pins:Rat) := by
        have qb (j : Fin h.val.pins) (_ : j∈List.finRange h.val.pins) : Box (q h j (W.copyName k).tip) 1 :=
          J.route.weight_box (T.sTask a G i z) (by decide) (T.sCap a0 a1 G i z) _ _
        have d := sum_box _ _ _ qb
        rwa [rat_sum_const,List.length_finRange,Rat.mul_one] at d
      have d := sum_box _ _ _ hc
      rw [rat_sum_const,Rat.mul_comm] at d
      exact d
    · simp only [amp,e,ite_false,eq,T.slot_pin_weight_support a i z h _ _ e,Rat.mul_zero,rat_sum_const]
      exact ⟨by decide,by decide⟩
  have denom := W.signed_mean_from_nominal q ζ ζ z0 z0 z1 pins
    (W.pin_count_nominal_box ζ z0 ceiling) amp bound
  apply denom.weaken
  have ζ0 : 0<1+ζ := by grind
  let mass := fun h : A.HostHub=>if h.val.guest=i then (h.val.pins:Rat) else 0
  have row (h : A.HostHub) (_ : h∈A.hub.attach) :
      amp h / ((1+ζ)*(h.val.pins:Rat))≤2*mass h := by
    have den := Rat.mul_pos ζ0 (Rat.natCast_pos.mpr (pins h))
    have e := Rat.inv_mul_cancel _ (Rat.ne_of_gt den)
    apply Rat.le_of_mul_le_mul_right _ den
    simp only [Rat.div_def,Rat.mul_assoc,e,Rat.mul_one,amp,mass]
    by_cases pick : h.val.guest=i
    · simp only [pick,ite_true]
      have c := ceiling h
      have u := Rat.mul_le_mul_of_nonneg_left c (Rat.natCast_nonneg (a:=h.val.pins))
      have w := Rat.mul_nonneg (Rat.natCast_nonneg (a:=h.val.pins)) (Rat.natCast_nonneg (a:=h.val.pins))
      grind
    · simp only [pick,ite_false,Rat.mul_zero,Rat.zero_mul,Rat.le_refl]
  have bp := rat_sum_map_le A.hub.attach _ _ row
  have mass_exact : (A.hub.attach.map mass).sum=(guestPinLoad A.hub i:Rat) := by
    unfold guestPinLoad
    rw [cast_sum_nat,List.map_map]
    simp only [Function.comp_def]
    rw [←List.attach_map_val (l:=A.hub)
      (f:=fun h=>((if h.guest=i then h.pins else 0:Nat):Rat))]
    apply congrArg List.sum
    apply List.map_congr_left
    intro h _
    by_cases e : h.val.guest=i <;> simp only [mass,e,ite_true,ite_false,Rat.natCast_ofNat]
  rw [rat_sum_map_scale,mass_exact] at bp
  have geom := A.seat_count J.sound J.same i
  have size := J.size i
  have ord := J.order
  have bound : guestPinLoad A.hub i≤v := by omega
  have lp := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr bound) (by decide : (0:Rat)≤2)
  have e := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans bp lp) (Rat.mul_nonneg (by decide : (0:Rat)≤2) z0)
  exact Rat.le_trans e (by grind)

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
