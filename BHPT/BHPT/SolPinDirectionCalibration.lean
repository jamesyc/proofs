module
public import BHPT.SolPinNominalDirection

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinMerge PinColor PinSample Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (a : Rat) (a0 : 0<a) (a1 : a≤C.leaf)
    (tag : Fin 5) (D₀ : Nat) (deg : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (offer : BulkHubOffer (T.colors.bulkPaint t scale protect) A.hub)

local notation "P" => T.colors.bulkPaint t scale protect
local notation "column" => T.directionPinPaintColumn a tag D₀ deg offer.unique a0 a1

private theorem map_attach_fin {α β : Type} (L : List α) (f : {a // a∈L}→β) :
    (List.finRange L.length).map (fun i=>f ⟨L.get i,List.get_mem _ _⟩)=L.attach.map f := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_map,List.getElem_finRange]
  congr 1
  apply Subtype.ext
  simp

theorem direction_pin_live (y z : Fin v) (W : BulkSelection offer)
    {Z : List (Fin v)} {r : Nat} (same : offer.mask=A.actualPinPool Z r) :
    let st := BulkGauge.state P W.d W.k W.ω
    let m := rawTerminalSlots P st W.σ 1
    scoreOf ((column y z).late P W.d W.k W.ω) W.σ=
      (v:Rat)⁻¹*(W.namedStock same).nominalMean (fun h j x=>J.route.pinPart (T.dTask a m y z) h j x) := by
  intro st m
  rw [T.direction_pin_nominal a y z m (W.namedStock same),
    ←rat_sum_map_scale,BulkColumn.late,BulkColumn.score]
  conv => rhs; rw [←map_attach_fin]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  let h := A.hub.get i
  let r := T.directionPinAverage a y z ⟨h,List.get_mem _ _⟩
  let A₀ := BulkWinner.wire h y tag
  let A₁ : BulkWire v g 5 := .color (guestSlotPort h.guest z) 1
  change (v:Rat)⁻¹*r*
    (((BulkWire.late P W.d W.k W.ω A₀).eval W.σ)*(((BulkWire.late P W.d W.k W.ω A₁).eval W.σ)*1))=_
  rw [BulkWinner.observed,BulkWinner.at_tip P W.d W.k W.ω (rosterHome A.hub) offer.named,Rat.mul_one]
  let K := W.namedStock same
  have f : (K.fibre ⟨h,List.get_mem _ _⟩).bank=
      nativeHubSelectedCopies B t W.d W.k W.ω h := rfl
  have g : (BulkWire.late P W.d W.k W.ω A₁).eval W.σ=permitted m z h.guest := by
    change indicator (decide ((P).color st W.σ (guestSlotPort h.guest z)=some 1))=_
    rfl
  rw [g]
  change (v:Rat)⁻¹*r*(indicator
    ((K.fibre ⟨h,List.get_mem _ _⟩).bank.any (fun k=>decide ((K.copyName k).tip=y)))*
      permitted m z h.guest)=(v:Rat)⁻¹*(r*permitted m z h.guest*_)
  grind

noncomputable def guardedDirection (y z : Fin v) : Rat :=
  (A.hub.attach.map fun h=>T.directionPinAverage a y z h*
    TipPlan.gate T.colors h.val.guest z*
    targetCredit offer.mask (rosterBase offer.profile) h.val y).sum

theorem direction_pin_rounding (y z : Fin v) (p ζ : Rat)
    (keep : (P).keepRate=fun _=>p) (p0 : 0<p) (p1 : p≤1) (z0 : 0≤1+ζ)
    (bank : (P).bank.scale=inflation p ζ) :
    Box ((column y z).Estimate P-(v:Rat)⁻¹*((1+ζ)*T.guardedDirection t scale protect a offer y z))
      ((A.hub.length:Rat)*(v:Rat)⁻¹*(1/((2^t:Nat):Rat))) := by
  let V := A.hub.attach
  let r := fun h : A.HostHub=>T.directionPinAverage a y z h
  let s := fun h : A.HostHub=>TipPlan.gate T.colors h.val.guest z
  let f := fun h : A.HostHub=>BulkWire.prediction P (BulkWinner.wire h.val y tag)
  let g := fun h : A.HostHub=>targetCredit offer.mask (rosterBase offer.profile) h.val y
  let e := 1/((2^t:Nat):Rat)
  have estimate : (column y z).Estimate P=(v:Rat)⁻¹*(V.map fun h=>r h*s h*f h).sum := by
    unfold BulkColumn.Estimate
    rw [←rat_sum_map_scale]
    change (List.map _ (List.finRange A.hub.length)).sum=(A.hub.attach.map _).sum
    rw [←map_attach_fin]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    change (v:Rat)⁻¹*r ⟨_,List.get_mem _ i⟩*(f ⟨_,List.get_mem _ i⟩*
      ((P).density (guestSlotPort (A.hub.get i).guest z,1)*1))=_
    rw [T.direction_actual_gate t scale protect,Rat.mul_one]
    grind
  have row (h : A.HostHub) (_ : h∈V) : Box (r h*s h*f h-(1+ζ)*(r h*s h*g h)) e := by
    have l := (T.direction_pin_average_unit a a0 a1 y z h).mul
      (TailProbe.seat_aim_unit T.colors h.val.guest z)
    have m := l.mul (offer.expected h.val h.property y tag p ζ keep p0 p1 z0 bank)
    have eq : r h*s h*f h-(1+ζ)*(r h*s h*g h)=r h*s h*(f h-(1+ζ)*g h) := by grind
    rw [eq]
    change Box (r h*s h*(f h-(1+ζ)*g h)) ((1:Rat)*1*e) at m
    simpa only [Rat.one_mul] using m
  have all := sum_box V _ _ row
  rw [rat_sum_map_sub,rat_sum_map_scale,rat_sum_const,List.length_attach] at all
  have iv : 0≤(v:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0))
  have measured := (show Box (v:Rat)⁻¹ (v:Rat)⁻¹ from ⟨by grind,Rat.le_refl⟩).mul all
  rw [estimate]
  unfold guardedDirection
  change Box ((v:Rat)⁻¹*(V.map fun h=>r h*s h*f h).sum-
    (v:Rat)⁻¹*((1+ζ)*(V.map fun h=>r h*s h*g h).sum)) _
  exact ⟨by have h := measured.1;grind,by have h := measured.2;grind⟩

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
