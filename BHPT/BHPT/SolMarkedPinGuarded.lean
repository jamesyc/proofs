module
public import BHPT.SolMarkedPinMeasure

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Binary Coins Nibble PinMerge PinSample TerminalMoments PinColor
variable {g v K n c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} (J : TipBook R A n)
    {P : BulkPaint v g c} (O : BulkHubOffer P A.hub)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (tag : Fin c) (y z : Fin v)

/-- The rounded protected winner forecast centers on the original
guarded physical pair list, with the absolute count of immutable
marked parent ranks as its coefficient. -/
noncomputable def guardedMarkPin (p : Rat) :=
  (A.hub.map fun h =>
    p*((J.pinMarkWeight (fun _=>false) z).rowMass h*(h.pins:Rat)⁻¹)*
      targetCredit O.mask (rosterBase O.profile) h y).sum

include O in
private theorem pin_mark_ratio (h : A.HostHub) :
    Box ((J.pinMarkWeight (fun _=>false) z).rowMass h.val*(h.val.pins:Rat)⁻¹) 1 := by
  exact (J.markedPinPrice O (fun _=>false) z).small h.val h.property

theorem marked_ideal_rounded (p ζ : Rat) (kp : P.keepRate=fun _=>p) (p0 : 0<p) (p1 : p≤1)
    (z0 : 0≤1+ζ) (scale : P.bank.scale=inflation p ζ) :
    let C := J.registeredMarkPin O D₀ degree tag y z
    Box ((1-p)*C.column.Estimate P-(v:Rat)⁻¹*((1+ζ)*J.guardedMarkPin O y z (1-p)))
      ((A.hub.length:Rat)*(v:Rat)⁻¹*(1/((2^P.rounds:Nat):Rat))) := by
  intro C
  let b := (1-p)
  let r := fun h : HubPlacement v g => (J.pinMarkWeight (fun _=>false) z).rowMass h*(h.pins:Rat)⁻¹
  let u := fun h : HubPlacement v g => BulkWire.prediction P (BulkWinner.wire h y tag)
  let j := fun h : HubPlacement v g => targetCredit O.mask (rosterBase O.profile) h y
  have bb : Box b 1 := ⟨by dsimp [b]; grind, by dsimp [b]; grind⟩
  let err := (1/((2^P.rounds:Nat):Rat))
  have E (h : HubPlacement v g) (hm : h∈A.hub) :
      Box (b*(r h*u h)-(1+ζ)*(b*r h*j h)) err := by
    have a := O.expected h hm y tag p ζ kp p0 p1 z0 scale
    have w := bb.mul (J.pin_mark_ratio O z ⟨h,hm⟩)
    rw [Rat.mul_one] at w
    have f := w.mul a
    rw [Rat.one_mul] at f
    change Box (b*r h*(u h-(1+ζ)*j h)) err at f
    have eq : b*(r h*u h)-(1+ζ)*(b*r h*j h)=b*r h*(u h-(1+ζ)*j h) := by grind
    rwa [eq]
  have all := sum_box A.hub _ (fun _=>err) E
  rw [rat_sum_map_sub,rat_sum_const] at all
  have e : 0≤(v:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr O.order))
  have scaled := (show Box ((v:Rat)⁻¹) ((v:Rat)⁻¹) from ⟨by grind,Rat.le_refl⟩).mul all
  have est : C.column.Estimate P=(v:Rat)⁻¹*(A.hub.map (fun h=>r h*u h)).sum := by
    unfold BulkColumn.Estimate
    rw [←rat_sum_map_scale]
    conv => rhs; rw [←bulk_map_fin]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    change (v:Rat)⁻¹*r (A.hub.get i)*(u (A.hub.get i)*1)=_
    simp only [Rat.mul_assoc,Rat.mul_one]
  rw [est]
  unfold guardedMarkPin
  change Box (b*((v:Rat)⁻¹*(A.hub.map fun h=>r h*u h).sum)-
    (v:Rat)⁻¹*((1+ζ)*(A.hub.map (fun h=>b*r h*j h)).sum)) _
  rw [rat_sum_map_scale,rat_sum_map_scale] at scaled
  change Box ((v:Rat)⁻¹*(b*(A.hub.map fun h=>r h*u h).sum-
    (1+ζ)*(A.hub.map fun h=>b*r h*j h).sum)) ((v:Rat)⁻¹*((A.hub.length:Rat)*err)) at scaled
  exact ⟨by have a := scaled.1; dsimp [err] at *; grind,
    by have a := scaled.2; dsimp [err] at *; grind⟩

end BHPT.AtomPrep.AtomDecomposition.TipBook
