module
public import BHPT.AtomDecompAIroom
public import BHPT.AtomStockColorBudget

@[expose] public section

/-! Slot charge in the exact address-indexed bank consumed by the
color process, not an independent relaxation of its two ports. -/
namespace BHPT.AtomPrep.PinMerge.RosterJointBook
open Binary Coins Nibble PinColor
variable {v g n a : Nat} {H : List (HubPlacement v g)}
    {b κ M : Rat} {P : LoadProfile v} (L : RosterJointBook H n a b M P)

theorem pin_slot_bound (old : List (Edge v)) (sk : Fin g→List (Fin v)) (r : Nat)
    (B : NativeBank v g)
    (all : B.lines=(rosterPins H (actualPinMask H old sk L.pin.exceptional r)).map RosterPin.line)
    (mass : ∀ a∈rosterPins H (actualPinMask H old sk L.pin.exceptional r),
      B.mass a.line=rosterBase L.pin.O a.hub a.tip)
    (kb : κ≤b) (b1 : b≤1) (i : Fin g) (y : Fin v) :
    nativePinMass B (guestSlotPort i y) ≤ SSeat.unit v κ*(guestPinLoad H i:Rat) := by
  let mask := actualPinMask H old sk L.pin.exceptional r
  rw [nativePinMass_actual B H mask (rosterBase L.pin.O) all mass,
    guestSlotPort,roster_slot_credit_exact,index_lookup]
  apply roster_slot_bound _ _ _ _ _ _ (by grind)
  intro h m k
  have e : ¬(h.site∈L.pin.exceptional ∧ y∈L.pin.exceptional) := by
    rintro ⟨u,t⟩
    have j := actual_pin_mask_exception H old sk L.pin.exceptional r m u t
    exact Bool.noConfusion (j.symm.trans k)
  have t := (L.pin.site_range h.site y e).2
  grind

end BHPT.AtomPrep.PinMerge.RosterJointBook
