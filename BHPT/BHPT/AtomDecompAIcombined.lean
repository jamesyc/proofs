module
public import BHPT.AtomDecompAIcredit

@[expose] public section

/-! The slot side of the color request on the exact cropped
ordinary and terminal lists of each guest. The row premise
of the roster-based S construction is a conclusion here. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge PinColor
variable {v g n a K : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (A : U.Scaffold v) {b κ M μ : Rat} {P : LoadProfile v}
    (L : RosterJointBook A.hub n a b M P)
    (old : List (Edge v)) (sk : Fin g→List (Fin v)) (r : Nat)
    (B : NativeBank v g)
    (all : B.lines=(rosterPins A.hub (actualPinMask A.hub old sk L.pin.exceptional r)).map RosterPin.line)
    (mass : ∀ a∈rosterPins A.hub (actualPinMask A.hub old sk L.pin.exceptional r),
      B.mass a.line=rosterBase L.pin.O a.hub a.tip)
    (kb : κ≤b) (b1 : b≤1) (k0 : 0<κ) (order : v=2*n+1)

include all mass kb b1 order in
theorem slots (f t : (i : Fin g)→Fin (F i).order→Fin v→Rat)
    (ordinary : ∀ i,∀ x∈D.seats i,∀ y,f i x y≤2-κ)
    (terminal : ∀ i,∀ x∈(D i).terminal,∀ y,t i x y≤2-κ)
    (i : Fin g) (y : Fin v) :
    nativePinMass B (guestSlotPort i y)+SSeat.bill (D.seats i) (f i) y+
      SSeat.bill (D i).terminal (t i) y ≤
    SSeat.unit v κ*((guestPinLoad A.hub i+(D.seats i).length+(D i).terminal.length:Nat):Rat) := by
  have v0 : 0<v := by omega
  rw [Rat.natCast_add,Rat.natCast_add,Rat.mul_add,Rat.mul_add]
  exact PinToll.add (PinToll.add
    (L.pin_slot_bound old sk r B all mass kb b1 i y)
    (SSeat.bill_bound _ _ _ v0 (fun x u => ordinary i x u y)))
    (SSeat.bill_bound _ _ _ v0 (fun x u => terminal i x u y))

include all mass kb b1 k0 order in
theorem combined (fresh : D.Sound) (same : D.Recrop U)
    (size : ∀ i,(F i).order≤n+1) (pay : 2≤(κ-μ)*(v:Rat))
    (f t : (i : Fin g)→Fin (F i).order→Fin v→Rat)
    (ordinary : ∀ i,∀ x∈D.seats i,∀ y,f i x y≤2-κ)
    (terminal : ∀ i,∀ x∈(D i).terminal,∀ y,t i x y≤2-κ)
    (i : Fin g) (y : Fin v) :
    nativePinMass B (guestSlotPort i y)+SSeat.bill (D.seats i) (f i) y+
      SSeat.bill (D i).terminal (t i) y ≤ 1-μ/2 :=
  Rat.le_trans (A.slots (D:=D) L old sk r B all mass kb b1 order f t ordinary terminal i y)
    (SSeat.paid order k0 (Rat.le_trans kb b1) (A.pack_count fresh same size i) pay)

end BHPT.AtomPrep.AtomDecomposition.Scaffold
