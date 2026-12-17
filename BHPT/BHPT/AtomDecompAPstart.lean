module
public import BHPT.AtomDecompAPgoal
public import BHPT.AtomStockChooseS

@[expose] public section

/-! A precommitment of legal slot totals at every guest, using
the exact pre-paint ordinary ledger and a native pin bank. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge PinColor
variable {v g n a K : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
    (A : U.Scaffold v) {b κ M : Rat}
    (order : v=2*n+1) (v0 : 0<v) (n0 : 0<n) (b0 : 0<b)
    (L : RosterJointBook A.hub n a b M (rosterLoadProfile A.hub n v0))
    (old : List (Edge v)) (sk : Fin g→List (Fin v)) (r : Nat)
    (B : NativeBank v g)
    (all : B.lines=(rosterPins A.hub (actualPinMask A.hub old sk L.pin.exceptional r)).map RosterPin.line)
    (mass : ∀ a∈rosterPins A.hub (actualPinMask A.hub old sk L.pin.exceptional r),
      B.mass a.line=rosterBase L.pin.O a.hub a.tip)
    (C : SColorScale) (rem : C.δ≤b) (kb : κ≤b) (b1 : b≤1) (k0 : 0<κ)
    (fresh : D.Sound) (same : D.Recrop U) (size : ∀ i,(F i).order≤n+1)
    (pay : 2≤(κ-C.κ)*(v:Rat)) (S : SeatPlan R v) (limits : ∀ a,(S.law a).Envelope κ M)
    (T : Fin g→Fin v→Rat)
    (tight : ∀ i y,T i y≤SSeat.unit v κ*((D i).terminal.length:Rat))

include order all mass kb b1 k0 fresh same size pay limits tight in
theorem area_slot (i : Fin g) (y : Fin v) :
    nativePinMass B (guestSlotPort i y)+S.demand i y+T i y ≤ 1-C.κ/2 := by
  apply Rat.le_trans _ (SSeat.paid order k0 (Rat.le_trans kb b1)
    (A.pack_count fresh same size i) pay)
  rw [Rat.natCast_add,Rat.natCast_add,Rat.mul_add,Rat.mul_add]
  exact PinToll.add (PinToll.add (L.pin_slot_bound old sk r B all mass kb b1 i y)
    (S.area limits i y)) (tight i y)

noncomputable def from_seats (t0 : ∀ i y,0≤T i y) : SColorTargets B C :=
  SColorTargets.fromRoster order v0 n0 b0 L old sk r B all mass C rem
    S.demand T S.nonneg t0 (A.area_slot order v0 L old sk r B all mass C kb b1 k0
      fresh same size pay S limits T tight)

end BHPT.AtomPrep.AtomDecomposition.Scaffold
