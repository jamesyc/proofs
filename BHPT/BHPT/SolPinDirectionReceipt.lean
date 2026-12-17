module
public import BHPT.SolPinDirectionDenominator
public import BHPT.SolPinGuardedIdeal

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinMerge PinColor PinSample Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (a : Rat) (a0 : 0<a) (a1 : a≤C.leaf)
    (tag : Fin 5) (D₀ : Nat) (deg : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (O : BulkHubOffer (T.colors.bulkPaint t scale protect) A.hub)
    (W : BulkSelection O)
    {Z : List (Fin v)} {r : Nat} (same : O.mask=A.actualPinPool Z r)

local notation "P" => T.colors.bulkPaint t scale protect
local notation "column" => T.directionPinPaintColumn a tag D₀ deg O.unique a0 a1
local notation "B₁" => W.namedStock same
local notation "Sₘ" => rawTerminalSlots P (BulkGauge.state P W.d W.k W.ω) W.σ 1

theorem direction_pin_receipt (y z : Fin v) (ζ : Rat) (z0 : 0≤ζ) (z1 : ζ≤1/2)
    (p : Rat) (keep : (P).keepRate=fun _=>p) (p0 : 0<p) (p1 : p≤1)
    (bank : (P).bank.scale=inflation p ζ)
    (ceiling : ∀ h : A.HostHub,(((B₁).fibre h).bank.length:Rat)≤(1+2*ζ)*(h.val.pins:Rat))
    (old : List (Edge v)) (sk : Fin g→List (Fin v))
    (mask : O.mask=actualPinMask A.hub old sk Z r)
    (profile : O.profile=J.book.pin.O) (M err : Rat)
    (M0 : 0≤M) (face : ∀ x y,Box (O.profile x y) M) (cap : ∀ h∈A.hub,h.pins≤v)
    (paint : Box (scoreOf ((column y z).late P W.d W.k W.ω) W.σ-(column y z).Estimate P) err) :
    let q := fun h j x=>J.route.pinPart (T.dTask a Sₘ y z) h j x
    Box ((B₁).signedSourceMean q-J.pinGoal (T.dMean a y z))
      (2*ζ*(g:Rat)+(v:Rat)*(err+(A.hub.length:Rat)*(v:Rat)⁻¹*(1/((2^t:Nat):Rat)))+
        BulkHubOffer.incomingGuardFee old sk Z r D₀ M y) := by
  intro q
  have live := T.direction_pin_live t scale protect a a0 a1 tag D₀ deg O y z W same
  dsimp only at live
  rw [live] at paint
  exact (B₁).signed_pin_paint_transfer q ζ _ _ _ _ _ _ _ J.v0 z0
    (T.direction_pin_denominator a a0 a1 y z Sₘ B₁ ζ z0 z1
      (fun h=>O.active h.val h.property) ceiling)
    paint (T.direction_pin_rounding t scale protect a a0 a1 tag D₀ deg O y z p ζ keep p0 p1
      (by grind) bank)
    (T.direction_pin_guarded t scale protect O a a0 a1 y z old sk Z r D₀ deg mask profile M M0 face cap)

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
