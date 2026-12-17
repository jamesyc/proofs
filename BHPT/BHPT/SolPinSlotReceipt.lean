module
public import BHPT.SolPinSlotDenominator
public import BHPT.SolPinSlotLive
public import BHPT.SolPinSlotGuard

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
local notation "sc(" i "," z ")" => T.slotPinPaintColumn a i z tag D₀ deg O.unique a0 a1
local notation "B₁" => W.namedStock same
local notation "Gₘ" => rawTerminalGraph P (BulkGauge.state P W.d W.k W.ω) W.σ 1

theorem slot_pin_receipt (i : Fin g) (z : Fin v) (ζ : Rat) (z0 : 0≤ζ) (z1 : ζ≤1/2)
    (p : Rat) (keep : (P).keepRate=fun _=>p) (p0 : 0<p) (p1 : p≤1)
    (bank : (P).bank.scale=inflation p ζ)
    (ceiling : ∀ h : A.HostHub,(((B₁).fibre h).bank.length:Rat)≤(1+2*ζ)*(h.val.pins:Rat))
    (profile : O.profile=J.book.pin.O) (M b loop err : Rat)
    (M0 : 0≤M) (b0 : 0≤b) (l0 : 0≤loop)
    (face : ∀ x y,Box (O.profile x y) M)
    (bias : ∀ y,y≠z→Box (TipPlan.density T.colors (y,z)-T.pinnedSlotDensity t scale protect y z) b)
    (diag : Box (TipPlan.density T.colors (z,z)) loop)
    (reject : Nat) (deny : ∀ h∈A.hub,anchorReject (O.mask h)≤reject)
    (self : ∀ h∈A.hub,O.mask h h.site=false)
    (paint : Box (scoreOf ((sc(i,z)).late P W.d W.k W.ω) W.σ-(sc(i,z)).Estimate P) err) :
    let q := fun h j x=>J.route.pinPart (T.sTask a Gₘ i z) h j x
    Box ((B₁).signedSourceMean q-J.pinGoal (T.sMean a i z))
      (4*ζ*(v:Rat)+(v:Rat)*(err+((slotPinHubs A i).length:Rat)*(1/((2^t:Nat):Rat)))+
        M*(b*(v:Rat)+loop+(reject:Rat))) := by
  intro q
  have live := T.slot_pin_live t scale protect a a0 a1 tag D₀ deg O i z W same
  dsimp only at live
  rw [live] at paint
  exact (B₁).signed_pin_paint_transfer q ζ _ _ _ _ _ _ _ J.v0 z0
    (T.slot_pin_denominator a a0 a1 i z Gₘ B₁ ζ z0 z1
      (fun h=>O.active h.val h.property) ceiling)
    paint (T.slot_pin_rounding t scale protect a a0 a1 tag D₀ deg O i z p ζ keep p0 p1
      (by grind) bank)
    (T.slot_pin_guarded t scale protect a a0 a1 O i z profile M b loop M0 b0 l0 face bias diag
      (fun y=>T.pinned_slot_density_unit t scale protect y z p keep p0 p1) reject deny self)

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
