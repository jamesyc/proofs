module
public import BHPT.SolPinSlotNativeBudget
public import BHPT.SolPinDirectionNativeBudget
public import BHPT.SolPinPaintCatalogue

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
local notation "bias" => 2*C.ε*C.stock⁻¹
local notation "Mₘ" => rawTerminalSlots P (BulkGauge.state P W.d W.k W.ω) W.σ 1

set_option maxHeartbeats 900000 in
theorem far_pin_centers
    (h : Nat) (ζ : Rat) (excess : W.ζ=ζ) (z0 : 0≤ζ) (z1 : ζ≤1/2)
    (p : Rat) (keep : (P).keepRate=fun _=>p) (p0 : 0<p) (p1 : p≤1)
    (bank : (P).bank.scale=inflation p ζ)
    (profile : O.profile=J.book.pin.O) (M : Rat)
    (M0 : 0≤M) (face : ∀ x y,Box (O.profile x y) M)
    (mass : ∀ x,hostPinLoad A.hub x≤v)
    (sym : ∀ x y,T.colors.ideal x y=T.colors.ideal y x)
    (D₁ s : Nat) (edges : ∀ h∈A.hub,(oldNeighbors W.old h.site).length≤D₁)
    (skel : ∀ i,(W.sk i).length≤s)
    (δ e : Rat) (e0 : 0≤e)
    (paint : ∀ Y∈T.weightedPinPaintMenu a a0 a1 tag D₀ deg O.unique h,Y.Read P W.d W.k W.ω W.σ δ e) :
    (∀ y z,¬Within (hubIncidence (rosterHome A.hub)) (h+h) (.inl y) (.inl z)→
      Box ((B₁).signedSourceMean (fun h j x=>J.route.pinPart (T.dTask a Mₘ y z) h j x)-J.pinGoal (T.dMean a y z))
       (2*ζ*(g:Rat)+(v:Rat)*(3*δ+(2*(P).bank.scale*O.upper)*e+
          (A.hub.length:Rat)*(v:Rat)⁻¹*(1/((2^t:Nat):Rat)))+
          BulkHubOffer.incomingGuardFee A.skeletonEdges A.occupied Z r D₀ M y)) ∧
    (∀ i z,¬Within (hubIncidence (rosterHome A.hub)) (h+h) (.inr i) (.inl z)→
      Box ((B₁).signedSourceMean (fun h j x=>J.route.pinPart (T.sTask a Gₘ i z) h j x)-J.pinGoal (T.sMean a i z))
       (4*ζ*(v:Rat)+(v:Rat)*(3*δ+(2*(P).bank.scale*O.upper)*e+
          ((slotPinHubs A i).length:Rat)*(1/((2^t:Nat):Rat)))+
          M*(bias*(v:Rat)+1+(W.guardCap D₀ D₁ s:Rat)))) := by
  constructor
  · intro y z apart
    exact T.direction_pin_native_budget t scale protect a a0 a1 tag D₀ deg O W same y z
      ζ excess z0 z1 p keep p0 p1 bank profile M M0 face mass δ e e0
      (paint _ (T.direction_pin_paint_mem a a0 a1 tag D₀ deg O.unique h y z apart))
  · intro i z apart
    exact T.slot_pin_native_budget t scale protect a a0 a1 tag D₀ deg O W same i z
      ζ excess z0 z1 p keep p0 p1 bank profile M M0 face sym D₁ s edges skel δ e e0
      (paint _ (T.slot_pin_paint_mem a a0 a1 tag D₀ deg O.unique h i z apart))

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
