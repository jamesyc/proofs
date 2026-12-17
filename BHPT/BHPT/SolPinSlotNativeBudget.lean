module
public import BHPT.SolPinSlotReceipt
public import BHPT.SolPinPaintCost
public import BHPT.SolPinSelectedBankCount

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

theorem slot_pin_native_budget (i : Fin g) (z : Fin v)
    (ζ : Rat) (excess : W.ζ=ζ) (z0 : 0≤ζ) (z1 : ζ≤1/2)
    (p : Rat) (keep : (P).keepRate=fun _=>p) (p0 : 0<p) (p1 : p≤1)
    (bank : (P).bank.scale=inflation p ζ)
    (profile : O.profile=J.book.pin.O) (M : Rat)
    (M0 : 0≤M) (face : ∀ x y,Box (O.profile x y) M)
    (sym : ∀ x y,T.colors.ideal x y=T.colors.ideal y x)
    (D₁ s : Nat) (edges : ∀ h∈A.hub,(oldNeighbors W.old h.site).length≤D₁)
    (skel : ∀ i,(W.sk i).length≤s)
    (δ e : Rat) (e0 : 0≤e)
    (paint : (sc(i,z)).Read P W.d W.k W.ω W.σ δ e) :
    let q := fun h j x=>J.route.pinPart (T.sTask a Gₘ i z) h j x
    Box ((B₁).signedSourceMean q-J.pinGoal (T.sMean a i z))
      (4*ζ*(v:Rat)+(v:Rat)*(3*δ+(2*(P).bank.scale*O.upper)*e+
        ((slotPinHubs A i).length:Rat)*(1/((2^t:Nat):Rat)))+
        M*(bias*(v:Rat)+1+(W.guardCap D₀ D₁ s:Rat))) := by
  intro q
  have b0 : 0≤bias := Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt C.ε0))
    (Rat.le_of_lt (Rat.inv_pos.mpr (SColorTargets.stock_pos (C:=C))))
  have ap (y : Fin v) (ne : y≠z) :
      Box (TipPlan.density T.colors (y,z)-T.pinnedSlotDensity t scale protect y z) bias := by
    have h := T.slot_terminal_forecast_bias t scale protect sym y z ne
    have eq : T.pinnedSlotDensity t scale protect y z=(P).density (physicalPort (Edge.ofDistinct y z ne),1) :=
      dite_eq_left ne
    rw [eq]
    exact ⟨by have q:=h.2;grind,by have q:=h.1;grind⟩
  have diag : Box (TipPlan.density T.colors (z,z)) 1 := by
    have h := TipPlan.physical_at T.colors a0 a1 z z
    exact ⟨Rat.le_trans (by decide) (Rat.le_trans (Rat.mul_nonneg (Rat.le_of_lt a0) (Rat.le_of_lt C.δ0)) h.1),h.2⟩
  have self (h : HubPlacement v g) (_ : h∈A.hub) : O.mask h h.site=false := W.slot_self_blocked h
  have deny (h : HubPlacement v g) (hm : h∈A.hub) : anchorReject (O.mask h)≤W.guardCap D₀ D₁ s :=
    W.slot_guard_budget D₀ D₁ s deg edges skel ⟨h,hm⟩
  have ceiling (h : A.HostHub) : (((B₁).fibre h).bank.length:Rat)≤(1+2*ζ)*(h.val.pins:Rat) := by
    change ((nativeHubSelectedCopies (P).bank (P).rounds W.d W.k W.ω h.val).length:Rat)≤_
    rw [←excess]
    exact W.native_selected_quota_bound h
  have err := Rat.mul_le_mul_of_nonneg_right (T.slot_pin_paint_cost a a0 a1 tag D₀ deg P O i z) e0
  have nominal := paint.weaken (rat_add_le (Rat.le_refl (a:=3*δ)) err)
  exact T.slot_pin_receipt t scale protect a a0 a1 tag D₀ deg O W same i z ζ z0 z1 p keep p0 p1 bank
    ceiling profile M bias 1 _ M0 b0 (by decide) face ap diag (W.guardCap D₀ D₁ s) deny self nominal

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
