module
public import BHPT.SolPinDirectionReceipt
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
local notation "dc(" y "," z ")" => T.directionPinPaintColumn a tag D₀ deg O.unique a0 a1 y z
local notation "B₁" => W.namedStock same
local notation "Mₘ" => rawTerminalSlots P (BulkGauge.state P W.d W.k W.ω) W.σ 1

set_option maxHeartbeats 550000 in
theorem direction_pin_native_budget (y z : Fin v)
    (ζ : Rat) (excess : W.ζ=ζ) (z0 : 0≤ζ) (z1 : ζ≤1/2)
    (p : Rat) (keep : (P).keepRate=fun _=>p) (p0 : 0<p) (p1 : p≤1)
    (bank : (P).bank.scale=inflation p ζ)
    (profile : O.profile=J.book.pin.O) (M : Rat)
    (M0 : 0≤M) (face : ∀ x y,Box (O.profile x y) M)
    (mass : ∀ x,hostPinLoad A.hub x≤v)
    (δ e : Rat) (e0 : 0≤e)
    (paint : (dc(y,z)).Read P W.d W.k W.ω W.σ δ e) :
    let q := fun h j x=>J.route.pinPart (T.dTask a Mₘ y z) h j x
    Box ((B₁).signedSourceMean q-J.pinGoal (T.dMean a y z))
      (2*ζ*(g:Rat)+(v:Rat)*(3*δ+(2*(P).bank.scale*O.upper)*e+
        (A.hub.length:Rat)*(v:Rat)⁻¹*(1/((2^t:Nat):Rat)))+
        BulkHubOffer.incomingGuardFee A.skeletonEdges A.occupied Z r D₀ M y) := by
  intro q
  have cap (h : HubPlacement v g) (hm : h∈A.hub) : h.pins≤v := by
    unfold hostPinLoad at mass
    have has : h.pins∈A.hub.map (fun h' => if h'.site=h.site then h'.pins else 0) :=
      List.mem_map.mpr ⟨h,hm,by simp⟩
    obtain ⟨L,R,eq⟩ := List.append_of_mem has
    have p := mass h.site
    rw [eq,List.sum_append,List.sum_cons] at p
    omega
  have ceiling (h : A.HostHub) : (((B₁).fibre h).bank.length:Rat)≤(1+2*ζ)*(h.val.pins:Rat) := by
    change ((nativeHubSelectedCopies (P).bank (P).rounds W.d W.k W.ω h.val).length:Rat)≤_
    rw [←excess]
    exact W.native_selected_quota_bound h
  have err := Rat.mul_le_mul_of_nonneg_right (T.direction_pin_paint_cost a a0 a1 tag D₀ deg P O y z mass) e0
  have nominal := paint.weaken (rat_add_le (Rat.le_refl (a:=3*δ)) err)
  exact T.direction_pin_receipt t scale protect a a0 a1 tag D₀ deg O W same y z ζ z0 z1 p keep p0 p1 bank
    ceiling A.skeletonEdges A.occupied same profile M _ M0 face cap nominal

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
