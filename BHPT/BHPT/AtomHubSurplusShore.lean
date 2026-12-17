module
public import BHPT.AtomActualHubSurplus
public import BHPT.AtomHubForecastShore

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open PinColor Coins Nibble
variable {v g : Nat}

theorem actual_hub_surplus_shore (v0 : 0<v) (B : NativeBank v g)
    (H : List (HubPlacement v g)) (old : List (Edge v))
    (skeleton : Fin g→List (Fin v)) (Z : List (Fin v)) (k : Nat)
    (O : Fin v→Fin v→Rat) (h : HubPlacement v g) (h0 : 0<h.pins)
    (nd : (H.map hubKey).Nodup) (mem : h∈H)
    (lines : B.lines=(rosterPins H (actualPinMask H old skeleton Z k)).map RosterPin.line)
    (mass : ∀ a∈rosterPins H (actualPinMask H old skeleton Z k),B.mass a.line=rosterBase O a.hub a.tip)
    (C : Rat) (C0 : 0≤C) (abs : ∀ y,Box (O h.site y) C) (norm : anchorSum (O h.site)=(v:Rat))
    (n : Nat) (pA pB ζ : Rat) (pA0 : 0<pA) (pA1 : pA≤1) (pB0 : 0<pB) (pB1 : pB≤1) (ζ0 : 0≤ζ) (scale : B.scale=inflationPair pA pB ζ)
    (guard : ((guardTargets H old skeleton Z k h).length:Rat)*C*(1+ζ)≤ζ/4*(v:Rat))
    (round : (v:Rat)≤ζ/4*((2^n:Nat):Rat)*(h.pins:Rat)) :
    Box ((h.pins:Rat)⁻¹*
      expectation (shoreKeep pA pB) (allNativePorts v g) (B.forecast n (rosterHubTest h))-(1+ζ)) (ζ/2) := by
  let U := allNativePorts v g
  have Uod : U.Nodup := addresses_nodup _ _
  have R : forecastReads B.lines (rosterHubTest h)⊆U := fun a _ => address_mem a
  have err := roster_hub_forecast_error_shore v0 B H old skeleton Z k O h nd mem lines mass C C0 abs norm
    n pA pB ζ pA0 pA1 pB0 pB1 (by grind) scale U Uod R
  let N := (v:Rat)
  let W := (h.pins:Rat)
  let Q := ((2^n:Nat):Rat)
  let D := ((guardTargets H old skeleton Z k h).length:Rat)
  have bN := Rat.natCast_pos.mpr v0
  have bW := Rat.natCast_pos.mpr h0
  have bQ := Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0<2) (n := n))
  have Nv := Rat.mul_inv_cancel N (Rat.ne_of_gt bN)
  have Wv := Rat.mul_inv_cancel W (Rat.ne_of_gt bW)
  have Qv := Rat.mul_inv_cancel Q (Rat.ne_of_gt bQ)
  have a := Rat.mul_le_mul_of_nonneg_right guard (Rat.le_of_lt (Rat.inv_pos.mpr bN))
  have b := Rat.mul_le_mul_of_nonneg_right round
    (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr bW)) (Rat.le_of_lt (Rat.inv_pos.mpr bQ)))
  change D*C*(1+ζ)*N⁻¹≤ζ/4*N*N⁻¹ at a
  change N*(W⁻¹*Q⁻¹)≤ζ/4*Q*W*(W⁻¹*Q⁻¹) at b
  let E := N/Q+(1+ζ)*(D*(C*N⁻¹*W))
  have c : (4:Rat)⁻¹+(4:Rat)⁻¹=(2:Rat)⁻¹ := by decide +kernel
  have ag : (1+ζ)*(D*(C*N⁻¹))≤ζ/4 := by
    calc
      _ = D*C*(1+ζ)*N⁻¹ := by grind
      _ ≤ (ζ/4)*N*N⁻¹ := a
      _ = ζ/4 := by rw [Rat.mul_assoc,Nv,Rat.mul_one]
  have ar : W⁻¹*(N/Q)≤ζ/4 := by
    calc
      _ = N*(W⁻¹*Q⁻¹) := by simp only [Rat.div_def]; grind
      _ ≤ ζ/4*Q*W*(W⁻¹*Q⁻¹) := b
      _ = ζ/4 := by grind
  have eg : W⁻¹*((1+ζ)*(D*(C*N⁻¹*W)))=(1+ζ)*(D*(C*N⁻¹)) := by grind
  have fit : W⁻¹*E≤ζ/2 := by
    unfold E
    rw [Rat.mul_add,eg]
    have both := rat_add_le ar ag
    simp only [Rat.div_def] at both ⊢
    grind
  have invBox : Box W⁻¹ W⁻¹ := ⟨by have k := Rat.inv_pos.mpr bW; grind,Rat.le_refl⟩
  have t := invBox.mul err
  let μ := expectation (shoreKeep pA pB) U (B.forecast n (rosterHubTest h))
  change Box (W⁻¹*(μ-(1+ζ)*W)) (W⁻¹*E) at t
  change Box (W⁻¹*μ-(1+ζ)) (ζ/2)
  have eq : W⁻¹*(μ-(1+ζ)*W)=W⁻¹*μ-(1+ζ) := by
    calc
      _ = W⁻¹*μ-(1+ζ)*(W*W⁻¹) := by grind
      _ = _ := by rw [Wv,Rat.mul_one]
  rw [eq] at t
  exact ⟨Rat.le_trans (Rat.neg_le_neg fit) t.1,
    Rat.le_trans t.2 fit⟩


end BHPT.AtomPrep.PinMerge
