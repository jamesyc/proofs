module
public import BHPT.AtomRosterHubForecast
public import BHPT.PinProtectedShore

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open PinColor Coins Nibble
variable {l r v g : Nat}

theorem pin_bank_protected_mean_error_shore (B : PinBank l r) (n : Nat) (pA pB ζ : Rat)
    (pA0 : 0<pA) (pA1 : pA≤1) (pB0 : 0<pB) (pB1 : pB≤1) (ζ0 : 0≤1+ζ) (scale : B.scale=inflationPair pA pB ζ)
    (F : Line l r→Bool) (U : List (Port l r)) (nd : U.Nodup)
    (good : forecastReads B.lines F⊆U) :
    Box (expectation (shoreKeep pA pB) U (B.forecast n F)-
      (1+ζ)*((B.lines.filter F).map B.mass).sum)
        ((B.lines.filter F).length/((2^n:Nat):Rat)) := by
  unfold PinBank.forecast PinColor.forecast
  rw [expectation_sum,←rat_sum_map_scale,←rat_sum_map_sub]
  let k := 2^n
  have k0 : 0<k := Nat.pow_pos (by decide)
  let E e := expectation (shoreKeep pA pB) U
      (fun keep => copyFrequency k (if keep (left e) && keep (right e) then B.scale*B.mass e else 0))-
      (1+ζ)*B.mass e
  change Box ((B.lines.filter F).map E).sum ((B.lines.filter F).length/(k:Rat))
  have z := sum_box (B.lines.filter F) E (fun _ => 1/(k:Rat)) (fun e he => by
    have w := protected_intensity_shore U nd e
      (good (List.mem_flatMap.mpr ⟨e,he,by simp⟩))
      (good (List.mem_flatMap.mpr ⟨e,he,by simp⟩))
      k k0 pA pB ζ (B.mass e) pA0 pA1 pB0 pB1 ζ0 (B.mass_nonneg e (List.mem_filter.mp he).1)
    unfold E
    rw [scale]
    exact ⟨by have a := w.2; grind,by have a := w.1; grind⟩)
  rw [rat_sum_const] at z
  simpa only [Rat.div_def,Rat.one_mul] using z

/-- The real protected-bank row for one hub has mean equal to its
prescribed inflated pin stock up to the measured deterministic
guard loss and one dyadic unit per possible tip. No unconditional
full-size row or independence of the selected tips is assumed. -/
theorem roster_hub_forecast_error_shore (v0 : 0<v) (B : NativeBank v g) (H : List (HubPlacement v g))
    (old : List (Edge v)) (skeleton : Fin g→List (Fin v)) (Z : List (Fin v)) (k : Nat)
    (O : Fin v→Fin v→Rat) (h : HubPlacement v g) (nd : (H.map hubKey).Nodup) (mem : h∈H)
    (lines : B.lines=(rosterPins H (actualPinMask H old skeleton Z k)).map RosterPin.line)
    (mass : ∀ a∈rosterPins H (actualPinMask H old skeleton Z k),B.mass a.line=rosterBase O a.hub a.tip)
    (C : Rat) (C0 : 0≤C) (abs : ∀ y,Box (O h.site y) C) (norm : anchorSum (O h.site)=(v:Rat))
    (n : Nat) (pA pB ζ : Rat) (pA0 : 0<pA) (pA1 : pA≤1) (pB0 : 0<pB) (pB1 : pB≤1) (ζ0 : 0≤1+ζ) (scale : B.scale=inflationPair pA pB ζ)
    (U : List (NativePort v g)) (Uod : U.Nodup)
    (good : forecastReads B.lines (rosterHubTest h)⊆U) :
    Box (expectation (shoreKeep pA pB) U (B.forecast n (rosterHubTest h))-(1+ζ)*(h.pins:Rat))
      ((v:Rat)/((2^n:Nat):Rat)+(1+ζ)*
        ((guardTargets H old skeleton Z k h).length*(C*(v:Rat)⁻¹*(h.pins:Rat)))) := by
  let M := actualPinMask H old skeleton Z k
  have p := pin_bank_protected_mean_error_shore B n pA pB ζ pA0 pA1 pB0 pB1 ζ0 scale (rosterHubTest h) U Uod good
  rw [installed_roster_hub_mass B H M (rosterBase O) h nd mem lines mass] at p
  have count : (B.lines.filter (rosterHubTest h)).length≤v := by
    rw [lines]
    exact roster_hub_target_count H M h nd mem
  have larger := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr count)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0<2) (n := n)))))
  have e : Box (expectation (shoreKeep pA pB) U (B.forecast n (rosterHubTest h))-
      (1+ζ)*anchorSum (targetCredit M (rosterBase O) h)) ((v:Rat)/((2^n:Nat):Rat)) :=
    ⟨by have q := p.1; simp only [Rat.div_def] at q ⊢; grind,
      Rat.le_trans p.2 larger⟩
  have q := guarded_hub_stock v0 H old skeleton Z k O h C C0 norm abs
  have z : Box (1+ζ) (1+ζ) := ⟨by grind,Rat.le_refl⟩
  have f := e.add (z.mul q)
  exact ⟨by have p := f.1; grind,by have p := f.2; grind⟩


end BHPT.AtomPrep.PinMerge
