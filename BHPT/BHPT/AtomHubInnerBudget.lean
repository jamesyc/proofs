module
public import BHPT.AtomHubOuterBudget

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {l r v g : Nat}

theorem exact_pin_forecast_copy_count (B : PinBank l r) (n : Nat) (F : Line l r→Bool)
    (keep : Port l r→Bool) (c : Rat) (c0 : 0≤c) :
    B.forecast n F keep=(((B.hubRow n keep F c c0).copies.length:Nat):Rat)*((2^n:Nat):Rat)⁻¹ := by
  change roundedMean n B.lines (B.liveWeight keep) F=_
  rw [rounded_mean_formula,show (B.hubRow n keep F c c0).copies.length=_ from
    protected_plan_size (B.prepared n keep) F]

theorem hub_forecast_weight_upper (B : PinBank l r) (n : Nat) (F : Line l r→Bool)
    (keep : Port l r→Bool) (c W : Rat) (c0 : 0≤c) (W0 : 0≤W)
    (per : ∀ e∈B.lines,F e=true→c*(B.scale*B.mass e)≤W) :
    c*B.forecast n F keep≤((B.lines.filter F).length:Rat)*W := by
  unfold PinBank.forecast PinColor.forecast
  rw [←rat_sum_map_scale]
  have total := rat_sum_map_le (B.lines.filter F) _ (fun _ => W) (fun e m => by
    have em := List.mem_filter.mp m
    let p := B.scale*B.mass e
    have p0 := Rat.mul_nonneg B.scale_nonneg (B.mass_nonneg e em.1)
    have k0 : 0<2^n := Nat.pow_pos (by decide)
    have one : c*copyFrequency (2^n) (if keep (left e) && keep (right e) then p else 0)≤W := by
      cases b : keep (left e) && keep (right e)
      · have q := Rat.mul_le_mul_of_nonneg_left (frequency_bounds _ k0 0 Rat.le_refl).1 c0
        simp only [Rat.mul_zero] at q
        exact Rat.le_trans q W0
      · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (frequency_bounds _ k0 p p0).1 c0)
          (per e em.1 em.2)
    exact one)
  rwa [rat_sum_const] at total

theorem hub_copy_credit_bound (B : PinBank l r) (n d : Nat) (F : Line l r→Bool)
    (keep : Port l r→Bool) (c W : Rat) (c0 : 0≤c) (W0 : 0≤W)
    (per : ∀ e∈B.lines,F e=true→c*(B.scale*B.mass e)≤W) :
    let T := B.hubRow n keep F c c0
    T.rowCredit (2^n) n d=(copyConeBudget (2^n) n d:Rat)*c ∧
    T.totalCredit (2^n) n d≤
      ((B.lines.filter F).length:Rat)*W*((2^n:Nat):Rat)*
        (copyConeBudget (2^n) n d:Rat)*(2*((2^n:Nat):Rat)) := by
  let K := ((2^n:Nat):Rat)
  let T := B.hubRow n keep F c c0
  let J := (copyConeBudget (2^n) n d:Rat)
  have q := hub_forecast_weight_upper B n F keep c W c0 W0 per
  rw [exact_pin_forecast_copy_count B n F keep c c0] at q
  change c*((T.copies.length:Rat)*K⁻¹)≤_ at q
  have K0 : 0<K := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  have e := Rat.mul_inv_cancel K (Rat.ne_of_gt K0)
  have p := Rat.mul_le_mul_of_nonneg_right q (Rat.le_of_lt K0)
  have u : (T.copies.length:Rat)*c≤((B.lines.filter F).length:Rat)*W*K := by grind
  refine ⟨rfl,?_⟩
  change ((T.copies.length*(copyConeBudget (2^n) n d*(2*2^n)):Nat):Rat)*c≤_
  simp only [Rat.natCast_mul,Rat.natCast_ofNat]
  change (T.copies.length:Rat)*(J*(2*K))*c≤((B.lines.filter F).length:Rat)*W*K*J*(2*K)
  have t := Rat.mul_le_mul_of_nonneg_right u
    (Rat.mul_nonneg (show 0≤J from Rat.natCast_nonneg)
      (Rat.mul_nonneg (by decide : (0:Rat)≤2) (Rat.le_of_lt K0)))
  grind

theorem installed_hub_inner_credits (B : NativeBank v g) (H : List (HubPlacement v g))
    (M : HubPlacement v g→Fin v→Bool) (O : Fin v→Fin v→Rat)
    (h : HubPlacement v g) (hPos : 0<h.pins) (v0 : 0<v)
    (nd : (H.map hubKey).Nodup) (mem : h∈H) (C : Rat) (C0 : 0≤C)
    (lines : B.lines=(rosterPins H M).map RosterPin.line)
    (mass : ∀ a∈rosterPins H M,B.mass a.line=rosterBase O a.hub a.tip)
    (cap : ∀ y,M h y=true→O h.site y≤C) (n d : Nat) (keep : NativePort v g→Bool) :
    let T := B.hubOfferTest n keep (rosterHubOffer h hPos)
    T.rowCredit (2^n) n d=(copyConeBudget (2^n) n d:Rat)*(h.pins:Rat)⁻¹ ∧
      T.totalCredit (2^n) n d≤B.scale*C*((2^n:Nat):Rat)*(copyConeBudget (2^n) n d:Rat)*(2*((2^n:Nat):Rat)) := by
  let W := B.scale*C/(v:Rat)
  have p0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hPos))
  have W0 : 0≤W := Rat.mul_nonneg (Rat.mul_nonneg B.scale_nonneg C0)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
  have p := hub_copy_credit_bound B n d (rosterHubTest h) keep (h.pins:Rat)⁻¹ W p0 W0
    (installed_hub_width_amplifier B H M O h hPos v0 nd mem C lines mass cap)
  refine ⟨p.1,Rat.le_trans p.2 ?_⟩
  have len : (B.lines.filter (rosterHubTest h)).length≤v := by
    rw [lines]
    exact roster_hub_target_count H M h nd mem
  have m := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr len) W0
  have q := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  have u : ((B.lines.filter (rosterHubTest h)).length:Rat)*W≤B.scale*C := by
    calc
      _ ≤ (v:Rat)*W := m
      _ = B.scale*C*((v:Rat)*(v:Rat)⁻¹) := by simp only [W,Rat.div_def]; grind
      _ = _ := by rw [q,Rat.mul_one]
  have z := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right u (show 0≤((2^n:Nat):Rat) from Rat.natCast_nonneg))
    (show 0≤(copyConeBudget (2^n) n d:Rat) from Rat.natCast_nonneg))
    (Rat.mul_nonneg (by decide : (0:Rat)≤2) (show (0:Rat)≤((2^n:Nat):Rat) from Rat.natCast_nonneg))
  exact z

end BHPT.AtomPrep.PinMerge
