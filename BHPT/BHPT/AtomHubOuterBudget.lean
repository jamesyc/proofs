module
public import BHPT.AtomHubOuterReads

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g : Nat}

theorem roster_key_reflect (H : List (HubPlacement v g)) (nd : (H.map hubKey).Nodup)
    {a b : HubPlacement v g} (am : a∈H) (bm : b∈H) (eq : hubKey a=hubKey b) : a=b := by
  have pa := find_exact_by_key H hubKey nd am
  have pb := find_exact_by_key H hubKey nd bm
  rw [eq,pb] at pa
  exact (Option.some.inj pa).symm

theorem installed_hub_width_amplifier (B : NativeBank v g) (H : List (HubPlacement v g))
    (M : HubPlacement v g→Fin v→Bool) (O : Fin v→Fin v→Rat)
    (h : HubPlacement v g) (hPos : 0<h.pins) (v0 : 0<v)
    (nd : (H.map hubKey).Nodup) (mem : h∈H) (C : Rat)
    (lines : B.lines=(rosterPins H M).map RosterPin.line)
    (mass : ∀ a∈rosterPins H M,B.mass a.line=rosterBase O a.hub a.tip)
    (cap : ∀ y,M h y=true→O h.site y≤C) :
    ∀ e∈B.lines,rosterHubTest h e=true→
      (h.pins:Rat)⁻¹*(B.scale*B.mass e)≤B.scale*C/(v:Rat) := by
  intro e m test
  rw [lines] at m
  obtain ⟨a,am,rfl⟩ := List.mem_map.mp m
  have m := mem_roster_pins.mp am
  have eq := roster_key_reflect H nd m.1 mem ((tested_roster_hub h a).mp test)
  have inv := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hPos))
  have b := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left (cap a.tip (eq ▸ m.2)) B.scale_nonneg)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
  rw [mass a am,rosterBase,eq]
  change (h.pins:Rat)⁻¹*(B.scale*(O h.site a.tip*(v:Rat)⁻¹*(h.pins:Rat)))≤_
  simp only [Rat.div_def]
  grind

theorem installed_hub_outer_credits (B : NativeBank v g) (H : List (HubPlacement v g))
    (M : HubPlacement v g→Fin v→Bool) (O : Fin v→Fin v→Rat)
    (h : HubPlacement v g) (hPos : 0<h.pins) (v0 : 0<v)
    (nd : (H.map hubKey).Nodup) (mem : h∈H) (C : Rat) (C0 : 0≤C)
    (lines : B.lines=(rosterPins H M).map RosterPin.line)
    (mass : ∀ a∈rosterPins H M,B.mass a.line=rosterBase O a.hub a.tip)
    (cap : ∀ y,M h y=true→O h.site y≤C) (n : Nat)
    (U : List (NativePort v g)) (Uod : U.Nodup) :
    let F := protectedHubReads B n (rosterHubTest h) (h.pins:Rat)⁻¹
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hPos)))
    (∀ p,addressWidth F p≤B.scale*C/(v:Rat)) ∧ rangeTotal U F≤2*(B.scale*C) := by
  have p0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hPos))
  have W0 : 0≤B.scale*C/(v:Rat) :=
    Rat.mul_nonneg (Rat.mul_nonneg B.scale_nonneg C0)
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
  have f : B.named (rosterHome H) := fun e em => roster_pin_lines_named H M (lines ▸ em)
  have nDup : B.lines.Nodup := lines.symm ▸ roster_pin_lines_unique H M nd
  have amp := installed_hub_width_amplifier B H M O h hPos v0 nd mem C lines mass cap
  refine ⟨fun p => one_hub_outer_credit B (rosterHome H) f nDup h n _ _ p0 W0 amp p,?_⟩
  have len : (B.lines.filter (rosterHubTest h)).length≤v := by
    rw [lines]
    exact roster_hub_target_count H M h nd mem
  have r := one_hub_outer_total B (rosterHubTest h) n U Uod _ _ p0 W0 amp
  have q := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr len)
    (Rat.mul_nonneg (by decide : (0:Rat)≤2) W0)
  have c := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  have t := Rat.le_trans r q
  have e : (v:Rat)*(2*(B.scale*C/(v:Rat)))=2*(B.scale*C) := by
    calc
      _ = 2*(B.scale*C)*((v:Rat)*(v:Rat)⁻¹) := by simp only [Rat.div_def]; grind
      _ = _ := by rw [c,Rat.mul_one]
  rwa [e] at t

end BHPT.AtomPrep.PinMerge
