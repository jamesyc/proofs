module
public import BHPT.AtomRosterPinStock

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open PinColor Coins Nibble
variable {v g : Nat}

theorem odd_host_half (n : Nat) (order : v=2*n+1) :
    2*(n:Rat)*(v:Rat)⁻¹≤1 := by
  have v0 : 0<v := by omega
  have q : 2*n≤v := by omega
  have cast : (2:Rat)*(n:Rat)≤(v:Rat) := by
    have a := Rat.natCast_le_natCast.mpr q
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using a
  have inv : 0≤(v:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  have c := Rat.mul_le_mul_of_nonneg_right cast inv
  rwa [Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))] at c

theorem odd_guest_pin_room (n : Nat) (order : v=2*n+1) (H : List (HubPlacement v g))
    (δ : Rat) (δ1 : δ≤1) (guest : ∀ i,guestPinLoad H i≤n) (i : Fin g) :
    (2-δ)*(v:Rat)⁻¹*(guestPinLoad H i:Rat)≤1-δ/2 := by
  have h := odd_host_half n order
  have v0 : 0<v := by omega
  have V0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  have c : 0≤2-δ := by grind
  have cc := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (guest i)) (Rat.mul_nonneg c V0)
  have q := Rat.mul_le_mul_of_nonneg_left h (show 0≤1-δ/2 by grind)
  have d := Rat.div_mul_cancel (a := δ) (show (2:Rat)≠0 by decide)
  grind

theorem odd_physical_pin_room (n : Nat) (order : v=2*n+1) (H : List (HubPlacement v g))
    (O : Fin v→Fin v→Rat) (δ : Rat) (δ1 : δ≤1) (x y : Fin v)
    (res : O x y*(hostPinLoad H x:Rat)+O y x*(hostPinLoad H y:Rat)≤2*(n:Rat)*(1-δ)) :
    physicalIdeal H O x y≤1-δ := by
  have v0 : 0<v := by omega
  have V0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  have c := Rat.mul_le_mul_of_nonneg_right res V0
  have b := Rat.mul_le_mul_of_nonneg_right (odd_host_half n order) (show 0≤1-δ by grind)
  unfold physicalIdeal
  grind

/-- Protected bank made from the actual greedy roster and exact skeleton
exclusions on the odd host. The two numerical inputs are precisely the
analytic site-density range and residual floor; there is no assumed
fractional pin graph, injectivity, or prevalidated slot maximum. -/
theorem actual_roster_protected_bank (n : Nat) (order : v=2*n+1)
    (H : List (HubPlacement v g)) (C : List (HubRequest g))
    (run : GreedyHubRun hubAdmissionList [] C H) (guest : ∀ i,guestPinLoad H i≤n)
    (old : List (Edge v)) (skeleton : Fin g→List (Fin v)) (Z : List (Fin v)) (r : Nat)
    (O : Fin v→Fin v→Rat) (δ ρ ζ : Rat) (δ0 : 0≤δ) (δ1 : δ≤1)
    (ρ0 : 0≤ρ) (ρδ : 8*ρ≤δ/2) (ζ0 : 0≤ζ) (ζδ : 8*ζ≤δ/2)
    (range : ∀ h∈H,∀ y,actualPinMask H old skeleton Z r h y=true→0≤O h.site y ∧ O h.site y≤2-δ)
    (res : ∀ x y,x≠y→¬(x∈Z ∧ y∈Z)→
      0≤O x y ∧ 0≤O y x ∧
        O x y*(hostPinLoad H x:Rat)+O y x*(hostPinLoad H y:Rat)≤2*(n:Rat)*(1-δ)) :
    let M := actualPinMask H old skeleton Z r
    ∃ P : NativeBank v g,
      P.named (rosterHome H) ∧ P.lines.Nodup ∧ P.lines=(rosterPins H M).map RosterPin.line ∧
      P.scale=inflation (1-ρ) ζ ∧
      ∀ a∈rosterPins H M,P.mass a.line=rosterBase O a.hub a.tip := by
  let M := actualPinMask H old skeleton Z r
  have d : (H.map hubKey).Nodup := run.roster_keys_unique (by simp)
  have ph := guarded_physical_budget H old skeleton Z r O (1-δ/2) (fun x y ne good => by
    obtain ⟨a,b,c⟩ := res x y ne good
    exact ⟨a,b,Rat.le_trans (odd_physical_pin_room n order H O δ δ1 x y c) (by grind)⟩)
  let P := protectedRosterBank H M O d (δ/2) ρ ζ (2-δ)
    (by grind) (by grind) ρ0 ρδ ζ0 ζδ (by grind) range (odd_guest_pin_room n order H δ δ1 guest) ph
  refine ⟨P,fun _ m => roster_pin_lines_named H M m,roster_pin_lines_unique H M d,rfl,rfl,?_⟩
  intro a m
  exact roster_line_mass_exact (rosterBase O) d m

end BHPT.AtomPrep.PinMerge
