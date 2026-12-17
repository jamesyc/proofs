module
public import BHPT.AtomRosterPinOdd
public import BHPT.PinProtectedShore

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open PinColor Coins Nibble
variable {v g : Nat}

/-- Actual roster pin graph, with slack for protecting and inflating the
entries, from the continuous old-host and guest load inequalities. -/
def protectedRosterBankShore (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool)
    (O : Fin v→Fin v→Rat) (nd : (H.map hubKey).Nodup)
    (δ ρE ρS ζ B : Rat) (δ0 : 0≤δ) (δ1 : δ≤1) (ρE0 : 0≤ρE) (ρEδ : 8*ρE≤δ) (ρS0 : 0≤ρS) (ρSδ : 8*ρS≤δ)
    (ζ0 : 0≤ζ) (ζδ : 8*ζ≤δ) (B0 : 0≤B)
    (cap : ∀ h∈H,∀ y,M h y=true→0≤O h.site y ∧ O h.site y≤B)
    (Hcap : ∀ i,B*(v:Rat)⁻¹*(guestPinLoad H i:Rat)≤1-δ)
    (P : PhysicalPinBudget H M O (1-δ)) : NativeBank v g :=
  rosterBank H M (rosterBase O) nd (fun h hh y yOk => roster_base_nonneg O h y (cap h hh y yOk).1)
    (inflationPair (1-ρE) (1-ρS) ζ) (1-δ)
    (by
      unfold inflationPair
      have p : 0<1-ρE := by grind
      have q : 0<1-ρS := by grind
      exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos p q))))
    (pair_protection_room δ ρE ρS ζ δ0 δ1 ρE0 ρEδ ρS0 ρSδ ζ0 ζδ)
    (roster_all_port_budget H M O (1-δ) B (by grind) B0
      (fun h hh y hy => (cap h hh y hy).2) Hcap P)

/-- Protected bank made from the actual greedy roster and exact skeleton
exclusions on the odd host. The two numerical inputs are precisely the
analytic site-density range and residual floor; there is no assumed
fractional pin graph, injectivity, or prevalidated slot maximum. -/
theorem actual_roster_protected_bank_shore (n : Nat) (order : v=2*n+1)
    (H : List (HubPlacement v g)) (C : List (HubRequest g))
    (run : GreedyHubRun hubAdmissionList [] C H) (guest : ∀ i,guestPinLoad H i≤n)
    (old : List (Edge v)) (skeleton : Fin g→List (Fin v)) (Z : List (Fin v)) (r : Nat)
    (O : Fin v→Fin v→Rat) (δ ρE ρS ζ : Rat) (δ0 : 0≤δ) (δ1 : δ≤1)
    (ρE0 : 0≤ρE) (ρEδ : 8*ρE≤δ/2) (ρS0 : 0≤ρS) (ρSδ : 8*ρS≤δ/2) (ζ0 : 0≤ζ) (ζδ : 8*ζ≤δ/2)
    (range : ∀ h∈H,∀ y,actualPinMask H old skeleton Z r h y=true→0≤O h.site y ∧ O h.site y≤2-δ)
    (res : ∀ x y,x≠y→¬(x∈Z ∧ y∈Z)→
      0≤O x y ∧ 0≤O y x ∧
        O x y*(hostPinLoad H x:Rat)+O y x*(hostPinLoad H y:Rat)≤2*(n:Rat)*(1-δ)) :
    let M := actualPinMask H old skeleton Z r
    ∃ P : NativeBank v g,
      P.named (rosterHome H) ∧ P.lines.Nodup ∧ P.lines=(rosterPins H M).map RosterPin.line ∧
      P.scale=inflationPair (1-ρE) (1-ρS) ζ ∧
      ∀ a∈rosterPins H M,P.mass a.line=rosterBase O a.hub a.tip := by
  let M := actualPinMask H old skeleton Z r
  have d : (H.map hubKey).Nodup := run.roster_keys_unique (by simp)
  have ph := guarded_physical_budget H old skeleton Z r O (1-δ/2) (fun x y ne good => by
    obtain ⟨a,b,c⟩ := res x y ne good
    exact ⟨a,b,Rat.le_trans (odd_physical_pin_room n order H O δ δ1 x y c) (by grind)⟩)
  let P := protectedRosterBankShore H M O d (δ/2) ρE ρS ζ (2-δ)
    (by grind) (by grind) ρE0 ρEδ ρS0 ρSδ ζ0 ζδ (by grind) range (odd_guest_pin_room n order H δ δ1 guest) ph
  refine ⟨P,fun _ m => roster_pin_lines_named H M m,roster_pin_lines_unique H M d,rfl,rfl,?_⟩
  intro a m
  exact roster_line_mass_exact (rosterBase O) d m


end BHPT.AtomPrep.PinMerge
