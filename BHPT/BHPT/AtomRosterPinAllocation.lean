module
public import BHPT.AtomRosterPinCredit
public import BHPT.AtomLoadWeights

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open PinColor Coins Nibble
variable {v g : Nat}

def rosterBase (O : Fin v→Fin v→Rat) (h : HubPlacement v g) (y : Fin v) : Rat :=
  O h.site y*(v:Rat)⁻¹*(h.pins:Rat)

private theorem reciprocal_nonneg {a : Rat} (h : 0≤a) : 0≤a⁻¹ := by
  by_cases e : a=0
  · rw [e,Rat.inv_zero]
    exact Rat.le_refl
  · exact Rat.le_of_lt (Rat.inv_pos.mpr (by grind))

theorem roster_base_nonneg (O : Fin v→Fin v→Rat) (h : HubPlacement v g) (y : Fin v)
    (m : 0≤O h.site y) : 0≤rosterBase O h y :=
  Rat.mul_nonneg (Rat.mul_nonneg m (reciprocal_nonneg Rat.natCast_nonneg)) Rat.natCast_nonneg

theorem roster_slot_bound (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool)
    (O : Fin v→Fin v→Rat) (i : Fin g) (y : Fin v) (B : Rat) (B0 : 0≤B)
    (cap : ∀ h∈H,M h y=true→O h.site y≤B) :
    slotCredit H M (rosterBase O) i y≤B*(v:Rat)⁻¹*(guestPinLoad H i:Rat) := by
  unfold slotCredit guestPinLoad
  rw [cast_sum_nat,List.map_map,←rat_sum_map_scale]
  apply rat_sum_map_le
  intro h hh
  by_cases G : h.guest=i
  · simp only [Function.comp_def,G,ite_true]
    unfold targetCredit
    split
    · rename_i t
      exact Rat.mul_le_mul_of_nonneg_right
        (Rat.mul_le_mul_of_nonneg_right (cap h hh t.2) (reciprocal_nonneg Rat.natCast_nonneg))
        Rat.natCast_nonneg
    · exact Rat.mul_nonneg (Rat.mul_nonneg B0 (reciprocal_nonneg Rat.natCast_nonneg)) Rat.natCast_nonneg
  · simp [G,Rat.mul_zero]

theorem roster_directed_bound (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool)
    (O : Fin v→Fin v→Rat) (x y : Fin v) (pos : 0≤O x y) :
    directedCredit H M (rosterBase O) x y≤O x y*(v:Rat)⁻¹*(hostPinLoad H x:Rat) := by
  unfold directedCredit hostPinLoad
  rw [cast_sum_nat,List.map_map,←rat_sum_map_scale]
  apply rat_sum_map_le
  intro h _
  by_cases G : h.site=x
  · simp only [Function.comp_def,G,ite_true]
    unfold targetCredit
    split
    · rw [rosterBase,G]
      exact Rat.le_refl
    · exact Rat.mul_nonneg (Rat.mul_nonneg pos (reciprocal_nonneg Rat.natCast_nonneg)) Rat.natCast_nonneg
  · simp [G,Rat.mul_zero]

theorem roster_directed_exact (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool)
    (O : Fin v→Fin v→Rat) (x y : Fin v) (ne : x≠y)
    (all : ∀ h∈H,h.site=x→M h y=true) :
    directedCredit H M (rosterBase O) x y=O x y*(v:Rat)⁻¹*(hostPinLoad H x:Rat) := by
  unfold directedCredit hostPinLoad
  rw [cast_sum_nat,List.map_map,←rat_sum_map_scale]
  congr 1
  apply List.map_congr_left
  intro h m
  by_cases G : h.site=x
  · simp [G,targetCredit,rosterBase,ne,all h m G]
  · simp [G,Rat.mul_zero]

theorem roster_directed_zero (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool)
    (A : HubPlacement v g→Fin v→Rat) (x y : Fin v)
    (no : ∀ h∈H,h.site=x→M h y=false) :
    directedCredit H M A x y=0 := by
  unfold directedCredit
  have q : ∀ h∈H,(if h.site=x then targetCredit M A h y else 0)=0 := by
    intro h m
    by_cases G : h.site=x
    · simp [targetCredit,G,no h m G]
    · simp [G]
  rw [List.map_congr_left q,rat_sum_const,Rat.mul_zero]

def physicalIdeal (H : List (HubPlacement v g)) (O : Fin v→Fin v→Rat) (x y : Fin v) : Rat :=
  O x y*(v:Rat)⁻¹*(hostPinLoad H x:Rat)+O y x*(v:Rat)⁻¹*(hostPinLoad H y:Rat)

/-- The two old-hub directions on a physical pair are either both
forbidden by the exceptional-host rule or controlled by one common
positive residual. No double credit from one guest slot is allowed. -/
def PhysicalPinBudget (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool)
    (O : Fin v→Fin v→Rat) (room : Rat) : Prop :=
  ∀ x y,x≠y→
    ((∀ h∈H,h.site=x→M h y=false) ∧ (∀ h∈H,h.site=y→M h x=false)) ∨
    (0≤O x y ∧ 0≤O y x ∧ physicalIdeal H O x y≤room)

theorem roster_physical_budget (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool)
    (O : Fin v→Fin v→Rat) (room : Rat) (r0 : 0≤room)
    (P : PhysicalPinBudget H M O room) (k : Fin (Edge.complete v).length) :
    rosterPortMass H M (rosterBase O) (.inl k)≤room := by
  rw [roster_physical_credit_exact]
  let e := (Edge.complete v)[k.val]
  rcases P e.low e.high e.low_ne_high with ⟨a,b⟩|⟨a,b,c⟩
  · rw [roster_directed_zero H M _ e.low e.high a,roster_directed_zero H M _ e.high e.low b,
      Rat.zero_add]
    exact r0
  · exact Rat.le_trans (rat_add_le (roster_directed_bound H M O e.low e.high a)
      (roster_directed_bound H M O e.high e.low b)) c

theorem roster_all_port_budget (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool)
    (O : Fin v→Fin v→Rat) (room B : Rat) (r0 : 0≤room) (B0 : 0≤B)
    (cap : ∀ h∈H,∀ y,M h y=true→O h.site y≤B)
    (Hcap : ∀ i,B*(v:Rat)⁻¹*(guestPinLoad H i:Rat)≤room)
    (P : PhysicalPinBudget H M O room) :
    ∀ x,rosterPortMass H M (rosterBase O) x≤room := by
  intro x
  cases x with
  | inl k => exact roster_physical_budget H M O room r0 P k
  | inr k =>
    rw [roster_slot_credit_exact]
    exact Rat.le_trans (roster_slot_bound H M O _ _ B B0 (fun h m l => cap h m _ l)) (Hcap _)

/-- Actual roster pin graph, with slack for protecting and inflating the
entries, from the continuous old-host and guest load inequalities. -/
def protectedRosterBank (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool)
    (O : Fin v→Fin v→Rat) (nd : (H.map hubKey).Nodup)
    (δ ρ ζ B : Rat) (δ0 : 0≤δ) (δ1 : δ≤1) (ρ0 : 0≤ρ) (ρδ : 8*ρ≤δ)
    (ζ0 : 0≤ζ) (ζδ : 8*ζ≤δ) (B0 : 0≤B)
    (cap : ∀ h∈H,∀ y,M h y=true→0≤O h.site y ∧ O h.site y≤B)
    (Hcap : ∀ i,B*(v:Rat)⁻¹*(guestPinLoad H i:Rat)≤1-δ)
    (P : PhysicalPinBudget H M O (1-δ)) : NativeBank v g :=
  rosterBank H M (rosterBase O) nd (fun h hh y yOk => roster_base_nonneg O h y (cap h hh y yOk).1)
    (inflation (1-ρ) ζ) (1-δ)
    (by
      unfold inflation
      have t : 0<1-ρ := by grind
      exact Rat.mul_nonneg (by grind) (reciprocal_nonneg (Rat.le_of_lt (Rat.mul_pos t t))))
    (protection_room δ ρ ζ δ0 δ1 ρ0 ρδ ζδ)
    (roster_all_port_budget H M O (1-δ) B (by grind) B0
      (fun h hh y hy => (cap h hh y hy).2) Hcap P)

end BHPT.AtomPrep.PinMerge
