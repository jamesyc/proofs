module
public import BHPT.AtomPolylogGeometry

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g : Nat}

structure HubPlacement (v g : Nat) where
  guest : Fin g
  site : Fin v
  pins : Nat

def rosterHome (H : List (HubPlacement v g)) (i : Fin g) (x : Fin v) : Prop :=
  ∃ h∈H,h.guest=i ∧ h.site=x

def rosterIncidence (H : List (HubPlacement v g)) : Name v g→List (Name v g)
  | .inl x => (H.filter fun h => decide (h.site=x)).map (fun h => .inr h.guest)
  | .inr i => (H.filter fun h => decide (h.guest=i)).map (fun h => .inl h.site)

theorem roster_incidence_coverage (H : List (HubPlacement v g)) {x y : Name v g}
    (e : hubIncidence (rosterHome H) x y) : y∈rosterIncidence H x := by
  cases x with
  | inl x =>
    cases y with
    | inl y => exact False.elim e
    | inr i =>
      obtain ⟨h,m,hI,hX⟩ := e
      exact List.mem_map.mpr ⟨h,List.mem_filter.mpr ⟨m,decide_eq_true hX⟩,congrArg Sum.inr hI⟩
  | inr i =>
    cases y with
    | inl x =>
      obtain ⟨h,m,hI,hX⟩ := e
      exact List.mem_map.mpr ⟨h,List.mem_filter.mpr ⟨m,decide_eq_true hI⟩,congrArg Sum.inl hX⟩
    | inr j => exact False.elim e

private theorem list_mass_pays_size (S : List β) (w : β→Nat) (p : Nat) (bound : ∀ b∈S,p≤w b) :
    S.length*p≤(S.map w).sum := by
  induction S with
  | nil => simp
  | cons x S ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
    have a := ih (fun b hb => bound b (List.mem_cons_of_mem _ hb))
    have b := bound x (by simp)
    omega

def pinMassOn (H : List (HubPlacement v g)) (u : Name v g) : Nat :=
  match u with
  | .inl x => ((H.filter fun h => decide (h.site=x)).map HubPlacement.pins).sum
  | .inr i => ((H.filter fun h => decide (h.guest=i)).map HubPlacement.pins).sum

/-- One actual old-host list and one actual guest list supply both
side-degree bounds. Even if a site appeared twice in one guest,
this upper bound counts it twice rather than losing pressure. -/
theorem roster_degree_mass (H : List (HubPlacement v g)) (p : Nat)
    (min : ∀ h∈H,p≤h.pins) (u : Name v g) :
    (rosterIncidence H u).length*p≤pinMassOn H u := by
  cases u <;> simp only [pinMassOn,rosterIncidence,List.length_map] <;>
  exact list_mass_pays_size _ _ p (fun h hh => min h (List.mem_filter.mp hh).1)

theorem roster_degree_bound (H : List (HubPlacement v g)) (p D : Nat)
    (p0 : 0<p) (floor : ∀ h∈H,p≤h.pins)
    (room : ∀ u,pinMassOn H u≤D*p) (u : Name v g) :
    (rosterIncidence H u).length≤D := by
  have s := Nat.le_trans (roster_degree_mass H p floor u) (room u)
  exact Nat.le_of_mul_le_mul_right s p0

/-- The precise endpoint look-up bound used in the outer
forecast read accounting, now in terms of actual host and guest
pin mass rather than a given abstract adjacency matrix. -/
theorem native_roster_read_count (B : NativeBank v g) (H : List (HubPlacement v g))
    (names : B.named (rosterHome H)) (w D : Nat) (w0 : 0<w)
    (floor : ∀ h∈H,w≤h.pins) (room : ∀ u,pinMassOn H u≤D*w)
    (U : List (NativePort v g)) (nd : U.Nodup) (p : NativePort v g)
    (reads : ∀ u∈U,p∈nativeForecastNeighborhood B u) :
    U.length≤2*((D+1)^2)^2 :=
  native_forecast_read_count B (rosterHome H) names (rosterIncidence H)
    (roster_incidence_coverage H) D (roster_degree_bound H w D w0 floor room) U nd p reads

end BHPT.AtomPrep.PinMerge
