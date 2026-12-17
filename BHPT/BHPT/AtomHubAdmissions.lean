module
public import BHPT.AtomHubRun

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Binary Nibble
variable {v g : Nat}

def guestSites (H : List (HubPlacement v g)) (i : Fin g) : List (Fin v) :=
  (H.filter fun h => decide (h.guest=i)).map HubPlacement.site

def siteGuests (H : List (HubPlacement v g)) (x : Fin v) : List (Fin g) :=
  (H.filter fun h => decide (h.site=x)).map HubPlacement.guest

theorem site_guess_exact (H : List (HubPlacement v g)) (i : Fin g) (x : Fin v) :
    x∈guestSites H i ↔ i∈siteGuests H x := by
  unfold guestSites siteGuests
  simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun ⟨h,⟨a,b⟩,c⟩ => ⟨h,⟨a,c⟩,b⟩,fun ⟨h,⟨a,b⟩,c⟩ => ⟨h,⟨a,c⟩,b⟩⟩

def cooccurring (H : List (HubPlacement v g)) (x : Fin v) : List (Fin v) :=
  (siteGuests H x).flatMap (guestSites H)

/-- Conservatively forbid any repeated pair of old hub hosts, even
when that pair need not be an edge of the guest. This pays only
polylogarithmically many omissions and leaves every old skeleton
edge unambiguously assigned. -/
def hubAdmissionList (H : List (HubPlacement v g)) (i : Fin g) : List (Fin v) :=
  guestSites H i ++ (guestSites H i).flatMap (cooccurring H)

theorem admits_then_distinct (H : List (HubPlacement v g)) (i : Fin g) (x : Fin v)
    (allowed : x∉hubAdmissionList H i) :
    x∉guestSites H i ∧ ∀ y∈guestSites H i,∀ j,y∈guestSites H j→x∉guestSites H j := by
  refine ⟨fun m => allowed (List.mem_append_left _ m),?_⟩
  intro y hy j yh xx
  have jm := (site_guess_exact H j y).mp yh
  have c : x∈cooccurring H y := List.mem_flatMap.mpr ⟨j,jm,xx⟩
  exact allowed (List.mem_append_right _ (List.mem_flatMap.mpr ⟨y,hy,c⟩))

theorem hub_admission_size (H : List (HubPlacement v g)) (i : Fin g) (A B : Nat)
    (a : ∀ j,(guestSites H j).length≤A) (b : ∀ x,(siteGuests H x).length≤B) :
    (hubAdmissionList H i).length≤A+A*(B*A) := by
  have c (x : Fin v) : (cooccurring H x).length≤B*A :=
    Nat.le_trans (flatMap_length_bound (siteGuests H x) (guestSites H) A (fun j _ => a j))
      (Nat.mul_le_mul_right A (b x))
  have d := flatMap_length_bound (guestSites H i) (cooccurring H) (B*A) (fun x _ => c x)
  have e := Nat.le_trans d (Nat.mul_le_mul_right (B*A) (a i))
  unfold hubAdmissionList
  rw [List.length_append]
  exact Nat.add_le_add (a i) e

def guestPinLoad (H : List (HubPlacement v g)) (i : Fin g) : Nat :=
  (H.map fun h => if h.guest=i then h.pins else 0).sum

def futurePinLoad (R : List (HubRequest g)) (i : Fin g) : Nat :=
  (R.map fun r => if r.1=i then r.2 else 0).sum

private theorem nat_sum_filter_weight (L : List α) (b : α→Bool) (f : α→Nat) :
    ((L.filter b).map f).sum=(L.map fun x => if b x then f x else 0).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases h : b x <;> simp [h,ih]

theorem actual_guest_pin_mass (H : List (HubPlacement v g)) (i : Fin g) :
    pinMassOn H (.inr i)=guestPinLoad H i := by
  simp only [pinMassOn,guestPinLoad]
  rw [nat_sum_filter_weight]
  simp only [decide_eq_true_eq]

theorem actual_host_pin_mass (H : List (HubPlacement v g)) (x : Fin v) :
    pinMassOn H (.inl x)=hostPinLoad H x := by
  simp only [pinMassOn,hostPinLoad]
  rw [nat_sum_filter_weight]
  simp only [decide_eq_true_eq]

theorem hub_degree_from_prefix (H : List (HubPlacement v g)) (n k D : Nat)
    (k0 : 0<k) (nD : n≤D*k) (low : ∀ h∈H,k≤h.pins)
    (hCap : ∀ x,hostPinLoad H x≤2*n-1) (gCap : ∀ i,guestPinLoad H i≤n) :
    (∀ i,(guestSites H i).length≤D) ∧ (∀ x,(siteGuests H x).length≤2*D) := by
  constructor
  · intro i
    have m := roster_degree_mass H k low (.inr i)
    rw [actual_guest_pin_mass] at m
    have t := Nat.le_trans m (Nat.le_trans (gCap i) nD)
    apply Nat.le_of_mul_le_mul_right _ k0
    simpa only [guestSites,rosterIncidence,List.length_map] using t
  · intro x
    have m := roster_degree_mass H k low (.inl x)
    rw [actual_host_pin_mass] at m
    have t := Nat.le_trans m (hCap x)
    have a := Nat.mul_le_mul_left 2 nD
    rw [←Nat.mul_assoc] at a
    apply Nat.le_of_mul_le_mul_right _ k0
    have p : 2*n-1≤(2*D)*k := by omega
    exact Nat.le_trans (by simpa only [siteGuests,rosterIncidence,List.length_map] using t) p

theorem guest_budget_push (H : List (HubPlacement v g)) (R : List (HubRequest g)) (r : HubRequest g)
    (h : HubPlacement v g) (hi : h.guest=r.1) (hP : h.pins=r.2) (j : Fin g) :
    guestPinLoad (h::H) j+futurePinLoad R j=guestPinLoad H j+futurePinLoad (r::R) j := by
  unfold guestPinLoad futurePinLoad
  simp only [List.map_cons,List.sum_cons,hi,hP]
  omega

end BHPT.AtomPrep.PinMerge
