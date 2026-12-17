module
public import BHPT.AtomOldPinExposure
public import BHPT.AtomAnchorCalibration

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g : Nat}

/-- Real guest/host incidences of the already placed skeleton,
with either kind of vertex allowed. The hub pin count is unchanged
for the initial roster and zero on an added nonhub occurrence. -/
def addSkeleton (A : List (HubPlacement v g)) (i : Fin g) (y : Fin v) : List (HubPlacement v g) :=
  ⟨i,y,0⟩ :: A

def skelSites (A : List (HubPlacement v g)) (i : Fin g) : List (Fin v) :=
  (A.filter fun h => decide (h.guest=i)).map HubPlacement.site

def hostGuests (A : List (HubPlacement v g)) (y : Fin v) : List (Fin g) :=
  (A.filter fun h => decide (h.site=y)).map HubPlacement.guest

theorem guest_sites_card (A : List (HubPlacement v g)) (i : Fin g) :
    (skelSites A i).length=(rosterIncidence A (.inr i)).length := by
  simp only [skelSites,rosterIncidence,List.length_map]

theorem host_guests_card (A : List (HubPlacement v g)) (y : Fin v) :
    (hostGuests A y).length=(rosterIncidence A (.inl y)).length := by
  simp only [hostGuests,rosterIncidence,List.length_map]

theorem on_guest_sites (A : List (HubPlacement v g)) (i : Fin g) (y : Fin v) :
    y∈skelSites A i ↔ rosterHome A i y := by
  simp only [skelSites,List.mem_map,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun ⟨h,⟨a,b⟩,c⟩ => ⟨h,a,b,c⟩,fun ⟨h,a,b,c⟩ => ⟨h,⟨a,b⟩,c⟩⟩

theorem on_host_guests (A : List (HubPlacement v g)) (i : Fin g) (y : Fin v) :
    i∈hostGuests A y ↔ rosterHome A i y := by
  simp only [hostGuests,List.mem_map,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun ⟨h,⟨a,b⟩,c⟩ => ⟨h,a,c,b⟩,fun ⟨h,a,b,c⟩ => ⟨h,⟨a,c⟩,b⟩⟩

def nearHosts (A : List (HubPlacement v g)) (r : Nat) (x : Name v g) : List (Fin v) :=
  (walkBall (rosterIncidence A) r x).filterMap (fun a => match a with
    | .inl y => some y
    | .inr _ => none)

def nearGuests (A : List (HubPlacement v g)) (r : Nat) (x : Name v g) : List (Fin g) :=
  (walkBall (rosterIncidence A) r x).filterMap (fun a => match a with
    | .inl _ => none
    | .inr i => some i)

theorem near_hosts_mem (A : List (HubPlacement v g)) (r : Nat) (x : Name v g) (y : Fin v)
    (h : Within (hubIncidence (rosterHome A)) r x (.inl y)) : y∈nearHosts A r x :=
  List.mem_filterMap.mpr ⟨.inl y,within_walk_ball (rosterIncidence A)
    (fun q => roster_incidence_coverage A q) r x (.inl y) h,rfl⟩

theorem near_guests_mem (A : List (HubPlacement v g)) (r : Nat) (x : Name v g) (i : Fin g)
    (h : Within (hubIncidence (rosterHome A)) r x (.inr i)) : i∈nearGuests A r x :=
  List.mem_filterMap.mpr ⟨.inr i,within_walk_ball (rosterIncidence A)
    (fun q => roster_incidence_coverage A q) r x (.inr i) h,rfl⟩

theorem near_hosts_cap (A : List (HubPlacement v g)) (r D : Nat) (x : Name v g)
    (cap : ∀ z,(rosterIncidence A z).length≤D) : (nearHosts A r x).length≤(D+1)^r :=
  Nat.le_trans (List.length_filterMap_le ..) (walk_ball_length (rosterIncidence A) D cap r x)

theorem near_guests_cap (A : List (HubPlacement v g)) (r D : Nat) (x : Name v g)
    (cap : ∀ z,(rosterIncidence A z).length≤D) : (nearGuests A r x).length≤(D+1)^r :=
  Nat.le_trans (List.length_filterMap_le ..) (walk_ball_length (rosterIncidence A) D cap r x)

def skeletonAtCapacity (A : List (HubPlacement v g)) (cap : Nat) : List (Fin v) :=
  (List.finRange v).filter (fun y => decide (cap≤(hostGuests A y).length))

private theorem add_host_load (A : List (HubPlacement v g)) (i : Fin g) (x y : Fin v) :
    (hostGuests (addSkeleton A i x) y).length=
      (hostGuests A y).length+(if x=y then 1 else 0) := by
  unfold hostGuests addSkeleton
  by_cases e : x=y <;> simp [e,Nat.add_comm]

theorem host_guest_sum (A : List (HubPlacement v g)) :
    ((List.finRange v).map (fun y => (hostGuests A y).length)).sum=A.length := by
  induction A with
  | nil => simp [hostGuests,DegreeLedger.sum_map_const]
  | cons h A ih =>
    have hw (y : Fin v) :
        (hostGuests (h::A) y).length=(hostGuests A y).length+(if h.site=y then 1 else 0) := by
      unfold hostGuests
      by_cases e : h.site=y <;> simp [e,Nat.add_comm]
    rw [List.map_congr_left (fun y _ => hw y),Graph.sum_map_add,ih]
    have eq : ((List.finRange v).filter fun y => decide (h.site=y)).Perm [h.site] :=
      (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
        (fun y => by simp [eq_comm])
    have z := eq.length_eq
    change ((List.finRange v).filter fun y => decide (h.site=y)).length=1 at z
    have h1 : ((List.finRange v).map (fun y => if h.site=y then 1 else 0)).sum=1 := by
      have f := @sum_if_const_nat (Fin v) (List.finRange v) (fun y => decide (h.site=y)) 1
      simpa only [decide_eq_true_eq,Nat.mul_one,List.countP_eq_length_filter,z] using f
    rw [h1,List.length_cons]

theorem saturated_sites_paid (A : List (HubPlacement v g)) (cap : Nat) :
    (skeletonAtCapacity A cap).length*cap≤A.length := by
  rw [←host_guest_sum A]
  unfold skeletonAtCapacity
  have w := DegreeLedger.sum_map_le (List.finRange v)
    (fun y => if decide (cap≤(hostGuests A y).length) then cap else 0)
    (fun y => (hostGuests A y).length) (fun y _ => by
      simp only [decide_eq_true_eq]
      split
      · assumption
      · exact Nat.zero_le _)
  rw [sum_if_const_nat,List.countP_eq_length_filter] at w
  exact w

theorem host_cap_preserved (A : List (HubPlacement v g)) (i : Fin g) (x : Fin v) (cap : Nat)
    (holds : ∀ y,(hostGuests A y).length≤cap) (safe : x∉skeletonAtCapacity A cap) :
    ∀ y,(hostGuests (addSkeleton A i x) y).length≤cap := by
  intro y
  rw [add_host_load]
  by_cases e : x=y
  · subst y
    have h : ¬cap≤(hostGuests A x).length := fun k =>
      safe (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true k⟩)
    rw [ite_eq_left rfl]
    omega
  · simpa only [ite_eq_right e,Nat.add_zero] using holds y

theorem cooccurrence_implies_short_trace (A : List (HubPlacement v g)) (i j : Fin g) (x y : Fin v)
    (ix : rosterHome A i x) (jx : rosterHome A j x) (jy : rosterHome A j y) :
    Within (hubIncidence (rosterHome A)) 7 (.inr i) (.inl y) :=
  ⟨[.inl x,.inr j,.inl y],⟨ix,jx,jy,rfl⟩,by simp⟩

end BHPT.AtomPrep.PinMerge
