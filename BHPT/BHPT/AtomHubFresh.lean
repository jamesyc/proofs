module
public import BHPT.AtomHubAdmittedRun

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

variable {v g : Nat}

theorem guest_site_has_old_hub (H : List (HubPlacement v g)) (i : Fin g) (x : Fin v)
    (hi : x∈guestSites H i) : x∈H.map HubPlacement.site := by
  obtain ⟨h,hm,rfl⟩ := List.mem_map.mp hi
  exact List.mem_map.mpr ⟨h,(List.mem_filter.mp hm).1,rfl⟩

theorem admitted_if_fresh (H : List (HubPlacement v g)) (i : Fin g) (x : Fin v)
    (fresh : x∉H.map HubPlacement.site) : x∉hubAdmissionList H i := by
  intro h
  rcases List.mem_append.mp h with now|old
  · exact fresh (guest_site_has_old_hub H i x now)
  · obtain ⟨y,hy,c⟩ := List.mem_flatMap.mp old
    obtain ⟨j,ji,xj⟩ := List.mem_flatMap.mp c
    exact fresh (guest_site_has_old_hub H j x xj)

theorem fresh_host_exists (H : List (HubPlacement v g)) (room : H.length<v) :
    ∃ x : Fin v,x∉H.map HubPlacement.site := by
  classical
  by_cases p : ∃ x : Fin v,x∉H.map HubPlacement.site
  · exact p
  · have eq : (List.finRange v)⊆H.map HubPlacement.site := by
      intro x _
      by_cases h : x∈H.map HubPlacement.site
      · exact h
      · exact False.elim (p ⟨x,h⟩)
    have t := List.Nodup.length_le_of_subset (List.nodup_finRange v) eq
    rw [List.length_finRange,List.length_map] at t
    omega

theorem host_load_zero_iff_fresh (H : List (HubPlacement v g)) (x : Fin v)
    (pos : ∀ h∈H,0<h.pins) : hostPinLoad H x=0 ↔ x∉H.map HubPlacement.site := by
  induction H with
  | nil => simp [hostPinLoad]
  | cons h H ih =>
    have a := pos h (List.mem_cons_self ..)
    have b := ih (fun y hy => pos y (List.mem_cons_of_mem _ hy))
    rw [host_load_push,List.map_cons]
    by_cases q : h.site=x
    · simp only [q,ite_true,List.mem_cons,true_or,not_true_eq_false,iff_false]
      omega
    · rw [ite_eq_right q,Nat.add_zero,b]
      have q' : x≠h.site := Ne.symm q
      simp only [List.mem_cons,q',false_or]

/-- Until every host has received a hub, the actual least-eligible
algorithm chooses a new site. This is the correct old-hub
prefix needed for the overloaded case of the continuous law. -/
theorem least_admitted_host_fresh (H : List (HubPlacement v g)) (i : Fin g) (x : Fin v)
    (room : H.length<v) (pos : ∀ h∈H,0<h.pins)
    (least : ∀ y,y∉hubAdmissionList H i→hostPinLoad H x≤hostPinLoad H y) :
    x∉H.map HubPlacement.site := by
  obtain ⟨y,hy⟩ := fresh_host_exists H room
  have w := least y (admitted_if_fresh H i y hy)
  rw [(host_load_zero_iff_fresh H y pos).mpr hy] at w
  exact (host_load_zero_iff_fresh H x pos).mp (by omega)

theorem GreedyHubRun.fresh_prefix (R : List (HubRequest g)) {H K : List (HubPlacement v g)}
    (run : GreedyHubRun hubAdmissionList H R K) (card : H.length+R.length≤v)
    (old : (H.map HubPlacement.site).Nodup) (pos : ∀ h∈H,0<h.pins)
    (rPos : ∀ r∈R,0<r.2) :
    (K.map HubPlacement.site).Nodup := by
  induction run with
  | done => exact old
  | @place H r A h K hg hp admitted least tail ih =>
    simp only [List.length_cons] at card
    have hx : h.site∉H.map HubPlacement.site :=
      least_admitted_host_fresh H r.1 h.site (by omega) pos least
    have posNew (a : HubPlacement v g) (ha : a∈h::H) : 0<a.pins := by
      rcases List.mem_cons.mp ha with rfl|ha
      · rw [hp]
        exact rPos r (List.mem_cons_self ..)
      · exact pos a ha
    exact ih (by simp only [List.length_cons]; omega) (List.nodup_cons.mpr ⟨hx,old⟩) posNew
      (fun u hu => rPos u (List.mem_cons_of_mem _ hu))

end BHPT.AtomPrep.PinMerge
