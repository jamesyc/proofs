module
public import BHPT.AtomHubFresh

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

variable {v g : Nat}

theorem GreedyHubRun.load_mono (ban : HubAdmission v g)
    {H C : List (HubPlacement v g)} {R : List (HubRequest g)}
    (run : GreedyHubRun ban H R C) (x : Fin v) : hostPinLoad H x≤hostPinLoad C x := by
  induction run with
  | done => exact Nat.le_refl _
  | place _ _ _ _ _ ih =>
    rw [host_load_push] at ih
    exact Nat.le_trans (Nat.le_add_right ..) ih

theorem GreedyHubRun.guest_mono (ban : HubAdmission v g)
    {H C : List (HubPlacement v g)} {R : List (HubRequest g)}
    (run : GreedyHubRun ban H R C) (i : Fin g) : guestPinLoad H i≤guestPinLoad C i := by
  induction run with
  | done => exact Nat.le_refl _
  | place _ _ _ _ _ ih =>
    unfold guestPinLoad at ih ⊢
    simp only [List.map_cons,List.sum_cons] at ih
    omega

theorem host_load_contains (H : List (HubPlacement v g)) {h : HubPlacement v g}
    (m : h∈H) : h.pins≤hostPinLoad H h.site := by
  induction H with
  | nil => simp at m
  | cons a H ih =>
    rw [host_load_push]
    rcases List.mem_cons.mp m with rfl|u
    · simp
    · exact Nat.le_trans (ih u) (Nat.le_add_right ..)

structure LastHubInsertion (C : List (HubPlacement v g)) (x : Fin v) (n : Nat) where
  prior : List (HubPlacement v g)
  last : HubPlacement v g
  atSite : last.site=x
  weight_pos : 0<last.pins
  weight_cap : last.pins≤n
  older : ∀ h∈prior,last.pins≤h.pins
  loadExact : hostPinLoad C x=hostPinLoad prior x+last.pins
  loadBelow : ∀ y,hostPinLoad prior y≤hostPinLoad C y
  guestBelow : ∀ i,guestPinLoad prior i≤guestPinLoad C i
  least : ∀ y,y∉hubAdmissionList prior last.guest→hostPinLoad prior x≤hostPinLoad prior y

/-- The last insertion at a specified nonempty final site, with its
actual admission set and a certificate that earlier weights dominate
it. This is extracted from the real greedy history. -/
theorem GreedyHubRun.last_insertion {H C : List (HubPlacement v g)} {R : List (HubRequest g)}
    (run : GreedyHubRun hubAdmissionList H R C) (x : Fin v) (n : Nat)
    (sorted : R.Pairwise fun a b => b.2≤a.2) (cap : ∀ r∈R,0<r.2 ∧ r.2≤n)
    (older : ∀ h∈H,∀ r∈R,r.2≤h.pins)
    (inc : hostPinLoad H x<hostPinLoad C x) :
    ∃ S : LastHubInsertion C x n,S.last.pins∈R.map Prod.snd := by
  induction run with
  | done => omega
  | @place H r A h C hg hp eligible least rest ih =>
    obtain ⟨s,ss⟩ := List.pairwise_cons.mp sorted
    have o (k : HubPlacement v g) (kk : k∈h::H) (a : HubRequest g) (aa : a∈A) :
        a.2≤k.pins := by
      rcases List.mem_cons.mp kk with rfl|Hk
      · exact hp ▸ s a aa
      · exact older k Hk a (List.mem_cons_of_mem _ aa)
    have mono := GreedyHubRun.load_mono hubAdmissionList rest x
    by_cases after : hostPinLoad (h::H) x<hostPinLoad C x
    · obtain ⟨S,pins⟩ := ih ss (fun a m => cap a (List.mem_cons_of_mem _ m)) o after
      exact ⟨S,List.mem_cons_of_mem _ pins⟩
    · have eq : hostPinLoad C x = hostPinLoad (h::H) x := by omega
      have there : h.site=x := by
        by_cases yes : h.site=x
        · exact yes
        · rw [host_load_push,ite_eq_right yes,Nat.add_zero] at eq
          omega
      have ⟨mn,mx⟩ := cap r (List.mem_cons_self ..)
      refine ⟨⟨H,h,there,hp.symm ▸ mn,hp.symm ▸ mx,
        (fun a m => hp.symm ▸ older a m r (List.mem_cons_self ..)),?_,?_,?_,?_⟩,
        List.mem_cons.mpr (.inl hp)⟩
      · rw [eq,host_load_push,ite_eq_left there]
      · intro y
        have a := GreedyHubRun.load_mono hubAdmissionList rest y
        rw [host_load_push] at a
        exact Nat.le_trans (Nat.le_add_right ..) a
      · intro i
        have p := GreedyHubRun.guest_mono hubAdmissionList rest i
        unfold guestPinLoad at p ⊢
        simp only [List.map_cons,List.sum_cons] at p
        omega
      · intro y a
        exact there ▸ least y (hg ▸ a)

theorem LastHubInsertion.prior_positive {C : List (HubPlacement v g)} {x : Fin v} {n : Nat}
    (S : LastHubInsertion C x n) (over : n<hostPinLoad C x) : 0<hostPinLoad S.prior x := by
  have a := S.loadExact
  have b := S.weight_cap
  omega

theorem LastHubInsertion.global_floor {C : List (HubPlacement v g)} {x : Fin v} {n : Nat}
    (S : LastHubInsertion C x n) (over : n<hostPinLoad C x) (y : Fin v) :
    S.last.pins≤hostPinLoad S.prior y := by
  have pos (a : HubPlacement v g) (m : a∈S.prior) : 0<a.pins :=
    Nat.lt_of_lt_of_le S.weight_pos (S.older a m)
  by_cases fresh : y∉S.prior.map HubPlacement.site
  · have h := S.least y (admitted_if_fresh S.prior S.last.guest y fresh)
    have q := (host_load_zero_iff_fresh S.prior y pos).mpr fresh
    have b := S.prior_positive over
    omega
  · obtain ⟨a,h,m⟩ := List.mem_map.mp (by
      by_cases q : y∈S.prior.map HubPlacement.site
      · exact q
      · exact False.elim (fresh q) : y∈S.prior.map HubPlacement.site)
    rw [←m]
    exact Nat.le_trans (S.older a h) (host_load_contains S.prior h)

def LastHubInsertion.exceptional {C : List (HubPlacement v g)} {x : Fin v} {n : Nat}
    (S : LastHubInsertion C x n) : List (Fin v) :=
  (List.finRange v).filter (fun y => decide (hostPinLoad C y<hostPinLoad S.prior x))

theorem LastHubInsertion.exceptional_count {C : List (HubPlacement v g)} {x : Fin v} {n : Nat}
    (S : LastHubInsertion C x n) :
    S.exceptional.length≤(hubAdmissionList S.prior S.last.guest).length := by
  apply List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _)
  intro y m
  have lo := of_decide_eq_true (List.mem_filter.mp m).2
  by_cases e : y∈hubAdmissionList S.prior S.last.guest
  · exact e
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (S.least y e) (S.loadBelow y)) lo)

theorem LastHubInsertion.final_range {C : List (HubPlacement v g)} {x : Fin v} {n : Nat}
    (S : LastHubInsertion C x n) (over : n<hostPinLoad C x)
    (maximal : ∀ y,hostPinLoad C y≤hostPinLoad C x) :
    S.last.pins≤hostPinLoad S.prior x ∧
    (∀ y,S.last.pins≤hostPinLoad C y ∧ hostPinLoad C y≤hostPinLoad S.prior x+S.last.pins) ∧
    (∀ y,y∉S.exceptional→hostPinLoad S.prior x≤hostPinLoad C y) := by
  refine ⟨S.global_floor over x,fun y => ⟨Nat.le_trans (S.global_floor over y) (S.loadBelow y),?_⟩,?_⟩
  · exact S.loadExact ▸ maximal y
  · intro y hn
    by_cases q : hostPinLoad C y<hostPinLoad S.prior x
    · exact False.elim (hn (List.mem_filter.mpr ⟨List.mem_finRange y,decide_eq_true q⟩))
    · omega

end BHPT.AtomPrep.PinMerge
