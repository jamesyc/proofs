module
public import BHPT.AtomHubGreedy

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

variable {v g : Nat}

abbrev HubRequest (g : Nat) := Fin g×Nat
abbrev HubAdmission (v g : Nat) := List (HubPlacement v g)→Fin g→List (Fin v)

inductive GreedyHubRun (ban : HubAdmission v g) :
    List (HubPlacement v g)→List (HubRequest g)→List (HubPlacement v g)→Prop
  | done {H : List (HubPlacement v g)} : GreedyHubRun ban H [] H
  | place {H : List (HubPlacement v g)} {r : HubRequest g} {A : List (HubRequest g)}
      {h : HubPlacement v g} {K : List (HubPlacement v g)} :
      h.guest=r.1→h.pins=r.2→h.site∉ban H r.1→
      (∀ y,y∉ban H r.1→hostPinLoad H h.site≤hostPinLoad H y) →
      GreedyHubRun ban (h::H) A K→GreedyHubRun ban H (r::A) K

theorem GreedyHubRun.exact_mass (ban : HubAdmission v g)
    {H K : List (HubPlacement v g)} {A : List (HubRequest g)} (run : GreedyHubRun ban H A K) :
    (K.map HubPlacement.pins).sum=(H.map HubPlacement.pins).sum+(A.map Prod.snd).sum := by
  induction run with
  | done => simp
  | place _ hp _ _ _ ih =>
    simp only [List.map_cons,List.sum_cons,hp] at ih ⊢
    omega

/-- The entire least-eligible sequence is real, not obtained by
independently rounding the terminal load profile. The restriction
is measured on the actually exposed history. -/
theorem run_hubs_with_admissions (ban : HubAdmission v g) (n f : Nat) (n0 : 0<n)
    (bound : ∀ H : List (HubPlacement v g),∀ i : Fin g,
      (∀ x,hostPinLoad H x≤2*n-1)→
      (H.map HubPlacement.pins).sum<(v-f)*n→(ban H i).length≤f)
    (H : List (HubPlacement v g)) (R : List (HubRequest g))
    (load : ∀ x,hostPinLoad H x≤2*n-1) (wN : ∀ r∈R,r.2≤n)
    (sum : (H.map HubPlacement.pins).sum+(R.map Prod.snd).sum<(v-f)*n) :
    ∃ K,GreedyHubRun ban H R K ∧ ∀ x,hostPinLoad K x≤2*n-1 := by
  induction R generalizing H with
  | nil => exact ⟨H,.done,load⟩
  | cons r R ih =>
    have before : (H.map HubPlacement.pins).sum<(v-f)*n := by omega
    have lim : (ban H r.1).length≤f := bound H r.1 load before
    have enough : (H.map HubPlacement.pins).sum<(v-(ban H r.1).length)*n :=
      Nat.lt_of_lt_of_le before (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨h,hi,hw,allowed,least,valid⟩ :=
      insert_actual_hub H r.1 r.2 n (ban H r.1) n0 (wN r (by simp)) load enough
    have pay : ((h::H).map HubPlacement.pins).sum+(R.map Prod.snd).sum<(v-f)*n := by
      simp only [List.map_cons,List.sum_cons,hw] at sum ⊢
      omega
    obtain ⟨K,out,Kcap⟩ := ih (h::H) valid (fun r hr => wN r (List.mem_cons_of_mem _ hr)) pay
    exact ⟨K,.place hi hw allowed least out,Kcap⟩

theorem run_hubs_from_empty (ban : HubAdmission v g) (n f : Nat) (n0 : 0<n)
    (bound : ∀ H : List (HubPlacement v g),∀ i : Fin g,
      (∀ x,hostPinLoad H x≤2*n-1)→
      (H.map HubPlacement.pins).sum<(v-f)*n→(ban H i).length≤f)
    (R : List (HubRequest g))
    (wN : ∀ r∈R,r.2≤n) (sum : (R.map Prod.snd).sum<(v-f)*n) :
    ∃ K,GreedyHubRun ban [] R K ∧ ∀ x,hostPinLoad K x≤2*n-1 :=
  run_hubs_with_admissions ban n f n0 bound [] R (by intro x; change 0≤2*n-1; omega) wN (by simpa using sum)

end BHPT.AtomPrep.PinMerge
