module
public import BHPT.AtomHubAdmissions

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

variable {v g : Nat}

def admissionLimit (D : Nat) : Nat := D+D*(2*D*D)

/-- Actual greedy hub placement with all co-occurrence
prohibitions and their measured per-guest and per-host load
budgets checked through the whole history. -/
theorem qualified_greedy_hubs (n k D : Nat) (n0 : 0<n) (k0 : 0<k) (nD : n≤D*k)
    (H : List (HubPlacement v g)) (R : List (HubRequest g))
    (floor : ∀ h∈H,k≤h.pins)
    (cap : ∀ x,hostPinLoad H x≤2*n-1)
    (rSizes : ∀ r∈R,k≤r.2 ∧ r.2≤n)
    (guest : ∀ i,guestPinLoad H i+futurePinLoad R i≤n)
    (room : (H.map HubPlacement.pins).sum+(R.map Prod.snd).sum<(v-admissionLimit D)*n) :
    ∃ K,GreedyHubRun hubAdmissionList H R K ∧
      (∀ x,hostPinLoad K x≤2*n-1) ∧ (∀ i,guestPinLoad K i≤n) ∧ (∀ h∈K,k≤h.pins) := by
  induction R generalizing H with
  | nil =>
    refine ⟨H,.done,cap,fun i => ?_,floor⟩
    have h := guest i
    change guestPinLoad H i+0≤n at h
    simpa only [Nat.add_zero] using h
  | cons r R ih =>
    have gNow : ∀ i,guestPinLoad H i≤n := by
      intro i
      have z := guest i
      omega
    obtain ⟨a,b⟩ := hub_degree_from_prefix H n k D k0 nD floor cap gNow
    have banned : (hubAdmissionList H r.1).length≤admissionLimit D :=
      hub_admission_size H r.1 D (2*D) a b
    have before : (H.map HubPlacement.pins).sum<(v-admissionLimit D)*n := by omega
    have omitSites : v-admissionLimit D≤v-(hubAdmissionList H r.1).length := by omega
    have here : (H.map HubPlacement.pins).sum<(v-(hubAdmissionList H r.1).length)*n :=
      Nat.lt_of_lt_of_le before (Nat.mul_le_mul_right n omitSites)
    have ⟨r0,rN⟩ := rSizes r (List.mem_cons_self ..)
    obtain ⟨h,hi,hp,allowed,least,step⟩ :=
      insert_actual_hub H r.1 r.2 n (hubAdmissionList H r.1) n0 rN cap here
    have l (a : HubPlacement v g) (m : a∈h::H) : k≤a.pins := by
      rcases List.mem_cons.mp m with rfl|m
      · exact hp ▸ r0
      · exact floor a m
    have g : ∀ i,guestPinLoad (h::H) i+futurePinLoad R i≤n := by
      intro j
      rw [guest_budget_push H R r h hi hp]
      exact guest j
    have hroom : ((h::H).map HubPlacement.pins).sum+(R.map Prod.snd).sum<(v-admissionLimit D)*n := by
      simp only [List.map_cons,List.sum_cons,hp] at room ⊢
      omega
    obtain ⟨K,q,load,g,f⟩ := ih (h::H) l step (fun u hu => rSizes u (List.mem_cons_of_mem _ hu)) g hroom
    exact ⟨K,.place hi hp allowed least q,load,g,f⟩

theorem guest_sites_insert (H : List (HubPlacement v g)) (h : HubPlacement v g)
    (i : Fin g) (x : Fin v) :
    x∈guestSites (h::H) i ↔ (h.guest=i ∧ x=h.site) ∨ x∈guestSites H i := by
  unfold guestSites
  by_cases q : h.guest=i
  · simp [q]
  · simp [q]

def UniqueGuestPairs (H : List (HubPlacement v g)) : Prop :=
  ∀ i j : Fin g,∀ x y : Fin v,i≠j→x≠y→
    x∈guestSites H i→y∈guestSites H i→x∈guestSites H j→y∈guestSites H j→False

private theorem new_guest_pair (H : List (HubPlacement v g)) (h : HubPlacement v g)
    (i : Fin g) (x y : Fin v) (xy : x≠y)
    (xA : x∈guestSites (h::H) i) (yA : y∈guestSites (h::H) i)
    (notOld : ¬(x∈guestSites H i ∧ y∈guestSites H i)) :
    h.guest=i ∧ ((x=h.site ∧ y∈guestSites H i)∨(y=h.site ∧ x∈guestSites H i)) := by
  rcases (guest_sites_insert H h i x).mp xA with ⟨ix,xNew⟩|xo
  · rcases (guest_sites_insert H h i y).mp yA with ⟨iy,yNew⟩|yo
    · exact False.elim (xy (xNew.trans yNew.symm))
    · exact ⟨ix,.inl ⟨xNew,yo⟩⟩
  · rcases (guest_sites_insert H h i y).mp yA with ⟨iy,yNew⟩|yo
    · exact ⟨iy,.inr ⟨yNew,xo⟩⟩
    · exact False.elim (notOld ⟨xo,yo⟩)

theorem hub_admission_preserves_unique_pairs (H : List (HubPlacement v g)) (h : HubPlacement v g)
    (old : UniqueGuestPairs H) (admitted : h.site∉hubAdmissionList H h.guest) :
    UniqueGuestPairs (h::H) := by
  classical
  have avoid := (admits_then_distinct H h.guest h.site admitted).2
  have never (i j : Fin g) (x y : Fin v) (ij : i≠j) (xy : x≠y)
      (xA : x∈guestSites (h::H) i) (yA : y∈guestSites (h::H) i)
      (xB : x∈guestSites (h::H) j) (yB : y∈guestSites (h::H) j)
      (broken : ¬(x∈guestSites H i ∧ y∈guestSites H i)) : False := by
    obtain ⟨gi,turn⟩ := new_guest_pair H h i x y xy xA yA broken
    have gj : h.guest≠j := fun e => ij (gi.symm.trans e)
    have xJ : x∈guestSites H j := ((guest_sites_insert H h j x).mp xB).elim
      (fun g => False.elim (gj g.1)) id
    have yJ : y∈guestSites H j := ((guest_sites_insert H h j y).mp yB).elim
      (fun g => False.elim (gj g.1)) id
    rcases turn with ⟨xs,yo⟩|⟨ys,xo⟩
    · exact avoid y (gi.symm ▸ yo) j yJ (xs ▸ xJ)
    · exact avoid x (gi.symm ▸ xo) j xJ (ys ▸ yJ)
  intro i j x y ij xy xa ya xb yb
  by_cases A : x∈guestSites H i ∧ y∈guestSites H i
  · by_cases B : x∈guestSites H j ∧ y∈guestSites H j
    · exact old i j x y ij xy A.1 A.2 B.1 B.2
    · exact never j i x y (Ne.symm ij) xy xb yb xa ya B
  · exact never i j x y ij xy xa ya xb yb A

theorem GreedyHubRun.unique_pairs {H K : List (HubPlacement v g)} {R : List (HubRequest g)}
    (run : GreedyHubRun hubAdmissionList H R K) (old : UniqueGuestPairs H) : UniqueGuestPairs K := by
  induction run with
  | done => exact old
  | place hg hp allowed least rest ih =>
    apply ih
    apply hub_admission_preserves_unique_pairs _ _ old
    simpa only [hg] using allowed

/-- Old hubs of the actual normalized bulk input can be placed
with the stated host cap and no repeated unordered co-guest
physical pair. The loss of possible names is paid against the
strict nonhub edge fraction, not charged as spent host edges. -/
theorem old_hub_placement_of_stock (n k D : Nat) (n0 : 0<n) (k0 : 0<k) (nD : n≤D*k)
    (v0 : 0<v) (δ : Rat) (δ0 : 0<δ)
    (R : List (HubRequest g)) (pins : ∀ r∈R,k≤r.2 ∧ r.2≤n)
    (guests : ∀ i,futurePinLoad R i≤n)
    (mass : ((R.map Prod.snd).sum:Rat)≤(1-δ)*(n:Rat)*(v:Rat))
    (fewer : 2*(admissionLimit D:Rat)≤δ*(v:Rat)) :
    ∃ H : List (HubPlacement v g),GreedyHubRun hubAdmissionList [] R H ∧
      (∀ x,hostPinLoad H x≤2*n-1) ∧ UniqueGuestPairs H := by
  have nv : 0<(n:Rat) := Rat.natCast_pos.mpr n0
  have vv : 0<(v:Rat) := Rat.natCast_pos.mpr v0
  have strict : (admissionLimit D:Rat)<δ*(v:Rat) := by
    have f0 : 0≤(admissionLimit D:Rat) := Rat.natCast_nonneg
    have g := Rat.mul_pos δ0 vv
    grind
  have strictV : (admissionLimit D:Rat)<(v:Rat) := by
    have pos : 0≤((R.map Prod.snd).sum:Rat) := Rat.natCast_nonneg
    have base : 0≤(1-δ)*(n:Rat)*(v:Rat) := Rat.le_trans pos mass
    have pro := Rat.mul_pos nv vv
    have delta : δ≤1 := by
      have a : 0≤(1-δ)*((n:Rat)*(v:Rat)) := by rwa [Rat.mul_assoc] at base
      have h : (0:Rat)*((n:Rat)*(v:Rat))≤(1-δ)*((n:Rat)*(v:Rat)) := by
        rw [Rat.zero_mul]
        exact a
      have b : 0≤1-δ := Rat.le_of_mul_le_mul_right h pro
      grind
    have dv := Rat.mul_le_mul_of_nonneg_right delta (Rat.le_of_lt vv)
    rw [Rat.one_mul] at dv
    grind
  have fLe : admissionLimit D≤v := Rat.natCast_le_natCast.mp (Rat.le_of_lt strictV)
  have room : (R.map Prod.snd).sum<(v-admissionLimit D)*n := by
    have frac := Rat.mul_lt_mul_of_pos_right strict nv
    have e : ((v-admissionLimit D:Nat):Rat)=(v:Rat)-(admissionLimit D:Rat) := by
      have t := Rat.natCast_add (v-admissionLimit D) (admissionLimit D)
      rw [Nat.sub_add_cancel fLe] at t
      grind
    apply Rat.natCast_lt_natCast.mp
    rw [Rat.natCast_mul,e]
    grind
  obtain ⟨H,h,cap,_,_⟩ := qualified_greedy_hubs n k D n0 k0 nD [] R
    (by simp) (by intro x; change 0≤2*n-1; omega) pins
    (by intro i; simpa [guestPinLoad] using guests i) (by simpa using room)
  exact ⟨H,h,cap,h.unique_pairs (by simp [UniqueGuestPairs,guestSites])⟩

end BHPT.AtomPrep.PinMerge
