module
public import BHPT.TerminalNativeDegreeBank

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Binary Coins Nibble PinColor
variable {v g : Nat}

/-- Replay the chosen chronology, including its actual tie breaks.
No second roster is selected. -/
theorem GreedyHubRun.replay_host_cap {H U : List (HubPlacement v g)} {R : List (HubRequest g)}
    (W : GreedyHubRun hubAdmissionList H R U)
    (n k D : Nat) (n0 : 0<n) (k0 : 0<k) (nD : n≤D*k)
    (floor : ∀ h∈H,k≤h.pins)
    (cap : ∀ x,hostPinLoad H x≤2*n-1)
    (rSizes : ∀ r∈R,k≤r.2 ∧ r.2≤n)
    (guest : ∀ i,guestPinLoad H i+futurePinLoad R i≤n)
    (room : (H.map HubPlacement.pins).sum+(R.map Prod.snd).sum<(v-admissionLimit D)*n) :
    (∀ x,hostPinLoad U x≤2*n-1) ∧ (∀ h∈U,k≤h.pins) := by
  induction W with
  | done => exact ⟨cap,floor⟩
  | @place H r R h Z hg hp allowed least rest ih =>
    have gNow (i : Fin g) : guestPinLoad H i≤n := by
      have m := guest i
      omega
    obtain ⟨a,b⟩ := hub_degree_from_prefix H n k D k0 nD floor cap gNow
    have banned : (hubAdmissionList H r.1).length≤admissionLimit D :=
      hub_admission_size H r.1 D (2*D) a b
    have next : (H.map HubPlacement.pins).sum<(v-(hubAdmissionList H r.1).length)*n := by
      have r₁ : (H.map HubPlacement.pins).sum<(v-admissionLimit D)*n := by omega
      exact Nat.lt_of_lt_of_le r₁ (Nat.mul_le_mul_right n (by omega))
    have sum : ((List.finRange v).map (hostPinLoad H)).sum<
        (v-(hubAdmissionList H r.1).length)*((n-1)+1) := by
      rwa [host_load_total,show n-1+1=n by omega]
    obtain ⟨y,ok,lc,_⟩ := choose_hub_minimum (hostPinLoad H) (hubAdmissionList H r.1) (n-1) sum
    have hl := Nat.le_trans (least y ok) lc
    obtain ⟨r0,rN⟩ := rSizes r (List.mem_cons_self ..)
    have l (x : HubPlacement v g) (m : x∈h::H) : k≤x.pins := by
      rcases List.mem_cons.mp m with rfl|m
      · exact hp ▸ r0
      · exact floor x m
    have step (x : Fin v) : hostPinLoad (h::H) x≤2*n-1 := by
      rw [host_load_push]
      by_cases eq : h.site=x
      · simp only [eq,ite_true]
        rw [eq] at hl
        rw [hp]
        omega
      · simpa only [eq,ite_false,Nat.add_zero] using cap x
    have gs (i : Fin g) : guestPinLoad (h::H) i+futurePinLoad R i≤n := by
      rw [guest_budget_push H R r h hg hp]
      exact guest i
    have cost : ((h::H).map HubPlacement.pins).sum+(R.map Prod.snd).sum<(v-admissionLimit D)*n := by
      simp only [List.map_cons,List.sum_cons,hp] at room ⊢
      omega
    exact ih l step (fun r hr => rSizes r (List.mem_cons_of_mem _ hr)) gs cost

end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge PinColor TerminalMoments
variable {g v K : Nat} {F : Family g} {U : AtomDecomposition F K}
variable (X : U.Scaffold v)

theorem future_load_is_actual (i : Fin g) :
    futurePinLoad (U.heavyFirst.map U.request) i=guestPinLoad X.hub i := by
  rw [X.hub_names]
  unfold futurePinLoad guestPinLoad
  rw [List.map_map,List.map_reverse,List.sum_reverse_nat]
  rfl

private theorem nat_le_list_sum_of_mem (a : Nat) (R : List Nat) (m : a∈R) : a≤R.sum := by
  induction R with
  | nil => simp at m
  | cons q R ih =>
    rcases List.mem_cons.mp m with eq|mem
    · rw [eq,List.sum_cons]; omega
    · have b := ih mem
      simp only [List.sum_cons]
      omega

include X in
theorem actual_request_sizes {n k : Nat} (size : ∀ i,(F i).order≤n+1)
    (floor : ∀ i x,x∈(U i).hubs→k≤((U i).pins x).length) :
    ∀ r∈U.heavyFirst.map U.request,k≤r.2 ∧ r.2≤n := by
  intro r m
  obtain ⟨⟨i,x⟩,mem,rfl⟩ := List.mem_map.mp m
  have orig : x∈(U i).hubs := U.heavy_first_mem.mp mem
  refine ⟨floor i x orig,?_⟩
  have y := X.guest_pin_budget size i
  rw [X.quota] at y
  change ((U i).pins x).length≤n
  rw [List.length_flatMap] at y
  have p : ((U i).pins x).length∈(U i).hubs.map (fun p=>((U i).pins p).length) :=
    List.mem_map.mpr ⟨x,orig,rfl⟩
  exact Nat.le_trans (nat_le_list_sum_of_mem _ _ p) y

/-- The actual scaffold has the source-paper host cap. The
admission budget is a source count, not a count of choices
silently introduced after the geometry was fixed. -/
theorem cap_from_original_source {n k D : Nat} (n0 : 0<n) (k0 : 0<k) (nD : n≤D*k)
    (size : ∀ i,(F i).order≤n+1)
    (floor : ∀ i x,x∈(U i).hubs→k≤((U i).pins x).length)
    (room : (X.hub.map HubPlacement.pins).sum<(v-admissionLimit D)*n) :
    (∀ y,hostPinLoad X.hub y≤2*n-1) ∧ (∀ h∈X.hub,k≤h.pins) := by
  have exactMass := X.hubRun.exact_mass hubAdmissionList
  rw [exactMass] at room
  exact X.hubRun.replay_host_cap n k D n0 k0 nD (by simp)
    (by intro y; exact Nat.zero_le _)
    (X.actual_request_sizes size floor)
    (by intro i; rw [X.future_load_is_actual]; simpa only [guestPinLoad,List.map_nil,List.sum_nil,Nat.zero_add] using X.guest_pin_budget size i) room


private theorem guest_mass_total (H : List (HubPlacement v g)) :
    Series (guestPinLoad H)=(H.map HubPlacement.pins).sum := by
  induction H with
  | nil => rw [Orientation.series_map]; change ((List.finRange g).map (fun _ => (0:Nat))).sum=0; rw [DegreeLedger.sum_map_const,Nat.zero_mul]
  | cons h H ih =>
    rw [Orientation.series_map] at ih ⊢
    change ((List.finRange g).map (fun i => (if h.guest=i then h.pins else 0)+guestPinLoad H i)).sum=_
    rw [Graph.sum_map_add,ih,List.map_cons,List.sum_cons]
    have p : (fun i : Fin g => if h.guest=i then h.pins else 0)=
        (fun i => if i=h.guest then h.pins else 0) := by funext i; simp [eq_comm]
    rw [p,Scaffold.at_one]

/-- Literal old-pin mass and the named terminal leaves consume
disjoint original vertex stock, allowing for the one root per
guest that is not an edge. -/
theorem pin_terminal_stock {D : AtomDecomposition F K} (fresh : D.Sound) (same : D.Recrop U) :
    (X.hub.map HubPlacement.pins).sum+D.idList.length≤totalEdges F := by
  have row (i : Fin g) : guestPinLoad X.hub i+(D i).terminal.length≤(F i).size := by
    have unit := (F i).order_eq_size_add_one
    have measure := X.seat_count fresh same i
    by_cases nz : (U i).skeleton≠[]
    · obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ nz
      have p := List.length_pos_of_mem m
      omega
    · have z : (U i).skeleton=[] := Classical.byContradiction (fun h => nz h)
      have hub : (U i).hubs=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro h m
        have p := (X.valid i).hubsInside m
        rw [z] at p
        exact List.not_mem_nil p
      have q := X.quota i
      rw [hub,List.flatMap_nil,List.length_nil] at q
      rw [q,Nat.zero_add]
      by_cases term : (D i).terminal=[]
      · rw [term,List.length_nil]; exact Nat.zero_le _
      · obtain ⟨t,tm⟩ := List.exists_mem_of_ne_nil _ term
        let r := (D i).parent t
        have nd : (r::(D i).terminal).Nodup :=
          List.nodup_cons.mpr ⟨(fresh i).parentActive t tm,(fresh i).terminalsDistinct⟩
        have H := nd.length_le_of_subset (l₂:=List.finRange (F i).order)
          (fun _ _ => List.mem_finRange _)
        rw [List.length_cons,List.length_finRange] at H
        omega
  unfold totalEdges
  rw [←guest_mass_total,D.idList_length fresh,←series_add]
  simp only [Orientation.series_map]
  exact DegreeLedger.sum_map_le _ _ _ (fun i _=> row i)

/-- The terminal stock gives the strict spare-name fraction in
the source greedy argument, on the same native roster. -/
theorem cap_from_named_terminals {D : AtomDecomposition F K} (fresh : D.Sound) (same : D.Recrop U)
    {n k A : Nat} (fit : Fits n F) (order : v=hostOrder n)
    (n0 : 0<n) (k0 : 0<k) (nA : n≤A*k)
    (floor : ∀ i x,x∈(U i).hubs→k≤((U i).pins x).length)
    (theta : Rat) (theta0 : 0<theta)
    (amount : (D.idList.length:Rat)≥theta*(n:Rat)*(v:Rat))
    (few : 2*(admissionLimit A:Rat)≤theta*(v:Rat)) :
    (∀ y,hostPinLoad X.hub y≤2*n-1) ∧ (∀ h∈X.hub,k≤h.pins) := by
  have v0 : 0<v := by rw [order]; unfold hostOrder; omega
  have booked := Nat.le_trans (X.pin_terminal_stock fresh same) fit.2
  have whole := Rat.natCast_le_natCast.mpr booked
  rw [hostBudget,←order,Rat.natCast_add,Rat.natCast_mul] at whole
  have r := Rat.mul_pos theta0 (Rat.natCast_pos.mpr v0)
  have strict : (admissionLimit A:Rat)<theta*(v:Rat) := by
    have a := Rat.natCast_nonneg (a:=admissionLimit A)
    grind
  have aN := Rat.mul_lt_mul_of_pos_right strict (Rat.natCast_pos.mpr n0)
  have ap : (admissionLimit A*(n:Nat):Nat)<v*n := by
    apply Rat.natCast_lt_natCast.mp
    simp only [Rat.natCast_mul]
    have z := Rat.natCast_nonneg (a:=(X.hub.map HubPlacement.pins).sum)
    grind
  have leV : admissionLimit A≤v := by
    apply Nat.le_of_mul_le_mul_right _ n0
    exact Nat.le_of_lt ap
  have cast : (↑(v-admissionLimit A):Rat)=(v:Rat)-(admissionLimit A:Rat) := by
    have t := Rat.natCast_add (v-admissionLimit A) (admissionLimit A)
    rw [Nat.sub_add_cancel leV] at t
    grind
  have stock : (X.hub.map HubPlacement.pins).sum<(v-admissionLimit A)*n := by
    apply Rat.natCast_lt_natCast.mp
    rw [Rat.natCast_mul,cast]
    grind
  exact X.cap_from_original_source n0 k0 nA
    (fun i => by rw [(F i).order_eq_size_add_one]; exact Nat.add_le_add_right (fit.1 i) 1)
    floor stock

end BHPT.AtomPrep.AtomDecomposition.Scaffold
