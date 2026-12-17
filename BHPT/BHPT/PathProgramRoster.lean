module
public import BHPT.PathPairedPrePin
public import BHPT.AtomDecompHpath
public import BHPT.AtomDecompPsources

@[expose] public section

/-! The parity deletion is performed *before* allocating hubs. The
retained bare stock pays a strictly positive margin even in rows
outside the scheduled path pool, charged on the original packing. -/
namespace BHPT.AtomPrep.Parity.Program
open Decomp Decomp.Stage PathCase PinMerge Coins Nibble PinSample TerminalMoments AtomDecomposition
variable {g n K w l c v : Nat} {F : Family g} {W : Batch F}

private theorem original_quota (U : AtomDecomposition F K) (i : Fin g) :
    futurePinLoad (U.heavyFirst.map U.request) i=(U i).pinSites.length := by
  let f := fun t : HubRequest g => if t.1=i then t.2 else 0
  let pos := fun s : FamilyAnchorSite F => f (U.request s)
  rw [futurePinLoad,List.map_map]
  change (U.heavyFirst.map pos).sum=_
  rw [Scaffold.same_counts U.heavy_first_perm,hubSites,gatherSites,Tariff.nested]
  refine Eq.trans ?_ (Scaffold.at_one i (fun j => (U j).pinSites.length))
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  rw [List.map_map]
  by_cases e : j=i
  · subst j
    simp only [pos,f,Function.comp_def,request,ite_true,AnchorTopology.pin_sum]
  simp only [pos,f,Function.comp_def,request,ite_eq_right e,DegreeLedger.sum_map_const,
    Nat.zero_mul]


private theorem original_mass (U : AtomDecomposition F K) :
    ((U.heavyFirst.map U.request).map Prod.snd).sum=U.pinMass := by
  rw [List.map_map,Scaffold.same_counts U.heavy_first_perm,hubSites,gatherSites,Tariff.nested,
    pinMass,Orientation.series_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [List.map_map,AnchorTopology.pin_sum]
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



theorem path_pin_mass_floor (S : Program W K w l v) (c : AnchorScale w K v) :
    let k := (baseCut w K v+1)/2
    0<k ∧ v≤(2*hubQuota w K v)*k ∧
      ∀ i x,x∈(S.D i).hubs→k≤((S.D i).pins x).length := by
  let b := baseCut w K v
  let k := (b+1)/2
  intro _
  have pos : 0<k := by have h := c.room; change 8*(hubQuota w K v+1)≤b at h; dsimp [k]; omega
  have ceil : b≤2*k := by dsimp [k]; omega
  refine ⟨pos,Nat.le_trans c.cover (Nat.le_trans (Nat.mul_le_mul_right _ ceil)
    (Nat.le_of_eq (by ac_rfl))),fun i x hx => ?_⟩
  have h := (S.priced i).hubPins x hx
  change b≤2*((S.D i).pins x).length at h
  omega


theorem path_guest (S : Program W K w l (hostOrder n)) (s : NormalStock n F) (i : Fin g) :
    futurePinLoad (S.D.heavyFirst.map S.D.request) i≤n := by
  rw [original_quota]
  have a : (S.plans i).root∈(S.D i).skeleton :=
    (S.plans i).R.skel_of_seed _ _ (List.mem_cons_self ..)
  have b := (S.sound i).tips_and_pins _ a
  have h := s.order i
  have sz : (W.family i).order≤(F i).order := Nat.le.intro (W.rows i).size
  have m := (W.family i).order_eq_size_add_one
  omega

private theorem original_sizes (S : Program W K w l (hostOrder n)) (s : NormalStock n F)
    (sc : AnchorScale w K (hostOrder n)) :
    let k := (baseCut w K (hostOrder n)+1)/2
    0<k ∧ n≤(2*hubQuota w K (hostOrder n))*k ∧
      ∀ r∈S.D.heavyFirst.map S.D.request,k≤r.2 ∧ r.2≤n := by
  intro k
  obtain ⟨k0,cover,floor⟩ := S.path_pin_mass_floor sc
  refine ⟨k0,Nat.le_trans (by unfold hostOrder;omega) cover,?_⟩
  intro r m
  obtain ⟨⟨i,x⟩,mem,rfl⟩ := List.mem_map.mp m
  have orig : x∈(S.D i).hubs := S.D.heavy_first_mem.mp mem
  refine ⟨floor i x orig,?_⟩
  have y := S.path_guest s i
  rw [original_quota,AnchorTopology.pin_sum] at y
  exact Nat.le_trans (nat_le_list_sum_of_mem _ _ (List.mem_map.mpr ⟨x,orig,rfl⟩)) y


theorem path_spare (S : Program W K w l (hostOrder n)) (s : NormalStock n F)
    (c0 : 0<c) (P : (i : Fin g)→BarePacking (F i))
    (stock : hostBudget n≤162*c*bareStock F P) (high : 2≤baseCut w K (hostOrder n)) :
    (((S.D.heavyFirst.map S.D.request).map Prod.snd).sum:Rat)≤
      (1-primaryFloor c)*(n:Rat)*(hostOrder n:Rat) := by
  rw [original_mass]
  have pos : (0:Rat)<1296*(c:Rat) := Rat.mul_pos (by decide) (Rat.natCast_pos.mpr c0)
  have h := S.pin_and_bare s P high
  have t := Rat.natCast_le_natCast.mpr (show S.D.pinMass+bareStock F P≤hostBudget n by omega)
  have d := Rat.natCast_le_natCast.mpr (show hostBudget n≤1296*c*bareStock F P from
    Nat.le_trans stock (Nat.mul_le_mul_right _ (by omega)))
  simp only [hostBudget,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at t d
  have bill := Rat.mul_le_mul_of_nonneg_right d (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  rw [Rat.mul_comm (1296*(c:Rat)),Rat.mul_assoc (bareStock F P:Rat),Rat.mul_inv_cancel _ (Rat.ne_of_gt pos),Rat.mul_one] at bill
  unfold primaryFloor
  simp only [Rat.div_def,Rat.one_mul]
  grind only

theorem path_roster (S : Program W K w l (hostOrder n)) (s : NormalStock n F)
    (n0 : 0<n) (v0 : 0<hostOrder n) (c0 : 0<c) (P : (i : Fin g)→BarePacking (F i))
    (stock : hostBudget n≤162*c*bareStock F P)
    (sc : AnchorScale w K (hostOrder n))
    (q : Nat) (small : 2*hubQuota w K (hostOrder n)+1≤2^(q*(mergeLogDepth (hostOrder n))^5))
    (cut : sourceAdmissionCutoff q 5 (primaryAdmission c)≤hostOrder n) :
    let D := 2*hubQuota w K (hostOrder n)
    ∃ H : List (HubPlacement (hostOrder n) g),
      GreedyHubRun hubAdmissionList [] (S.D.heavyFirst.map S.D.request) H ∧
      (∀ y,hostPinLoad H y≤2*n-1) ∧ (∀ i,guestPinLoad H i≤n) ∧
      (∀ h∈H,hostOrder n≤D*h.pins) ∧
      ∃ B : RosterJointBook H n (admissionLimit D) (primaryMin c) (primaryMax c)
        (rosterLoadProfile H n v0), B.RegularSources := by
  intro D
  obtain ⟨k0,nD,sizes⟩ := S.original_sizes s sc
  obtain ⟨p,u,f,t,_⟩ := primary_floor_ranges c0
  have vpos := Rat.natCast_pos.mpr v0
  have fee := source_admission_from_cutoff q 5 _ f _ D cut (Nat.le_trans (Nat.le_succ _) small)
  have few := Rat.le_trans fee (Rat.mul_le_mul_of_nonneg_right t (Rat.le_of_lt vpos))
  have spare := S.path_spare s c0 P stock (by have h := sc.room;omega)
  obtain ⟨H,run,host,_⟩ := old_hub_placement_of_stock _ _ _ n0 k0 nD v0 _ p _ sizes
    (S.path_guest s) spare few
  have names : (S.D.heavyFirst.map S.D.request)=H.reverse.map (fun h => (h.guest,h.pins)) := by
    simpa only [List.reverse_nil,List.map_nil,List.nil_append] using run.request_chronology.symm
  have guest (i) : guestPinLoad H i≤n := by
    have j := S.path_guest s i
    rw [futurePinLoad,names,List.map_map,List.map_reverse,List.sum_reverse_nat] at j
    exact j
  have low (h) (m : h∈H) : hostOrder n≤D*h.pins := by
    have r : (h.guest,h.pins)∈S.D.heavyFirst.map S.D.request := by
      rw [names]
      exact List.mem_map.mpr ⟨h,List.mem_reverse.mpr m,rfl⟩
    exact Nat.le_trans (S.path_pin_mass_floor sc).2.1
      (Nat.mul_le_mul_left _ (sizes _ r).1)
  refine ⟨H,run,host,guest,low,?_⟩
  rw [names,List.map_map,List.map_reverse,List.sum_reverse_nat] at spare
  have vA : admissionLimit D≤hostOrder n := by
    apply Rat.natCast_le_natCast.mp
    have z := Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt vpos)
    grind only
  have margin : 2*(admissionLimit D:Rat)*(hostOrder n:Rat)⁻¹≤primaryAdmission c := by
    have h := Rat.mul_le_mul_of_nonneg_right fee (Rat.le_of_lt (Rat.inv_pos.mpr vpos))
    rwa [Rat.mul_assoc (primaryAdmission c),Rat.mul_inv_cancel _ (Rat.ne_of_gt vpos),Rat.mul_one] at h
  exact regular_source_all run v0 _ _ _ n0 k0 nD S.D.heavy_first_sorted sizes guest
    host _ (primaryFloor c/4) p u (Rat.mul_pos p (Rat.inv_pos.mpr (by decide))) Rat.le_refl
    spare vA margin


end BHPT.AtomPrep.Parity.Program
