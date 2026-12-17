module
public import BHPT.PhysicalPairedPocket
public import BHPT.AtomRosterJointActual
public import BHPT.AtomHubAdmittedRun
public import BHPT.TerminalNativeTipBook
public import BHPT.TerminalScaffoldUncut
public import BHPT.TerminalNativeAdmission

@[expose] public section

namespace BHPT.AtomPrep.Decomp.Stage
open PinMerge Coins Nibble PinSample TerminalMoments AtomDecomposition
variable {g n K w l c v : Nat} {F : Family g}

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

private theorem original_guest (S : Stage F K w l (hostOrder n)) (s : NormalStock n F) (i : Fin g) :
    futurePinLoad (S.uncut.heavyFirst.map S.uncut.request) i≤n := by
  rw [original_quota]
  have a : (S.plans i).root∈(S.uncut i).skeleton :=
    (S.plans i).R.skel_of_seed _ _ (List.mem_cons_self ..)
  have b := (S.uncut_sound i).tips_and_pins _ a
  have h := s.order i
  have u := (F i).order_eq_size_add_one
  omega

private theorem nat_le_list_sum_of_mem (a : Nat) (R : List Nat) (m : a∈R) : a≤R.sum := by
  induction R with
  | nil => simp at m
  | cons q R ih =>
    rcases List.mem_cons.mp m with eq|mem
    · rw [eq,List.sum_cons]; omega
    · have b := ih mem
      simp only [List.sum_cons]
      omega


private theorem original_sizes (S : Stage F K w l (hostOrder n)) (s : NormalStock n F)
    (sc : AnchorScale w K (hostOrder n)) :
    let k := (baseCut w K (hostOrder n)+1)/2
    0<k ∧ n≤(2*hubQuota w K (hostOrder n))*k ∧
      ∀ r∈S.uncut.heavyFirst.map S.uncut.request,k≤r.2 ∧ r.2≤n := by
  intro k
  obtain ⟨k0,cover,floor⟩ := S.actual_pin_floor S.zeroSkeletonCrop sc
  refine ⟨k0,Nat.le_trans (by unfold hostOrder;omega) cover,?_⟩
  intro r m
  obtain ⟨⟨i,x⟩,mem,rfl⟩ := List.mem_map.mp m
  have orig : x∈(S.uncut i).hubs := S.uncut.heavy_first_mem.mp mem
  refine ⟨floor i x orig,?_⟩
  have y := original_guest S s i
  rw [original_quota,AnchorTopology.pin_sum] at y
  exact Nat.le_trans (nat_le_list_sum_of_mem _ _ (List.mem_map.mpr ⟨x,orig,rfl⟩)) y

def primaryFloor (c : Nat) : Rat := 1/(1296*(c:Rat))

private theorem original_spare (S : Stage F K w l (hostOrder n)) (s : NormalStock n F)
    (n0 : 0<n) (c0 : 0<c) (wC : 1944*c≤w)
    (stock : hostBudget n≤162*c*leafStock F) (large : 2*(648*c)≤hostBudget n) :
    (((S.uncut.heavyFirst.map S.uncut.request).map Prod.snd).sum:Rat)≤
      (1-primaryFloor c)*(n:Rat)*(hostOrder n:Rat) := by
  obtain ⟨C,_,len,_⟩ := S.crop_after s c0 wC stock [] (by simp) _ (terminal_tip_count n c)
  have h := S.pin_and_tips s C
  rw [len,hostBudget] at h
  have p := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_add,Rat.natCast_mul] at p
  have hv : 0<(hostOrder n:Rat) := Rat.natCast_pos.mpr (by unfold hostOrder;omega)
  have den := Rat.mul_pos (Rat.natCast_pos.mpr n0) hv
  have h1 := Rat.mul_le_mul_of_nonneg_right (terminal_tip_fraction n c c0 large) (Rat.le_of_lt den)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt den)] at h1
  rw [original_mass,primaryFloor]
  grind only


def primaryAdmission (c : Nat) := (primaryFloor c/4/2)*(primaryFloor c/2)
def primaryMin (c : Nat) := primaryFloor c*(primaryFloor c/4)/2
def primaryMax (c : Nat) := 1+16/primaryFloor c

theorem primary_floor_ranges (c0 : 0<c) :
    0<primaryFloor c ∧ primaryFloor c≤1 ∧
    0<primaryAdmission c ∧ primaryAdmission c≤primaryFloor c ∧
    0<primaryMin c ∧ primaryMin c≤1 ∧ 1≤primaryMax c := by
  have a : (1:Rat)≤(c:Rat) := by exact_mod_cast c0
  have d : (0:Rat)<1296*(c:Rat) := by grind only
  have q : (0:Rat)<primaryFloor c := Rat.mul_pos (by decide) (Rat.inv_pos.mpr d)
  have u : primaryFloor c≤1 := by
    apply Rat.le_of_mul_le_mul_right _ d
    rw [primaryFloor,Rat.div_mul_cancel (Rat.ne_of_gt d)]
    grind only
  have p := Rat.mul_pos q q
  have r := Rat.mul_le_mul_of_nonneg_left u (Rat.le_of_lt q)
  have i := Rat.inv_pos.mpr q
  refine ⟨q,u,?_⟩
  unfold primaryAdmission primaryMin primaryMax
  simp only [Rat.div_def]
  grind only

theorem original_roster (S : Stage F K w l (hostOrder n)) (s : NormalStock n F)
    (n0 : 0<n) (v0 : 0<hostOrder n) (c0 : 0<c) (wC : 1944*c≤w)
    (stock : hostBudget n≤162*c*leafStock F) (large : 2*(648*c)≤hostBudget n)
    (sc : AnchorScale w K (hostOrder n))
    (q : Nat) (small : 2*hubQuota w K (hostOrder n)+1≤2^(q*(mergeLogDepth (hostOrder n))^5))
    (cut : sourceAdmissionCutoff q 5 (primaryAdmission c)≤hostOrder n) :
    let D := 2*hubQuota w K (hostOrder n)
    ∃ H : List (HubPlacement (hostOrder n) g),
      GreedyHubRun hubAdmissionList [] (S.uncut.heavyFirst.map S.uncut.request) H ∧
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
  have spare := S.original_spare s n0 c0 wC stock large
  obtain ⟨H,run,host,_⟩ := old_hub_placement_of_stock _ _ _ n0 k0 nD v0 _ p _ sizes
    (S.original_guest s) spare few
  have names : (S.uncut.heavyFirst.map S.uncut.request)=H.reverse.map (fun h => (h.guest,h.pins)) := by
    simpa only [List.reverse_nil,List.map_nil,List.nil_append] using run.request_chronology.symm
  have guest (i) : guestPinLoad H i≤n := by
    have j := S.original_guest s i
    rw [futurePinLoad,names,List.map_map,List.map_reverse,List.sum_reverse_nat] at j
    exact j
  have low (h) (m : h∈H) : hostOrder n≤D*h.pins := by
    have r : (h.guest,h.pins)∈S.uncut.heavyFirst.map S.uncut.request := by
      rw [names]
      exact List.mem_map.mpr ⟨h,List.mem_reverse.mpr m,rfl⟩
    exact Nat.le_trans (S.actual_pin_floor S.zeroSkeletonCrop sc).2.1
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
  exact regular_source_all run v0 _ _ _ n0 k0 nD S.uncut.heavy_first_sorted sizes guest
    host _ (primaryFloor c/4) p u (Rat.mul_pos p (Rat.inv_pos.mpr (by decide))) Rat.le_refl
    spare vA margin

end BHPT.AtomPrep.Decomp.Stage
