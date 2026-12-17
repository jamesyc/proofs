module
public import BHPT.PhysicalDualSkeleton

@[expose] public section

/-! Simultaneous, not separate, scaffold realization. Forgetting
the second bill preserves the exact old chronological witness. -/
namespace BHPT.AtomPrep.Decomp.Stage
open Coins PinMerge FamilyAnchorState AtomDecomposition
variable {v g K w l : Nat} {F : Family g} (S : Stage F K w l v)
variable (X : S.uncut.Scaffold v) (hist : SkeletalHistory v g 2) (fees : ChargeRow F)

private theorem dual_sites :
    ((hist.map (fun p => addSkeleton [] p.1.guest p.2)).flatten).map HubPlacement.site=
      hist.map Prod.snd := by
  induction hist with
  | nil => rfl
  | cons a hist ih =>
    simp only [List.map_cons,List.flatten_cons,addSkeleton,List.cons_append,List.nil_append]
    simp only [addSkeleton] at ih ⊢
    exact congrArg (List.cons a.2) ih

private theorem dual_bill_label
    (chron : X.skel=(hist.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse)
    (k : Nat) (hk : k<S.uncut.nonhubSites.length) (hp : k<hist.length) :
    let a := S.uncut.nonhubSites[k]
    X.label a.1 a.2=hist[k].2 := by
  intro a
  have h : a∈S.uncut.nonhubSites := List.getElem_mem ..
  have nd : S.uncut.nonhubSites.Nodup := by
    apply S.uncut.gather_sites_nd
    intro i
    exact List.Pairwise.filter _ (List.nodup_append.mp ((X.valid i).old_nodup _)).1
  have cnt : Alignment.index (L:=S.uncut.nonhubSites) ⟨a,h⟩=⟨k,hk⟩ :=
    Fin.ext (nd.idxOf_getElem _ hk)
  have ord : X.skel.reverse.map HubPlacement.site=hist.map Prod.snd := by
    rw [chron,List.reverse_reverse,dual_sites]
  have p := List.getElem_of_eq ord (i:=k) (by rw [List.length_map,←X.skel_len];exact hk)
  rw [List.getElem_map,List.getElem_map] at p
  apply Eq.trans (X.label_nonhub (S.uncut.nonhub_sites_mem.mp h))
  change (X.nonhubAt ⟨a,h⟩).site=hist[k].2
  unfold Scaffold.nonhubAt Alignment.take
  rw [cnt]
  exact p

theorem skeleton_extra_exact
    (bills : hist.map Prod.fst=S.doubleBills fees)
    (chron : X.skel=(hist.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse) (z : Fin v) :
    X.oldPaid fees [z] = labelMultiplicity (hist.charge 1) z := by
  unfold Scaffold.oldPaid labelMultiplicity SkeletalHistory.charge
  rw [List.countP_flatMap]
  apply congrArg List.sum
  unfold doubleBills at bills
  have lengths : hist.length=S.uncut.nonhubSites.length := by
    simpa only [List.length_map] using congrArg List.length bills
  refine List.ext_getElem (by rw [List.length_map,List.length_map,lengths]) ?_
  intro k h h'
  have hk : k<S.uncut.nonhubSites.length := by rwa [List.length_map] at h
  have hp : k<hist.length := by rwa [List.length_map] at h'
  have first := List.getElem_of_eq bills (i:=k) (by rw [List.length_map];exact hp)
  rw [List.getElem_map,List.getElem_map] at first
  have q := S.dual_bill_label X hist chron k hk hp
  let a := S.uncut.nonhubSites[k]
  rw [List.getElem_map,List.getElem_map]
  change X.label a.1 a.2=hist[k].2 at q
  change hist[k].1=⟨a.1,fun j => if j=0 then K*(F a.1).graph.degree a.2 else sitePrice fees a⟩ at first
  change (if X.label a.1 a.2∈[z] then sitePrice fees a else 0)=
    (List.replicate (hist[k].1.weight 1) hist[k].2).countP _
  by_cases m : hist[k].2=z <;>
    simp [q,first,List.countP_replicate,m]

private theorem cast_double_env {H : List (HubPlacement v g)}
    {L R : List (Fin g)} (e : L=R) (P : SkeletonPlan H R) :
    (e.symm ▸ P : SkeletonPlan H L).env=P.env := by
  subst R
  rfl

private theorem cast_double_run {H : List (HubPlacement v g)}
    {L R : List (Fin g)} (e : L=R) (P : SkeletonPlan H R) {B}
    (run : SkeletonRun (e.symm ▸ P) L [] B) : SkeletonRun P R [] B := by
  subst R
  exact run

/-- Regroup literal owner-degree weights retained by the original
positive-skeleton history. This is one actual O(v/w) host bound. -/
theorem nonhub_double_place {H : List (HubPlacement v g)}
    (P : SkeletonPlan H (S.uncut.nonhubSites.map Sigma.fst))
    (modest : S.uncut.Modest fees (24*v))
    (env : P.env≤2) (w0 : 0<w) (hosts : g≤2*v) (large : skeletonWeightOrder 1 2≤v)
    (A : AnchorScale w K v) (logs : K*w≤logPower v) :
    ∃ B,∃ hist : SkeletalHistory v g 2,
      SkeletonRun P (S.uncut.nonhubSites.map Sigma.fst) [] B ∧
      hist.map Prod.fst=S.doubleBills fees ∧
      B=(hist.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse ∧
      (∀ y,labelMultiplicity (hist.charge 1) y≤2329*v) ∧
      ∀ y,(labelMultiplicity (hist.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1 := by
  have v0 := Nat.lt_of_lt_of_le (skeleton_weight_order_positive 1 2) large
  let R : SkeletonPlan H ((S.doubleBills fees).map SkeletonBill.guest) :=
    (S.double_order fees).symm ▸ P
  have er : R.env≤(2:Rat) := by
    have eq : R.env=P.env := cast_double_env (S.double_order fees) P
    rwa [eq]
  let W := S.doublePlan fees R er large modest
  obtain ⟨B,hist,tr,align,rev,charge⟩ := W.complete v0
  have tr' : SkeletonRun P (S.uncut.nonhubSites.map Sigma.fst) [] B :=
    cast_double_run (S.double_order fees) P tr
  have wR : 0<(w:Rat) := Rat.natCast_pos.mpr w0
  have c := Nat.le_trans (S.nonhub_bill_total 0) (Nat.mul_le_mul_right v hosts)
  have lr := Rat.natCast_le_natCast.mpr c
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at lr
  have total : (totalBills S.nonhubDegreeBills 0:Rat)≤(1/(8*(w:Rat)))*(v:Rat)^2 := by
    have wp : 0<8*(w:Rat) := Rat.mul_pos (by decide) wR
    apply Rat.le_of_mul_le_mul_right _ wp
    have inv := Rat.mul_inv_cancel _ (Rat.ne_of_gt wp)
    have re : (1/(8*(w:Rat)))*(v:Rat)^2*(8*(w:Rat))=(v:Rat)*(v:Rat) := by
      calc
        _ = ((8*(w:Rat))*(8*(w:Rat))⁻¹)*((v:Rat)*(v:Rat)) := by
          simp only [Rat.div_def,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
          rw [Rat.mul_comm _ (8*(w:Rat)),←Rat.mul_assoc]
        _ = _ := by rw [inv,Rat.one_mul]
    rw [re]
    apply Rat.le_of_mul_le_mul_right _ (show 0<(2:Rat) by decide)
    grind
  have capBound := skeleton_weight_cap_upper v 1 2 (totalBills S.nonhubDegreeBills 0) large _ total
  have hi := Nat.le_trans (Nat.mul_le_mul_left (topCut w K v) logs) A.sparse
  have hr := Rat.natCast_le_natCast.mpr hi
  simp only [Rat.natCast_mul] at hr
  have peak : ((K*topCut w K v:Nat):Rat)≤(v:Rat)/(w:Rat) := by
    apply Rat.le_of_mul_le_mul_right _ wR
    rw [Rat.div_mul_cancel (Rat.ne_of_gt wR),Rat.natCast_mul]
    grind
  have extra (y) : labelMultiplicity (hist.charge 1) y≤2329*v :=
    Nat.le_trans (charge 1 y) (S.extra_cap fees modest hosts large)
  refine ⟨B,hist,tr',align,rev,extra,fun y=>?_⟩
  have b := Rat.natCast_le_natCast.mpr (charge 0 y)
  change (labelMultiplicity (hist.charge 0) y:Rat)≤
    ((skeletonWeightCap v 1 2 (totalBills (S.doubleBills fees) 0)+K*topCut w K v:Nat):Rat) at b
  rw [S.double_base fees,Rat.natCast_add] at b
  refine Rat.le_trans b ?_
  have capCoe : (skeletonWeightOrder 1 2:Rat)=24 := by decide
  rw [capCoe] at capBound
  simp only [Rat.div_def,Rat.one_mul,Rat.inv_mul_rev] at capBound peak ⊢
  have z : (2:Rat)*24*(8:Rat)⁻¹=6 := by decide +kernel
  grind


variable {n E : Nat}

/-- Weight caps hold on the same old skeleton that supplies the
native pin/paint geometry. The history uses the literal original
source order, so it accounts for multiple old sites of one guest. -/
theorem terminal_place_double_uncut (S : Stage F K w l v)
    (extra : ChargeRow F) (modest : S.uncut.Modest extra (24*v))
    {H : List (HubPlacement v g)} {a M : Rat} {L : LoadProfile v}
    (hub : GreedyHubRun hubAdmissionList [] (S.uncut.heavyFirst.map S.uncut.request) H)
    (J : RosterJointBook H n E a M L) (a0 : 0≤a) (hosts : g≤2*v)
    (q t d : Nat) (q0 : 0<q) (w0 : 0<w)
    (Psmall : 2*hubQuota w K v+1≤2^(q*(mergeLogDepth v)^5))
    (tSmall : t≤q*(mergeLogDepth v)^5) (dSmall : d+1≤q*(mergeLogDepth v)^5)
    (Esmall : E≤admissionLimit (2*hubQuota w K v))
    (low : ∀ h∈H,v≤(2*hubQuota w K v)*h.pins)
    (cap : ∀ y,hostPinLoad H y≤v) (guest : ∀ i,guestPinLoad H i≤v)
    (cut : skeletonMassCutoff (terminalScaffoldCoefficient q) 10 2≤v)
    (large : max (skeletonWeightOrder 1 2) (2^(K*w))≤v)
    (paid : AnchorScale w K v) :
    ∃ X : S.uncut.Scaffold v, ∃ hist : SkeletalHistory v g 1,
      X.hub=H ∧ X.bound.radius=4*(t*(d+1))+2 ∧
      hist.map Prod.fst=S.nonhubDegreeBills ∧
      X.skel=(hist.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse ∧
      (∀ y,(labelMultiplicity (hist.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1) ∧
      (∀ y,X.oldPaid extra [y]≤2329*v) ∧
      let z := terminalScaffoldCoefficient q*(mergeLogDepth v)^10
      X.bound.fixedDegree+1≤2^z ∧ X.bound.perGuest+1≤2^z ∧
        X.bound.cap+1≤2^z ∧ X.bound.radius≤z := by
  have big := Nat.le_trans (Nat.le_max_left ..) large
  have v8 : 8≤v := Nat.le_trans (by decide : 8≤skeletonWeightOrder 1 2) big
  have v0 : 0<v := by omega
  have deg := roster_degree_from_scaled_piles H v0 _ low cap guest
  obtain ⟨D,cp,r,Eroom,Esize⟩ := terminal_scaffold_geometry_from_merge v w K E t d q q0 Psmall tSmall dSmall Esmall
  have f : skeletonPerGuest v w K+1≤2^(terminalScaffoldCoefficient q*(mergeLogDepth v)^10) := by omega
  obtain ⟨P,pR,pC,pD,pF,_,pw⟩ := S.terminal_skeleton_plan S.zeroSkeletonCrop J a0 v8 hosts
    (2*hubQuota w K v) (4*(t*(d+1))+2) (terminalScaffoldCoefficient q) 10 deg cut
    ⟨Nat.le_trans (Nat.le_succ _) D,Nat.le_trans (Nat.le_succ _) cp,r,Eroom,Esize⟩
  let P' : SkeletonPlan H (S.uncut.nonhubSites.map Sigma.fst) :=
    P.tightenEnvelope 2 (by decide) (fun i y => by
      rw [pw]
      have h := (J.marginals none y (J.normal_all y)).2.1
      grind)
  have pe : P'.env≤(2:Rat) := by change min P.env 2≤_; rw [Rat.min_def]; split <;> grind
  obtain ⟨B,hist,run,ids,chron,fin,wt⟩ := S.nonhub_double_place extra P' modest pe w0 hosts big paid
    (log_power_pays_width v (K*w) (Nat.le_trans (Nat.le_max_right ..) large))
  let X : S.uncut.Scaffold v := ⟨S.uncut_sound,H,B,P',hub,run,⟨0,v0⟩⟩
  refine ⟨X,firstHistory hist,rfl,pR,S.double_original extra hist ids,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [first_sites];exact chron
  · rw [first_charge];exact wt
  · intro y;rw [S.skeleton_extra_exact X hist extra ids chron y];exact fin y
  · change P.fixedDegree+1≤_; rwa [pD]
  · change P.perGuest+1≤_; rwa [pF]
  · change P.cap+1≤_; rwa [pC]
  · change P.radius≤_; rwa [pR]

end BHPT.AtomPrep.Decomp.Stage
