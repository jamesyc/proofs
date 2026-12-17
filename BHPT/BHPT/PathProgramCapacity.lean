module
public import BHPT.PathProgramSchedule

@[expose] public section

/-! Two old-site prices on the forced parity schedule, in one
weighted placement. The first is the K-weighted original degree,
the second is the specified one-hop charge. -/
namespace BHPT.AtomPrep.Parity.Program
open Decomp Decomp.Stage PinMerge Coins Nibble AtomDecomposition
variable {g K w l v : Nat} {F : Family g} {W : Batch F} (S : Program W K w l v)
   (R : ChargeRow W.family)

noncomputable def pathBills : List (SkeletonBill g 2) :=
  S.D.nonhubSites.map fun x =>
    ⟨x.1,fun j=>if j=0 then K*(W.family x.1).graph.degree x.2 else sitePrice R x⟩

theorem path_order :
    (S.pathBills R).map SkeletonBill.guest=S.D.nonhubSites.map Sigma.fst := by
  rw [pathBills,List.map_map];rfl

variable (modest : S.D.Modest R (24*v))

include modest in
theorem path_width (a : SkeletonBill g 2) (m : a∈S.pathBills R) (j : Fin 2) :
    a.weight j≤if j=0 then K*topCut w K v else 24*v := by
  obtain ⟨⟨i,x⟩,p,rfl⟩ := List.mem_map.mp m
  have hp := S.D.nonhub_sites_mem.mp p
  by_cases eq : j=0
  · simp only [eq,ite_true]
    exact Nat.mul_le_mul_left K (S.cap i x (of_decide_eq_true (List.mem_filter.mp hp).2))
  simp only [ite_eq_right eq]
  exact modest.point i x (List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mp hp).1))

include modest in
theorem path_extra_total (few : g≤2*v) :
    totalBills (S.pathBills R) 1≤48*(v*v) := by
  have h := mass_le modest
  rw [source_split modest.none] at h
  have t : g*(24*v)≤48*(v*v) := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ few)
    rw [show 48=2*24 by decide]
    exact Nat.le_of_eq (by ac_rfl)
  rw [totalBills,pathBills,List.map_map]
  change (S.D.nonhubSites.map (sitePrice R)).sum≤_
  omega

noncomputable def pathPlan {H : List (HubPlacement v g)}
    (P : SkeletonPlan H ((S.pathBills R).map SkeletonBill.guest)) (env : P.env≤2)
    (large : skeletonWeightOrder 1 2≤v) (modest : S.D.Modest R (24*v)) :
    SkeletonWeightedPlan (H:=H) (v:=v) (S.pathBills R) where
  base := P
  cap j := skeletonWeightCap v 1 2 (totalBills (S.pathBills R) j)
  width j := if j=0 then K*topCut w K v else 24*v
  room _ := skeletonWeightRoom v 1 2
  positive _ := Nat.succ_pos _
  width_ok := S.path_width R modest
  total_ok j := skeleton_weight_room_tax v 1 2 (totalBills (S.pathBills R) j) large
  sparse := dual_room large P.env env

include modest in
theorem path_fee_cap (few : g≤2*v) (large : skeletonWeightOrder 1 2≤v) :
    skeletonWeightCap v 1 2 (totalBills (S.pathBills R) 1)+24*v≤2329*v := by
  have t := Rat.natCast_le_natCast.mpr (S.path_extra_total R modest few)
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at t
  have bound := skeleton_weight_cap_upper v 1 2 _ large 48
    (show (totalBills (S.pathBills R) 1:Rat)≤48*(v:Rat)^2 by
      simpa only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using t)
  rw [show (skeletonWeightOrder 1 2:Rat)=24 by decide] at bound
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_mul,Rat.natCast_ofNat]
  have v24 := Rat.natCast_le_natCast.mpr large
  rw [show (skeletonWeightOrder 1 2:Rat)=24 by decide] at v24
  grind only


theorem path_degree_total :
    16*w*totalBills (S.pathBills R) 0≤g*v := by
  unfold totalBills pathBills AtomDecomposition.nonhubSites AtomDecomposition.gatherSites
  rw [List.map_map,Tariff.nested]
  simp only [List.map_map,Function.comp_def]
  let alpha := fun i : Fin g => (((S.D i).nonhubIDs).map (fun x => K*(W.family i).graph.degree x)).sum
  let L := List.finRange g
  change (16*w)*(L.map alpha).sum≤g*v
  have a := SmallCore.mass_scale L (16*w) alpha
  change (L.map (fun i => (16*w)*alpha i)).sum=(16*w)*(L.map alpha).sum at a
  rw [←a]
  refine Nat.le_trans (DegreeLedger.sum_map_le L _ (fun _ => v) ?_) ?_
  · intro i _
    have e := SmallCore.mass_scale (S.D i).nonhubIDs K (W.family i).graph.degree
    change alpha i=K*(((S.D i).nonhubIDs).map (W.family i).graph.degree).sum at e
    have le : (((S.D i).nonhubIDs).map (W.family i).graph.degree).sum≤(S.plans i).topology.exceptionalCharge := by
      unfold AnchorTopology.exceptionalCharge AnchorTopology.exceptions
      rw [List.map_append,List.sum_append]
      apply Nat.le_add_right
    rw [e]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)) (S.priced i).exceptional
  · rw [DegreeLedger.sum_map_const]
    unfold L
    rw [List.length_finRange,Nat.mul_comm]
    exact Nat.le_refl _



variable (fees : ChargeRow W.family)
private theorem cast_path_env {H : List (HubPlacement v g)}
    {L R : List (Fin g)} (e : L=R) (P : SkeletonPlan H R) :
    (e.symm ▸ P : SkeletonPlan H L).env=P.env := by
  subst R
  rfl

private theorem cast_path_run {H : List (HubPlacement v g)}
    {L R : List (Fin g)} (e : L=R) (P : SkeletonPlan H R) {B}
    (run : SkeletonRun (e.symm ▸ P) L [] B) : SkeletonRun P R [] B := by
  subst R
  exact run

/-- Regroup literal owner-degree weights retained by the original
positive-skeleton history. This is one actual O(v/w) host bound. -/
theorem nonhub_path_place {H : List (HubPlacement v g)}
    (P : SkeletonPlan H (S.D.nonhubSites.map Sigma.fst))
    (modest : S.D.Modest fees (24*v))
    (env : P.env≤2) (w0 : 0<w) (hosts : g≤2*v) (large : skeletonWeightOrder 1 2≤v)
    (A : AnchorScale w K v) (logs : K*w≤logPower v) :
    ∃ B,∃ hist : SkeletalHistory v g 2,
      SkeletonRun P (S.D.nonhubSites.map Sigma.fst) [] B ∧
      hist.map Prod.fst=S.pathBills fees ∧
      B=(hist.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse ∧
      (∀ y,labelMultiplicity (hist.charge 1) y≤2329*v) ∧
      ∀ y,(labelMultiplicity (hist.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1 := by
  have v0 := Nat.lt_of_lt_of_le (skeleton_weight_order_positive 1 2) large
  let R : SkeletonPlan H ((S.pathBills fees).map SkeletonBill.guest) :=
    (S.path_order fees).symm ▸ P
  have er : R.env≤(2:Rat) := by
    have eq : R.env=P.env := cast_path_env (S.path_order fees) P
    rwa [eq]
  let W := S.pathPlan fees R er large modest
  obtain ⟨B,hist,tr,align,rev,charge⟩ := W.complete v0
  have tr' : SkeletonRun P (S.D.nonhubSites.map Sigma.fst) [] B :=
    cast_path_run (S.path_order fees) P tr
  have wR : 0<(w:Rat) := Rat.natCast_pos.mpr w0
  have c := Nat.le_trans (S.path_degree_total fees) (Nat.mul_le_mul_right v hosts)
  have lr := Rat.natCast_le_natCast.mpr c
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at lr
  have total : (totalBills (S.pathBills fees) 0:Rat)≤(1/(8*(w:Rat)))*(v:Rat)^2 := by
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
  have capBound := skeleton_weight_cap_upper v 1 2 (totalBills (S.pathBills fees) 0) large _ total
  have hi := Nat.le_trans (Nat.mul_le_mul_left (topCut w K v) logs) A.sparse
  have hr := Rat.natCast_le_natCast.mpr hi
  simp only [Rat.natCast_mul] at hr
  have peak : ((K*topCut w K v:Nat):Rat)≤(v:Rat)/(w:Rat) := by
    apply Rat.le_of_mul_le_mul_right _ wR
    rw [Rat.div_mul_cancel (Rat.ne_of_gt wR),Rat.natCast_mul]
    grind
  have extra (y) : labelMultiplicity (hist.charge 1) y≤2329*v :=
    Nat.le_trans (charge 1 y) (S.path_fee_cap fees modest hosts large)
  refine ⟨B,hist,tr',align,rev,extra,fun y=>?_⟩
  have b := Rat.natCast_le_natCast.mpr (charge 0 y)
  change (labelMultiplicity (hist.charge 0) y:Rat)≤
    ((skeletonWeightCap v 1 2 (totalBills (S.pathBills fees) 0)+K*topCut w K v:Nat):Rat) at b
  rw [Rat.natCast_add] at b
  refine Rat.le_trans b ?_
  have capCoe : (skeletonWeightOrder 1 2:Rat)=24 := by decide
  rw [capCoe] at capBound
  simp only [Rat.div_def,Rat.one_mul,Rat.inv_mul_rev] at capBound peak ⊢
  have z : (2:Rat)*24*(8:Rat)⁻¹=6 := by decide +kernel
  grind



end BHPT.AtomPrep.Parity.Program
