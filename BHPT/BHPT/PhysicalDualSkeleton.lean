module
public import BHPT.TerminalPhysicalInitial

@[expose] public section

/-! Two simultaneous skeleton budgets. One is the exceptional degree
budget already needed at the terminal. The other prices an arbitrary
one-hop predecessor vector. The same occupied sites carry both. -/
namespace BHPT.AtomPrep.Decomp.Stage
open Coins PinMerge AtomDecomposition
variable {v g K w l : Nat} {F : Family g} (S : Stage F K w l v)
    (R : ChargeRow F)

def firstBill (a : SkeletonBill g 2) : SkeletonBill g 1 := ⟨a.guest,fun _=>a.weight 0⟩

def firstHistory (A : SkeletalHistory v g 2) : SkeletalHistory v g 1 :=
  A.map fun p => (firstBill p.1,p.2)

theorem first_charge (A : SkeletalHistory v g 2) :
    (firstHistory A).charge 0=A.charge 0 := by
  simp only [SkeletalHistory.charge,firstHistory,List.flatMap_map]
  rfl

theorem first_sites (A : SkeletalHistory v g 2) :
    (firstHistory A).map (fun p=>addSkeleton [] p.1.guest p.2)=
    A.map (fun p=>addSkeleton [] p.1.guest p.2) := by
  rw [firstHistory,List.map_map];rfl

noncomputable def doubleBills : List (SkeletonBill g 2) :=
  S.uncut.nonhubSites.map fun x =>
    ⟨x.1,fun j=>if j=0 then K*(F x.1).graph.degree x.2 else sitePrice R x⟩

theorem double_order :
    (S.doubleBills R).map SkeletonBill.guest=S.uncut.nonhubSites.map Sigma.fst := by
  rw [doubleBills,List.map_map];rfl

theorem double_original (A : SkeletalHistory v g 2)
    (bills : A.map Prod.fst=S.doubleBills R) :
    (firstHistory A).map Prod.fst=S.nonhubDegreeBills := by
  rw [firstHistory,List.map_map]
  change A.map (firstBill ∘ Prod.fst)=_
  rw [←List.map_map,bills,doubleBills,List.map_map]
  rfl

theorem double_base :
    totalBills (S.doubleBills R) 0=totalBills S.nonhubDegreeBills 0 := by
  rw [totalBills,totalBills,doubleBills,nonhubDegreeBills,List.map_map,List.map_map]
  rfl

variable (modest : S.uncut.Modest R (24*v))

include modest in
theorem double_width (a : SkeletonBill g 2) (m : a∈S.doubleBills R) (j : Fin 2) :
    a.weight j≤if j=0 then K*topCut w K v else 24*v := by
  obtain ⟨⟨i,x⟩,p,rfl⟩ := List.mem_map.mp m
  have hp := S.uncut.nonhub_sites_mem.mp p
  by_cases eq : j=0
  · simp only [eq,ite_true]
    exact Nat.mul_le_mul_left K (S.uncut_cap i x (of_decide_eq_true (List.mem_filter.mp hp).2))
  simp only [ite_eq_right eq]
  exact modest.point i x (List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mp hp).1))

include modest in
theorem double_extra_total (few : g≤2*v) :
    totalBills (S.doubleBills R) 1≤48*(v*v) := by
  have h := mass_le modest
  rw [source_split modest.none] at h
  have t : g*(24*v)≤48*(v*v) := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ few)
    rw [show 48=2*24 by decide]
    exact Nat.le_of_eq (by ac_rfl)
  rw [totalBills,doubleBills,List.map_map]
  change (S.uncut.nonhubSites.map (sitePrice R)).sum≤_
  omega

theorem dual_room (large : skeletonWeightOrder 1 2≤v) (e : Rat) (e2 : e≤2) :
    (Series (fun _ : Fin 2=>skeletonWeightRoom v 1 2):Rat)*(2*e/(v:Rat))<1 := by
  have v0 := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le (skeleton_weight_order_positive 1 2) large)
  have r := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self v (skeletonWeightOrder 1 2))
  change ((skeletonWeightRoom v 1 2 *24:Nat):Rat)≤(v:Rat) at r
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at r
  have q := Rat.mul_le_mul_of_nonneg_left e2 (Rat.natCast_nonneg (a:=skeletonWeightRoom v 1 2))
  rw [Orientation.series_map,DegreeLedger.sum_map_const,List.length_finRange,
    Rat.natCast_mul,Rat.natCast_ofNat]
  have u := Rat.mul_le_mul_of_nonneg_right q (Rat.le_of_lt (Rat.inv_pos.mpr v0))
  have m := Rat.mul_le_mul_of_nonneg_right r (Rat.le_of_lt (Rat.inv_pos.mpr v0))
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt v0)] at m
  simp only [Rat.div_def]
  grind only

noncomputable def doublePlan {H : List (HubPlacement v g)}
    (P : SkeletonPlan H ((S.doubleBills R).map SkeletonBill.guest)) (env : P.env≤2)
    (large : skeletonWeightOrder 1 2≤v) (modest : S.uncut.Modest R (24*v)) :
    SkeletonWeightedPlan (H:=H) (v:=v) (S.doubleBills R) where
  base := P
  cap j := skeletonWeightCap v 1 2 (totalBills (S.doubleBills R) j)
  width j := if j=0 then K*topCut w K v else 24*v
  room _ := skeletonWeightRoom v 1 2
  positive _ := Nat.succ_pos _
  width_ok := S.double_width R modest
  total_ok j := skeleton_weight_room_tax v 1 2 (totalBills (S.doubleBills R) j) large
  sparse := dual_room large P.env env

include modest in
theorem extra_cap (few : g≤2*v) (large : skeletonWeightOrder 1 2≤v) :
    skeletonWeightCap v 1 2 (totalBills (S.doubleBills R) 1)+24*v≤2329*v := by
  have t := Rat.natCast_le_natCast.mpr (S.double_extra_total R modest few)
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at t
  have bound := skeleton_weight_cap_upper v 1 2 _ large 48
    (show (totalBills (S.doubleBills R) 1:Rat)≤48*(v:Rat)^2 by
      simpa only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using t)
  rw [show (skeletonWeightOrder 1 2:Rat)=24 by decide] at bound
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_mul,Rat.natCast_ofNat]
  have v24 := Rat.natCast_le_natCast.mpr large
  rw [show (skeletonWeightOrder 1 2:Rat)=24 by decide] at v24
  grind only

end BHPT.AtomPrep.Decomp.Stage
