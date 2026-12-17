module
public import BHPT.TerminalScaffoldUncut
public import BHPT.AtomSkeletonWeightedScale

@[expose] public section

namespace BHPT.AtomPrep.Decomp.Stage

open PinMerge
variable {v g K w l : Nat} {F : Family g} (S : Stage F K w l v)

/-- One literal charge per original nonhub skeleton source. Its
identity is kept by the source roster order, not by the guest name. -/
noncomputable def nonhubDegreeBills : List (SkeletonBill g 1) :=
  S.uncut.nonhubSites.map fun x => ⟨x.1,fun _ => K*(F x.1).graph.degree x.2⟩

theorem nonhub_bill_order :
    S.nonhubDegreeBills.map SkeletonBill.guest=S.uncut.nonhubSites.map Sigma.fst := by
  rw [nonhubDegreeBills,List.map_map]
  rfl

theorem nonhub_bill_width (b : SkeletonBill g 1) (m : b∈S.nonhubDegreeBills) (r : Fin 1) :
    b.weight r≤K*topCut w K v := by
  obtain ⟨⟨i,x⟩,p,rfl⟩ := List.mem_map.mp m
  have hp := S.uncut.nonhub_sites_mem.mp p
  exact Nat.mul_le_mul_left K (S.uncut_cap i x (of_decide_eq_true (List.mem_filter.mp hp).2))

theorem nonhub_bill_total (r : Fin 1) :
    16*w*totalBills S.nonhubDegreeBills r≤g*v := by
  unfold totalBills nonhubDegreeBills AtomDecomposition.nonhubSites AtomDecomposition.gatherSites
  rw [List.map_map,Tariff.nested]
  simp only [List.map_map,Function.comp_def]
  let alpha := fun i : Fin g => (((S.uncut i).nonhubIDs).map (fun x => K*(F i).graph.degree x)).sum
  let L := List.finRange g
  change (16*w)*(L.map alpha).sum≤g*v
  have a := SmallCore.mass_scale L (16*w) alpha
  change (L.map (fun i => (16*w)*alpha i)).sum=(16*w)*(L.map alpha).sum at a
  rw [←a]
  refine Nat.le_trans (DegreeLedger.sum_map_le L _ (fun _ => v) ?_) ?_
  · intro i _
    have e := SmallCore.mass_scale (S.uncut i).nonhubIDs K (F i).graph.degree
    change alpha i=K*(((S.uncut i).nonhubIDs).map (F i).graph.degree).sum at e
    have le : (((S.uncut i).nonhubIDs).map (F i).graph.degree).sum≤(S.plans i).topology.exceptionalCharge := by
      unfold AnchorTopology.exceptionalCharge AnchorTopology.exceptions
      rw [List.map_append,List.sum_append]
      apply Nat.le_add_right
    rw [e]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)) (S.priced i).exceptional
  · rw [DegreeLedger.sum_map_const]
    unfold L
    rw [List.length_finRange,Nat.mul_comm]
    exact Nat.le_refl _

private theorem cast_skeleton_env {H : List (HubPlacement v g)}
    {L R : List (Fin g)} (e : L=R) (P : SkeletonPlan H R) :
    (e.symm ▸ P : SkeletonPlan H L).env=P.env := by
  subst R
  rfl

private theorem cast_skeleton_run {H : List (HubPlacement v g)}
    {L R : List (Fin g)} (e : L=R) (P : SkeletonPlan H R) {B}
    (run : SkeletonRun (e.symm ▸ P) L [] B) : SkeletonRun P R [] B := by
  subst R
  exact run

/-- Regroup literal owner-degree weights retained by the original
positive-skeleton history. This is one actual O(v/w) host bound. -/
theorem nonhub_weighted_place {H : List (HubPlacement v g)}
    (P : SkeletonPlan H (S.uncut.nonhubSites.map Sigma.fst))
    (env : P.env≤2) (w0 : 0<w) (hosts : g≤2*v) (large : skeletonWeightOrder 1 2≤v)
    (A : AnchorScale w K v) (logs : K*w≤logPower v) :
    ∃ B,∃ hist : SkeletalHistory v g 1,
      SkeletonRun P (S.uncut.nonhubSites.map Sigma.fst) [] B ∧
      hist.map Prod.fst=S.nonhubDegreeBills ∧
      B=(hist.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse ∧
      ∀ y,(labelMultiplicity (hist.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1 := by
  have v0 := Nat.lt_of_lt_of_le (skeleton_weight_order_positive 1 2) large
  let R : SkeletonPlan H (S.nonhubDegreeBills.map SkeletonBill.guest) :=
    S.nonhub_bill_order.symm ▸ P
  have er : R.env≤(2:Rat) := by
    have eq : R.env=P.env := cast_skeleton_env S.nonhub_bill_order P
    rwa [eq]
  let W := R.weighted 2 er large (fun _ => K*topCut w K v) (S.nonhub_bill_width)
  obtain ⟨B,hist,tr,align,rev,charge⟩ := W.complete v0
  have tr' : SkeletonRun P (S.uncut.nonhubSites.map Sigma.fst) [] B :=
    cast_skeleton_run S.nonhub_bill_order P tr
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
  refine ⟨B,hist,tr',align,rev,fun y=>?_⟩
  have b := Rat.natCast_le_natCast.mpr (charge 0 y)
  change (labelMultiplicity (hist.charge 0) y:Rat)≤
    ((skeletonWeightCap v 1 2 (totalBills S.nonhubDegreeBills 0)+K*topCut w K v:Nat):Rat) at b
  rw [Rat.natCast_add] at b
  refine Rat.le_trans b ?_
  have capCoe : (skeletonWeightOrder 1 2:Rat)=24 := by decide
  rw [capCoe] at capBound
  simp only [Rat.div_def,Rat.one_mul,Rat.inv_mul_rev] at capBound peak ⊢
  have z : (2:Rat)*24*(8:Rat)⁻¹=6 := by decide +kernel
  grind

end BHPT.AtomPrep.Decomp.Stage
