module
public import BHPT.AtomAnchorStaticBudget

@[expose] public section

namespace BHPT.AtomPrep.FamilyAnchorState

open PinMerge
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)}

private theorem sum_swap_nat {α β : Type} (L : List α) (M : List β) (w : α→β→Nat) :
    (L.map (fun a => (M.map (w a)).sum)).sum=(M.map (fun b => (L.map (fun a => w a b)).sum)).sum := by
  induction L with
  | nil => simp only [List.map_nil,List.sum_nil,DegreeLedger.sum_map_const,Nat.zero_mul]
  | cons a L ih => simp only [List.map_cons,List.sum_cons,ih,Graph.sum_map_add]

private theorem sum_site_nat (y : Fin v) (k : Nat) : (Series fun x => if x=y then k else 0)=k := by
  let p := fun x : Fin v => decide (x=y)
  rw [Orientation.series_map,show (fun x : Fin v => if x=y then k else 0)=
      (fun x => if p x then k else 0) from by funext x; simp [p],sum_if_const_nat,List.countP_eq_length_filter]
  have f : ((List.finRange v).filter p).Perm [y] :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr (by intro x; simp [p])
  rw [f.length_eq,List.length_singleton,Nat.one_mul]

theorem total_exact_anchor_charge (A : FamilyAnchorState D v O E) (exactly : A.exactCharges) :
    A.S.charges.length=Series (fun i => (((D i).placedIDs (A.A i).1).map (anchorCharge D i)).sum) := by
  have eq : A.S.charges.length=Series A.sourceColumn := by
    rw [←label_mult_sum,Orientation.series_map,List.map_congr_left (fun _ _ => exactly _)]
  rw [eq]
  unfold sourceColumn
  simp only [Orientation.series_map]
  rw [sum_swap_nat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  unfold sourceRow
  rw [sum_swap_nat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  simpa only [Orientation.series_map] using sum_site_nat (A.label i a) (anchorCharge D i a)

theorem total_anchor_charge_le (A : FamilyAnchorState D v O E) (good : D.Sound) (exactly : A.exactCharges) :
    A.S.charges.length≤Series (fun i => 2*(D i).linkCount+(D i).newOrder.length) := by
  rw [A.total_exact_anchor_charge exactly]
  apply series_le
  intro i
  let T := D i
  have sub : (T.placedIDs (A.A i).1).Sublist T.anchors :=
    (List.Sublist.refl T.old).append (List.take_sublist _ _)
  have mono {L M : List Nat} (q : L.Sublist M) : L.sum≤M.sum := by
    induction q with
    | slnil => exact Nat.le_refl _
    | cons a q ih => simpa only [List.sum_cons] using Nat.le_trans ih (Nat.le_add_left _ _)
    | cons_cons a q ih => simpa only [List.sum_cons] using Nat.add_le_add_left ih a
  have non := mono (sub.map (anchorCharge D i))
  have cnt : (T.anchors.map (anchorCharge D i)).sum=2*T.linkCount+T.newOrder.length := by
    change (T.anchors.map (fun a => T.linkDegree a+(if a∈T.newOrder then 1 else 0))).sum=_
    rw [Graph.sum_map_add,(good i).link_sum]
    let P := fun x : Fin (F i).order => decide (x∈T.newOrder)
    have w : (fun x : Fin (F i).order => if x∈T.newOrder then 1 else 0)=(fun x => if P x then 1 else 0) := by
      funext x
      simp [P]
    rw [w,sum_if_const_nat,List.countP_eq_length_filter,Nat.mul_one]
    have h : (T.anchors.filter P).Perm T.newOrder :=
      (List.perm_ext_iff_of_nodup ((good i).anchorsDistinct.filter _) ((List.nodup_append.mp (good i).anchorsDistinct).2.1)).mpr
        (fun a => ⟨fun m => of_decide_eq_true (List.mem_filter.mp m).2,fun m =>
          List.mem_filter.mpr ⟨List.mem_append_right _ m,decide_eq_true m⟩⟩)
    rw [h.length_eq]
  exact Nat.le_trans non (by simpa only [T] using Nat.le_of_eq cnt)

end BHPT.AtomPrep.FamilyAnchorState
