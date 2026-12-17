module
public import BHPT.AtomDecompATskip
public import BHPT.AtomDecompFamily
public import BHPT.AtomOldScaffold

@[expose] public section

namespace BHPT.AtomPrep.Decomp.Stage

open PinMerge
variable {v g K w l n E : Nat} {F : Family g}
variable (S : Stage F K w l v) (A : S.Crops)

def skeletonPerGuest (v w K : Nat) := 4*(hubQuota w K v+1)

theorem nonhub_sites_per_guest (i : Fin g) :
    (S.result A i).nonhubIDs.length ≤ skeletonPerGuest v w K := by
  have a := List.length_filter_le (fun x => decide (x∉(S.result A i).hubs)) (S.result A i).skeleton
  change (S.result A i).nonhubIDs.length≤(S.plans i).topology.skeleton.length at a
  exact Nat.le_trans a (Nat.le_trans (S.plans i).skeleton_bound
    (Nat.mul_le_mul_left 4 (Nat.succ_le_succ (S.priced i).hubCount)))

/-- Count the actual source roster, including all scheduled copies
from one flagged guest. A flag cannot omit any one of its copies. -/
theorem nonhub_schedule_count (flag : Fin g→Bool) :
    (((S.result A).nonhubSites).map Sigma.fst).countP flag =
      ((List.finRange g).map fun i =>
        if flag i then (S.result A i).nonhubIDs.length else 0).sum := by
  unfold AtomDecomposition.nonhubSites AtomDecomposition.gatherSites
  rw [List.map_flatMap,List.countP_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [List.map_map,Function.comp_def,List.countP_map]
  cases flag i
  · simp only [Bool.false_eq_true,ite_false]
    exact List.countP_eq_zero.mpr (by simp)
  · simp only [ite_true]
    exact List.countP_eq_length.mpr (by simp)

theorem nonhub_schedule_bound (flag : Fin g→Bool) :
    (((S.result A).nonhubSites).map Sigma.fst).countP flag ≤
      (List.finRange g).countP flag*skeletonPerGuest v w K := by
  rw [S.nonhub_schedule_count A flag,←sum_if_const_nat]
  apply DegreeLedger.sum_map_le
  intro i _
  cases flag i
  · simp
  · simpa only [ite_true] using S.nonhub_sites_per_guest A i

theorem nonhub_schedule_each (i : Fin g) :
    (((S.result A).nonhubSites).map Sigma.fst).countP (fun j => decide (i=j))≤skeletonPerGuest v w K := by
  have h := S.nonhub_schedule_bound A (fun j => decide (i=j))
  have one : (List.finRange g).countP (fun j => decide (i=j))=1 := by
    rw [List.countP_eq_length_filter]
    have eq : ((List.finRange g).filter fun j => decide (i=j)).Perm [i] :=
      (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
        (fun j => by simp [eq_comm])
    exact eq.length_eq
  rwa [one,Nat.one_mul] at h

theorem nonhub_schedule_total :
    (((S.result A).nonhubSites).map Sigma.fst).length≤g*skeletonPerGuest v w K := by
  have h := S.nonhub_schedule_bound A (fun _ => true)
  have eq {α : Type} (L : List α) : L.countP (fun _ => true)=L.length := List.countP_eq_length.mpr (by simp)
  rwa [eq,eq,List.length_finRange] at h

theorem nonhub_schedule_exception {Z : List (HubPlacement v g)} {a M : Rat} {L : LoadProfile v}
    (J : RosterJointBook Z n E a M L) (D : Nat) (cap : ∀ x,(rosterIncidence Z (.inl x)).length≤D) :
    (((S.result A).nonhubSites).map Sigma.fst).countP (exceptionalRosterGuest Z J.pin.exceptional)≤
      E*D*skeletonPerGuest v w K := by
  let flag := exceptionalRosterGuest Z J.pin.exceptional
  have incl : ((List.finRange g).filter flag) ⊆ J.badGuests := by
    intro i m
    have e : flag i=true := (List.mem_filter.mp m).2
    unfold flag exceptionalRosterGuest at e
    obtain ⟨h,mh,pr⟩ := List.any_eq_true.mp e
    obtain ⟨hi,hz⟩ := of_decide_eq_true pr
    exact List.mem_flatMap.mpr ⟨h.site,hz,List.mem_map.mpr
      ⟨h,List.mem_filter.mpr ⟨mh,decide_eq_true rfl⟩,hi⟩⟩
  have high : (List.finRange g).countP flag≤E*D := by
    rw [List.countP_eq_length_filter]
    exact Nat.le_trans (List.Nodup.length_le_of_subset ((List.nodup_finRange g).filter _) incl) (J.few_bad cap)
  exact Nat.le_trans (S.nonhub_schedule_bound A flag) (Nat.mul_le_mul_right _ high)

end BHPT.AtomPrep.Decomp.Stage
