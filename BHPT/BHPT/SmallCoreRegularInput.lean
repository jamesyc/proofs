module
public import BHPT.SmallCoreVariableExtras
public import BHPT.SmallCoreRegularMerge

@[expose] public section

namespace BHPT.SmallCore.Regular

abbrev sizes (F : Family g) (i : Fin g) := (F i).size
abbrev slot (F : Family g) (m : Nat) := allocate (m:=m) (sizes F)
abbrev load (F : Family g) (m : Nat) := binLoad (sizes F) (slot F m)

/-- Allows the nonintegral mean after carving out passive bins. -/
structure SortedInput (F : Family g) (n m : Nat) : Prop where
  sorted : ∀ k i,k.val≤i.val→sizes F i≤sizes F k
  bounded : ∀ i,sizes F i≤n
  lower : (m+1)*n≤totalEdges F
  upper : totalEdges F<(m+1+1)*n
  bins : n≤m+1
  one : ∀ i j,2*sizes F i≤n→2*sizes F j≤n→i=j

variable {F : Family g} {n m : Nat}

theorem SortedInput.band (s : SortedInput F n m) (y : Fin (m+1)) :
    n≤2*load F m y ∧ load F m y≤2*n :=
  allocate_variable_band (sizes F) n s.sorted s.bounded s.lower s.upper s.bins y

theorem SortedInput.four (s : SortedInput F n m) (y : Fin (m+1)) :
    ((List.finRange g).filter (fun i => decide (slot F m i=y))).length≤4 :=
  allocate_variable_bin_count (sizes F) n s.bounded s.upper s.bins s.one y

/-- Bound only the bins registered as mergeable. In particular the
possibly huge core of a giant in a deleted bin is never charged. -/
theorem Merged.bin_core (M : Merged F (slot F m)) (s : SortedInput F n m)
    (x : Fin (m+1)) (T : Nat) (cap : ∀ i,slot F m i=x→(F i).coreExcess≤T) :
    (M.family x).coreCount≤4*T+1 := by
  let C := (List.finRange g).filter (fun i => decide (slot F m i=x))
  have eq : (C.map (fun i => (F i).coreExcess)).sum=(M.family x).coreExcess := by
    rw [M.cores]
    unfold C
    rw [DegreeLedger.sum_filter_as_weight]
    simp only [decide_eq_true_eq,binLoad,Series,List.finRange,List.map_ofFn,Function.comp_def]
  have le := DegreeLedger.sum_map_le C (fun i => (F i).coreExcess) (fun _ => T)
    (fun i h => cap i (of_decide_eq_true (List.mem_filter.mp h).2))
  rw [eq,DegreeLedger.sum_map_const,Nat.mul_comm T] at le
  have h := Nat.le_trans le (Nat.mul_le_mul_right T (s.four x))
  unfold Tree.coreExcess at h
  omega

theorem Merged.restricted_budget (M : Merged F (slot F m)) (s : SortedInput F n m)
    (keep : Fin (m+1)→Bool) :
    ((((List.finRange (m+1)).filter keep).map (fun i => (M.family i).size)).sum)≤(m+1+1)*n := by
  have all : ((List.finRange (m+1)).map (fun i => (M.family i).size)).sum=totalEdges F := by
    rw [←M.total]
    simp only [List.finRange,List.map_ofFn,Function.comp_def,totalEdges,Series]
  rw [DegreeLedger.sum_filter_as_weight]
  refine Nat.le_trans (DegreeLedger.sum_map_le _ _ (fun i => (M.family i).size) ?_) ?_
  · intro i _
    split <;> omega
  · rw [all]
    exact Nat.le_of_lt s.upper

end BHPT.SmallCore.Regular
