module
public import BHPT.SmallCoreCyclicRowLedger

@[expose] public section

namespace BHPT.SmallCore.SafePairs.Native
variable {l b : Nat}

/-- Every row coordinate denotes one actual edge between two
disjoint width-b blocks. Coordinates are in first/successor order. -/
def cyclePairs (b : Nat) : List (Fin b × Fin b) :=
  (List.finRange b).flatMap fun u => (List.finRange b).map (fun v => (u,v))

theorem cycle_pairs_mem (h : Fin b × Fin b) : h∈cyclePairs b :=
  List.mem_flatMap.mpr ⟨h.1,List.mem_finRange _,List.mem_map.mpr ⟨h.2,List.mem_finRange _,rfl⟩⟩

theorem cycle_pairs_length (b : Nat) : (cyclePairs b).length=b*b := by
  simp only [cyclePairs,List.length_flatMap,List.length_map,List.length_finRange]
  rw [DegreeLedger.sum_map_const,List.length_finRange]

theorem cycle_pairs_nodup (b : Nat) : (cyclePairs b).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun u _ => List.Pairwise.map _ (fun _ _ ne eq => ne (congrArg Prod.snd eq))
    (List.nodup_finRange _),?_⟩
  apply (List.nodup_finRange b).imp
  intro u v uv x xm y ym eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp xm
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ym
  exact uv (congrArg Prod.fst eq)

namespace CycleChoice
variable {D : Fin l→Int} (A : CycleChoice D b)

def pairFirst (i : Fin l) : List (Fin b × Fin b) := (cyclePairs b).take (A.first i)
def pairSecond (i : Fin l) : List (Fin b × Fin b) := (cyclePairs b).drop (A.first i)

theorem pair_partition (i : Fin l) : A.pairFirst i++A.pairSecond i=cyclePairs b :=
  List.take_append_drop _ _

theorem pair_counts (i : Fin l) :
    (A.pairFirst i).length=A.first i ∧ (A.pairSecond i).length=b*b-A.first i := by
  simp only [pairFirst,pairSecond,List.length_take,List.length_drop,cycle_pairs_length]
  rw [Nat.min_eq_left (A.first_fits_square i)]
  exact ⟨rfl,True.intro⟩

theorem pair_nonduplicating (i : Fin l) : (A.pairFirst i++A.pairSecond i).Nodup := by
  rw [A.pair_partition]
  exact cycle_pairs_nodup b

theorem physical_debit_count (i : Fin l) :
    (A.pairFirst i).length+(A.pairSecond (cycPred i)).length=A.debit i := by
  rw [(A.pair_counts i).1,(A.pair_counts _).2]
  rfl

end CycleChoice
end BHPT.SmallCore.SafePairs.Native
