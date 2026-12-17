module
public import BHPT.SmallCoreRegularSort
public import BHPT.SmallCoreRegularInput

@[expose] public section

namespace BHPT.SmallCore.Regular

/-- Sort the ordinary input once, preserving each exact original tree
and each of its associated flags via the same permutation. -/
theorem sort_to_input (F : Family g) (n m : Nat)
    (bounded : ∀ i,sizes F i≤n)
    (lower : (m+1)*n≤totalEdges F)
    (upper : totalEdges F<(m+1+1)*n)
    (bins : n≤m+1)
    (one : ∀ i j,2*sizes F i≤n→2*sizes F j≤n→i=j) :
    SortedInput (sort_family F) n m where
  sorted := sort_family_ordered F
  bounded := fun i => bounded (sortOrigin F i)
  lower := sort_total_edges F ▸ lower
  upper := sort_total_edges F ▸ upper
  bins := bins
  one i j ih jh := sort_origin_injective F (one (sortOrigin F i) (sortOrigin F j) ih jh)

/-- Conventional entry point when the unsorted original main registers
carry a giant flag or any other original membership flag. -/
theorem sort_flagged_input (F : Family g) (flag : Fin g→Bool) (n m : Nat)
    (bounded : ∀ i,sizes F i≤n)
    (lower : (m+1)*n≤totalEdges F)
    (upper : totalEdges F<(m+1+1)*n)
    (bins : n≤m+1)
    (one : ∀ i j,2*sizes F i≤n→2*sizes F j≤n→i=j) :
    ∃ H : Family g, ∃ σ : Fin g→Fin g, ∃ flags : Fin g→Bool,
      (∀ i,H i=F (σ i) ∧ flags i=flag (σ i)) ∧
      (∀ {i j},σ i=σ j→i=j) ∧ (∀ i,∃ j,σ j=i) ∧
      SortedInput H n m ∧ totalEdges H=totalEdges F ∧ Nonempty (Refinement F H) := by
  exact ⟨sort_family F,sortOrigin F,fun i => flag (sortOrigin F i),
    fun _ => ⟨rfl,rfl⟩,fun h => sort_origin_injective F h,sort_origin_surjective F,
    sort_to_input F n m bounded lower upper bins one,sort_total_edges F,⟨sort_refinement F⟩⟩

end BHPT.SmallCore.Regular
