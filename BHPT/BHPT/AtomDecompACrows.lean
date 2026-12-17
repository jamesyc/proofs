module
public import BHPT.AtomDecompABjoin
public import BHPT.AtomBulkFinishSeed
public import BHPT.NibbleEditWidth

@[expose] public section

/-! Concrete reports registered on the no-label seed. The job graph,
role, trial law, sparse mask and signed coefficients are fixed.
The filler argument is not an installed endpoint. -/
namespace BHPT.AtomPrep.PinMerge.BulkSeed
open Coins Nibble AtomDecomposition
variable {g v K c : Nat} {F : Family g} {D : AtomDecomposition F K} {R : D.Expansion}
    (S : BulkSeed R v c)

abbrev Tests (R : D.Expansion) (v : Nat) :=
  (y : Fin v)→List ((a : Fin D.jobs.length)→Site (R:=R) y a→Rat)

noncomputable def slotCard (i : Fin g) (y : Fin v)
    (q : (a : Fin D.jobs.length)→Site (R:=R) y a→Rat) : PinCard F v :=
  ⟨i,(S.atSlot i y q).raw⟩

noncomputable def pairCard (i : Fin g) (y z : Fin v) : PinCard F v :=
  ⟨i,(S.atEdge i y z).raw⟩

noncomputable def inventory (W : Tests R v) : List (PinCard F v) :=
  (List.finRange g).flatMap fun i => (List.finRange v).flatMap fun y =>
    (W y).map (S.slotCard i y) ++ (List.finRange v).map (S.pairCard i y)

theorem slot_member (W : Tests R v) (i : Fin g) (y : Fin v)
    {q} (pick : q∈W y) : S.slotCard i y q∈S.inventory W :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_flatMap.mpr
    ⟨y,List.mem_finRange y,List.mem_append_left _ (List.mem_map.mpr ⟨q,pick,rfl⟩)⟩⟩

theorem pair_member (W : Tests R v) (i : Fin g) (y z : Fin v) :
    S.pairCard i y z∈S.inventory W :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_flatMap.mpr
    ⟨y,List.mem_finRange y,List.mem_append_right _ (List.mem_map.mpr ⟨z,List.mem_finRange z,rfl⟩)⟩⟩

theorem inventory_size (W : Tests R v) (m : Nat) (width : ∀ y,(W y).length≤m) :
    (S.inventory W).length ≤ g*(v*(m+v)) := by
  unfold inventory
  refine Nat.le_trans (flatMap_length_bound _ _ (v*(m+v)) ?_) ?_
  · intro i _
    refine Nat.le_trans (flatMap_length_bound _ _ (m+v) ?_) ?_
    · intro y _
      simp only [List.length_append,List.length_map,List.length_finRange]
      exact Nat.add_le_add_right (width y) v
    · rw [List.length_finRange]; exact Nat.le_refl _
  · rw [List.length_finRange]; exact Nat.le_refl _

end BHPT.AtomPrep.PinMerge.BulkSeed
