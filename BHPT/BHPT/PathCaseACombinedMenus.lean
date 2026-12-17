module
public import BHPT.PathCaseAOriginalStartBudget
public import BHPT.EdgePinsMenu
public import BHPT.OldGateMenu
public import BHPT.PathCaseAPairNoiseMenu
public import BHPT.PathCaseAPairPredecessor

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble PinMerge PinColor FamilyAnchorState NativeAnchorRun BulkSnapshot

-- Arithmetic joins only; all menus are computed before choosing the same native q.
theorem path_combined_old_room {J : Type} (pin gate charge : List J) (f : J→Rat)
    (a : (pin.map f).sum<1/4) (b : (gate.map f).sum≤1/8) (c : (charge.map f).sum≤1/8) :
    ((((pin++gate)++charge).map f).sum)≤1/2 := by
  simp only [List.map_append,List.sum_append]
  have h := rat_add_le (rat_add_le (Rat.le_of_lt a) b) c
  exact Rat.le_trans h (by decide +kernel)

theorem path_combined_fresh_room {J : Type} (pair pred : List J) (f : J→Rat)
    (a : (pair.map f).sum<1/16) (b : (pred.map f).sum<1/16) :
    (((pair++pred).map f).sum)≤1/2 := by
  simp only [List.map_append,List.sum_append]
  have h := rat_add_le (Rat.le_of_lt a) (Rat.le_of_lt b)
  exact Rat.le_trans h (by decide +kernel)

end BHPT.AtomPrep.AtomDecomposition.Scaffold
