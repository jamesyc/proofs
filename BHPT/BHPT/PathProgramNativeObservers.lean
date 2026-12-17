module
public import BHPT.PathProgramNativeCuts
public import BHPT.PathProgramOldSelect
public import BHPT.PathProgramHostDegree

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkSeed
open Decomp AtomDecomposition
variable {v g K : Nat} {F : Family g} {D : AtomDecomposition F K} {R : D.Expansion}

/-- The original run enrolls exactly the three compulsory slot reports.
Separate pair/degree-host alarms are carried in their own lists. -/
theorem empty_path_observer_width (mark : Fin D.jobs.length→Nat→Bool) {k : Nat}
    (v2 : 2≤v) (k2 : 2≤k) :
    (∀ y,(withPathDegree (withSpurParents (withPathSlots (R:=R) (v:=v) (fun _=>[]) mark) mark) mark y).length≤v^k) ∧
    (∀ y,(withSpurParents (withPathSlots (R:=R) (v:=v) (fun _=>[]) mark) mark y).length+1≤v^k) := by
  have p : 4≤v^k :=
    Nat.le_trans (Nat.pow_le_pow_left v2 2) (Nat.pow_le_pow_right (by omega) k2)
  exact ⟨fun _=>Nat.le_trans (by decide : 3≤4) p,fun _=>Nat.le_trans (by decide : 3≤4) p⟩
