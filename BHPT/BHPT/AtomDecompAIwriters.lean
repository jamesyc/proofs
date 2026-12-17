module
public import BHPT.AtomDecompAHlaw
public import BHPT.AtomBulkFinishWriter

@[expose] public section

/-! The common menu of eligible rooted transition laws, before
a cropped topology has been selected. -/
namespace BHPT.AtomPrep.PinMerge.RosterJointBook
open Coins Nibble Binary
variable {v g n a : Nat} {H : List (HubPlacement v g)}
    {b κ M : Rat} {P : LoadProfile v} (L : RosterJointBook H n a b M P)
    (v0 : 0<v) (b0 : 0<b) (b1 : b≤1) (m1 : 1≤M)
    (k0 : 0<κ) (gap : κ+5*PinFill.base v a M≤b)

def writer (s : Option (Fin v)) : BulkWriter v (EdgeLaw.Envelope.rate v κ M) :=
  ⟨L.cutLaw v0 b0 b1 m1 s,L.trials v0 b0 b1 m1 k0 gap s⟩

def writers : List (BulkWriter v (EdgeLaw.Envelope.rate v κ M)) :=
  (none :: (List.finRange v).map some).map (L.writer v0 b0 b1 m1 k0 gap)

theorem writers_size : (L.writers v0 b0 b1 m1 k0 gap).length=v+1 := by
  rw [writers,List.length_map,List.length_cons,List.length_map,List.length_finRange]

theorem writer_mem (s : Option (Fin v)) {E : EdgeLaw v} (same : E=L.cutLaw v0 b0 b1 m1 s)
    (T : TrialBounds E (EdgeLaw.Envelope.rate v κ M)) :
    (⟨E,T⟩ : BulkWriter v _)∈L.writers v0 b0 b1 m1 k0 gap := by
  subst E
  apply List.mem_map.mpr
  refine ⟨s,?_,rfl⟩
  cases s with
  | none => exact List.mem_cons_self
  | some x => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩)

end BHPT.AtomPrep.PinMerge.RosterJointBook
