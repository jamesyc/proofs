module
public import BHPT.AtomBulkFinishDoorMerge

@[expose] public section

/-! # Actual ordinary purchases avoid the residual terminal ink -/

namespace BHPT.AtomPrep
open Coins Nibble Binary PinMerge PinColor
variable {v g j c M r : Nat} {S : Fin j→AtomTemplate v g}
    {P : BulkPaint v g c} {I : BulkInk c} {A B : BulkProgram S P}
    {home : Fin g→Fin v→Prop} {p ρ : Rat}
    {st : BulkStatus v g} {σ : BulkTape v g c}

namespace PinMerge


theorem other_of_color {a : NativePort v g} {w : Fin c}
    (color : P.color st σ a=some w) (other : w≠(P.stock a).terminal) :
    P.color st σ a≠some (P.stock a).terminal :=
  fun h => other (Option.some.inj (color.symm.trans h))

namespace BulkProgram.Inked
variable {aux : Bool} (colors : P.PrivateInk I) (ink : A.Inked I aux)

include colors ink in
theorem fresh_ink {t : AtomChoice S} (m : t∈A.live st σ) {x}
    (k : x∈t.slots) : P.color st σ (guestSlotPort x.1 x.2)≠some (P.stock (guestSlotPort x.1 x.2)).terminal := by
  obtain ⟨i,actual⟩ := A.slot_color st σ t m x k
  rw [ink.slot] at actual
  apply other_of_color actual
  unfold BulkInk.slot
  split
  · exact colors.backupSlot _ _
  exact colors.ordinarySlot _ _

include colors ink in
theorem physical_ink {t : AtomChoice S} (m : t∈A.live st σ) {e}
    (k : e∈t.edges) : P.color st σ (physicalPort e)≠some (P.stock (physicalPort e)).terminal := by
  obtain ⟨i,_,actual⟩ := A.edge_color st σ t m e k
  obtain ⟨R,law⟩ := ink.edge t.1
  rw [law] at actual
  apply other_of_color actual
  unfold BulkInk.edge
  split
  · exact colors.backupEdge _
  split
  · exact colors.ordinaryEdge _
  exact colors.secondary _

end BulkProgram.Inked

end PinMerge

namespace BulkReceipt

variable {Q' : State (atomChoiceHypergraph (A.live st σ))}
    (R : BulkReceipt (A.live st σ) (B.live st σ) Q' M)
    (colors : P.PrivateInk I) (ordinary : A.Inked I false) (backup : B.Inked I true)
    {keep : NativePort v g→Bool}
    (bits : ∀ u,(st u).protectedBit= !(keep u))

include colors ordinary backup in
theorem no_terminal_slot {i y} (m : (i,y)∈R.paid.choices.flatMap AtomChoice.slots) :
    P.color st σ (guestSlotPort i y)≠some (P.stock (guestSlotPort i y)).terminal := by
  obtain ⟨t,mt,n⟩ := List.mem_flatMap.mp m
  rcases R.from_either mt with h|h
  · exact ordinary.fresh_ink colors h n
  exact backup.fresh_ink colors h n

include colors ordinary backup in
theorem no_terminal_edge {e} (m : e∈R.paid.choices.flatMap AtomChoice.edges) :
    P.color st σ (physicalPort e)≠some (P.stock (physicalPort e)).terminal := by
  obtain ⟨t,mt,n⟩ := List.mem_flatMap.mp m
  rcases R.from_either mt with h|h
  · exact ordinary.physical_ink colors h n
  exact backup.physical_ink colors h n


end BulkReceipt
end BHPT.AtomPrep
