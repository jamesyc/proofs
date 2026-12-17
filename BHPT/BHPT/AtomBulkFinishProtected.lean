module
public import BHPT.AtomBulkFinishMenu

@[expose] public section

/-! # Read actual statuses at every purchased slot and physical edge

The main and backup palettes may differ, and a receipt can contain
any combination of the two. Every active purchase has an observed
non-terminal color, so its pin gate was kept and vacant. The
conclusion is about the *final* flat lists, not fractional demand.
-/

namespace BHPT.AtomPrep
open Coins Nibble Binary PinMerge PinColor
variable {v g j c M r : Nat} {S : Fin j→AtomTemplate v g}
    {P : BulkPaint v g c} {I : BulkInk c} {A B : BulkProgram S P}
    {home : Fin g→Fin v→Prop} {p ρ : Rat}
    {st : BulkStatus v g} {σ : BulkTape v g c}

namespace PinMerge

structure BulkPaint.PrivateInk (P : BulkPaint v g c) (I : BulkInk c) : Prop where
  ordinarySlot : ∀ i y,I.ordinarySlot≠(P.stock (guestSlotPort i y)).terminal
  ordinaryEdge : ∀ e,I.ordinaryEdge≠(P.stock (physicalPort e)).terminal
  secondary : ∀ e,I.secondary≠(P.stock (physicalPort e)).terminal
  backupSlot : ∀ i y,I.backupSlot≠(P.stock (guestSlotPort i y)).terminal
  backupEdge : ∀ e,I.backupEdge≠(P.stock (physicalPort e)).terminal

structure BulkProgram.Inked (A : BulkProgram S P) (I : BulkInk c) (aux : Bool) : Prop where
  slot : ∀ a x,(A.menu a).slot x=I.slot aux
  edge : ∀ a,∃ R : RootedBulk (S a),(A.menu a).edge=I.edge R aux

theorem local_inked (L : ∀ a,BulkLocal (S a) P I home r p ρ) (aux : Bool) :
    (localBook L aux).Inked I aux :=
  ⟨fun _ _ => rfl,fun a => ⟨(L a).root,rfl⟩⟩

def Eligible (s : VacancyState) : Prop := s.protectedBit=false ∧ s.vacant=true

theorem eligible_of_color {a : NativePort v g} {w : Fin c}
    (color : P.color st σ a=some w) (other : w≠(P.stock a).terminal) :
    Eligible (st a) := by
  unfold BulkPaint.color ColorStock.finiteChoice at color
  cases u : (st a).protectedBit
  · cases t : (st a).vacant
    · simp only [u,t,Bool.false_eq_true,ite_false] at color
      contradiction
    exact ⟨u,t⟩
  rw [ite_eq_left u] at color
  exact False.elim (other (Option.some.inj color).symm)

namespace BulkProgram.Inked
variable {aux : Bool} (colors : P.PrivateInk I) (ink : A.Inked I aux)

include colors ink in
theorem fresh {t : AtomChoice S} (m : t∈A.live st σ) {x}
    (k : x∈t.slots) : Eligible (st (guestSlotPort x.1 x.2)) := by
  obtain ⟨i,actual⟩ := A.slot_color st σ t m x k
  rw [ink.slot] at actual
  apply eligible_of_color actual
  unfold BulkInk.slot
  split
  · exact colors.backupSlot _ _
  exact colors.ordinarySlot _ _

include colors ink in
theorem physical {t : AtomChoice S} (m : t∈A.live st σ) {e}
    (k : e∈t.edges) : Eligible (st (physicalPort e)) := by
  obtain ⟨i,_,actual⟩ := A.edge_color st σ t m e k
  obtain ⟨R,law⟩ := ink.edge t.1
  rw [law] at actual
  apply eligible_of_color actual
  unfold BulkInk.edge
  split
  · exact colors.backupEdge _
  split
  · exact colors.ordinaryEdge _
  exact colors.secondary _

end BulkProgram.Inked

end PinMerge

namespace BulkReceipt
variable {T U : List (AtomChoice S)} {Q : State (atomChoiceHypergraph T)}

theorem from_either (R : BulkReceipt T U Q M)
    {t} (m : t∈R.paid.choices) : t∈T ∨ t∈U := by
  rw [R.exactChoices] at m
  rcases List.mem_append.mp m with n|n
  · exact .inl (bulk_paid_from_table T Q n)
  exact .inr (R.fromReserve n)

variable {Q' : State (atomChoiceHypergraph (A.live st σ))}
    (R : BulkReceipt (A.live st σ) (B.live st σ) Q' M)
    (colors : P.PrivateInk I) (ordinary : A.Inked I false) (backup : B.Inked I true)
    {keep : NativePort v g→Bool}
    (bits : ∀ u,(st u).protectedBit= !(keep u))

include colors ordinary backup in
theorem eligible_slot {i y} (m : (i,y)∈R.paid.choices.flatMap AtomChoice.slots) :
    Eligible (st (guestSlotPort i y)) := by
  obtain ⟨t,mt,n⟩ := List.mem_flatMap.mp m
  rcases R.from_either mt with h|h
  · exact ordinary.fresh colors h n
  exact backup.fresh colors h n

include colors ordinary backup in
theorem eligible_edge {e} (m : e∈R.paid.choices.flatMap AtomChoice.edges) :
    Eligible (st (physicalPort e)) := by
  obtain ⟨t,mt,n⟩ := List.mem_flatMap.mp m
  rcases R.from_either mt with h|h
  · exact ordinary.physical colors h n
  exact backup.physical colors h n

include colors ordinary backup bits in
theorem guarded_slot {i y} (m : (i,y)∈R.paid.choices.flatMap AtomChoice.slots) :
    keep (guestSlotPort i y)=true := by
  have u := (R.eligible_slot colors ordinary backup m).1
  rw [bits] at u
  simpa using u

include colors ordinary backup bits in
theorem guarded_edge {e} (m : e∈R.paid.choices.flatMap AtomChoice.edges) :
    keep (physicalPort e)=true := by
  have u := (R.eligible_edge colors ordinary backup m).1
  rw [bits] at u
  simpa using u

end BulkReceipt
end BHPT.AtomPrep
