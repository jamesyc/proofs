module
public import BHPT.AtomNativeNonterminal

@[expose] public section

namespace BHPT.AtomPrep.FamilyAnchorState
open Coins Nibble PinMerge PinColor
variable {g K v c : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)}
namespace KeepsNew

theorem advance_terminal {A : NativeAnchorState D v O E} (P : NativeAnchorPaint v g c) (C : P.PrivateInk)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (H : KeepsNew (notTerminal P.stock st σ) A) (good : D.Sound) (i : Fin g) {hk p}
    (R : A.cur.AnchorRow i hk p) (u : Fin v) (pos : 0<R.mass u) (tags : R.tags=P.tags st σ) :
    KeepsNew (notTerminal P.stock st σ) (A.next good i R u pos) := by
  let W := (R.paid u pos).val
  have h := (AnchorGuardStock.law_support W.positive).2
  let k := notTerminal P.stock st σ
  have ks : k (guestSlotPort i W.site)=true := by
    cases b : k (guestSlotPort i W.site)
    · have gone := P.slot_zero_terminal C st σ i W.site b
      have z := (congrArg (fun t : AnchorTags v g => t.slot i W.site) tags).trans gone
      exact False.elim (h (PinMerge.AnchorTags.raw_zero_slot R.tags i _ _ z))
    · rfl
  have ke (x : Fin v) (m : x∈(A.cur.A i).2.directLabels hk) :
      k (physicalPort (Edge.ofDistinct x W.site (W.directNe x m)))=true := by
    cases b : k (physicalPort (Edge.ofDistinct x W.site (W.directNe x m)))
    · have gone := P.edge_zero_terminal C st σ x W.site (W.directNe x m) b
      have z := (congrArg (fun t : AnchorTags v g => t.direct x W.site) tags).trans gone
      exact False.elim (h (PinMerge.AnchorTags.raw_zero_edge R.tags i _ m z))
    · rfl
  constructor
  · intro j y hy
    change y∈(if j=i then W.site::A.cur.S.newSlots j else A.cur.S.newSlots j) at hy
    by_cases e : j=i
    · subst j
      rw [ite_eq_left rfl] at hy
      rcases List.mem_cons.mp hy with rfl|z
      · exact ks
      · exact H.slots i y z
    · rw [ite_eq_right e] at hy
      exact H.slots j y hy
  · intro e he
    change e∈A.cur.S.liveDirect++edgesAtAnchor ((A.cur.A i).2.directLabels hk) W.site W.directNe at he
    rcases List.mem_append.mp he with h|h
    · exact H.edges e h
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      exact ke x.val x.property

end KeepsNew

namespace NativeAnchorRun
variable {A B : NativeAnchorState D v O E} {p : Rat} {good : D.Sound} {W : List (Fin g)}

theorem reached_away_terminal (R : NativeAnchorRun good p A W) (P : NativeAnchorPaint v g c) (C : P.PrivateInk)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (first : KeepsNew (notTerminal P.stock st σ) A)
    (I : NativeAnchorState D v O E→Prop) (X : StepRule D v O E p)
    (tape : R.Consistent I (fun V i h row => row.tags=P.tags st σ ∧ X V i h row))
    {u : Trace v} (reached : R.Reaches B u) : KeepsNew (notTerminal P.stock st σ) B := by
  induction R generalizing u with
  | finish V _ =>
    cases u with
    | nil =>
      have e : B=V := reached
      exact e.symm ▸ first
    | cons _ _ => exact False.elim reached
  | draw V i U hh row next ih =>
    cases u with
    | nil => exact False.elim reached
    | cons y tail =>
      obtain ⟨pos,h⟩ := reached
      have future := first.advance_terminal P C st σ good i row y pos tape.2.1.1
      exact ih y pos future (tape.2.2 y pos) h

end NativeAnchorRun
end BHPT.AtomPrep.FamilyAnchorState
