module
public import BHPT.AtomAnchorApplied
public import BHPT.SmallCoreLedger

@[expose] public section

/-! A single physical/direct/link ledger for all guests. A prefix
update changes the labels of one as yet unplaced original source
vertex. In particular no previous probabilistic read changes. -/
namespace BHPT.AtomPrep

open PinMerge
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}

abbrev FamilyAnchorSite (F : Family g) := (i : Fin g) × Fin (F i).order
abbrev NamedPrefix (D : AtomDecomposition F K) (v : Nat) (i : Fin g) :=
  (depth : Nat) × AnchorPrefix (D i) depth v

def extendGuest (A : (i : Fin g)→NamedPrefix D v i) (i : Fin g)
    (next : AnchorPrefix (D i) ((A i).1+1) v) (j : Fin g) : NamedPrefix D v j :=
  if h : j=i then h.symm ▸ (⟨(A i).1+1,next⟩ : NamedPrefix D v i) else A j

@[simp] theorem extend_guest_self (A : (i : Fin g)→NamedPrefix D v i) (i : Fin g)
    (next : AnchorPrefix (D i) ((A i).1+1) v) : extendGuest A i next i=⟨(A i).1+1,next⟩ := by
  simp [extendGuest]

theorem extend_guest_other (A : (i : Fin g)→NamedPrefix D v i) (i j : Fin g)
    (next : AnchorPrefix (D i) ((A i).1+1) v) (ne : j≠i) : extendGuest A i next j=A j := by
  simp [extendGuest,ne]

/-- Source ordering and live capacities shared across every guest.
The caps are fixed at the start. Physical payments have unique
ownership; logical link activations can reuse a pair up to its cap. -/
structure FamilyAnchorState (D : AtomDecomposition F K) (v : Nat)
    (oldSlots : Fin g→List (Fin v)) (oldEdges : List (Edge v)) where
  A : (i : Fin g)→NamedPrefix D v i
  S : AnchorGuardStock v g
  bounded : ∀ i,(A i).1≤(D i).newOrder.length
  oldCover : ∀ i,∀ x∈(D i).old,(A i).2.label x∈oldSlots i
  newCover : ∀ i,∀ x∈(D i).newOrder.take (A i).1,(A i).2.label x∈S.newSlots i
  slots : ∀ i,(oldSlots i++S.newSlots i).Nodup
  slotCount : ∀ i,(S.newSlots i).length=(A i).1
  edges : (oldEdges++S.liveDirect).Nodup
  pair : ∀ x y,labelMultiplicity (oldNeighbors S.allLinks x) y≤S.pairCap
  away : ∀ i,(A i).2.NewAway (hubIncidence (rosterHome S.fixedHubs)) S.radius

namespace FamilyAnchorState

variable {O : Fin g→List (Fin v)} {E : List (Edge v)}

def done (P : FamilyAnchorState D v O E) := ∀ i,(P.A i).1=(D i).newOrder.length

def total (P : FamilyAnchorState D v O E) :=
  Series fun i => (P.A i).1

def available (_ : FamilyAnchorState D v O E) :=
  Series fun i => (D i).newOrder.length

theorem total_le (P : FamilyAnchorState D v O E) : P.total≤P.available :=
  series_le _ _ P.bounded

theorem done_or_step (P : FamilyAnchorState D v O E) :
    P.done ∨ ∃ i,(P.A i).1<(D i).newOrder.length := by
  classical
  by_cases h : P.done
  · exact .inl h
  · exact .inr (Classical.byContradiction fun no => h (fun i =>
      Nat.le_antisymm (P.bounded i) (Nat.le_of_not_lt (fun lt => no ⟨i,lt⟩))))

theorem slots_other (P : FamilyAnchorState D v O E) {i j : Fin g}
    {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge) (ne : j≠i) :
    R.nextStock.newSlots j=P.S.newSlots j := by
  simp [OriginalAnchorReceipt.nextStock,AnchorGuardStock.updated,ne]

def advance (P : FamilyAnchorState D v O E) (good : D.Sound)
    (i : Fin g) {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge) :
    FamilyAnchorState D v O E where
  A := extendGuest P.A i (R.nextPrefix (good i))
  S := R.nextStock
  bounded j := by
    by_cases e : j=i
    · subst j
      simpa only [extend_guest_self] using Nat.succ_le_of_lt hk
    · rw [extend_guest_other _ _ _ _ e]
      exact P.bounded j
  oldCover j := by
    by_cases e : j=i
    · subst j
      intro x hx
      change (extendGuest P.A i (R.nextPrefix (good i)) i).2.label x∈O i
      rw [extend_guest_self,R.previous_labels_preserved (good i) (List.mem_append_left _ hx)]
      exact P.oldCover i x hx
    · rw [extend_guest_other _ _ _ _ e]
      exact P.oldCover j
  newCover j := by
    by_cases e : j=i
    · subst j
      intro x hx
      have hx' : x∈(D i).newOrder.take ((P.A i).1+1) := by simpa only [extend_guest_self] using hx
      change (extendGuest P.A i (R.nextPrefix (good i)) i).2.label x∈R.nextStock.newSlots i
      rw [extend_guest_self]
      exact R.current_coverage (good i) (P.newCover i) x hx'
    · rw [extend_guest_other _ _ _ _ e,P.slots_other R e]
      exact P.newCover j
  slots j := by
    by_cases e : j=i
    · subst j
      exact R.slots
    · rw [P.slots_other R e]
      exact P.slots j
  slotCount j := by
    by_cases e : j=i
    · subst j
      change (R.nextStock.newSlots i).length=(extendGuest P.A i (R.nextPrefix (good i)) i).1
      rw [extend_guest_self]
      simp [OriginalAnchorReceipt.nextStock,AnchorGuardStock.updated,P.slotCount]
    · rw [extend_guest_other _ _ _ _ e,P.slots_other R e]
      exact P.slotCount j
  edges := R.edges
  pair := R.pairStock
  away j := by
    by_cases e : j=i
    · subst j
      change ((extendGuest P.A i (R.nextPrefix (good i)) i).2).NewAway _ _
      rw [extend_guest_self]
      exact R.new_away_preserved (good i) (P.away i)
    · rw [extend_guest_other _ _ _ _ e]
      exact P.away j

theorem previous_label (P : FamilyAnchorState D v O E) (good : D.Sound)
    (i j : Fin g) {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge)
    {x : Fin (F j).order} (m : x∈(D j).placedIDs (P.A j).1) :
    ((P.advance good i R).A j).2.label x=(P.A j).2.label x := by
  change ((extendGuest P.A i (R.nextPrefix (good i))) j).2.label x=_
  by_cases e : j=i
  · subst j
    rw [extend_guest_self]
    exact R.previous_labels_preserved (good i) m
  · rw [extend_guest_other _ _ _ _ e]

theorem next_label (P : FamilyAnchorState D v O E) (good : D.Sound)
    (i : Fin g) {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge) :
    ((P.advance good i R).A i).2.label ((D i).current (P.A i).1 hk)=R.site := by
  change ((extendGuest P.A i (R.nextPrefix (good i))) i).2.label _=_
  rw [extend_guest_self]
  simp [OriginalAnchorReceipt.nextPrefix,AnchorPrefix.extend]

theorem slot_depth_step (P : FamilyAnchorState D v O E) (good : D.Sound)
    (i : Fin g) {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge) :
    (fun j => ((P.advance good i R).A j).1)=SmallCore.bump (fun j => (P.A j).1) i 1 := by
  funext j
  change (extendGuest P.A i (R.nextPrefix (good i)) j).1=_
  by_cases e : j=i
  · subst j
    simp [SmallCore.bump]
  · rw [extend_guest_other _ _ _ _ e]
    simp [SmallCore.bump,Ne.symm e]

theorem total_step (P : FamilyAnchorState D v O E) (good : D.Sound)
    (i : Fin g) {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge) :
    (P.advance good i R).total=P.total+1 := by
  unfold total
  rw [P.slot_depth_step good i R,SmallCore.bump_total]

theorem available_invariant (P : FamilyAnchorState D v O E) (good : D.Sound)
    (i : Fin g) {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge) :
    (P.advance good i R).available=P.available := rfl

/-- Gap-free advance when the weighted native row supplier is
valid on every reached prefix. Piv carries the still-evolving
quantitative proof (exact source/legal bank invariants are already in
the prefix). No recoloring or replacement of earlier labels occurs. -/
theorem finish_under (good : D.Sound) (start : FamilyAnchorState D v O E)
    (Piv : FamilyAnchorState D v O E→Prop) (first : Piv start)
    (choose : ∀ (P : FamilyAnchorState D v O E),Piv P→∀ i,
      ∀ (hk : (P.A i).1<(D i).newOrder.length),
      ∃ (tag : AnchorTags v g) (charge : Nat)
        (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge),
      Piv (P.advance good i R)) :
    ∃ final : FamilyAnchorState D v O E,final.done ∧ Piv final := by
  have go (r : Nat) : ∀ P : FamilyAnchorState D v O E,Piv P→P.available-P.total=r→
      ∃ final : FamilyAnchorState D v O E,final.done ∧ Piv final := by
    induction r with
    | zero =>
      intro P hit eq
      rcases P.done_or_step with done|⟨i,hk⟩
      · exact ⟨P,done,hit⟩
      obtain ⟨tag,charge,R,_⟩ := choose P hit i hk
      have a := (P.advance good i R).total_le
      rw [P.total_step good i R,P.available_invariant good i R] at a
      omega
    | succ r ih =>
      intro P hit eq
      rcases P.done_or_step with done|⟨i,hk⟩
      · exact ⟨P,done,hit⟩
      obtain ⟨tag,charge,R,legal⟩ := choose P hit i hk
      apply ih _ legal
      rw [P.total_step good i R,P.available_invariant good i R]
      omega
  exact go _ start first rfl

end FamilyAnchorState
end BHPT.AtomPrep
