module
public import BHPT.AtomAnchorFamily
public import BHPT.AtomDecompBoundary

@[expose] public section

namespace BHPT.AtomPrep

open PinMerge
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)}

namespace FamilyAnchorState

def label (P : FamilyAnchorState D v O E) (i : Fin g) := (P.A i).2.label

def active (P : FamilyAnchorState D v O E) (o : Leaf.Occurrence F) : Prop :=
  o∈Leaf.occurrences F ∧
    o.2.low∈(D o.1).placedIDs (P.A o.1).1 ∧ o.2.high∈(D o.1).placedIDs (P.A o.1).1

def Act (P : FamilyAnchorState D v O E) (b : AnchorPair F) : Prop :=
  b.2.1∈(D b.1).newOrder.take (P.A b.1).1 ∧ b.2.2∈(D b.1).earlier b.2.1

def imageName (P : FamilyAnchorState D v O E) (o : Leaf.Occurrence F) :=
  AtomDecomposition.name P.label o

def pairName (P : FamilyAnchorState D v O E) (b : AnchorPair F) :=
  Orientation.name (P.label b.1 b.2.2,P.label b.1 b.2.1)

theorem previously_placed (P : FamilyAnchorState D v O E) (good : D.Sound)
    (i j : Fin g) {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge)
    {x : Fin (F j).order} (m : x∈(D j).placedIDs (P.A j).1) :
    x∈(D j).placedIDs ((P.advance good i R).A j).1 := by
  change _∈(D j).placedIDs (extendGuest P.A i (R.nextPrefix (good i)) j).1
  by_cases e : j=i
  · subst j
    rw [extend_guest_self,(D i).placed_succ _ hk]
    exact List.mem_append_left _ m
  · rwa [extend_guest_other _ _ _ _ e]

theorem old_act (P : FamilyAnchorState D v O E) (good : D.Sound)
    (i : Fin g) {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge)
    {b : AnchorPair F} (h : P.Act b) : (P.advance good i R).Act b := by
  refine ⟨?_,h.2⟩
  change b.2.1∈(D b.1).newOrder.take (extendGuest P.A i (R.nextPrefix (good i)) b.1).1
  by_cases e : b.1=i
  · subst i
    rw [extend_guest_self,List.take_succ_eq_append_getElem hk]
    exact List.mem_append_left _ h.1
  · rw [extend_guest_other _ _ _ _ e]
    exact h.1

theorem allowed_act (P : FamilyAnchorState D v O E) (good : D.Sound)
    {b : AnchorPair F} (h : P.Act b) :
    b.2.1∈(D b.1).placedIDs (P.A b.1).1 ∧ b.2.2∈(D b.1).placedIDs (P.A b.1).1 := by
  refine ⟨List.mem_append_right _ h.1,?_⟩
  rcases (good b.1).earlier_prior _ h.2 with o|⟨n,l⟩
  · exact List.mem_append_left _ o
  · have bnd := ((D b.1).mem_taken_iff (good b.1) _ _).mp h.1
    exact List.mem_append_right _ (((D b.1).mem_taken_iff (good b.1) _ _).mpr
      ⟨n,Nat.lt_trans l bnd.2⟩)

theorem old_pairName (P : FamilyAnchorState D v O E) (good : D.Sound)
    (i : Fin g) {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge)
    {b : AnchorPair F} (h : P.Act b) : (P.advance good i R).pairName b=P.pairName b := by
  obtain ⟨a,p⟩ := P.allowed_act good h
  unfold pairName label
  rw [P.previous_label good i _ R a,P.previous_label good i _ R p]

theorem split_activated (P : FamilyAnchorState D v O E) (good : D.Sound)
    (i : Fin g) {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge)
    {b : AnchorPair F} (m : (P.advance good i R).Act b) :
    P.Act b ∨ ∃ p∈(D i).earlier ((D i).current (P.A i).1 hk),
      b=⟨i,((D i).current (P.A i).1 hk,p)⟩ := by
  obtain ⟨j,a,p⟩ := b
  change a∈(D j).newOrder.take (extendGuest P.A i (R.nextPrefix (good i)) j).1 ∧
    p∈(D j).earlier a at m
  by_cases e : j=i
  · subst j
    rw [extend_guest_self,List.take_succ_eq_append_getElem hk,List.mem_append,List.mem_singleton] at m
    obtain ⟨past,h⟩ := m
    rcases past with old|eq
    · exact .inl ⟨old,h⟩
    · subst a
      exact .inr ⟨p,h,rfl⟩
  · rw [extend_guest_other _ _ _ _ e] at m
    exact .inl m

theorem new_pairName (P : FamilyAnchorState D v O E) (good : D.Sound)
    (i : Fin g) {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge)
    {p} (m : p∈(D i).earlier ((D i).current (P.A i).1 hk)) :
    (P.advance good i R).pairName ⟨i,((D i).current (P.A i).1 hk,p)⟩ =
      Orientation.name (P.label i p,R.site) := by
  unfold pairName label
  rw [P.previous_label good i i R ((D i).all_earlier_placed (good i) _ hk m),
    P.next_label good i R]

def linkStep (P : FamilyAnchorState D v O E) (i : Fin g)
    {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge) :
    List (AnchorPair F × Edge v) :=
  AtomDecomposition.linkBlock i ((D i).current (P.A i).1 hk)
    ((D i).earlier ((D i).current (P.A i).1 hk)) (P.label i) R.site R.earlierNe

theorem link_step_edge (P : FamilyAnchorState D v O E) (i : Fin g)
    {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge) :
    (P.linkStep i R).map Prod.snd=edgesAtAnchor ((P.A i).2.earlierLabels hk) R.site R.earlierNe :=
  AtomDecomposition.linkBlock_payment ..

/-- An occurrence list, not a set. Logical links on the same host
pair in distinct guests each retain their own ID and cap debit. -/
structure LinkHistory (P : FamilyAnchorState D v O E) where
  book : List (AnchorPair F × Edge v)
  exact : book.map Prod.snd=P.S.allLinks
  covers : ∀ b,P.Act b→∃ e,(b,e)∈book ∧ e.val=P.pairName b

def LinkHistory.advance {P : FamilyAnchorState D v O E} (I : P.LinkHistory) (good : D.Sound)
    (i : Fin g) {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge) :
    (P.advance good i R).LinkHistory where
  book := I.book++P.linkStep i R
  exact := by
    rw [List.map_append,I.exact,P.link_step_edge]
    rfl
  covers b m := by
    rcases P.split_activated good i R m with old|⟨p,pm,rfl⟩
    · obtain ⟨e,h,n⟩ := I.covers b old
      exact ⟨e,List.mem_append_left _ h,n.trans (P.old_pairName good i R old).symm⟩
    · let ne := R.earlierNe (P.label i p) (List.mem_map.mpr ⟨p,pm,rfl⟩)
      refine ⟨Edge.ofDistinct _ _ ne,List.mem_append_right _ ?_,?_⟩
      · exact List.mem_map.mpr ⟨⟨p,pm⟩,List.mem_attach _ _,rfl⟩
      · exact (Leaf.name_ofDistinct ne).trans (P.new_pairName good i R pm).symm

theorem full_placed (P : FamilyAnchorState D v O E) (done : P.done) (i : Fin g) :
    (D i).placedIDs (P.A i).1=(D i).anchors := by
  rw [done i,AnchorTopology.placedIDs,List.take_length]
  rfl

theorem LinkHistory.bulk_cap {P : FamilyAnchorState D v O E} (H : P.LinkHistory)
    (done : P.done) (I : D.Installed v) (names : I.label=P.label)
    (cap : D.NonhubCap P.S.pairCap) : BulkBoundaryCap I.templates P.S.pairCap := by
  apply I.bulk_cap cap H.book
  · intro b m
    have newMem : b.2.1∈(D b.1).newOrder.take (P.A b.1).1 := by rw [done b.1,List.take_length]; exact m.1
    obtain ⟨e,em,en⟩ := H.covers b ⟨newMem,List.mem_append_right _ m.2⟩
    exact ⟨e,em,by simpa only [names,pairName] using en⟩
  · rw [H.exact]
    exact fun x y _ => P.pair x y

end FamilyAnchorState
end BHPT.AtomPrep
