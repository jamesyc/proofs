module
public import BHPT.AtomAnchorHistory

@[expose] public section

/-! Original edge owners, separate from logical links. Every retained
physical payment has the exact sorted endpoint pair under the
installed source labels, including across distinct guests. -/
namespace BHPT.AtomPrep.FamilyAnchorState

open PinMerge
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)}

theorem label_in_book (P : FamilyAnchorState D v O E) (i : Fin g) (x : Fin (F i).order)
    (m : x∈(D i).placedIDs (P.A i).1) : P.label i x∈O i++P.S.newSlots i :=
  (P.A i).2.placed_from_slot_banks _ _ (P.oldCover i) (P.newCover i)
    (List.mem_map.mpr ⟨x,m,rfl⟩)

theorem old_imageName (P : FamilyAnchorState D v O E) (good : D.Sound)
    (i : Fin g) {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge)
    {o : Leaf.Occurrence F} (m : P.active o) : (P.advance good i R).imageName o=P.imageName o := by
  unfold imageName AtomDecomposition.name label
  rw [P.previous_label good i _ R m.2.1,P.previous_label good i _ R m.2.2]

theorem AnchorTopology.prior_from_placed {i : Fin g} (P : FamilyAnchorState D v O E)
    (good : D.Sound) (hk : (P.A i).1<(D i).newOrder.length) {p}
    (m : p∈(D i).placedIDs (P.A i).1) : (D i).Prior p ((D i).current (P.A i).1 hk) := by
  rcases List.mem_append.mp m with past|now
  · exact .inl past
  · obtain ⟨n,e⟩ := ((D i).mem_taken_iff (good i) _ _).mp now
    exact .inr ⟨n,by rwa [(D i).current_index (good i) _ hk]⟩

def directSource (P : FamilyAnchorState D v O E) (good : D.Sound) (i : Fin g)
    (hk : (P.A i).1<(D i).newOrder.length) (p : Fin (F i).order)
    (m : p∈(D i).direct ((D i).current (P.A i).1 hk)) : Leaf.Occurrence F :=
  ⟨i,Edge.ofDistinct p ((D i).current (P.A i).1 hk)
    (Graph.adj_ne (((good i).directExact _ _).mp m).2.2)⟩

theorem active_split (P : FamilyAnchorState D v O E) (good : D.Sound)
    (i : Fin g) {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge)
    {o : Leaf.Occurrence F} (m : (P.advance good i R).active o) :
    P.active o ∨ ∃ (p : Fin (F i).order)
      (h : p∈(D i).direct ((D i).current (P.A i).1 hk)),o=P.directSource good i hk p h := by
  obtain ⟨j,e⟩ := o
  have mo := m.1
  have m := m.2
  change e.low∈(D j).placedIDs (extendGuest P.A i (R.nextPrefix (good i)) j).1 ∧
    e.high∈(D j).placedIDs (extendGuest P.A i (R.nextPrefix (good i)) j).1 at m
  by_cases w : j=i
  · subst j
    rw [extend_guest_self,(D i).placed_succ _ hk,List.mem_append,List.mem_singleton,
      List.mem_append,List.mem_singleton] at m
    let a := (D i).current (P.A i).1 hk
    have ne := e.low_ne_high
    have newMem : a∈(D i).newOrder := List.getElem_mem hk
    have adj : (F i).graph.Adj e.low e.high :=
      ⟨e,Leaf.occurs_iff.mp mo,.inl ⟨rfl,rfl⟩⟩
    rcases m with ⟨lo|eq₁,hi|eq₂⟩
    · exact .inl ⟨mo,lo,hi⟩
    · have ar : (F i).graph.Adj e.low ((D i).current (P.A i).1 hk) := eq₂ ▸ adj
      have er := ((good i).directExact _ _).mpr
        ⟨newMem,AnchorTopology.prior_from_placed P good hk lo,ar⟩
      exact .inr ⟨e.low,er,congrArg (Sigma.mk i) (show e=Edge.ofDistinct e.low a _ by
        apply Subtype.ext
        symm
        rw [Leaf.name_ofDistinct,show a=e.high from eq₂.symm,
          ←Leaf.name_ofDistinct e.low_ne_high,Edge.canonical_low_high])⟩
    · have ar : (F i).graph.Adj e.high ((D i).current (P.A i).1 hk) := eq₁ ▸ (F i).graph.adj_symm adj
      have er := ((good i).directExact _ _).mpr
        ⟨newMem,AnchorTopology.prior_from_placed P good hk hi,ar⟩
      exact .inr ⟨e.high,er,congrArg (Sigma.mk i) (show e=Edge.ofDistinct e.high a _ by
        apply Subtype.ext
        symm
        rw [Leaf.name_ofDistinct,show a=e.low from eq₁.symm,
          ←Leaf.name_ofDistinct e.low_ne_high.symm,Edge.canonical_high_low])⟩
    · exact False.elim (ne (eq₁.trans eq₂.symm))
  · rw [extend_guest_other _ _ _ _ w] at m
    exact .inl ⟨mo,m.1,m.2⟩

theorem direct_source_name (P : FamilyAnchorState D v O E) (good : D.Sound)
    (i : Fin g) {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge)
    {p} (m : p∈(D i).direct ((D i).current (P.A i).1 hk)) :
    (P.advance good i R).imageName (P.directSource good i hk p m)=Orientation.name (P.label i p,R.site) := by
  let a := (D i).current (P.A i).1 hk
  let Q := P.advance good i R
  have ne : p≠a := Graph.adj_ne (((good i).directExact _ _).mp m).2.2
  have n := P.new_pairName good i R (List.mem_append_left _ m)
  change Orientation.name (Q.label i p,Q.label i a)=_ at n
  change Orientation.name (Q.label i (Edge.ofDistinct p a ne).low,
    Q.label i (Edge.ofDistinct p a ne).high)=_
  by_cases lt : p.val<a.val
  · simpa only [Edge.ofDistinct,dite_eq_left lt,Edge.low,Edge.high] using n
  · have sw : Orientation.name (Q.label i a,Q.label i p)=_ :=
      (Orientation.name_swap (Q.label i p,Q.label i a)).trans n
    simpa only [Edge.ofDistinct,dite_eq_right lt,Edge.low,Edge.high] using sw

def directStep (P : FamilyAnchorState D v O E) (good : D.Sound) (i : Fin g)
    {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge) :
    List (Leaf.Occurrence F×Edge v) :=
  ((D i).direct ((D i).current (P.A i).1 hk)).attach.map fun p =>
    (P.directSource good i hk p.val p.property,
      Edge.ofDistinct (P.label i p.val) R.site (R.directNe _ (List.mem_map_of_mem p.property)))

theorem direct_step_pay (P : FamilyAnchorState D v O E) (good : D.Sound) (i : Fin g)
    {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge) :
    (P.directStep good i R).map Prod.snd=edgesAtAnchor ((P.A i).2.directLabels hk) R.site R.directNe := by
  unfold directStep edgesAtAnchor AnchorPrefix.directLabels
  rw [List.attach_map,List.map_map,List.map_map]
  rfl

theorem direct_step_receipt (P : FamilyAnchorState D v O E) (good : D.Sound)
    (i : Fin g) {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge)
    (p : Fin (F i).order) (m : p∈(D i).direct ((D i).current (P.A i).1 hk)) :
    ∃ e,(P.directSource good i hk p m,e)∈P.directStep good i R ∧
      e.val=(P.advance good i R).imageName (P.directSource good i hk p m) := by
  let ne := R.directNe (P.label i p) (List.mem_map_of_mem m)
  refine ⟨Edge.ofDistinct _ _ ne,List.mem_map.mpr ⟨⟨p,m⟩,List.mem_attach _ _,rfl⟩,?_⟩
  rw [Leaf.name_ofDistinct,P.direct_source_name good i R m]

structure PhysicalHistory (P : FamilyAnchorState D v O E) where
  book : List (Leaf.Occurrence F×Edge v)
  exact : book.map Prod.snd=E++P.S.liveDirect
  covers : ∀ o,P.active o→∃ e,(o,e)∈book ∧ e.val=P.imageName o

def PhysicalHistory.advance {P : FamilyAnchorState D v O E} (I : P.PhysicalHistory) (good : D.Sound)
    (i : Fin g) {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge) :
    (P.advance good i R).PhysicalHistory where
  book := I.book++P.directStep good i R
  exact := by
    rw [List.map_append,I.exact,P.direct_step_pay]
    change (E++P.S.liveDirect)++_=E++(P.S.liveDirect++_)
    exact List.append_assoc ..
  covers o m := by
    rcases P.active_split good i R m with base|⟨p,pm,rfl⟩
    · obtain ⟨e,em,n⟩ := I.covers o base
      exact ⟨e,List.mem_append_left _ em,n.trans (P.old_imageName good i R base).symm⟩
    · obtain ⟨e,em,n⟩ := P.direct_step_receipt good i R p pm
      exact ⟨e,List.mem_append_right _ em,n⟩

private theorem pair_rows_unique (L : List (α×β)) (h : (L.map Prod.snd).Nodup)
    {x y} (mx : x∈L) (my : y∈L) (matchPaid : x.2=y.2) : x=y := by
  induction L with
  | nil => simp at mx
  | cons z L ih =>
    obtain ⟨hd,tl⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp mx with rfl|ax <;> rcases List.mem_cons.mp my with rfl|ay
    · rfl
    · exact False.elim (hd (List.mem_map.mpr ⟨_,ay,matchPaid.symm⟩))
    · exact False.elim (hd (List.mem_map.mpr ⟨_,ax,matchPaid⟩))
    · exact ih tl ax ay

theorem PhysicalHistory.unique {P : FamilyAnchorState D v O E} (H : P.PhysicalHistory)
    (o p : Leaf.Occurrence F) (mo : P.active o) (mp : P.active p)
    (e : P.imageName o=P.imageName p) : o=p := by
  obtain ⟨a,aa,an⟩ := H.covers o mo
  obtain ⟨b,bb,bn⟩ := H.covers p mp
  have nd : (H.book.map Prod.snd).Nodup := by rw [H.exact]; exact P.edges
  exact congrArg Prod.fst (pair_rows_unique _ nd aa bb (Subtype.ext (an.trans (e.trans bn.symm))))

/-- The actual source installation; masks are computed from the
same slot and physical banks certified by the source history. -/
def PhysicalHistory.install {P : FamilyAnchorState D v O E} (H : P.PhysicalHistory)
    (good : D.Sound) (complete : P.done) : D.Installed v where
  valid := good
  label := P.label
  slotOK i x := decide (x∉O i++P.S.newSlots i)
  edgeOK e := decide (e∉E++P.S.liveDirect)
  inj i x hx y hy e := (P.A i).2.injection x ((P.full_placed complete i).symm ▸ hx)
    y ((P.full_placed complete i).symm ▸ hy) e
  booked i x hx := decide_eq_false (fun n => n (P.label_in_book i x ((P.full_placed complete i).symm ▸ hx)))
  exclusive o mo p mp n := H.unique o p
    ⟨mo.1,(P.full_placed complete _).symm ▸ mo.2.1,(P.full_placed complete _).symm ▸ mo.2.2⟩
    ⟨mp.1,(P.full_placed complete _).symm ▸ mp.2.1,(P.full_placed complete _).symm ▸ mp.2.2⟩ n
  reserved o mo e name := by
    obtain ⟨u,um,h⟩ := H.covers o
      ⟨mo.1,(P.full_placed complete _).symm ▸ mo.2.1,(P.full_placed complete _).symm ▸ mo.2.2⟩
    refine decide_eq_false (fun n => n ?_)
    have s : e=u := Subtype.ext (name.trans h.symm)
    rw [s,←H.exact]
    exact List.mem_map.mpr ⟨_,um,rfl⟩

end BHPT.AtomPrep.FamilyAnchorState
