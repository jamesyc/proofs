module
public import BHPT.SmallCoreExceptionalOrdinaryClosure

@[expose] public section

namespace BHPT.SmallCore.Assisted

/-- Exactly the non-assisted exceptional-to-passive requests in the
large regime, after the native peel. The same set is paid by the
single, cyclic and spread auxiliary mechanisms. -/
def auxiliaryCut (P Z C : List (Fin w)) (e : Edge w) : Prop :=
  (e.low∈P ∧ e.high∈Z ∧ e.high∉C) ∨
  (e.high∈P ∧ e.low∈Z ∧ e.low∉C)

/-- Decompose the physical survivor panel into the actual K_Z,
non-assisted auxiliary cut and the remaining assisted P–C zone.
This is the large-regime counterpart of the small-panel debit
identity, and it classifies every edge rather than only degrees. -/
theorem large_panel_partition (P Z C : List (Fin w))
    (sep : ∀ x∈P,x∉Z) (sub : C⊆Z) (e : Edge w) :
    onPanel (Z++P) e ↔ onPanel Z e ∨ auxiliaryCut P Z C e ∨ e∈(cutZone P C).edges := by
  unfold cutZone auxiliaryCut onPanel
  rw [mem_debitForest,clique_iff_onPanel,clique_iff_onPanel]
  unfold onPanel
  simp only [List.mem_append]
  have a := sep e.low
  have b := sep e.high
  have c : e.low∈C→e.low∈Z := fun h => sub h
  have d : e.high∈C→e.high∈Z := fun h => sub h
  grind

theorem large_cut_away (P Z C : List (Fin w)) (sep : ∀ x∈P,x∉Z)
    (e : Edge w) (cut : e∈(cutZone P C).edges) :
    ¬onPanel Z e ∧ ¬auxiliaryCut P Z C e := by
  obtain ⟨inside,off⟩ := mem_debitForest.mp cut
  obtain ⟨lo,hi⟩ := clique_iff_onPanel.mp inside
  have cl : ¬(e.low∈C ∧ e.high∈C) := fun h => off (clique_iff_onPanel.mpr h)
  have a := List.mem_append.mp lo
  have b := List.mem_append.mp hi
  constructor
  · rintro ⟨l,h⟩
    exact cl ⟨a.resolve_left (fun p => sep _ p l),b.resolve_left (fun p => sep _ p h)⟩
  · rintro (⟨_,h,n⟩|⟨_,l,n⟩)
    · exact n (b.resolve_left (fun p => sep _ p h))
    · exact n (a.resolve_left (fun p => sep _ p l))

/-- The large exceptional physical remainder becomes the actual
assisted/passive row graph. Earlier peel, selected and auxiliary
edges have their native support and account for the other three
parts of the clique. -/
theorem large_history_residual {F : Fin w→Tree} {P E Z C : List (Fin w)} {D : List (Edge w)}
    (peel : PeelRun F P E Z D) (nd : (E++P).Nodup)
    (sub : C⊆Z)
    (K A : List (Edge w)) (selected : ∀ e,e∈K ↔ onPanel Z e)
    (aux : ∀ e,e∈A ↔ auxiliaryCut P Z C e)
    (B : AssistedPayments (cutZone P C) P C.length (P++C).length) :
    ∀ e,e∈(debitForest (cliqueZone (E++P)) (D++(K++(A++B.paid)))).edges ↔ e∈B.residual.edges := by
  have sep (x : Fin w) (px : x∈P) : x∉Z := fun z =>
    (List.nodup_append.mp nd).2.2 x (peel.remain z) x px rfl
  have big (x : Fin w) (xs : x∈Z++P) : x∈E++P :=
    (List.mem_append.mp xs).elim (fun z => List.mem_append_left _ (peel.remain z)) (List.mem_append_right _)
  intro e
  unfold AssistedPayments.residual
  rw [mem_debitForest,mem_debitForest,clique_iff_onPanel]
  simp only [List.mem_append]
  constructor
  · rintro ⟨loc,unpaid⟩
    have survive : onPanel (Z++P) e := by
      by_cases fail : onPanel (Z++P) e
      · exact fail
      · exact False.elim (unpaid (.inl ((peel.debit_spec nd e).mpr ⟨loc.1,loc.2,fail⟩)))
    rcases (large_panel_partition P Z C sep sub e).mp survive with z|a|c
    · exact False.elim (unpaid (.inr (.inl ((selected e).mpr z))))
    · exact False.elim (unpaid (.inr (.inr (.inl ((aux e).mpr a)))))
    · exact ⟨c,fun used => unpaid (.inr (.inr (.inr used)))⟩
  · rintro ⟨cut,no⟩
    have survive := (large_panel_partition P Z C sep sub e).mpr (.inr (.inr cut))
    refine ⟨⟨big _ survive.1,big _ survive.2⟩,?_⟩
    have rest := large_cut_away P Z C sep e cut
    rintro (spent|spent|spent|spent)
    · exact ((peel.debit_spec nd e).mp spent).2.2 survive
    · exact rest.1 ((selected e).mp spent)
    · exact rest.2 ((aux e).mp spent)
    · exact no spent

theorem large_history_nodup {F : Fin w→Tree} {P E Z C : List (Fin w)} {D : List (Edge w)}
    (peel : PeelRun F P E Z D) (nd : (E++P).Nodup) (sub : C⊆Z)
    (K A : List (Edge w)) (kn : K.Nodup) (an : A.Nodup)
    (selected : ∀ e∈K,onPanel Z e) (aux : ∀ e∈A,auxiliaryCut P Z C e)
    (B : AssistedPayments (cutZone P C) P C.length (P++C).length) :
    (D++(K++(A++B.paid))).Nodup := by
  have sep (x : Fin w) (px : x∈P) : x∉Z := fun z =>
    (List.nodup_append.mp nd).2.2 x (peel.remain z) x px rfl
  have fit (e : Edge w) (h : e∈K++(A++B.paid)) : onPanel (Z++P) e := by
    apply (large_panel_partition P Z C sep sub e).mpr
    rcases List.mem_append.mp h with k|more
    · exact .inl (selected e k)
    · exact .inr ((List.mem_append.mp more).elim (fun a => .inl (aux e a))
        (fun b => .inr (B.physical b)))
  apply List.nodup_append.mpr
  refine ⟨peel.debit_distinct nd,?_,fun e em f fm eq =>
    ((peel.debit_spec nd e).mp em).2.2 (eq.symm ▸ fit f fm)⟩
  apply List.nodup_append.mpr
  refine ⟨kn,?_,?_⟩
  · exact List.nodup_append.mpr ⟨an,B.disjoint,fun _ em f fm eq =>
      ((large_cut_away P Z C sep f (B.physical fm)).2) (eq ▸ aux _ em)⟩
  · intro e em f fm eq
    subst f
    rcases List.mem_append.mp fm with a|b
    · have inside := selected e em
      exact (aux e a).elim (fun h => sep _ h.1 inside.1) (fun h => sep _ h.1 inside.2)
    · exact (large_cut_away P Z C sep e (B.physical b)).1 (selected e em)

/-- With no passive labels, the native peel and actual K_Z receipt
already cover the complete exception panel. -/
theorem no_passive_history {F : Fin w→Tree} {E Z : List (Fin w)} {D : List (Edge w)}
    (peel : PeelRun F [] E Z D) (nd : E.Nodup) (K : List (Edge w))
    (selected : ∀ e,onPanel Z e→e∈K) :
    ∀ x∈E,∀ y∈E,x≠y→Orientation.name (x,y)∈(D++K).map Subtype.val := by
  apply clique_join_covered E D K (cliqueZone Z) ?_ (fun {_} h => selected _ (clique_iff_onPanel.mp h))
  intro e
  rw [mem_debitForest,clique_iff_onPanel,clique_iff_onPanel]
  have old := peel.debit_spec (by simpa only [List.append_nil] using nd) e
  simp only [List.append_nil] at old
  constructor
  · rintro ⟨on,live⟩
    by_cases hit : onPanel Z e
    · exact hit
    · exact False.elim (live (old.mpr ⟨on.1,on.2,hit⟩))
  · intro hit
    exact ⟨⟨peel.remain hit.1,peel.remain hit.2⟩,fun h => (old.mp h).2.2 hit⟩


end BHPT.SmallCore.Assisted
