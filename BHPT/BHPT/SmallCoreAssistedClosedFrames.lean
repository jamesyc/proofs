module
public import BHPT.SmallCoreAssistedPanelOwnership
public import BHPT.SmallCoreOriginalLeafFrame
public import BHPT.SmallCoreOriginalPaidRehost

@[expose] public section

namespace BHPT.SmallCore.Assisted.ClosedTransfers
open MultiLeaf

variable {F : Fin w→Tree} {Q W : List (Fin w)} {q n b K d : Nat}
  {M : IterationParameters Q W q n b d}
  {last : IterationStock M ([] : List (ClosedGuest F q K n b)) d}

abbrev OriginalFrame (F : Fin w→Tree) := (i : Fin w) × Frame (F i) (Edge.graphComplete w)
noncomputable def bill (u : OriginalFrame F) : List (Edge w) :=
  u.2.placed.payment (fun _ => true)

noncomputable def dates {L : List (ClosedGuest F q K n b)} {r : Nat} {first : IterationStock M L r} :
    ClosedTransfers M first last→List (OriginalFrame F)
  | .finish _ => []
  | .more (g:=g) _ receipt _ _ _ rest =>
    ⟨g.id,Frame.from_anchor receipt.extended g.source.g₀
      (List.mem_append_left _ (g.source.center_bundle_live List.mem_cons_self))
      (fun v h => List.mem_append_left _ ((g.source.core_live v).mpr h))⟩ :: dates rest

theorem dates_ids {L : List (ClosedGuest F q K n b)} {r : Nat} {first : IterationStock M L r}
    (S : ClosedTransfers M first last) : S.dates.map Sigma.fst=L.map ClosedGuest.id := by
  induction S with
  | finish => rfl
  | more _ _ _ _ _ _ ih => simp only [dates,List.map_cons,ih]

/-- The prepayment for the original final frames is exactly the set
of new core and star bills from this very tape. The earlier left-hand
star history stays distinct and is not charged again. -/
theorem dates_invoice {L : List (ClosedGuest F q K n b)} {r : Nat} {first : IterationStock M L r}
    (S : ClosedTransfers M first last) :
    (first.ledger.physical.paid++S.dates.flatMap bill).Perm (S.newCore++last.ledger.physical.paid) := by
  induction S with
  | finish => simp [dates,newCore]
  | @more g L r past receipt next same last rest ih =>
    let old := past.ledger
    let new := receipt.next
    have concat : new.star=old.star++receipt.added := receipt.addStar
    have nl : noLoops receipt.added := fun a h => new.noLoops a (concat.symm ▸ List.mem_append_right _ h)
    have stars : new.physical.paid=old.physical.paid++orientedDebit receipt.added nl := by
      rw [new.exactPaid,old.exactPaid]
      have dep {F G : DirectedSystem w} (h : F=G) (all₀ : noLoops F) (all₁ : noLoops G) :
          orientedDebit F all₀=orientedDebit G all₁ := by cases h; rfl
      exact (dep concat new.noLoops (noLoops_append old.noLoops nl)).trans (orientedDebit_append old.noLoops nl)
    have nd : new.physical.paid.Nodup := new.physical.disjoint
    have good : (orientedDebit receipt.added nl).Nodup :=
      (List.nodup_append.mp (stars ▸ nd)).2.1
    have separate (e) (em : e∈orientedDebit receipt.added nl) :
        e∉receipt.embedding.payment (fun _ => true) := by
      intro h
      have k : e∈new.core := receipt.addCore.symm ▸ List.mem_append_right _ h
      have pay : e∈new.physical.paid := stars.symm ▸ List.mem_append_right _ em
      exact (List.nodup_append.mp new.whole_paid_nodup).2.2 _ k _ pay rfl
    have body := receipt.original.exact_payment receipt.keeps nl good separate
    change (old.physical.paid++(receipt.extended.payment (fun _ => true)++rest.dates.flatMap bill)).Perm
      (receipt.embedding.payment (fun _ => true)++rest.newCore++last.ledger.physical.paid)
    rw [same,stars] at ih
    have head := (body.symm.append_right (rest.dates.flatMap bill)).append_left old.physical.paid
    refine head.trans ?_
    have flip := (List.perm_append_comm
      (l₁:=old.physical.paid) (l₂:=receipt.embedding.payment (fun _ => true))).append_right
      (orientedDebit receipt.added nl++rest.dates.flatMap bill)
    have step := ih.append_left (receipt.embedding.payment (fun _ => true))
    apply List.Perm.trans (by simpa only [List.append_assoc] using flip)
    simpa only [List.append_assoc] using step

end BHPT.SmallCore.Assisted.ClosedTransfers
