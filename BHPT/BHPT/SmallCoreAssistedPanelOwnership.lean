module
public import BHPT.SmallCoreAssistedSmallPanel

@[expose] public section

namespace BHPT.SmallCore.Assisted
variable {F : Fin w→Tree} {Q W : List (Fin w)} {q K n b d : Nat}

namespace ClosedTransfers
variable {M : IterationParameters Q W q n b d}
    {L : List (ClosedGuest F q K n b)} {r : Nat}
    {first : IterationStock M L r}
    {last : IterationStock M ([] : List (ClosedGuest F q K n b)) d}

noncomputable def newCore {L : List (ClosedGuest F q K n b)} {r : Nat} {first : IterationStock M L r} :
    ClosedTransfers M first last→List (Edge w)
  | .finish _ => []
  | .more _ receipt _ _ _ r => receipt.embedding.payment (fun _ => true)++newCore r

theorem exact_core_split (S : ClosedTransfers M first last) :
    last.ledger.core=first.ledger.core++S.newCore := by
  induction S with
  | finish => simp [newCore]
  | @more g L r past receipt next same endState rest ih =>
    rw [ih,same,receipt.addCore]
    simp [newCore,List.append_assoc]

theorem exact_new_nodup (S : ClosedTransfers M first last) :
    (S.newCore++last.ledger.physical.paid).Nodup := by
  have e := last.ledger.whole_paid_nodup
  rw [S.exact_core_split,List.append_assoc] at e
  exact (List.nodup_append.mp e).2.1

theorem split_forbidden {P E Z : List (Fin w)} {D early : List (Edge w)}
    {M : IterationParameters (P++Z) W (P++Z).length n b Z.length}
    {L : List (ClosedGuest F (P++Z).length K n b)}
    {first : IterationStock M L 0}
    {last : IterationStock M ([] : List (ClosedGuest F (P++Z).length K n b)) Z.length}
    (S : ClosedTransfers M first last) (beg : first.ledger.core=early)
    (R : PeelRun F P E Z D) (Epn : (E++P).Nodup) (separate : ∀ x∈W,x∉E++P)
    (earlyW : ∀ e∈early,onPanel W e)
    (guardInside : pairHeads (roundArcs L)⊆P++Z) :
    (D++(S.newCore++last.ledger.physical.paid)).Nodup ∧
      (∀ e∈D++(S.newCore++last.ledger.physical.paid),e∉early) ∧
      ∀ e,e∈(debitForest (cliqueZone (E++P)) (D++(S.newCore++last.ledger.physical.paid))).edges
        ↔ e∈last.ledger.physical.residual.edges := by
  have support := S.core_support (fun e em => ⟨List.mem_append_right _ (earlyW e (beg ▸ em)).1,
    List.mem_append_right _ (earlyW e (beg ▸ em)).2⟩) guardInside
  obtain ⟨all,whole⟩ := R.join_physical last.ledger Epn separate support
  have full : ((D++early)++(S.newCore++last.ledger.physical.paid)).Nodup := by
    rw [S.exact_core_split,beg] at all
    simpa only [List.append_assoc] using all
  obtain ⟨firstND,secondND,cross⟩ := List.nodup_append.mp full
  have DND := (List.nodup_append.mp firstND).1
  have leaves : (D++(S.newCore++last.ledger.physical.paid)).Nodup :=
    List.nodup_append.mpr ⟨DND,secondND,fun e he f hf eq => cross e (List.mem_append_left _ he) f hf eq⟩
  refine ⟨leaves,?_,?_⟩
  · intro e em ee
    rcases List.mem_append.mp em with h|h
    · have ht := (R.debit_spec Epn e).mp h
      exact separate _ (earlyW e ee).1 ht.1
    · exact cross e (List.mem_append_right _ ee) e h rfl
  · intro e
    have earlyOutside : e∈(cliqueZone (E++P)).edges→e∉early := fun a h =>
      separate _ (earlyW e h).1 (clique_iff_onPanel.mp a).1
    rw [←whole]
    simp only [mem_debitForest,S.exact_core_split,beg,List.mem_append]
    constructor
    · rintro ⟨h,neq⟩
      exact ⟨h,fun m => m.elim (fun z => neq (.inl z)) (fun z =>
        z.elim (fun a => a.elim (earlyOutside h) (fun y => neq (.inr (.inl y))))
          (fun a => neq (.inr (.inr a))))⟩
    · rintro ⟨h,neq⟩
      exact ⟨h,fun m => m.elim (fun z => neq (.inl z)) (fun z =>
        z.elim (fun a => neq (.inr (.inl (.inr a)))) (fun a => neq (.inr (.inr a))))⟩

end ClosedTransfers
end BHPT.SmallCore.Assisted
