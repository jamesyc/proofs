module
public import BHPT.SmallCoreAssistedClosedIteration
public import BHPT.SmallCoreAssistedRows

@[expose] public section

namespace BHPT.SmallCore.Assisted
open DiffuseOwner

variable {F : Fin w→Tree} {Q W : List (Fin w)} {q n b K d : Nat}

/-- Retain every original guest's true core placement and leaf
extension together with the exact ledger from which it was chosen. -/
inductive ClosedTransfers (M : IterationParameters Q W q n b d) :
    {L : List (ClosedGuest F q K n b)}→{r : Nat}→
    IterationStock M L r→IterationStock M ([] : List (ClosedGuest F q K n b)) d→Type
  | finish (endState : IterationStock M ([] : List (ClosedGuest F q K n b)) d) :
      ClosedTransfers M endState endState
  | more {g : ClosedGuest F q K n b} {L r} (past : IterationStock M (g::L) r)
      (receipt : g.source.StepReceipt W past.ledger) (next : IterationStock M L (r+1))
      (same : next.ledger=receipt.next)
      (endState : IterationStock M ([] : List (ClosedGuest F q K n b)) d)
      (rest : ClosedTransfers M next endState) :
      ClosedTransfers M past endState

theorem run_closed_ledger (M : IterationParameters Q W q n b d)
    (Klarge : 3000000000000≤K) (L : List (ClosedGuest F q K n b)) {r : Nat}
    (past : IterationStock M L r)
    (distinct : (pairHeads (roundArcs L)).Nodup)
    (inside : pairHeads (roundArcs L)⊆Q)
    (scales : ∀ g∈L,(F g.id).coreLabels.length≤b ∧ (F g.id).coreGraph.edges.length≤b) :
    ∃ endState : IterationStock M ([] : List (ClosedGuest F q K n b)) d,
      Nonempty (ClosedTransfers M past endState) := by
  induction L generalizing r with
  | nil =>
    have eq : r=d := by simpa using past.stepCount
    subst r
    exact ⟨past,⟨.finish past⟩⟩
  | cons g L ih =>
    have hs := scales g List.mem_cons_self
    obtain ⟨receipt,next,same,_⟩ := IterationStock.step M past Klarge distinct inside hs.1 hs.2
    have ds := (List.nodup_cons.mp (List.nodup_cons.mp distinct).2).2
    have inn : pairHeads (roundArcs L)⊆Q :=
      fun x hx => inside (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    obtain ⟨result,⟨tail⟩⟩ := ih next ds inn (fun g h => scales g (List.mem_cons_of_mem _ h))
    exact ⟨result,⟨.more past receipt next same result tail⟩⟩

/-- Build the genuine chronological roster directly from the original
unpeeled host/guest IDs. Each guest keeps its actual indexed tree.
Guard addresses are paired injectively in the physical panel. -/
theorem compile_small_roster {P E Z : List (Fin w)} {D : List (Edge w)}
    (R : PeelRun F P E Z D) (n b K : Nat)
    (nd : (P++Z).Nodup) (small : 8*Z.length≤P.length)
    (size : ∀ x∈Z,2≤(F x).size ∧ n≤2*(F x).size)
    (boundPos : 0<b) (core : ∀ x∈Z,(F x).coreLabels.length≤b ∧ (F x).coreGraph.edges.length≤b)
    (tiny : 100*b≤n) (Ktiny : 100*(K*b)≤n)
    (enough : 20000020*(P++Z).length≤n)
    (q0 : 2000≤(P++Z).length) (K0 : 2≤K) :
    ∃ L : List (ClosedGuest F (P++Z).length K n b), L.map ClosedGuest.id=Z ∧
      (pairHeads (roundArcs L)).Nodup ∧ pairHeads (roundArcs L)⊆P++Z := by
  let q := (P++Z).length
  have sub : ∀ x∈Z,Nonempty (ClosedSource (F x) q K n b) := by
    intro x hx
    have eq : (Z++P).length=q := by simp only [q,List.length_append,Nat.add_comm]
    rw [←eq]
    have s := size x hx
    have h := core x hx
    exact small_closed_source R hx ⟨0,(F x).nonempty⟩ n b K s.1 s.2 boundPos h.1 h.2 tiny Ktiny
      (eq.symm ▸ enough) (eq.symm ▸ q0) K0
  obtain ⟨pairs,pl,pn,ps⟩ := reserve_guard_pairs (P++Z) Z.length (by simp only [List.length_append]; omega) nd
  let deck := Z.attach.zip pairs
  let mk (a : {i // i∈Z}×(Fin w×Fin w)) : ClosedGuest F q K n b :=
    ⟨a.1.val,Classical.choice (sub a.1.val a.1.property),a.2⟩
  let L := deck.map mk
  have first : L.map ClosedGuest.id=Z := by
    have e : L.map ClosedGuest.id=((Z.attach.zip pairs).map Prod.fst).map Subtype.val := by
      unfold L deck
      simp only [List.map_map]
      rfl
    rw [e,List.map_fst_zip (by simp [pl]),List.attach_map_subtype_val]
  have second : roundArcs L=pairs := by
    unfold roundArcs L deck
    rw [List.map_map]
    exact List.map_snd_zip (by simp [pl])
  exact ⟨L,first,second.symm ▸ pn,second.symm ▸ ps⟩

/-- The completed transcript supplies the actual balanced residual
rows, with exactly the paper's ordinary slot supply. -/
theorem closed_ordinary_rows {P Z : List (Fin w)}
    {M : IterationParameters (P++Z) W (P++Z).length n b Z.length}
    (endState : IterationStock M ([] : List (ClosedGuest F (P++Z).length K n b)) Z.length)
    (p0 : 0<P.length) (small : 8*Z.length≤P.length) :
    Nonempty (PassiveRows endState.ledger.physical.residual P.length) :=
  small_assisted_rows P Z M.Qnd p0 small endState.ledger.physical

end BHPT.SmallCore.Assisted
