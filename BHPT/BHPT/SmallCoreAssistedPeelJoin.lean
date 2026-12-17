module
public import BHPT.SmallCoreAssistedClosedFinish

@[expose] public section

namespace BHPT.SmallCore.Assisted

def onPanel (L : List (Fin w)) (e : Edge w) : Prop := e.low∈L ∧ e.high∈L

theorem clique_iff_onPanel {L : List (Fin w)} {e : Edge w} :
    e∈(cliqueZone L).edges ↔ onPanel L e :=
  ⟨fun h => ((Graph.mem_induce _ _ _).mp h).2,
   fun h => (Graph.mem_induce _ _ _).mpr ⟨Edge.mem_complete _,h⟩⟩

namespace ClosedSource
variable {T : Tree} {q K n b : Nat} (U : ClosedSource T q K n b)

theorem step_core_in_panel {Q W : List (Fin w)} {a c : Fin w}
    {rest : List (Fin w×Fin w)} {r : Nat} {L : ClosedLedger Q ((a,c)::rest) q r}
    (A : U.StepReceipt W L) (LQ : a∈Q) (RQ : c∈Q) :
    ∀ e∈A.embedding.payment (fun _ => true),onPanel (Q++W) e := by
  intro e h
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp h
  have em := PartialEmbedding.mem_ownedSource.mp g.property
  have press (u : Fin T.order) (um : u∈finalLive U.fixed U.steps) :
      A.embedding.image u∈Q++W := by
    rcases U.center_or_donor u um with h|h
    · subst u
      exact List.mem_append_left _ (A.guardLeft.symm ▸ LQ)
    · rcases h with h|h
      · subst u
        exact List.mem_append_left _ (A.guardRight.symm ▸ RQ)
      · rcases h with h|h
        · exact List.mem_append_left _ (A.centerLocations u h)
        · exact List.mem_append_right _ (A.donorLocations u h)
  have p := press _ em.2.1
  have q := press _ em.2.2.1
  rcases A.embedding.transport_ends g with ⟨l,r⟩|⟨l,r⟩
  · exact ⟨l ▸ p,r ▸ q⟩
  · exact ⟨r ▸ q,l ▸ p⟩

end ClosedSource

namespace ClosedTransfers
variable {F : Fin w→Tree} {Q W : List (Fin w)} {q K n b d r : Nat}
    {M : IterationParameters Q W q n b d} {pending : List (ClosedGuest F q K n b)}
    {start : IterationStock M pending r} {stop : IterationStock M ([] : List (ClosedGuest F q K n b)) d}
    (trace : ClosedTransfers M start stop)

include trace
theorem core_support
    (init : ∀ e∈start.ledger.core,onPanel (Q++W) e)
    (guardInside : pairHeads (roundArcs pending)⊆Q) :
    ∀ e∈stop.ledger.core,onPanel (Q++W) e := by
  induction trace with
  | finish => exact init
  | @more g L r past A next exactNext _ _ ih =>
    apply ih
    · rw [exactNext,A.addCore]
      intro e em
      rcases List.mem_append.mp em with old|new
      · exact init _ old
      · exact g.source.step_core_in_panel A (guardInside List.mem_cons_self)
          (guardInside (List.mem_cons_of_mem _ List.mem_cons_self)) e new
    · exact fun _ h => guardInside (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))

end ClosedTransfers

namespace PeelRun
variable {F : Fin w→Tree} {P E Z : List (Fin w)} {D : List (Edge w)}
    (R : PeelRun F P E Z D)

include R
theorem outside_later (W : List (Fin w)) (nd : (E++P).Nodup)
    (noCross : ∀ x∈W,x∉E++P) :
    ∀ e∈D,¬onPanel ((P++Z)++W) e := by
  intro e em panel
  have paid := (R.debit_spec nd e).mp em
  have part (x : Fin w) (early : x∈E++P) (h : x∈(P++Z)++W) : x∈Z++P := by
    rcases List.mem_append.mp h with late|later
    · exact (List.mem_append.mp late).elim (List.mem_append_right _) (List.mem_append_left _)
    · exact False.elim (noCross x later early)
  exact paid.2.2 ⟨part _ paid.1 panel.1,part _ paid.2.1 panel.2⟩

theorem join_physical {W : List (Fin w)} {q r : Nat}
    (A : ClosedLedger (P++Z) [] q r) (nd : (E++P).Nodup)
    (noCross : ∀ x∈W,x∉E++P) (support : ∀ e∈A.core,onPanel ((P++Z)++W) e) :
    (D++(A.core++A.physical.paid)).Nodup ∧
    ∀ e,e∈(debitForest (cliqueZone (E++P)) (D++(A.core++A.physical.paid))).edges
      ↔ e∈A.physical.residual.edges := by
  have starSub (e : Edge w) (h : e∈A.physical.paid) : onPanel ((P++Z)++W) e := by
    have v := clique_iff_onPanel.mp (A.physical.physical h)
    exact ⟨List.mem_append_left _ v.1,List.mem_append_left _ v.2⟩
  refine ⟨List.nodup_append.mpr ⟨R.debit_distinct nd,A.whole_paid_nodup,?_⟩,?_⟩
  · intro e he f hf eq
    subst f
    exact R.outside_later W nd noCross _ he
      ((List.mem_append.mp hf).elim (support e) (starSub e))
  · intro e
    rw [mem_debitForest,clique_iff_onPanel]
    change _↔ e∈(debitForest (cliqueZone (P++Z)) A.physical.paid).edges
    rw [mem_debitForest,clique_iff_onPanel]
    simp only [List.mem_append]
    rw [R.debit_spec nd]
    have p (x : Fin w) (m : x∈Z++P) : x∈E++P :=
      (List.mem_append.mp m).elim (fun h => List.mem_append_left _ (R.remain h)) (List.mem_append_right _)
    have equival (x : Fin w) : x∈P++Z ↔ x∈Z++P := by simp [List.mem_append,or_comm]
    constructor
    · rintro ⟨⟨al,ah⟩,good⟩
      have hz : e.low∈Z++P ∧ e.high∈Z++P := by
        apply Classical.byContradiction
        intro no
        exact good (.inl ⟨al,ah,no⟩)
      exact ⟨⟨(equival _).mpr hz.1,(equival _).mpr hz.2⟩,
        fun paid => good (.inr (.inr paid))⟩
    · rintro ⟨on,noPaid⟩
      have late : e.low∈Z++P ∧ e.high∈Z++P := ⟨(equival _).mp on.1,(equival _).mp on.2⟩
      refine ⟨⟨p _ late.1,p _ late.2⟩,?_⟩
      intro h
      rcases h with h|h
      · exact h.2.2 late
      · exact h.elim (fun old => A.safe e old (clique_iff_onPanel.mpr on)) noPaid

end PeelRun
end BHPT.SmallCore.Assisted
