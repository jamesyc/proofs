module
public import BHPT.SmallCoreEarlyAssistedOutside
public import BHPT.SmallCoreAssistedClosedFinish

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {Q W : List (Fin (m+1+p))} {b K q d : Nat} {A : Fin (m+1+p)→Tree}
  {M : IterationParameters Q W q n b d}

/-- Lift the actual short original-job chronology to the native host
ledger. Every original leaf payment is taken from the checked existing
guarded run; no cyclic or stage-wide choices are made in a second
model. The resulting physical edge list is exactly the actual cut and
core accounting. -/
theorem EarlyRun.replay_small_assisted_outside
    {L : List (ClosedGuest A q K n b)} {r : Nat}
    {B : IterationStock M L r} {last : IterationStock M ([] : List (ClosedGuest A q K n b)) d}
    (trace : ClosedTransfers M B last)
    {E ignored : List (Edge (m+1+p))} (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (named : (Z.internalDebits++E).Perm (ignored++(B.ledger.core++B.ledger.physical.paid)))
    (gInside : pairHeads (roundArcs L)⊆Q) (outside : (Q++W)⊆Z.outerLabels)
    (ignoredOff : ∀ e∈ignored,¬onPanel (Q++W) e) :
    ∃ next : List (Edge (m+1+p)),Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits next) ∧
      (Z.internalDebits++next).Perm (ignored++(last.ledger.core++last.ledger.physical.paid)) := by
  induction trace generalizing E with
  | finish stop => exact ⟨E,⟨run⟩,named⟩
  | @more g L r past receipt next same last rest ih =>
    let old := past.ledger
    let new := receipt.next
    let f := receipt.embedding
    let loc := receipt.extended
    have fuse : new.star=old.star++receipt.added := receipt.addStar
    have nl : noLoops receipt.added := fun a h =>
      new.noLoops a (fuse.symm ▸ List.mem_append_right _ h)
    have exactEdges : new.physical.paid=old.physical.paid++orientedDebit receipt.added nl := by
      rw [new.exactPaid,old.exactPaid]
      have cong {L R : DirectedSystem (m+1+p)} (eq : L=R) (l : noLoops L) (r : noLoops R) :
          orientedDebit L l=orientedDebit R r := by cases eq; rfl
      have q := cong fuse new.noLoops (noLoops_append old.noLoops nl)
      exact q.trans (orientedDebit_append old.noLoops nl)
    have nD : (old.physical.paid++orientedDebit receipt.added nl).Nodup :=
      exactEdges ▸ new.physical.disjoint
    have trueNew : (orientedDebit receipt.added nl).Nodup := (List.nodup_append.mp nD).2.1
    have support : orientedDebit receipt.added nl⊆
        (debitForest (cliqueZone Q) (orientedDebit old.star old.noLoops)).edges := by
      intro e h
      apply mem_debitForest.mpr
      have em : e∈new.physical.paid := by rw [exactEdges]; exact List.mem_append_right _ h
      refine ⟨new.physical.physical em,?_⟩
      intro oldH
      exact (List.nodup_append.mp nD).2.2 e (old.exactPaid.symm ▸ oldH) e h rfl
    have split : ∀ e∈f.payment (fun _ => true),e∉(cliqueZone Q).edges :=
      fun e em => new.safe e (receipt.addCore.symm ▸ List.mem_append_right _ em)
    have usable : orientedDebit receipt.added nl⊆(debitForest Z.hostGraph old.core).edges :=
      fun _ h => mem_debitForest.mpr
        ⟨Edge.mem_complete _,fun oldE => old.safe _ oldE (mem_debitForest.mp (support h)).1⟩
    have qA : g.guards.1∈Q := gInside List.mem_cons_self
    have qB : g.guards.2∈Q := gInside (List.mem_cons_of_mem _ List.mem_cons_self)
    have locate : ∀ u∈finalLive g.source.fixed g.source.steps++receipt.extra,loc.image u∈Q++W := by
      intro u um
      rcases List.mem_append.mp um with h|h
      · change receipt.extended.image u∈Q++W
        rw [receipt.keeps u h]
        rcases g.source.center_or_donor u h with eq|eq
        · subst u
          exact List.mem_append_left _ (receipt.guardLeft.symm ▸ qA)
        · rcases eq with eq|eq
          · subst u
            exact List.mem_append_left _ (receipt.guardRight.symm ▸ qB)
          · exact eq.elim (fun c => List.mem_append_left _ (receipt.centerLocations u c))
              (fun s => List.mem_append_right _ (receipt.donorLocations u s))
      · rw [receipt.original.extraExact] at h
        obtain ⟨row,rm,eq⟩ := List.mem_map.mp h
        have arc : (f.image row.1.1,row.2)∈receipt.added := by
          rw [receipt.original.orientation,directed]
          exact List.mem_map.mpr ⟨row,rm,rfl⟩
        have edge := clique_iff_onPanel.mp (mem_debitForest.mp (support (paid_arc nl arc))).1
        have head : row.2∈Q := by
          rcases Nat.lt_or_ge (f.image row.1.1).val row.2.val with h|h
          · simpa only [Edge.high,Edge.ofDistinct,dite_eq_left h] using edge.2
          · simpa only [Edge.low,Edge.ofDistinct,dite_eq_right (Nat.not_lt.mpr h)] using edge.1
        exact eq ▸ (receipt.original.host row rm).symm ▸ List.mem_append_left W head
    obtain ⟨later,⟨checked⟩,samePay⟩ := run.add_assisted_outside Z old.noLoops nl
      (old.exactPaid ▸ named) (cliqueZone Q) split
      (old.exactPaid ▸ old.physical.physical) support usable trueNew receipt.keeps receipt.original (.outer (fun u h => outside (locate u h)))
      (fun e h seen => ignoredOff e seen (loc.payment_on_panel _ (Q++W) locate h))
    have following : (Z.internalDebits++later).Perm (ignored++(next.ledger.core++next.ledger.physical.paid)) := by
      rw [same,receipt.addCore,exactEdges,old.exactPaid,←orientedDebit_append old.noLoops nl]
      exact samePay
    exact ih checked following (fun _ h =>
      gInside (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))

theorem EarlyRun.replay_small_assisted
    {L : List (ClosedGuest A q K n b)} {r : Nat}
    {B : IterationStock M L r} {last : IterationStock M ([] : List (ClosedGuest A q K n b)) d}
    (trace : ClosedTransfers M B last)
    {E : List (Edge (m+1+p))} (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (named : (Z.internalDebits++E).Perm (B.ledger.core++B.ledger.physical.paid))
    (gInside : pairHeads (roundArcs L)⊆Q) (outside : (Q++W)⊆Z.outerLabels) :
    ∃ next : List (Edge (m+1+p)),Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits next) ∧
      (Z.internalDebits++next).Perm (last.ledger.core++last.ledger.physical.paid) := by
  have h := run.replay_small_assisted_outside Z trace (ignored:=[])
    (by simpa only [List.nil_append] using named) gInside outside (by simp)
  simpa only [List.nil_append] using h

end BHPT.SmallCore.Regular.Layout
