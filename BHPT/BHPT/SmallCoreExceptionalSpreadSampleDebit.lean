module
public import BHPT.SmallCoreExceptionalSpreadSampleBook

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSpread
open Assisted

variable {T : Tree} {E : List (Edge w)} {Q W wBase : List (Fin w)}
    {old : List (Fin w×Nat)} {sample trace : List (Fin T.order)}
    {tag : Fin T.order→Bool} {floor p : Nat} {fixed : Fin w} {sQ sW qwPrior qwStep : Nat}

/-- Protect both old real edge accounts. Bans are actual physical
labels in the debit ledger, not slot counts or a supplied center map. -/
def spreadDonorBan (E : List (Edge w)) (Q W extra : List (Fin w)) (sQ sW : Nat) :=
  busyForest (incidenceRows E Q) sQ++busyForest (incidenceRows E W) sW++extra

theorem spread_sample_pay_debit
    (A : SampleCore T E sample Q W (busyForest old (20*p))
      (spreadDonorBan E Q W wBase sQ sW) floor fixed trace tag)
    (prior : ∀ y,forestLoad old y≤21*p) (nd : trace.Nodup) (eND : E.Nodup)
    (weight : Fin T.order→Nat) (cap : ∀ u∈sample,weight u≤p)
    (qCap : ∀ x∈W,(targetsInto E Q x).length≤sQ+sample.length)
    (wCap : ∀ x∈W,(targetsInto E W x).length≤sW+trace.length)
    (disjoint : ∀ x∈W,x∉Q)
    (qPrice : Fin T.order→Nat)
    (price : ∀ u∈sample,(T.graph.induce (finalLive [] (spreadMoves trace tag))).degree u≤qPrice u)
    (qwCap : ∀ x∈Q,(targetsInto E W x).length≤qwPrior)
    (qwPrice : ∀ u∈sample,qPrice u≤qwStep)
    (qND : Q.Nodup)
    (tr : List (Fin w)) (reached : A.R.law.Reached tr) :
    ∃ f : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E)
        (finalLive [] (spreadMoves trace tag)),
      let added := f.payment (fun _ => true)
      let updatedBill := (sample.map fun u => (f.image u,weight u))++old
      sample.map f.image=tr ∧
      (E++added).Nodup ∧
      (∀ y,forestLoad updatedBill y≤21*p) ∧
      (∀ x∈W,(targetsInto (E++added) Q x).length≤sQ+sample.length) ∧
      (∀ x∈W,(targetsInto (E++added) W x).length≤sW+trace.length) ∧
      (∀ x∈Q,(targetsInto (E++added) W x).length≤qwPrior+qwStep) ∧
      mass added (qCost Q)≤mass sample qPrice := by
  obtain ⟨f,read,center,donor,load⟩ := A.pay_sample prior nd weight cap tr reached
  let L := finalLive [] (spreadMoves trace tag)
  let added := f.payment (fun _ => true)
  have live : ∀ x,x∈L ↔ x∈trace := by
    intro x
    simp [L,finalLive,List.map_reverse,spread_move_sites]
  have Lnd : L.Nodup := by
    simpa [L,finalLive,List.map_reverse,spread_move_sites] using (List.reverse_perm _).nodup_iff.mpr nd
  have side (u : Fin T.order) (um : u∈L) :
      u∈sample ∨ u∈donorSites (spreadMoves trace tag) := by
    have pm : u∈(spreadMoves trace tag).map Prod.fst := by simpa [spread_move_sites] using (live u).mp um
    simpa only [spread_sample_sites,A.exactRoster] using (roster_split _ _).mp pm
  have onQ (u : Fin T.order) (um : u∈L) (q : f.image u∈Q) : u∈sample :=
    (side u um).resolve_right (fun e => disjoint _ (donor u e).1 q)
  have onW (u : Fin T.order) (um : u∈L) (q : f.image u∈W) : u∈donorSites (spreadMoves trace tag) :=
    (side u um).resolve_left (fun e => disjoint _ q (center u e).1)
  have eqs : ((L.filter (fun u => decide (f.image u∈Q)))).Perm sample := by
    apply (List.perm_ext_iff_of_nodup (Lnd.filter _) (A.exactRoster ▸ nd.filter tag)).mpr
    intro x
    rw [List.mem_filter]
    constructor
    · rintro ⟨xm,q⟩
      exact onQ x xm (of_decide_eq_true q)
    · intro xs
      refine ⟨(live x).mpr (List.mem_filter.mp (A.exactRoster.symm ▸ xs)).1,decide_eq_true (center x xs).1⟩
  have lenQ : ((L.map f.image).filter (fun y => decide (y∈Q))).length≤sample.length := by
    rw [List.filter_map,List.length_map]
    exact Nat.le_of_eq eqs.length_eq
  have lenW : ((L.map f.image).filter (fun y => decide (y∈W))).length≤trace.length := by
    exact Nat.le_trans (List.length_filter_le _ _) (by simp [L,finalLive,spreadMoves])
  have qavoid (u : Fin T.order) (um : u∈L) (ww : f.image u∈W) :
      f.image u∉busyForest (incidenceRows E Q) sQ :=
    fun b => (donor u (onW u um ww)).2 (by simp [spreadDonorBan,b])
  have wavoid (u : Fin T.order) (um : u∈L) (ww : f.image u∈W) :
      f.image u∉busyForest (incidenceRows E W) sW :=
    fun b => (donor u (onW u um ww)).2 (by simp [spreadDonorBan,b])
  have fresh : (E++added).Nodup := List.nodup_append.mpr
    ⟨eND,f.payment_nodup _,fun e um f' fm eq =>
      (mem_debitForest.mp (f.payment_available _ fm)).2 (eq ▸ um)⟩
  have qwc (x : Fin w) (xq : x∈Q) : (targetsInto (E++added) W x).length≤qwPrior+qwStep := by
    rw [target_into_append,List.length_append]
    apply Nat.add_le_add (qwCap x xq)
    apply Nat.le_trans (List.length_filter_le _ _)
    by_cases seen : x∈L.map f.image
    · obtain ⟨u,um,e⟩ := List.mem_map.mp seen
      have us := onQ u um (e.symm ▸ xq)
      exact Nat.le_trans (f.payment_debit_charge _ um e) (Nat.le_trans (price u us) (qwPrice u us))
    · rw [f.payment_debit_zero _ (fun u um eq => seen (List.mem_map.mpr ⟨u,um,eq⟩))]
      exact Nat.zero_le _
  have tot := q_source_charge f (fun _ => true) Lnd Q qND qPrice
    (fun u um q => price u (onQ u um q))
  change mass added (qCost Q)≤((L.filter (fun u => decide (f.image u∈Q))).map qPrice).sum at tot
  rw [(eqs.map qPrice).sum_nat] at tot
  exact ⟨f,read,fresh,load,
    replay_paid_donor_caps E f _ Q W sQ sample.length qCap qavoid lenQ,
    replay_paid_donor_caps E f _ W W sW trace.length wCap wavoid lenW,qwc,tot⟩

end BHPT.SmallCore.ExceptionalSpread
