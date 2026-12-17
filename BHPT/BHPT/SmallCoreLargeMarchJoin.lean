module
public import BHPT.SmallCoreLargeRemainingInvoice

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted MultiLeaf ClosedTransfers
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {C : List (Fin (m+1+p))} {S₀ E : List (Edge (m+1+p))}

private theorem aggregate_contact {w : Nat} {F : Fin w→Tree} (W : List (Fin w))
    (L : List (OriginalFrame F)) (b : Nat)
    (bound : ∀ f∈L,mass (bill f) (qCost W)≤2*b) :
    mass (L.flatMap bill) (qCost W)≤L.length*(2*b) := by
  induction L with
  | nil => simp [mass]
  | cons f rest ih =>
    rw [List.flatMap_cons,mass_append_exact,List.length_cons,Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add (bound _ List.mem_cons_self)
      (ih (fun f h => bound f (List.mem_cons_of_mem _ h)))) (Nat.le_of_eq (Nat.add_comm _ _))

set_option maxHeartbeats 1200000 in
set_option maxHeartbeats 1200000 in
/-- Actual large-to-peeled splice. All guest dates use the same native
host and exact original names. The total bills and the fresh donor
pairs for the remaining peel are derived, not passed as new oracles. -/
theorem large_debris_from_native_frames (r : RosterSource F G) {d b k τ : Nat}
    (S : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive C S₀)
    (largest : S.Largest) (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (frames : List (OriginalFrame Z.exceptionalFamily))
    (ids : (frames.map Sigma.fst).Perm C) (billing : E.Perm (S₀++frames.flatMap bill))
    (H : Graph (m+1+p)) (rows : PassiveRows H p)
    (residual : ∀ e,e∈(debitForest (cliqueZone Z.exceptionAndPassive) E).edges↔e∈H.edges)
    (loc : ∀ f∈frames,f.2.frameSite ((Z.exceptionPassive++C)++Z.restLabels))
    (onW : ∀ f∈frames,∀ a : {e // e∈PartialEmbedding.ownedSource
      (Z.exceptionalFamily f.1).graph f.2.live (fun _=>true)},
      ((f.2.placed.transport a).low∈Z.restLabels ∨ (f.2.placed.transport a).high∈Z.restLabels) →
      a.val.low∈(Z.exceptionalFamily f.1).coreLabels ∧ a.val.high∈(Z.exceptionalFamily f.1).coreLabels)
    (degree : ∀ y∈Z.restLabels,(targetsInto (Z.internalDebits++E) Z.restLabels y).length≤
      Z.restLabels.length/5+5*b)
    (waitW : ∀ y∈Z.restLabels,mass frames (fun f => f.2.waitAt y)≤τ+k/2)
    (waitOther : ∀ y∈Z.exceptionPassive++C,mass frames (fun f => f.2.waitAt y)≤k)
    (τ0 : 0<τ) (w0 : 0<width n R) (bw : b≤width n R)
    (room : 10000*(Z.exceptionActive.length+width n R)≤Z.restLabels.length)
    (capacity : Z.exceptionActive.length*k≤τ*(Z.restLabels.length/100))
    (capSite : τ+k/2≤k) (capDonor : DonorLoad n d (τ+k/2))
    (sizes : ∀ x∈Z.exceptionActive,2≤(Z.exceptionalFamily x).size ∧
      (Z.exceptionalFamily x).size≤k ∧ (Z.exceptionalFamily x).coreLabels.length≤b ∧
      (Z.exceptionalFamily x).coreGraph.edges.length≤b) :
    Nonempty (Z.DebrisLedger r d k) := by
  let W := Z.restLabels
  let Q := Z.exceptionPassive++C
  let invoice := remainderInvoice frames W
  have nd := List.nodup_append.mp Z.exception_separate
  have through (f : OriginalFrame Z.exceptionalFamily) (fm : f∈frames) : f.1∈Z.exceptionActive :=
    S.remain (ids.mem_iff.mp (List.mem_map_of_mem fm))
  have framesLen : frames.length=C.length := by simpa only [List.length_map] using ids.length_eq
  have blank : mass S₀ (qCost W)=0 := by
    unfold mass
    rw [show S₀.map (qCost W)=S₀.map (fun _ => 0) by
      apply List.map_congr_left
      intro e h
      have g := (S.debit_spec nd.1 e).mp h
      have lo : e.low∉W := fun v => nd.2.2 _ g.1 _ v rfl
      have hi : e.high∉W := fun v => nd.2.2 _ g.2.1 _ v rfl
      simp [qCost,lo,hi]]
    exact (mass_const S₀ 0).trans (Nat.zero_mul _)
  have payBound : mass (frames.flatMap bill) (qCost W)≤C.length*(2*b) := by
    rw [←framesLen]
    exact aggregate_contact W frames b (fun f fm =>
      Nat.le_trans (f.2.physical_donor_total W (onW f fm))
        (Nat.mul_le_mul_left _ (sizes f.1 (through f fm)).2.2.2))
  have boundContacts : mass (Z.internalDebits++E) (qCost W)≤W.length*width n R+2*C.length*(b+1) := by
    have eq := (billing.map (qCost W)).sum_nat
    change mass E (qCost W)=mass (S₀++frames.flatMap bill) (qCost W) at eq
    rw [mass_append_exact,eq,mass_append_exact,blank,Nat.zero_add]
    apply Nat.add_le_add Z.internal_rest_total
    exact Nat.le_trans payBound (Nat.le_trans
      (Nat.mul_le_mul_left C.length (Nat.mul_le_mul_left 2 (Nat.le_add_right b 1))) (Nat.le_of_eq (by ac_rfl)))
  have available (x) (xr : x∈S.removed) (y) (yw : y∈W) :
      (debitForest Z.hostGraph (Z.internalDebits++E)).Adj x y := by
    have xE : x∈Z.exceptionalLabels := List.mem_append_left _ (S.removed_original xr)
    have xW : x∉W := fun h => nd.2.2 x xE x h rfl
    have ne : x≠y := fun eq => xW (eq ▸ yw)
    let e := Edge.ofDistinct x y ne
    have ends : (x=e.low ∧ y=e.high) ∨ (x=e.high ∧ y=e.low) := by
      unfold e Edge.ofDistinct
      split <;> simp [Edge.low,Edge.high]
    have xC : x∉C :=
      fun h => (List.nodup_append.mp ((S.removed_partition (List.nodup_append.mp nd.1).1).nodup_iff.mpr
        (List.nodup_append.mp nd.1).1)).2.2 x xr x h rfl
    have xP : x∉Z.exceptionPassive := fun h => (List.nodup_append.mp nd.1).2.2 x
      (S.removed_original xr) x h rfl
    have xOut : x∉Q++W := fun h => (List.mem_append.mp h).elim
      (fun h => (List.mem_append.mp h).elim xP xC) xW
    refine ⟨e,mem_debitForest.mpr ⟨Edge.mem_complete e,?_⟩,ends⟩
    intro bad
    rcases List.mem_append.mp bad with internal|outer
    · have h : Orientation.name (x,y)∈Z.internalDebits.map Subtype.val := by
        rw [←Leaf.name_ofDistinct ne]
        exact List.mem_map_of_mem internal
      rw [←Orientation.name_swap (x,y),Prod.swap] at h
      exact Z.exceptional_no_internal xE (Z.hit_internal_name h)
    · rcases List.mem_append.mp (billing.mem_iff.mp outer) with earlier|late
      · have s := (S.debit_spec nd.1 e).mp earlier
        exact nd.2.2 _ (ends.elim (fun q => q.2 ▸ s.2.1) (fun q => q.2 ▸ s.1)) _ yw rfl
      · obtain ⟨f,fm,spent⟩ := List.mem_flatMap.mp late
        have inside := f.2.placed.payment_on_panel (fun _ => true) (Q++W) (loc f fm) spent
        exact xOut (ends.elim (fun h => h.1 ▸ inside.1) (fun h => h.1 ▸ inside.2))
  have actualLoad (y : Fin (m+1+p)) : forestLoad invoice y≤τ+k/2 := by
    rw [remainder_invoice_at]
    by_cases yw : y∈W
    · simpa only [yw,ite_true] using waitW y yw
    · simp [yw]
  have boundLeaves : mass invoice Prod.snd≤C.length*k := by
    rw [←framesLen]
    apply remainder_invoice_total
    intro f fm
    let row := Z.peeledGroup r f (through f fm)
    have h := row.pending_and_old
    change row.old.length+(f.2.pending.map (f.2.placed.image ∘ f.2.parent)).length=
      (Z.exceptionalFamily f.1).size at h
    rw [List.length_map] at h
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_of_eq h) (sizes f.1 (through f fm)).2.1)
  have all : C.length+S.removed.length≤Z.exceptionActive.length := by
    have e := S.future_count (List.nodup_append.mp nd.1).1
    omega
  obtain ⟨meter⟩ := Z.peel_large_meter b k τ C.length τ0 w0 bw room run available degree actualLoad all
    boundContacts boundLeaves capacity
  exact Z.debris_after_march_perm r S largest (Z.peel_large_rates b k τ τ0 w0 bw room) rfl rfl
    frames E H invoice meter ids billing rows residual (fun x h => (sizes x h).2.1) loc
    (fun y h => by
      change mass frames (fun f => f.2.waitAt y)≤forestLoad (remainderInvoice frames W) y
      rw [remainder_invoice_at]
      have hy : y∈W := h
      simp only [hy,ite_true,Nat.le_refl]) waitOther capSite capDonor sizes

end BHPT.SmallCore.Regular.Layout
