module
public import BHPT.SmallCoreSelectedNativeEndpoint

@[expose] public section

namespace BHPT.SmallCore.PartialEmbedding

variable {w : Nat} {T : Tree} {H J : Graph w} {P L : List (Fin T.order)}

/-- A genuine original source edge whose payment touches the donor
palette has both its original endpoints in the core. -/
def DonorCoreFence (f : PartialEmbedding T.graph H P) (W : List (Fin w)) : Prop :=
  ∀ s : OwnedSource T.graph P (fun _=>true),
    ((f.transport s).low∈W ∨ (f.transport s).high∈W) →
      s.val.low∈T.coreLabels ∧ s.val.high∈T.coreLabels

theorem donor_fence_of_core (f : PartialEmbedding T.graph H P) (W : List (Fin w))
    (core : P⊆T.coreLabels) : f.DonorCoreFence W := by
  intro s _
  have info := mem_ownedSource.mp s.property
  exact ⟨core info.2.1,core info.2.2.1⟩

/-- Adding only billed edges off the donor palette preserves the
source classification. A physical name in the old bill is identified
with the original old source edge using the *new* embedding's
injectivity and its exact extension of every old image. -/
theorem donor_fence_of_invoice (f : PartialEmbedding T.graph H P)
    (q : PartialEmbedding T.graph J L) (W : List (Fin w)) {extra : List (Edge w)}
    (keep : ∀ u∈P,q.image u=f.image u) (sub : P⊆L)
    (invoice : (f.payment (fun _=>true)++extra).Perm (q.payment (fun _=>true)))
    (off : ∀ e∈extra,e.low∉W ∧ e.high∉W) (before : f.DonorCoreFence W) :
    q.DonorCoreFence W := by
  intro s touch
  have actual : q.transport s∈q.payment (fun _=>true) :=
    List.mem_map.mpr ⟨s,List.mem_attach _ _,rfl⟩
  have past := (List.mem_append.mp (invoice.mem_iff.mpr actual)).resolve_right
    (fun h => touch.elim (off _ h).1 (off _ h).2)
  obtain ⟨old,_,same⟩ := List.mem_map.mp past
  have info := mem_ownedSource.mp old.property
  let lifted : OwnedSource T.graph L (fun _=>true) :=
    ⟨old.val,mem_ownedSource.mpr ⟨info.1,sub info.2.1,sub info.2.2.1,rfl⟩⟩
  have owner : q.transport lifted=f.transport old := by
    unfold transport
    change Edge.ofDistinct (q.image old.val.low) (q.image old.val.high) _ =
      Edge.ofDistinct (f.image old.val.low) (f.image old.val.high) _
    congr 1
    · exact keep _ info.2.1
    · exact keep _ info.2.2.1
  have source : lifted=s := q.transport_injective (owner.trans same)
  have h₁ : old.val.low=s.val.low := congrArg (fun a => a.val.low) source
  have h₂ : old.val.high=s.val.high := congrArg (fun a => a.val.high) source
  have fence := before old (same.symm ▸ touch)
  exact ⟨h₁ ▸ fence.1,h₂ ▸ fence.2⟩

/-- A core-only resume cannot create a donor payment from a settled
original leaf. Its sole source neighbour was already installed, so
the old physical classification applies to its only edge. -/
theorem donor_fence_of_core_resume (f : PartialEmbedding T.graph H P)
    (q : PartialEmbedding T.graph J L) (W : List (Fin w))
    (keep : ∀ u∈P,q.image u=f.image u)
    (newCore : ∀ u∈L,u∉P→u∈T.coreLabels)
    (closed : ∀ u∈P,u∉T.coreLabels→∀ v,T.graph.Adj u v→v∈P)
    (before : f.DonorCoreFence W) : q.DonorCoreFence W := by
  intro s hit
  have info := mem_ownedSource.mp s.property
  have edge : T.graph.Adj s.val.low s.val.high := ⟨s.val,info.1,.inl ⟨rfl,rfl⟩⟩
  have restricted (both : s.val.low∈P ∧ s.val.high∈P) :
      s.val.low∈T.coreLabels ∧ s.val.high∈T.coreLabels := by
    let old : OwnedSource T.graph P (fun _=>true) :=
      ⟨s.val,mem_ownedSource.mpr ⟨info.1,both.1,both.2,rfl⟩⟩
    have same : q.transport s=f.transport old := by
      unfold transport
      change Edge.ofDistinct (q.image s.val.low) (q.image s.val.high) _ =
        Edge.ofDistinct (f.image s.val.low) (f.image s.val.high) _
      congr 1
      · exact keep _ both.1
      · exact keep _ both.2
    exact before old (same ▸ hit)
  classical
  by_cases hl : s.val.low∈T.coreLabels
  · by_cases hr : s.val.high∈T.coreLabels
    · exact ⟨hl,hr⟩
    · have old : s.val.high∈P := Classical.byContradiction (fun h => hr (newCore _ info.2.2.1 h))
      exact restricted ⟨closed _ old hr _ (T.graph.adj_symm edge),old⟩
  · have old : s.val.low∈P := Classical.byContradiction (fun h => hl (newCore _ info.2.1 h))
    exact restricted ⟨old,closed _ old hl _ edge⟩

end BHPT.SmallCore.PartialEmbedding

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted ExceptionalSpread MultiLeaf PartialEmbedding

variable {m w : Nat} {F : Family m} {H A : Graph w} {Q : Frames F H}
    {label : Fin m→Fin w} {S : SelectedSites Q label} {cell : Fin m→Fin 3}
    {li : ∀ ⦃a b⦄,label a=label b→a=b}
    (P : S.PaidFrames cell A li)

/-- Selected-stage payments lie in the real K_Z clique. Since it is
apart from the donor palette, the true post-Hall frames inherit
exactly the original donor-edge fence, with no degree assumptions. -/
theorem SelectedSites.PaidFrames.donor_fence (W : List (Fin w))
    (apart : ∀ i,label i∉W) (prior : ∀ i,(Q i).placed.DonorCoreFence W) :
    ∀ i,(P.next i).placed.DonorCoreFence W := by
  intro i
  apply donor_fence_of_invoice (Q i).placed (P.next i).placed W (P.keep i)
    (fun _ h => P.live_exact i ▸ List.mem_append_left _ h) (P.invoice i) _ (prior i)
  intro e em
  have hit := P.paid_panel S ((List.finRange m).map label) (fun _=>Iff.rfl) e
  have on := hit.mp (guestDebit_subset P.run li i em)
  constructor
  · obtain ⟨k,_,eq⟩ := List.mem_map.mp on.1
    exact eq ▸ apart k
  · obtain ⟨k,_,eq⟩ := List.mem_map.mp on.2
    exact eq ▸ apart k

end BHPT.SmallCore.ExceptionalSelected

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected MultiLeaf PartialEmbedding ClosedTransfers
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (U : List (Fin (m+1+p)))

/-- The geometric source fence in the exact dated frame representation
consumed by the common exceptional debris march. -/
theorem selected_dates_donor_fence {H A : Graph (m+1+p)}
    {Q : Frames (fun i : Fin U.length => Z.exceptionalFamily (U.get i)) H}
    {S : SelectedSites Q U.get} {cell : Fin U.length→Fin 3}
    {li : ∀ ⦃a b⦄,U.get a=U.get b→a=b} (P : S.PaidFrames cell A li)
    (remain : U⊆Z.exceptionActive)
    (prior : ∀ i,(Q i).placed.DonorCoreFence Z.restLabels) :
    ∀ t∈Z.selectedDates U P.next,t.2.placed.DonorCoreFence Z.restLabels := by
  have apart (i : Fin U.length) : U.get i∉Z.restLabels := fun yw =>
    (List.nodup_append.mp Z.exception_separate).2.2 (U.get i)
      (List.mem_append_left _ (remain (List.get_mem _ i))) _ yw rfl
  intro t tm
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp tm
  exact P.donor_fence Z.restLabels apart prior i

end BHPT.SmallCore.Regular.Layout

namespace BHPT.SmallCore

/-- Every installed noncore vertex is a paid original tip, and its
genuine source parent is already installed. -/
def OriginalTipParents (T : Tree) (live : List (Fin T.order)) : Prop :=
  ∀ u∈live,u∉T.coreLabels→∃ r∈live,u∈withheldLeaves T.graph r

theorem OriginalTipParents.of_core {T : Tree} {live : List (Fin T.order)}
    (core : live⊆T.coreLabels) : OriginalTipParents T live :=
  fun _ um no => (no (core um)).elim

theorem OriginalTipParents.of_core_resume {T : Tree} {old live : List (Fin T.order)}
    (before : OriginalTipParents T old) (sub : old⊆live)
    (newCore : ∀ u∈live,u∉old→u∈T.coreLabels) : OriginalTipParents T live := by
  intro u um no
  have base : u∈old := Classical.byContradiction (fun h => no (newCore _ um h))
  obtain ⟨r,rm,tip⟩ := before u base no
  exact ⟨r,sub rm,tip⟩

theorem PartialEmbedding.donor_fence_of_tip_resume {w : Nat} {T : Tree} {H J : Graph w}
    {old live : List (Fin T.order)}
    (f : PartialEmbedding T.graph H old) (q : PartialEmbedding T.graph J live)
    (W : List (Fin w)) (keep : ∀ u∈old,q.image u=f.image u)
    (newCore : ∀ u∈live,u∉old→u∈T.coreLabels)
    (parents : OriginalTipParents T old) (prior : f.DonorCoreFence W) :
    q.DonorCoreFence W := by
  apply donor_fence_of_core_resume f q W keep newCore _ prior
  intro u um no v adj
  obtain ⟨r,rm,tip⟩ := parents u um no
  exact (withheld_only_parent T.graph r u v tip adj).symm ▸ rm

namespace Assisted

theorem PaidOriginal.retains_tip_parents {T : Tree} {H : Graph w}
    {old extra : List (Fin T.order)} {f : PartialEmbedding T.graph H old}
    {D : DirectedSystem w} {q : PartialEmbedding T.graph H (old++extra)}
    (P : PaidOriginal f D extra q) (before : OriginalTipParents T old) :
    OriginalTipParents T (old++extra) := by
  intro u um no
  rcases List.mem_append.mp um with base|paid
  · obtain ⟨r,rm,tip⟩ := before u base no
    exact ⟨r,List.mem_append_left _ rm,tip⟩
  · have actual : u∈P.rows.map (fun r=>r.1.2) := P.extraExact ▸ paid
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp actual
    exact ⟨r.1.1,List.mem_append_left _ (P.owner r rm).1,(P.owner r rm).2.1⟩

end Assisted
end BHPT.SmallCore
