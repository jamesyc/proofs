module
public import BHPT.SmallCoreSpreadCutActual

@[expose] public section

namespace BHPT.SmallCore.Assisted

/-- Edges from an original embedding with independent non-donor sites
necessarily debit a donor. This is checked on source edge occurrences,
so it applies to both chronological spread core phases. -/
theorem payment_touches_donor {v w : Nat} {G : Graph v} {H : Graph w}
    {live centers : List (Fin v)} (f : PartialEmbedding G H live)
    (W : List (Fin w)) (owner : Edge v→Bool)
    (scope : ∀ u∈live, u∈centers ∨ f.image u∈W)
    (independent : ∀ u∈centers,∀ v∈centers,¬G.Adj u v)
    {e : Edge w} (em : e∈f.payment owner) :
    e.low∈W ∨ e.high∈W := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp em
  obtain ⟨src,lo,hi,_⟩ := PartialEmbedding.mem_ownedSource.mp a.property
  rcases scope _ lo with ol|wd
  · rcases scope _ hi with oh|wd
    · exact (independent _ ol _ oh ⟨a.val,src,.inl ⟨rfl,rfl⟩⟩).elim
    · exact (f.transport_ends a).elim
        (fun ⟨_,h⟩ => .inr (h ▸ wd)) (fun ⟨_,h⟩ => .inl (h ▸ wd))
  · exact (f.transport_ends a).elim
      (fun ⟨h,_⟩ => .inl (h ▸ wd)) (fun ⟨h,_⟩ => .inr (h ▸ wd))

end BHPT.SmallCore.Assisted

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (A : Z.NativeAuxTape)

theorem actual_spread_labels_empty
    (inactive : 20*(spreadLabels Z A).length<p) :
    Z.actualSpreadLabels A=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨xs,off⟩ := (Z.actual_spread_labels A x).mp hx
  apply off
  unfold AuxMenu.assisted
  rw [ite_eq_left inactive]
  exact List.mem_append_right _ xs

/-- The spread core pays only donor-touching edges, and spread cut
payments have a passive endpoint. Neither can consume a genuine
selected-clique edge, even if the physical receipt was reordered while
retaining its exact payment multiset. -/
theorem selected_stock_after_spread
    {E leadMid spreadPaid : List (Edge (m+1+p))}
    (bill : E.Perm (A.last++leadMid++spreadPaid))
    (lead : ∀ e∈leadMid,e.low∈Z.restLabels ∨ e.high∈Z.restLabels)
    (passive : ∀ e∈spreadPaid,∃ y∈Z.exceptionPassive,endpoint e y) :
    (cliqueZone A.U).edges⊆(debitForest Z.hostGraph (Z.internalDebits++E)).edges := by
  intro e em
  have on := clique_iff_onPanel.mp em
  have left : e.low∈Z.exceptionalLabels := List.mem_append_left _ (A.peel.remain on.1)
  have right : e.high∈Z.exceptionalLabels := List.mem_append_left _ (A.peel.remain on.2)
  have unused := (mem_debitForest.mp (A.selectedFresh em)).2
  refine mem_debitForest.mpr ⟨(mem_debitForest.mp (A.selectedFresh em)).1,?_⟩
  intro pay
  have named := (bill.append_left Z.internalDebits).mem_iff.mp pay
  simp only [←List.append_assoc,List.mem_append] at named
  rcases named with ((base|old)|d)|q
  · exact unused (List.mem_append_left _ base)
  · exact unused (List.mem_append_right _ old)
  · exact (lead e d).elim
      (fun h => (List.nodup_append.mp Z.exception_separate).2.2 _ left _ h rfl)
      (fun h => (List.nodup_append.mp Z.exception_separate).2.2 _ right _ h rfl)
  · obtain ⟨y,yp,ey⟩ := passive e q
    have yU : y∈A.U := ey.elim (fun h => h ▸ on.1) (fun h => h ▸ on.2)
    exact (List.nodup_append.mp (List.nodup_append.mp Z.exception_separate).1).2.2
      y (A.peel.remain yU) y yp rfl

theorem selected_stock_from_spread_cut
    {E leadMid spreadPaid : List (Edge (m+1+p))}
    (bill : E.Perm (A.last++leadMid++spreadPaid))
    (lead : ∀ e∈leadMid,e.low∈Z.restLabels ∨ e.high∈Z.restLabels)
    (spread : ∀ e,e∈spreadPaid↔crossHits (Z.actualSpreadLabels A) Z.exceptionPassive e) :
    (cliqueZone A.U).edges⊆(debitForest Z.hostGraph (Z.internalDebits++E)).edges :=
  Z.selected_stock_after_spread A bill lead (fun e he => ((spread e).mp he).2)

end BHPT.SmallCore.Regular.Layout

namespace BHPT.SmallCore.Assisted

/-- A mere regrouping for the final ledger; the EarlyRun itself is not
reordered. Each equality is supplied by that chronological phase. -/
theorem regroup_exceptional_bills {α : Type}
    {E₀ E₁ E₂ E₃ E₄ E₅ spreadCore spreadPaid selectedCore selectedPaid peeledDonor : List α}
    (lead : E₁.Perm (E₀++spreadCore)) (spread : E₂.Perm (E₁++spreadPaid))
    (selectCore : E₃.Perm (E₂++selectedCore)) (selectPaid : E₄.Perm (E₃++selectedPaid))
    (peeled : E₅.Perm (E₄++peeledDonor)) :
    E₅.Perm (E₀++spreadPaid++selectedPaid++(spreadCore++selectedCore++peeledDonor)) := by
  have lift₁ := spread.trans (lead.append_right spreadPaid)
  have lift₂ := selectCore.trans (lift₁.append_right selectedCore)
  have lift₃ := selectPaid.trans (lift₂.append_right selectedPaid)
  apply peeled.trans ((lift₃.append_right peeledDonor).trans ?_)
  have swap₁ : (spreadCore++spreadPaid).Perm (spreadPaid++spreadCore) := List.perm_append_comm
  have swap₂ : ((spreadCore++selectedCore)++selectedPaid).Perm
      (selectedPaid++(spreadCore++selectedCore)) := List.perm_append_comm
  have a := ((swap₁.append_left E₀).append_right selectedCore).append_right selectedPaid
  have b := (swap₂.append_left (E₀++spreadPaid)).append_right peeledDonor
  simpa only [List.append_assoc] using
    ((a.append_right peeledDonor).trans
      (by simpa only [List.append_assoc] using b))

end BHPT.SmallCore.Assisted
