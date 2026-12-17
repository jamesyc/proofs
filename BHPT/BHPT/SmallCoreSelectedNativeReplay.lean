module
public import BHPT.SmallCoreSelectedFrameRetain
public import BHPT.SmallCoreForestResumeNative

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected ExceptionalSpread MultiLeaf ClosedTransfers
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

/-- Exact paid receipt replay, with the same source vertices, old map,
and physical names. It reuses the timeline's canonical resume
operation rather than reopening old payments to other guests. -/
theorem EarlyRun.pay_original_invoice {E new : List (Edge (m+1+p))} {T : Tree}
    {P L : List (Fin T.order)} {H : Graph (m+1+p)}
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (f : PartialEmbedding T.graph H P)
    (q : PartialEmbedding T.graph Z.hostGraph L)
    (keep : ∀ u∈P,q.image u=f.image u) (sub : P⊆L)
    (invoice : (f.payment (fun _=>true)++new).Perm (q.payment (fun _=>true)))
    (old : f.payment (fun _=>true)⊆Z.internalDebits++E)
    (fresh : ∀ e∈new,e∉Z.internalDebits++E)
    (inside : ∀ u∈L,q.image u∈Z.outerLabels) :
    ∃ next : List (Edge (m+1+p)),Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits next) ∧
      next.Perm (E++new) := by
  let a := f.overComplete
  have fits : q.payment (fun _ => true)⊆(a.ownResidual (Z.internalDebits++E)).edges := by
    intro e paid
    refine mem_debitForest.mpr ⟨Edge.mem_complete e,?_⟩
    intro fail
    have mm := List.mem_filter.mp fail
    rcases List.mem_append.mp (invoice.mem_iff.mpr paid) with before|now
    · have aa : e∈a.payment (fun _ => true) := before
      simpa [aa] using mm.2
    · exact fresh e now mm.1
  let out := q.rehostPaid fits
  have keeps : ∀ u∈P,out.image u=a.image u := keep
  have nd := run.disjoint Z Z.internal_debits_nodup
  have sep := (List.nodup_append.mp (a.resume_replays_fresh _ out keeps sub nd)).2.2
  have newND : new.Nodup :=
    (List.nodup_append.mp (invoice.nodup_iff.mpr (q.payment_nodup _))).2.1
  have exactSuffix : (out.payment (PartialEmbedding.resumeOwner P)).Perm new := by
    apply (List.perm_ext_iff_of_nodup (out.payment_nodup _) newND).mpr
    intro e
    constructor
    · intro h
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨eg,el,eh,_⟩ := PartialEmbedding.mem_ownedSource.mp s.property
      let s' : PartialEmbedding.OwnedSource T.graph L (fun _=>true) :=
        ⟨s.val,PartialEmbedding.mem_ownedSource.mpr ⟨eg,el,eh,rfl⟩⟩
      have full : out.transport s∈q.payment (fun _=>true) :=
        List.mem_map.mpr ⟨s',List.mem_attach _ _,rfl⟩
      exact (List.mem_append.mp (invoice.mem_iff.mpr full)).resolve_left
        (fun before => sep _ (old before) _ (List.mem_map.mpr ⟨s,List.mem_attach _ _,rfl⟩) rfl)
    · intro h
      have full := invoice.mem_iff.mp (List.mem_append_right _ h)
      obtain ⟨s,_,eq⟩ := List.mem_map.mp full
      obtain ⟨eg,el,eh,_⟩ := PartialEmbedding.mem_ownedSource.mp s.property
      have suffix : ¬(s.val.low∈P ∧ s.val.high∈P) := by
        intro both
        let oldE : PartialEmbedding.OwnedSource T.graph P (fun _=>true) :=
          ⟨s.val,PartialEmbedding.mem_ownedSource.mpr ⟨eg,both.1,both.2,rfl⟩⟩
        have same : f.transport oldE=q.transport s := by
          unfold PartialEmbedding.transport
          change Edge.ofDistinct (f.image s.val.low) (f.image s.val.high) _ =
            Edge.ofDistinct (q.image s.val.low) (q.image s.val.high) _
          congr 1
          · exact (keep _ both.1).symm
          · exact (keep _ both.2).symm
        exact fresh e h (old (List.mem_map.mpr ⟨oldE,List.mem_attach _ _,same.trans eq⟩))
      let newE : PartialEmbedding.OwnedSource T.graph L (PartialEmbedding.resumeOwner P) :=
        ⟨s.val,PartialEmbedding.mem_ownedSource.mpr ⟨eg,el,eh,by simp [PartialEmbedding.resumeOwner,suffix]⟩⟩
      exact List.mem_map.mpr ⟨newE,List.mem_attach _ _,eq⟩
  obtain ⟨next,w,pay⟩ := run.append_native_resume Z a out keeps sub inside
  exact ⟨next,w,pay.trans (exactSuffix.append_left _)⟩

private theorem endpoint_new_no_old {T : Tree} {H : Graph (m+1+p)}
    {old live : List (Fin T.order)}
    (f : PartialEmbedding T.graph H old) (q : PartialEmbedding T.graph Z.hostGraph live)
    (keep : ∀ u∈old,q.image u=f.image u) (sub : old⊆live)
    {u : Fin T.order} (ul : u∈live) (fresh : u∉old)
    {e : Edge (m+1+p)} (hit : endpoint e (q.image u)) :
    e∉f.payment (fun _=>true) := by
  intro h
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
  have o := PartialEmbedding.mem_ownedSource.mp s.property
  have absent (v : Fin T.order) (vm : v∈old) (eq : q.image u=f.image v) : False :=
    fresh ((q.injectiveOn ul (sub vm) (eq.trans (keep v vm).symm)).symm ▸ vm)
  rcases f.transport_ends s with ⟨a,b⟩|⟨a,b⟩ <;> rcases hit with h|h
  · exact absent _ o.2.1 (h.trans a)
  · exact absent _ o.2.2.1 (h.trans b)
  · exact absent _ o.2.2.1 (h.trans b)
  · exact absent _ o.2.1 (h.trans a)

variable {j : Nat} {T : Family j} {H : Graph (m+1+p)}
    {Q : Frames T H} {label : Fin j→Fin (m+1+p)}
    {S : SelectedSites Q label} {cell : Fin j→Fin 3}
    {li : ∀ ⦃a b⦄,label a=label b→a=b}
    {E : List (Edge (m+1+p))}
local notation "A" => (debitForest Z.hostGraph (Z.internalDebits++E))

/-- Only old sites and physical selected-clique sites can occur in the
resulting original frames. Recover the new-site claim from a paid
original leaf edge, not a second invocation of the Hall chooser. -/
theorem selected_frames_scope (P : S.PaidFrames cell A li) (L : List (Fin (m+1+p)))
    (roster : ∀ x,x∈(List.finRange j).map label↔x∈L)
    (W : List (Fin (m+1+p))) (subPanel : L⊆W)
    (inside : ∀ i u,u∈(Q i).live→(Q i).placed.image u∈W) :
    ∀ i u,u∈(P.next i).live→(P.next i).placed.image u∈W := by
  intro i u ul
  by_cases old : u∈(Q i).live
  · rw [P.keep i u old]
    exact inside i u old
  have new := (List.mem_append.mp ((P.live_exact i) ▸ ul)).resolve_left old
  obtain ⟨r,rm,eq⟩ := List.mem_map.mp new
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp rm
  let site := S.tape.source i (atGuest i row)
  have who : site.2=u := eq
  have src := S.tape.originalTip i (atGuest i row)
  have parent : site.1∈(Q i).live := S.tape.ownerLive i (atGuest i row)
  have sub : (Q i).live⊆(P.next i).live := by
    rw [P.live_exact];exact fun _ h=>List.mem_append_left _ h
  have adjacency : (T i).graph.Adj u site.1 :=
    (T i).graph.adj_symm (who ▸ (withheld_degree _ _ _ src).2)
  let q := (P.next i).placed
  let e := Edge.ofDistinct (q.image u) (q.image site.1)
    (fun h => (T i).graph.adj_ne adjacency (q.injectiveOn ul (sub parent) h))
  have full : e∈q.payment (fun _=>true) := q.pay_original_pair ul (sub parent) adjacency
  have hit : endpoint e (q.image u) := ofDistinct_incident _
  have notOld := endpoint_new_no_old Z (Q i).placed q (P.keep i) sub ul old hit
  have used := (List.mem_append.mp ((P.invoice i).mem_iff.mpr full)).resolve_left notOld
  have inCut := (P.paid_panel S L roster e).mp (guestDebit_subset P.run li i used)
  exact subPanel (hit.elim (fun h => h ▸ inCut.1) (fun h => h ▸ inCut.2))

/-- Replay all actual selected K_Z rows on one unchanged chronological
world, carrying the original per-guest receipts. The aggregate new
debit is exactly the Hall witness's physical edge list. -/
theorem pay_selected_frames (P : S.PaidFrames cell A li)
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (old : ∀ i,(Q i).placed.payment (fun _=>true)⊆Z.internalDebits++E)
    (inside : ∀ i u,u∈(Q i).live→(Q i).placed.image u∈Z.outerLabels)
    (labelInside : ∀ i,label i∈Z.outerLabels) :
    ∃ next : List (Edge (m+1+p)),Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits next) ∧
      next.Perm (E++P.paid) := by
  let book := guestDebit P.run li
  have outer : ∀ i u,u∈(P.next i).live→(P.next i).placed.image u∈Z.outerLabels :=
    Z.selected_frames_scope P _ (fun _=>Iff.rfl) _ (fun _ h => by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact labelInside i) inside
  have go (L : List (Fin j)) (nd : (L.flatMap book).Nodup)
      (paid : List (Edge (m+1+p))) (current : Z.EarlyRun Z.hostGraph Z.internalDebits paid)
      (older : ∀ i∈L,(Q i).placed.payment (fun _=>true)⊆Z.internalDebits++paid)
      (fresh : ∀ e∈L.flatMap book,e∉Z.internalDebits++paid) :
      ∃ next : List (Edge (m+1+p)),Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits next) ∧
        next.Perm (paid++L.flatMap book) := by
    induction L generalizing paid with
    | nil => exact ⟨paid,⟨current⟩,by simp⟩
    | cons i L ih =>
      have distinct : (book i++L.flatMap book).Nodup := nd
      have sub : (Q i).live⊆(P.next i).live := by
        rw [P.live_exact];exact fun _ h=>List.mem_append_left _ h
      obtain ⟨B,⟨b⟩,invoice⟩ := current.pay_original_invoice Z (Q i).placed (P.next i).placed
        (P.keep i) sub (P.invoice i) (older i List.mem_cons_self)
        (fun e em => fresh e (List.mem_append_left _ em)) (outer i)
      have pB := invoice.append_left Z.internalDebits
      rw [←List.append_assoc] at pB
      obtain ⟨C,trail,tail⟩ := ih (List.nodup_append.mp distinct).2.1 B b
        (fun k km _ em => pB.mem_iff.mpr (List.mem_append_left _ (older k (List.mem_cons_of_mem _ km) em)))
        (fun e em fail => (List.mem_append.mp (pB.mem_iff.mp fail)).elim
          (fresh e (List.mem_append_right _ em))
          (fun same => (List.nodup_append.mp distinct).2.2 _ same _ em rfl))
      exact ⟨C,trail,by
        simpa only [List.flatMap_cons,List.append_assoc] using tail.trans (invoice.append_right _)⟩
  obtain ⟨next,current,invoice⟩ := go (List.finRange j) (P.guest_split.nodup_iff.mpr P.paidND) E run
    (fun i _ => old i) (fun e h => (mem_debitForest.mp (P.paid_inside (P.guest_split.mem_iff.mp h))).2)
  exact ⟨next,current,invoice.trans (P.guest_split.append_left _)⟩

end BHPT.SmallCore.Regular.Layout
