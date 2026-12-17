module
public import BHPT.SmallCoreSelectedFrameInvoices
public import BHPT.SmallCoreOriginalLeafFrame
public import BHPT.SmallCoreAssistedPeelJoin

@[expose] public section

/-! Run the already verified selected matching on the exact native unpaid
roster. Its result is an extension of the same original guest frames, not
a new favorable placement. All new physical edges remain accountable. -/
namespace BHPT.SmallCore.ExceptionalSelected
open Assisted ExceptionalSpread MultiLeaf

variable {m w : Nat} {F : Family m} {H A : Graph w}
variable {Q : Frames F H} {label : Fin m→Fin w}

abbrev SelectedSites.NativeRun (S : SelectedSites Q label) (cell : Fin m→Fin 3)
    (trace : List (Fin m×Fin (auxTape (live:=fun i=>(Q i).live) S.sites).length)) :=
  SelectedRun (allTickets (auxTape (live:=fun i=>(Q i).live) S.sites).length)
    S.graph.right S.graph.left (List.finRange m)
    (permittedHead S.graph (fun i=>(Q i).placed) label) (incoming cell) (List.finRange m)
    (empty_history (allTickets (auxTape (live:=fun i=>(Q i).live) S.sites).length) S.graph.right) trace

/-- Receipt of the literal selected clique payment, including original guest
names, unchanged paid vertices, and unchanged unspent source labels. -/
structure SelectedSites.PaidFrames (S : SelectedSites Q label) (cell : Fin m→Fin 3) (A : Graph w)
    (labelInj : ∀ ⦃a b⦄,label a=label b→a=b) where
  trace : List (Fin m×Fin (auxTape (live:=fun i=>(Q i).live) S.sites).length)
  run : S.NativeRun cell trace
  next : Frames F (Edge.graphComplete w)
  paidND : (selectedDebit run label labelInj).Nodup
  paid_exact : ∀ e,e∈selectedDebit run label labelInj↔e∈(cliqueZone ((List.finRange m).map label)).edges
  paid_inside : selectedDebit run label labelInj ⊆ A.edges
  guest_split : ((List.finRange m).flatMap (guestDebit run labelInj)).Perm (selectedDebit run label labelInj)
  keep : ∀ i x,x∈(Q i).live→(next i).placed.image x=(Q i).placed.image x
  live_exact : ∀ i,(next i).live=(Q i).live++(requestList (out:=trace) S.tape i).map (fun r=>r.1.2)
  pending_exact : ∀ i x,x∈(next i).pending↔x∈(Q i).pending∧
    x∉(requestList (out:=trace) S.tape i).map (fun r=>r.1.2)
  invoice : ∀ i,((Q i).placed.payment (fun _=>true)++guestDebit run labelInj i).Perm
    ((next i).placed.payment (fun _=>true))

variable (S : SelectedSites Q label) {cell : Fin m→Fin 3}
variable {labelInj : ∀ ⦃a b⦄,label a=label b→a=b}

def SelectedSites.PaidFrames.paid (P : S.PaidFrames cell A labelInj) : List (Edge w) :=
  selectedDebit P.run label labelInj

theorem SelectedSites.PaidFrames.paid_panel (P : S.PaidFrames cell A labelInj) (L : List (Fin w))
    (roster : ∀ x,x∈(List.finRange m).map label↔x∈L) (e : Edge w) :
    e∈P.paid↔onPanel L e := by
  rw [SelectedSites.PaidFrames.paid,P.paid_exact,clique_iff_onPanel,onPanel,onPanel,roster,roster]

def SelectedSites.PaidFrames.residual (P : S.PaidFrames cell A labelInj) : Graph w :=
  debitForest A P.paid

theorem SelectedSites.PaidFrames.residual_edges (P : S.PaidFrames cell A labelInj) (e : Edge w) :
    e∈P.residual.edges↔e∈A.edges ∧ ¬onPanel ((List.finRange m).map label) e := by
  rw [SelectedSites.PaidFrames.residual,mem_debitForest,P.paid_panel _ _ (fun _=>Iff.rfl)]

theorem SelectedSites.finish_frames (labelInj : ∀ ⦃a b⦄,label a=label b→a=b)
    (m0 : 0<m) (M : MeasuredSelected S.graph (fun i=>(Q i).placed) label cell)
    (fresh : ∀ x y,x≠y→A.Adj (label x) (label y)) (ambient : A.edges⊆H.edges)
    (clear : ∀ i e,e∈(Q i).placed.payment (fun _=>true)→e∉A.edges)
    (large : ∀ i,2≤(F i).size) (covers : ∀ i,(F i).coreLabels⊆(Q i).live) :
    Nonempty (S.PaidFrames cell A labelInj) := by
  classical
  obtain ⟨trace,R,nd,exactPaid,finished⟩ := full_selected_finish S.tape cell labelInj m0 M fresh ambient
  let extension (i : Fin m) := Classical.choose (finished i)
  have extension_spec (i : Fin m) := Classical.choose_spec (finished i)
  have cover (i : Fin m) : (F i).coreLabels ⊆
      (Q i).live++(requestList (out:=trace) S.tape i).map (fun r=>r.1.2) :=
    fun _ h=>List.mem_append_left _ (covers i h)
  let next (i : Fin m) := Frame.from_full_core (extension i) (large i) (cover i)
  have inside : selectedDebit R label labelInj⊆A.edges := by
    intro e em
    have panel := clique_iff_onPanel.mp ((exactPaid e).mp em)
    obtain ⟨x,_,xl⟩ := List.mem_map.mp panel.1
    obtain ⟨y,_,yl⟩ := List.mem_map.mp panel.2
    have xy : x≠y := by
      intro same
      exact e.low_ne_high (xl.symm.trans (congrArg label same |>.trans yl))
    have sides : A.Adj e.low e.high := by
      rw [←xl,←yl]
      exact fresh x y xy
    simpa only [Edge.canonical_low_high] using Graph.mem_edge_of_adj e.low_ne_high sides
  refine ⟨⟨trace,R,next,nd,exactPaid,inside,guestDebit_exact R labelInj,?_,?_,?_,?_⟩⟩
  · intro i x h
    exact (extension_spec i).1 x h
  · intro i
    rfl
  · intro i x
    change x∈(Frame.from_full_core (extension i) (large i) (cover i)).pending ↔ _
    rw [Frame.from_full_core_pending, List.mem_append,not_or]
    exact and_congr ⟨fun absent=>((Q i).cover x).resolve_left absent,(fun occurs live => (Q i).separate x live occurs)⟩ Iff.rfl
  · intro i
    change List.Perm _ ((Frame.from_full_core (extension i) (large i) (cover i)).placed.payment (fun _=>true))
    rw [Frame.from_full_core_old]
    exact per_original_bill R labelInj S.tape i (extension i) (extension_spec i).1 (extension_spec i).2
      (fun e em old=>clear i e old (inside (guestDebit_subset R labelInj i em)))

end BHPT.SmallCore.ExceptionalSelected
