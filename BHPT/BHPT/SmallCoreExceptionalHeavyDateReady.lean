module
public import BHPT.SmallCoreExceptionalHeavyAdvanceBooks
public import BHPT.SmallCoreSelectedHeavyDate

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner ExceptionalSelected RegularGreedy
variable {m k : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
local notation "N" => (m+1+p)
variable {T : Tree} {old : List (Fin T.order)} {base : PartialEmbedding T.graph Z.hostGraph old}
    (date : HeavyOriginalDate T Z.hostGraph old base)

/-- Presentation of the original date in the chronological index
used by the shared core engine; the original image is unchanged. -/
def chronologicalHeavyJob (cell : Fin T.order→List (Fin N)) : Z.HeavyDatedJob T where
  old := date.done.map Prod.fst++date.aux
  seed := date.normalized.relist (by intro u;rw [date.done_names])
  originalSelected := sampled date.todo
  originalAux := date.aux
  root := date.root
  todo := date.todo
  selectedExact := rfl
  marked := (date.sampled_todo.append_right _).nodup_iff.mpr date.picked
  fixedAux := fun _ h=>List.mem_append_right _ h
  fullCore := by rw [date.done_names]; exact date.normalized_full
  cell := cell

noncomputable def heavyReopenedDebit (paid : List (Edge N)) :=
  let seed := (Z.chronologicalHeavyJob date (fun _ => [])).seed
  (Z.internalDebits++paid).filter (fun e=> !decide (e∈seed.payment (fun _=>true)))

private noncomputable def dateImage (paid : List (Edge N)) :
    PartialEmbedding T.graph (debitForest (Edge.graphComplete N) (Z.heavyReopenedDebit date paid))
      (date.done.map Prod.fst++date.aux) :=
  (Z.chronologicalHeavyJob date (fun _=>[])).seed.reopenOwn (Z.internalDebits++paid)

private noncomputable def dateFixed (paid : List (Edge N)) :
    PartialEmbedding T.graph (debitForest (Edge.graphComplete N) (Z.heavyReopenedDebit date paid)) date.aux where
  image := (Z.dateImage date paid).image
  injectiveOn := fun a b e=>(Z.dateImage date paid).injectiveOn
    (List.mem_append_right _ a) (List.mem_append_right _ b) e
  adjacent := fun a b e=>(Z.dateImage date paid).adjacent
    (List.mem_append_right _ a) (List.mem_append_right _ b) e

set_option maxHeartbeats 2300000 in
theorem original_date_heavy_offer
    (paid : List (Edge N)) (Q W wBan : List (Fin N))
    (C : Fin 3→List (Fin N)) (kind : Fin T.order→Fin 3)
    (i : Fin k) (bk : HeavyPairBook k (Fin N)) (load : Fin N→Nat)
    {size a μ oc core cLoss dLoss fLoss : Nat}
    (aux : Fin k→List (Fin N×Nat)) (plan suffix : List ScheduledWeight)
    (big : 1000000≤size) (cut : heavyPairCutoff (a+10031)≤size)
    (room : Assisted.Room Q W [] wBan (size*333/1000) oc core date.aux.length cLoss dLoss fLoss)
    (cellND : ∀ c,(C c).Nodup) (cellQ : ∀ c,C c⊆Q)
    (cellRoom : ∀ c,size/3≤(C c).length)
    (sep : ∀ c d,c≠d→∀ y∈C c,y∉C d)
    (capacity : date.donors.length+date.later.length≤core) (spots : date.selected.length≤oc)
    (loss : 10000*cLoss≤size)
    (qRate : ∀ y∈W,(targetsInto (Z.heavyReopenedDebit date paid) Q y).length≤cLoss)
    (dRate : ∀ y∈W,(targetsInto (Z.heavyReopenedDebit date paid) W y).length≤dLoss)
    (cRate : ∀ y∈Q,(targetsInto (Z.heavyReopenedDebit date paid) W y).length≤dLoss)
    (auxRate : ∀ u∈date.aux,(targetsInto (Z.heavyReopenedDebit date paid) W (base.image u)).length≤fLoss)
    (donorNames : ∀ u∈date.donors,base.image u∈W)
    (palette : Q++W⊆Z.outerLabels)
    (oldSafe : ∀ u∈old,base.image u∈Z.outerLabels)
    (heavy : ∀ u∈date.selected,largeSite size (tipCount T u)=true)
    (cap : ∀ j,mass (aux j) Prod.snd≤a*size)
    (col : ∀ x,Series (fun j=>forestLoad (aux j) x)≤a*size)
    (mean : μ≤10009*size) (jump : ∀ t∈plan,t.2≤9*size)
    (funds : ∀ c,3*cellCharge c plan≤size*μ+27*size)
    (book : WeightedHeavyPrefix bk size aux load)
    (unused : book.paid i=[])
    (dates : ((aux i).map Prod.fst).Perm ((date.aux.map base.image).filter (fun x=>decide (x∈Q))))
    (stock : mass date.selected (tipCount T)≤10009*size)
    (progress : ActualHeavyProgress C (size*333/1000) plan
      ((sampled date.todo).map (fun u=>(kind u,tipCount T u))++suffix) load)
    (oldStock : ∀ j,j≠i→mass (book.paid j) Prod.snd≤10009*size) :
    Nonempty (HeavyDatedJob.Choice Z
      (Z.chronologicalHeavyJob date (fun u=>C (kind u))) paid Q W [] wBan
      (size*333/1000) i bk load) := by
  let P := Z.dateImage date paid
  let seed := Z.dateFixed date paid
  let marker := fun u : Fin T.order=>decide (u∈date.selected)
  have chronology := date.canonical_run_order (Q:=Q) seed P (fun _ _=>rfl) donorNames capacity spots
  have fixed : ∀ u,marker u=true→∀ v∈date.aux,¬T.graph.Adj u v :=
    fun u h => (date.next_independent u (of_decide_eq_true h)).1
  have apart : ∀ u,marker u=true→∀ v,marker v=true→¬T.graph.Adj u v :=
    fun u h v x => (date.next_independent u (of_decide_eq_true h)).2 v (of_decide_eq_true x)
  have fp : 0<size*333/1000 := by omega
  obtain ⟨run,_,geom,exactMenus⟩ := resume_actual_run room marker date.root seed date.done date.todo P
    chronology fp fixed apart qRate dRate cRate auxRate
  have baseRow : HeavyEnteredRow i (tipCount T) date.done P Q book := by
    refine ⟨?_,dates⟩
    rw [unused,date.sampled_done]
    exact List.Perm.refl _
  have bill : mass (book.paid i) Prod.snd+mass (sampled date.todo) (tipCount T)≤10009*size := by
    rw [unused,show mass ([] : List (Fin N×Nat)) Prod.snd=0 from rfl,Nat.zero_add]
    change (List.map (tipCount T) (sampled date.todo)).sum≤10009*size
    exact (date.sampled_todo.map (tipCount T)).sum_nat.symm ▸ stock
  have valid : Nonempty (EnteredHeavyFacts (Q:=Q) (W:=W) (oc:=oc) (core:=core) (m:=size)
      marker date.root seed i (tipCount T) kind C aux plan suffix date.done date.todo P bk load) :=
    ⟨⟨chronology,book,baseRow,progress,bill,oldStock⟩⟩
  have ready := original_heavy_ready marker date.root seed i (tipCount T) kind C aux plan suffix
    big cut room.qNodup cellND cellQ cellRoom sep room.disjoint loss fixed apart qRate dRate cRate auxRate
    (fun u h=>heavy u (of_decide_eq_true h)) cap col mean jump funds date.done date.todo P run geom exactMenus bk load valid
  let job := Z.chronologicalHeavyJob date (fun u=>C (kind u))
  have dg (u) (um : u∈job.old) : job.seed.image u∈Z.outerLabels :=
    oldSafe u (date.oldNames.mem_iff.mp (date.done_names ▸ um))
  exact ⟨⟨run,ready,geom,exactMenus,palette,dg⟩⟩

end BHPT.SmallCore.Regular.Layout
