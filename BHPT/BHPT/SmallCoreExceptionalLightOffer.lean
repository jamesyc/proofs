module
public import BHPT.SmallCoreExceptionalLightDated
public import BHPT.SmallCoreExceptionalLightCellWalk
public import BHPT.SmallCoreExceptionalHeavyDateReady

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner ExceptionalSelected ExceptionalSelected.Light
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {T : Tree} {old : List (Fin T.order)} {base : PartialEmbedding T.graph Z.hostGraph old}
    (date : HeavyOriginalDate T Z.hostGraph old base)

private noncomputable def lightFixed (paid : List (Edge (m+1+p))) :
    PartialEmbedding T.graph (debitForest (Edge.graphComplete (m+1+p)) (Z.heavyReopenedDebit date paid)) date.aux :=
  let full := (Z.chronologicalHeavyJob date (fun _=>[])).seed.reopenOwn (Z.internalDebits++paid)
  ⟨full.image,fun a b e=>full.injectiveOn (List.mem_append_right _ a) (List.mem_append_right _ b) e,
    fun a b e=>full.adjacent (List.mem_append_right _ a) (List.mem_append_right _ b) e⟩

/-- Same actual charged offer as the heavy lane, with no pair
exclusion. Each legal center is drawn only from its assigned cell.
There is no still-uncreated candidate after the physical proof. -/
theorem original_date_light_offer (paid : List (Edge (m+1+p))) (Q W wBan : List (Fin (m+1+p)))
    (C : Fin 3→List (Fin (m+1+p))) (kind : Fin T.order→Fin 3)
    {size oc core cLoss dLoss fLoss vis : Nat} (big : 1000000≤size) (qn : Q.length=size)
    (room : VisibleRoom Q W [] wBan (333*size/1000) oc core date.aux.length cLoss dLoss fLoss vis)
    (visible : ∀ u∈date.todo.map Prod.fst,(visibleNeighbors (T:=T) (old:=date.aux) u).length≤vis)
    (cellND : ∀ c,(C c).Nodup) (cellQ : ∀ c,C c⊆Q) (cellRoom : ∀ c,size/3≤(C c).length)
    (capacity : date.donors.length+date.later.length≤core) (spots : date.selected.length≤oc)
    (loss : 10000*cLoss≤size) (inject : 10000*(oc+date.aux.length)≤size)
    (qRate : ∀ y∈W,(targetsInto (Z.heavyReopenedDebit date paid) Q y).length≤cLoss)
    (dRate : ∀ y∈W,(targetsInto (Z.heavyReopenedDebit date paid) W y).length≤dLoss)
    (cRate : ∀ y∈Q,(targetsInto (Z.heavyReopenedDebit date paid) W y).length≤dLoss)
    (auxRate : ∀ u∈date.aux,(targetsInto (Z.heavyReopenedDebit date paid) W (base.image u)).length≤fLoss)
    (donorNames : ∀ u∈date.donors,base.image u∈W)
    (palette : Q++W⊆Z.outerLabels) (oldSafe : ∀ u∈old,base.image u∈Z.outerLabels) :
    Nonempty (HeavyDatedJob.LightChoice Z
      (Z.chronologicalHeavyJob date (fun u=>C (kind u))) paid Q W [] wBan) := by
  let J := Z.chronologicalHeavyJob date (fun u=>C (kind u))
  let P := J.seed.reopenOwn (Z.internalDebits++paid)
  let seed := Z.lightFixed date paid
  let marker := fun u : Fin T.order => decide (u∈date.selected)
  let spoil := oc+date.aux.length+cLoss
  let full := size-spoil
  have rates : VisibleRoom Q W [] wBan full oc core date.aux.length cLoss dLoss fLoss vis := by
    refine ⟨?_,room.dRoom,room.disjoint,room.qNodup,room.wNodup⟩
    simp only [qn,List.length_nil,Nat.add_zero]
    change full+oc+date.aux.length+cLoss≤size
    dsimp [full,spoil]
    omega
  have chronology := date.canonical_run_order (Q:=Q) seed P (fun _ _=>rfl) donorNames capacity spots
  have fixed : ∀ u,marker u=true→∀ v∈date.aux,¬T.graph.Adj u v :=
    fun u h => (date.next_independent u (of_decide_eq_true h)).1
  have apart : ∀ u,marker u=true→∀ v,marker v=true→¬T.graph.Adj u v :=
    fun u h v x => (date.next_independent u (of_decide_eq_true h)).2 v (of_decide_eq_true x)
  have fp : 0<full := by dsimp [full,spoil]; omega
  obtain ⟨R,stock,geom,all⟩ := resume_actual_visible_run marker date.root seed rates date.done date.todo P
    chronology fp fixed apart qRate dRate cRate auxRate visible
  have top : Q.length≤full+spoil := by rw [qn]; dsimp [full]; omega
  have bound (u : Fin T.order) : 333*size/1000+spoil≤(C (kind u)).length := by
    have wide := cellRoom (kind u)
    dsimp [spoil]
    omega
  obtain ⟨walk,available,addr,boundCell,exactCells⟩ := restrict_native_cells R Q W [] wBan (fun u=>C (kind u))
    full (333*size/1000) spoil (by omega) room.qNodup (fun u=>cellND (kind u))
    (fun u=>cellQ (kind u)) top bound stock geom all
  have dg (u) (um : u∈J.old) : J.seed.image u∈Z.outerLabels :=
    oldSafe u (date.oldNames.mem_iff.mp (date.done_names ▸ um))
  exact ⟨⟨walk,addr,palette,dg,qn.symm ▸ available,boundCell,exactCells⟩⟩

end BHPT.SmallCore.Regular.Layout
