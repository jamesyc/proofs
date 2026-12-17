module
public import BHPT.SmallCoreExceptionalHeavyTrace

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner ExceptionalSelected RegularGreedy
variable {m k : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
local notation "N" => (m+1+p)
variable {T : Tree} (J : Z.HeavyDatedJob T)
    {E : List (Edge (m+1+p))} {Q W wBan : List (Fin (m+1+p))} {floor : Nat}
    {i : Fin k} {B : HeavyPairBook k (Fin (m+1+p))} {S : Fin (m+1+p)→Nat}

/-- Same previously used receipt, with a separate proof that every menu
omission refers to the very frame paid by this receipt. -/
structure HeavyDatedJob.TraceReceipt where
  paid : HeavyDatedJob.Receipt Z J E Q W [] wBan i B S floor
  blame : HeavyTrace.Omissions
    ((Z.internalDebits++E).filter (fun e=> !decide (e∈J.seed.payment (fun _=>true))))
    i J.cell W J.root (tipCount T) paid.nextBook paid.placement.image J.originalSelected paid.bill

set_option maxHeartbeats 2000000 in
theorem HeavyDatedJob.advance_traced
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (choice : HeavyDatedJob.Choice Z J E Q W [] wBan floor i B S)
    (f0 : 0<floor) (off : ∀ y∈W,y∉Q)
    (palette : ∀ u,J.cell u⊆Q)
    (oldBook : ∀ u∈J.old,J.seed.image u∈Q→J.seed.image u∈B.atGuest i)
    (ancestry : ∀ s∈J.originalSelected,∀ u∈J.old,T.graph.Adj s u →
      J.seed.image u∈W ∧ T.graph.depth J.root u<T.graph.depth J.root s)
    (ordered : J.todo.Pairwise (fun u v=>T.graph.depth J.root u.1≤T.graph.depth J.root v.1))
    (apart : ∀ x∈J.originalSelected,∀ y∈J.originalSelected,¬T.graph.Adj x y) :
    Nonempty (HeavyDatedJob.TraceReceipt Z J (E:=E) (Q:=Q) (W:=W) (wBan:=wBan)
      (floor:=floor) (i:=i) (B:=B) (S:=S)) := by
  obtain ⟨L,B',trace,_,law,weight,scope,atI,selected,other⟩ :=
    realize_heavy_run_traced choice.walk i J.cell _ floor f0 B S choice.ready
  have prior : HeavyTrace.Prior (J.seed.reopenOwn (Z.internalDebits++E)) Q W J.root B i J.todo :=
    ⟨oldBook,fun s sm=>ancestry s (J.selectedExact ▸ sm)⟩
  obtain ⟨f,keep,read,centers,donors,omits⟩ :=
    HeavyTrace.replay_omissions trace Q W wBan J.root palette off choice.physical choice.completeMenus
      prior (fun _ h=>J.fullCore.mem_iff.mp h) ordered (fun u um v vm=>apart u (J.selectedExact ▸ um) v (J.selectedExact ▸ vm))
  have inside (u : Fin T.order) (um : u∈J.fullLive) : f.image u∈Z.outerLabels := by
    rcases List.mem_append.mp um with hm|hm
    · have appear : u∈J.todo.map Prod.fst := by simpa only [List.map_reverse,List.mem_reverse] using hm
      exact ((roster_split J.todo u).mp appear).elim
        (fun h=>choice.palette (List.mem_append_left _ (centers u h)))
        (fun h=>choice.palette (List.mem_append_right _ (donors u h).1))
    · exact (keep u hm).symm ▸ choice.oldSafe u hm
  obtain ⟨after,⟨march⟩,exactBill⟩ :=
    EarlyRun.append_native_resume Z run J.seed f keep J.oldInFull inside
  rw [J.selectedExact] at read scope weight centers omits
  refine ⟨⟨⟨f,keep,?_,donors,L,read,law,weight,scope,B',read.symm ▸ atI,
    read.symm ▸ selected,other,after,march,exactBill⟩,omits⟩⟩
  exact fun u h=> ⟨centers u h,List.not_mem_nil⟩

end BHPT.SmallCore.Regular.Layout

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner ExceptionalSelected RegularGreedy
variable {m k : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {T : Tree} {old : List (Fin T.order)} {P : PartialEmbedding T.graph Z.hostGraph old}
    (A : HeavyOriginalDate T Z.hostGraph old P)
variable {E : List (Edge (m+1+p))} {Q W wBan : List (Fin (m+1+p))} {floor : Nat}
    {i : Fin k} {B : HeavyPairBook k (Fin (m+1+p))} {S : Fin (m+1+p)→Nat}

theorem original_date_advance_traced (cell : Fin T.order→List (Fin (m+1+p)))
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (choice : HeavyDatedJob.Choice Z (Z.chronologicalHeavyJob A cell) E Q W [] wBan floor i B S)
    (f0 : 0<floor) (off : ∀ y∈W,y∉Q) (palette : ∀ u,cell u⊆Q)
    (oldDonors : ∀ u∈A.donors,P.image u∈W)
    (oldAux : ∀ u∈A.aux,P.image u∈Q→P.image u∈B.atGuest i) :
    Nonempty (HeavyDatedJob.TraceReceipt Z (Z.chronologicalHeavyJob A cell)
      (E:=E) (Q:=Q) (W:=W) (wBan:=wBan) (floor:=floor) (i:=i) (B:=B) (S:=S)) := by
  apply HeavyDatedJob.advance_traced Z _ run choice f0 off palette
  · intro u um uq
    change u∈A.done.map Prod.fst++A.aux at um
    rw [A.done_names] at um
    rcases List.mem_append.mp um with d|a
    · exact False.elim (off _ (oldDonors u d) uq)
    · exact oldAux u a uq
  · intro s sm u um adj
    change u∈A.done.map Prod.fst++A.aux at um
    rw [A.done_names] at um
    have ss := A.sampled_todo.mem_iff.mp sm
    rcases List.mem_append.mp um with d|a
    · have le := A.prior u d s (A.selectedLater ss)
      exact ⟨oldDonors u d,(adjacent_depth_direction T A.root (T.graph.adj_symm adj)).resolve_right (by omega)⟩
    · exact False.elim ((A.next_independent s ss).1 u a adj)
  · change A.todo.Pairwise _
    unfold HeavyOriginalDate.todo
    apply List.pairwise_map.mpr
    exact A.ordered
  · intro x xm y ym
    exact (A.next_independent x (A.sampled_todo.mem_iff.mp xm)).2 y (A.sampled_todo.mem_iff.mp ym)

end BHPT.SmallCore.Regular.Layout
