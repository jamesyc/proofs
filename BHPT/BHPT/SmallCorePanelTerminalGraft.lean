module
public import BHPT.SmallCoreTerminalLeafReceipts
public import BHPT.SmallCoreExternalStock

@[expose] public section

/-! All three native payments of one regular block graft back to
its same original trees. Internal IDs, panel IDs, and the residual
IDs are one exact partition of the original leaf tape. -/
namespace BHPT.SmallCore.Regular.Panel
open SafePairs BlockEligibility SampleFactorial.Tickets MultiLeaf Binary

variable {F : Family b} {δ : Rat} {B : SettledBlock F δ} (A : Panel B v)

abbrev LocalCopy := Copy B.core.frames

noncomputable def globalFrames : Frames F (Edge.graphComplete v) := fun i =>
  let P := B.core.frames i
  { P with placed :=
    ⟨fun x => A.loc.toFun (P.placed.image x),
     fun hx hy eq => P.placed.injectiveOn hx hy (A.loc.injective eq),
     fun hx hy adj => Graph.adj_complete.mpr (fun eq =>
        ((Edge.graphComplete b).adj_ne (P.placed.adjacent hx hy adj)) (A.loc.injective eq))⟩ }

abbrev GlobalCopy := Fin (tape A.globalFrames).length

theorem tail_global (e : A.GlobalCopy) :
    tailOf A.globalFrames e=A.loc.toFun (tailOf B.core.frames e) := rfl

theorem guest_global (e : A.GlobalCopy) :
    (copies A.globalFrames).left e=(copies B.core.frames).left e := rfl

def inHome (z : Fin v) : Prop := ∃ x,A.loc.toFun x=z

def liftName (x : Orientation.Arc b) : Orientation.Arc v :=
  Orientation.name (A.loc.toFun x.1,A.loc.toFun x.2)

theorem lift_name (x y : Fin b) :
    A.liftName (Orientation.name (x,y))=Orientation.name (A.loc.toFun x,A.loc.toFun y) := by
  by_cases h : x.val≤y.val
  · unfold liftName
    rw [show Orientation.name (x,y)=(x,y) from ite_eq_left h]
  · unfold liftName
    rw [show Orientation.name (x,y)=(y,x) from ite_eq_right h]
    exact Orientation.name_swap (A.loc.toFun x,A.loc.toFun y)

theorem lift_name_inj {x y : Orientation.Arc b}
    (xSorted : x.1.val≤x.2.val) (ySorted : y.1.val≤y.2.val)
    (eq : A.liftName x=A.liftName y) : x=y := by
  rcases Leaf.sorted_name_inj eq with straight|cross
  · exact Prod.ext (A.loc.injective straight.1) (A.loc.injective straight.2)
  · have u := A.loc.injective cross.1
    have v' := A.loc.injective cross.2
    have e : x.1=x.2 := by
      apply Fin.ext
      have aa := congrArg Fin.val u
      have bb := congrArg Fin.val v'
      omega
    exact Prod.ext (e.trans v') (e.symm.trans u)

theorem old_names_global :
    oldNames A.globalFrames=(oldNames B.core.frames).map A.liftName := by
  unfold oldNames
  rw [List.map_map]
  apply List.map_congr_left
  intro o _
  exact (A.lift_name _ _).symm

noncomputable def internalRows : List (Receipt A.globalFrames) :=
  B.paid.map (fun e => (e.1,A.loc.toFun e.2))

noncomputable def panelRows : List (Receipt A.globalFrames) :=
  (List.finRange A.requests.length).map (fun e => (A.idAt e,A.target e))

structure TerminalHeads where
  target : Fin A.remainder.length→Fin v
  outHome : ∀ i,¬A.inHome (target i)
  outPanel : ∀ i,target i∉A.heads
  noGuestRepeat : ∀ i j,(residualGraph B.core.frames A.ledger).left i=
    (residualGraph B.core.frames A.ledger).left j→target i=target j→i=j
  noEdgeRepeat : ∀ i j,Orientation.name
        (A.loc.toFun ((residualGraph B.core.frames A.ledger).right i),target i)=
      Orientation.name (A.loc.toFun ((residualGraph B.core.frames A.ledger).right j),target j)→i=j

variable {A} (T : A.TerminalHeads)

noncomputable def terminalRows : List (Receipt A.globalFrames) :=
  (List.finRange A.remainder.length).map (fun i => (A.remainder.get i,T.target i))

noncomputable def allRows : List (Receipt A.globalFrames) :=
  A.internalRows++A.panelRows++A.terminalRows T

theorem whole_row_IDs :
    ((A.allRows T).map Prod.fst).Perm (List.finRange (tape A.globalFrames).length) := by
  have ids : ((List.finRange A.remainder.length).map A.remainder.get)=A.remainder := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  unfold allRows internalRows panelRows terminalRows
  rw [List.map_append,List.map_append,List.map_map,List.map_map,List.map_map]
  change ((B.paid.map Prod.fst++A.charged)++(List.finRange A.remainder.length).map A.remainder.get).Perm _
  rw [ids]
  exact Hall.perm_without (List.nodup_finRange _) A.payment_ids (fun _ _ => List.mem_finRange _)

theorem internal_names :
    A.internalRows.map (receiptName A.globalFrames)=
      (B.paid.map Heavy.NativePrimary.paidName).map A.liftName := by
  unfold internalRows receiptName
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro e _
  exact (A.lift_name _ _).symm

theorem internal_names_nd : (A.internalRows.map (receiptName A.globalFrames)).Nodup := by
  rw [A.internal_names]
  have nd : (B.paid.map Heavy.NativePrimary.paidName).Nodup := by
    have all : (MultiLeaf.oldNames B.core.frames++B.paid.map Heavy.NativePrimary.paidName).Nodup :=
      B.partition.nodup_iff.mpr (List.Pairwise.map _ (fun _ _ ne same => ne (Subtype.ext same))
        (Edge.graphComplete b).nodup)
    exact (List.nodup_append.mp all).2.1
  have sorted (e : Orientation.Arc b) (em : e∈B.paid.map Heavy.NativePrimary.paidName) :
      e.1.val≤e.2.val := by
    have h := B.partition.mem_iff.mp (List.mem_append_right _ em)
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact Nat.le_of_lt x.property
  exact List.pairwise_map.mpr (nd.imp_of_mem (fun ex ey ne same =>
    ne (A.lift_name_inj (sorted _ ex) (sorted _ ey) same)))

theorem panel_names :
    A.panelRows.map (receiptName A.globalFrames)=A.bill.spent.map Subtype.val := by
  unfold panelRows BipartiteCopies.LeafBill.spent
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro e _
  exact (A.paid_edge e).symm

theorem panel_names_nd : (A.panelRows.map (receiptName A.globalFrames)).Nodup := by
  rw [A.panel_names]
  exact List.Pairwise.map _ (fun _ _ ne same => ne (Subtype.ext same)) A.physical_once

theorem terminal_names_nd : ((A.terminalRows T).map (receiptName A.globalFrames)).Nodup := by
  unfold terminalRows
  rw [List.map_map]
  exact List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne eq => ne (T.noEdgeRepeat _ _ eq)))

theorem old_internal_exact :
    (oldNames A.globalFrames++A.internalRows.map (receiptName A.globalFrames)).Perm
      (((Edge.graphComplete b).edges.map Subtype.val).map A.liftName) := by
  rw [A.old_names_global,A.internal_names,←List.map_append]
  exact B.partition.map _

theorem internal_home {e : Receipt A.globalFrames} (m : e∈A.internalRows) : A.inHome e.2 := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
  exact ⟨z.2,rfl⟩

theorem panel_out {e : Receipt A.globalFrames} (m : e∈A.panelRows) :
    ¬A.inHome e.2 ∧ e.2∈A.heads := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
  exact ⟨fun ⟨x,h⟩ => A.target_free z x h.symm,List.get_mem _ _⟩

theorem terminal_out {e : Receipt A.globalFrames} (m : e∈A.terminalRows T) :
    ¬A.inHome e.2 ∧ e.2∉A.heads := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
  exact ⟨T.outHome z,T.outPanel z⟩

theorem actual_tail_home (e : Receipt A.globalFrames) : A.inHome (tailOf A.globalFrames e.1) :=
  ⟨tailOf B.core.frames e.1,rfl⟩

theorem physical_internal {e : Receipt A.globalFrames} (m : e∈A.internalRows) :
    (Edge.graphComplete v).Adj (tailOf A.globalFrames e.1) e.2 := by
  obtain ⟨z,zm,rfl⟩ := List.mem_map.mp m
  apply Graph.adj_complete.mpr
  intro eq
  have tailEq : tailOf B.core.frames z.1=z.2 := A.loc.injective eq
  have pay : Heavy.NativePrimary.paidName z∈B.paid.map Heavy.NativePrimary.paidName :=
    List.mem_map.mpr ⟨z,zm,rfl⟩
  obtain ⟨h,hm,target⟩ := List.mem_map.mp (B.partition.mem_iff.mp (List.mem_append_right _ pay))
  change h.val=Orientation.name (tailOf B.core.frames z.1,z.2) at target
  rw [tailEq] at target
  have d : Orientation.name (z.2,z.2)=(z.2,z.2) := ite_eq_left (Nat.le_refl _)
  rw [d] at target
  exact Edge.low_ne_high h ((congrArg Prod.fst target).trans (congrArg Prod.snd target).symm)

theorem physical_cross {e : Receipt A.globalFrames} (m : ¬A.inHome e.2) :
    (Edge.graphComplete v).Adj (tailOf A.globalFrames e.1) e.2 :=
  Graph.adj_complete.mpr (fun h => m (h ▸ A.actual_tail_home e))

theorem initial_guest_unique {a z : Receipt A.globalFrames}
    (am : a∈A.internalRows) (zm : z∈A.internalRows)
    (guest : (copies A.globalFrames).left a.1=(copies A.globalFrames).left z.1) (head : a.2=z.2) :
    a=z := by
  obtain ⟨a',ap,rfl⟩ := List.mem_map.mp am
  obtain ⟨z',zp,rfl⟩ := List.mem_map.mp zm
  have same := B.heads a' ap z' zp guest (A.loc.injective head)
  rw [same]

theorem panel_guest_unique {a z : Receipt A.globalFrames}
    (am : a∈A.panelRows) (zm : z∈A.panelRows)
    (guest : (copies A.globalFrames).left a.1=(copies A.globalFrames).left z.1) (head : a.2=z.2) :
    a=z := by
  obtain ⟨a',_,rfl⟩ := List.mem_map.mp am
  obtain ⟨z',_,rfl⟩ := List.mem_map.mp zm
  rw [A.guest_unique guest head]

theorem terminal_guest_unique {a z : Receipt A.globalFrames}
    (am : a∈A.terminalRows T) (zm : z∈A.terminalRows T)
    (guest : (copies A.globalFrames).left a.1=(copies A.globalFrames).left z.1) (head : a.2=z.2) :
    a=z := by
  obtain ⟨a',_,rfl⟩ := List.mem_map.mp am
  obtain ⟨z',_,rfl⟩ := List.mem_map.mp zm
  rw [T.noGuestRepeat a' z' guest head]

private theorem internal_cross_names {a e : Receipt A.globalFrames}
    (inside : A.inHome a.2) (outside : ¬A.inHome e.2) :
    receiptName A.globalFrames a≠receiptName A.globalFrames e := by
  intro eq
  rcases Leaf.sorted_name_inj eq with h|h
  · exact outside (h.2 ▸ inside)
  · exact outside (h.1 ▸ A.actual_tail_home a)

private theorem cross_same_head {a e : Receipt A.globalFrames}
    (outside : ¬A.inHome e.2)
    (eq : receiptName A.globalFrames a=receiptName A.globalFrames e) : a.2=e.2 := by
  rcases Leaf.sorted_name_inj eq with h|h
  · exact h.2
  · exact False.elim (outside (h.1 ▸ A.actual_tail_home a))

theorem all_rows_name_nd : ((A.allRows T).map (receiptName A.globalFrames)).Nodup := by
  unfold allRows
  rw [List.map_append,List.map_append]
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨A.internal_names_nd,A.panel_names_nd,?_⟩,
    A.terminal_names_nd T,?_⟩
  · intro a am b bm eq
    obtain ⟨x,xm,rfl⟩ := List.mem_map.mp am
    obtain ⟨y,ym,rfl⟩ := List.mem_map.mp bm
    exact A.internal_cross_names (A.internal_home xm) (A.panel_out ym).1 eq
  · intro a am b bm eq
    obtain ⟨y,ym,rfl⟩ := List.mem_map.mp bm
    rcases List.mem_append.mp am with first|middle
    · obtain ⟨x,xm,rfl⟩ := List.mem_map.mp first
      exact A.internal_cross_names (A.internal_home xm) (A.terminal_out T ym).1 eq
    · obtain ⟨x,xm,rfl⟩ := List.mem_map.mp middle
      have same := A.cross_same_head (A.terminal_out T ym).1 eq
      exact (A.terminal_out T ym).2 (same ▸ (A.panel_out xm).2)

theorem all_rows_away (e : Receipt A.globalFrames) (em : e∈A.allRows T)
    (y : Fin (F ((copies A.globalFrames).left e.1)).order)
    (ym : y∈(A.globalFrames ((copies A.globalFrames).left e.1)).live) :
    e.2≠(A.globalFrames ((copies A.globalFrames).left e.1)).placed.image y := by
  let Y := (B.core.frames ((copies B.core.frames).left e.1)).placed.image y
  change e.2≠A.loc.toFun Y
  rcases List.mem_append.mp em with earlier|terminal
  · rcases List.mem_append.mp earlier with internal|panel
    · obtain ⟨z,zm,rfl⟩ := List.mem_map.mp internal
      intro eq
      apply B.free z zm
      exact List.mem_map.mpr ⟨y,ym,(A.loc.injective eq).symm⟩
    · exact fun eq => (A.panel_out panel).1 ⟨Y,eq.symm⟩
  · exact fun eq => (A.terminal_out T terminal).1 ⟨Y,eq.symm⟩

theorem all_rows_unique (a : Receipt A.globalFrames) (am : a∈A.allRows T)
    (z : Receipt A.globalFrames) (zm : z∈A.allRows T)
    (guest : (copies A.globalFrames).left a.1=(copies A.globalFrames).left z.1) (head : a.2=z.2) :
    a=z := by
  rcases List.mem_append.mp am with aEarlier|aLate <;> rcases List.mem_append.mp zm with zEarlier|zLate
  · rcases List.mem_append.mp aEarlier with aInt|aPanel <;> rcases List.mem_append.mp zEarlier with zInt|zPanel
    · exact A.initial_guest_unique aInt zInt guest head
    · exact False.elim ((A.panel_out zPanel).1 (head ▸ A.internal_home aInt))
    · exact False.elim ((A.panel_out aPanel).1 (head.symm ▸ A.internal_home zInt))
    · exact A.panel_guest_unique aPanel zPanel guest head
  · rcases List.mem_append.mp aEarlier with aInt|aPanel
    · exact False.elim ((A.terminal_out T zLate).1 (head ▸ A.internal_home aInt))
    · exact False.elim ((A.terminal_out T zLate).2 (head ▸ (A.panel_out aPanel).2))
  · rcases List.mem_append.mp zEarlier with zInt|zPanel
    · exact False.elim ((A.terminal_out T aLate).1 (head.symm ▸ A.internal_home zInt))
    · exact False.elim ((A.terminal_out T aLate).2 (head.symm ▸ (A.panel_out zPanel).2))
  · exact A.terminal_guest_unique T aLate zLate guest head

noncomputable def exactReceipts : ExactReceipts A.globalFrames (Edge.graphComplete v) where
  rows := A.allRows T
  indexPerm := A.whole_row_IDs T
  physical := by
    intro e em
    rcases List.mem_append.mp em with earlier|terminal
    · rcases List.mem_append.mp earlier with internal|panel
      · exact A.physical_internal internal
      · exact A.physical_cross (A.panel_out panel).1
    · exact A.physical_cross (A.terminal_out T terminal).1
  noDoubleHead := A.all_rows_unique T
  nameND := A.all_rows_name_nd T
  away := A.all_rows_away T

/-- Every real tree of this original block is now fully embedded.
Its exact host-edge ledger is the already-paid internal clique,
the actual cycle/fringe panel, and the terminal noncycle payments. -/
theorem graft_terminal :
    ∃ E : (i : Fin b)→Edge.Embedding (F i).order v,
      (∀ i x,x∈(B.core.frames i).live→(E i).toFun x=A.loc.toFun ((B.core.frames i).placed.image x)) ∧
      ((Leaf.occurrences F).map (fun a => (Edge.map (E a.1) a.2).val)).Perm
      ((((Edge.graphComplete b).edges.map Subtype.val).map A.liftName)++
        A.bill.spent.map Subtype.val++(A.terminalRows T).map (receiptName A.globalFrames)) := by
  obtain ⟨E,old,eq⟩ := (A.exactReceipts T).exact_embeddings (fun _ h => h)
  refine ⟨E,old,eq.trans ?_⟩
  change (oldNames A.globalFrames++(A.allRows T).map (receiptName A.globalFrames)).Perm _
  unfold allRows
  rw [List.map_append,List.map_append,A.panel_names,←List.append_assoc,←List.append_assoc]
  exact ((A.old_internal_exact.append_right _).append_right _)

end BHPT.SmallCore.Regular.Panel
