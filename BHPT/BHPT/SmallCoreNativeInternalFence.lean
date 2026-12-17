module
public import BHPT.SmallCoreTerminalReplayBridge

@[expose] public section

/-! The safe-policy witness now retains its diagonal.  Thus *no* regular
internal edge can have been spent by the early, giant or ordinary history.
Later receipts are confined to incidences at the fringe. -/
namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
variable (C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice)

theorem all_internal_nodup :
    ((List.finRange Z.l).flatMap Z.settledInternalNames).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    refine List.pairwise_map.mpr ((Edge.complete_nodup _).imp ?_)
    intro a b diff eq
    apply diff
    apply Leaf.map_edge_inj (Z.regLoc i)
    apply Subtype.ext
    unfold Edge.map
    rw [Leaf.name_ofDistinct,Leaf.name_ofDistinct]
    exact eq
  · apply (List.nodup_finRange _).imp
    intro i j diff a ha b hb eq
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hb
    rcases Leaf.sorted_name_inj eq with h|h
    · exact diff (Z.reg_addr_pairwise h.1)
    · exact diff (Z.reg_addr_pairwise h.1)

theorem cross_safe_joins {A B : List (Edge (m+1+p))}
    (left : Z.CrossDebitSafe C A) (right : Z.CrossDebitSafe C B) :
    Z.CrossDebitSafe C (A++B) := by
  intro i j u v h
  rw [List.map_append,List.mem_append] at h
  exact h.elim (left i j u v) (right i j u v)

theorem cross_safe_fringe {A : List (Edge (m+1+p))}
    (support : ∀ e∈A,e.low∈Z.fringeLabels ∨ e.high∈Z.fringeLabels) :
    Z.CrossDebitSafe C A := by
  intro i j u v h
  obtain ⟨e,em,eq⟩ := List.mem_map.mp h
  have nm : Orientation.name (Edge.low e,Edge.high e)=e.val := by
    rw [Orientation.name,ite_eq_left (show (Edge.low e).val≤(Edge.high e).val from Nat.le_of_lt e.property)]
    rfl
  rcases Leaf.sorted_name_inj (nm.trans eq) with h|h
  · exact False.elim ((support e em).elim
      (fun a => Z.reg_addr_fringe i u (h.1 ▸ a)) (fun a => Z.reg_addr_fringe j v (h.2 ▸ a)))
  · exact False.elim ((support e em).elim
      (fun a => Z.reg_addr_fringe j v (h.1 ▸ a)) (fun a => Z.reg_addr_fringe i u (h.2 ▸ a)))

theorem physical_no_repeat {A : List (Edge (m+1+p))}
    (diff : A.Nodup) (safe : Z.CrossDebitSafe C A) : (Z.physicalPriorNames A).Nodup := by
  refine List.nodup_append.mpr ⟨List.pairwise_map.mpr (diff.imp (fun ne eq => ne (Subtype.ext eq))),
    Z.all_internal_nodup,?_⟩
  intro u hu v hv eq
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hv
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hi
  exact (Z.selected_pair_legal C i i (safe i i _ _ (eq ▸ hu))).1 rfl

end BHPT.SmallCore.Regular.Layout
