module
public import BHPT.SmallCoreRegularCyclePanel

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native BlockEligibility SampleFactorial.Tickets
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {W : Fin Z.l→Int} (A : CycleChoice W (width n R))

theorem cycle_wants_no_reverse (l3 : 3≤Z.l) (used : List (Orientation.Arc (m+1+p)))
    {i j : Fin Z.l} {u v : Fin (width n R)}
    (ij : Z.wants A used i u ((Z.regLoc j).toFun v))
    (ji : Z.wants A used j v ((Z.regLoc i).toFun u)) : False := by
  rcases ij with f|⟨a,ay,af⟩|⟨a,ay,af⟩
  · exact Z.reg_addr_fringe _ _ f.1
  · have sj : cycSucc i=j := Z.reg_addr_pairwise ay
    subst j
    have av : a=v := (Z.regLoc _).injective ay
    subst a
    rcases ji with f|⟨a,ay,af'⟩|⟨a,ay,af'⟩
    · exact Z.reg_addr_fringe _ _ f.1
    · have double' : cycSucc (cycSucc i)=cycPred (cycSucc i) :=
        (Z.reg_addr_pairwise ay).trans (cyc_pred_succ i).symm
      exact (Z.cyc_other l3 (cycSucc i)).2.2 double'.symm
    · rw [cyc_pred_succ] at ay af'
      have au : a=u := (Z.regLoc i).injective ay
      subst a
      exact (List.nodup_append.mp (A.pair_nonduplicating i)).2.2 _ af _ af' rfl
  · have pj : cycPred i=j := Z.reg_addr_pairwise ay
    subst j
    have av : a=v := (Z.regLoc _).injective ay
    subst a
    rcases ji with f|⟨a,ay,af'⟩|⟨a,ay,af'⟩
    · exact Z.reg_addr_fringe _ _ f.1
    · rw [cyc_succ_pred] at ay
      have au : a=u := (Z.regLoc i).injective ay
      subst a
      exact (List.nodup_append.mp (A.pair_nonduplicating (cycPred i))).2.2 _ af' _ af rfl
    · have double : cycPred (cycPred i)=cycSucc (cycPred i) :=
        (Z.reg_addr_pairwise ay).trans (cyc_succ_pred i).symm
      exact (Z.cyc_other l3 (cycPred i)).2.2 double

theorem cycle_wants_distinct_blocks (l3 : 3≤Z.l) (used : List (Orientation.Arc (m+1+p)))
    {i j : Fin Z.l} (ne : i≠j) {u v : Fin (width n R)} {y z : Fin (m+1+p)}
    (ij : Z.wants A used i u y) (ji : Z.wants A used j v z) :
    Orientation.name ((Z.regLoc i).toFun u,y)≠Orientation.name ((Z.regLoc j).toFun v,z) := by
  intro eq
  rcases Leaf.sorted_name_inj eq with ⟨a,_⟩|⟨a,b⟩
  · exact ne (Z.reg_addr_pairwise a)
  · subst z
    subst y
    exact Z.cycle_wants_no_reverse A l3 used ij ji

theorem cycle_wants_fresh (used : List (Orientation.Arc (m+1+p)))
    (cycle_clear : ∀ i u v, Orientation.name ((Z.regLoc i).toFun u,
      (Z.regLoc (cycSucc i)).toFun v)∉used)
    {i : Fin Z.l} {u : Fin (width n R)} {y : Fin (m+1+p)} (want : Z.wants A used i u y) :
    Orientation.name ((Z.regLoc i).toFun u,y)∉used := by
  rcases want with f|⟨v,rfl,_⟩|⟨v,rfl,_⟩
  · exact f.2
  · exact cycle_clear i u v
  · change Orientation.name (Prod.swap ((Z.regLoc (cycPred i)).toFun v,(Z.regLoc i).toFun u))∉used
    rw [Orientation.name_swap]
    have h := cycle_clear (cycPred i) v u
    rwa [cyc_succ_pred] at h

/-- Exactly the required fresh fringe edges and all cycle edges are
covered by actual panel indices, not merely by a numerical capacity. -/
theorem physical_fringe_covered (l3 : 3≤Z.l) (used : List (Orientation.Arc (m+1+p)))
    (room : ∀ i : Fin Z.l,
      Z.allowance≤reserveSize (exactMean (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len)))
    (i : Fin Z.l) (u : Fin (width n R)) (y : Fin (m+1+p)) (hy : y∈Z.fringeLabels)
    (fresh : Orientation.name ((Z.regLoc i).toFun u,y)∉used) :
    let P := Z.cyclePanel A l3 used i (room i)
    ∃ e : P.Index,P.origin e=(Z.regLoc i).toFun u ∧ P.target e=y :=
  Z.cycle_panel_complete A l3 used i (room i) (.inl ⟨hy,fresh⟩)

theorem physical_cycle_covered (l3 : 3≤Z.l) (used : List (Orientation.Arc (m+1+p)))
    (room : ∀ i : Fin Z.l,
      Z.allowance≤reserveSize (exactMean (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len)))
    (i : Fin Z.l) (u v : Fin (width n R)) :
    (∃ e : (Z.cyclePanel A l3 used i (room i)).Index,
      (Z.cyclePanel A l3 used i (room i)).origin e=(Z.regLoc i).toFun u ∧
      (Z.cyclePanel A l3 used i (room i)).target e=(Z.regLoc (cycSucc i)).toFun v) ∨
    (∃ e : (Z.cyclePanel A l3 used (cycSucc i) (room (cycSucc i))).Index,
      (Z.cyclePanel A l3 used (cycSucc i) (room (cycSucc i))).origin e=(Z.regLoc (cycSucc i)).toFun v ∧
      (Z.cyclePanel A l3 used (cycSucc i) (room (cycSucc i))).target e=(Z.regLoc i).toFun u) := by
  have paid := cycle_pairs_mem (u,v)
  rw [←A.pair_partition i,List.mem_append] at paid
  rcases paid with first|second
  · exact .inl (Z.cycle_panel_complete A l3 used i (room i) (.inr (.inl ⟨v,rfl,first⟩)))
  · have wanted : Z.wants A used (cycSucc i) v ((Z.regLoc i).toFun u) := by
      apply Or.inr
      apply Or.inr
      rw [cyc_pred_succ]
      exact ⟨u,rfl,second⟩
    exact .inr (Z.cycle_panel_complete A l3 used (cycSucc i) (room (cycSucc i)) wanted)

theorem cycle_panel_edge_name (l3 : 3≤Z.l) (used : List (Orientation.Arc (m+1+p)))
    (i : Fin Z.l)
    (room : Z.allowance≤reserveSize (exactMean (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len)))
    (e : (Z.cyclePanel A l3 used i room).Index) :
    let P := Z.cyclePanel A l3 used i room
    (P.bill.physical e).val=Orientation.name (P.origin e,P.target e) := by
  dsimp only
  let P := Z.cyclePanel A l3 used i room
  rw [P.paid_edge,P.tail_at]
  rfl

theorem cycle_panel_edges_join (l3 : 3≤Z.l) (used : List (Orientation.Arc (m+1+p)))
    (room : ∀ i : Fin Z.l,
      Z.allowance≤reserveSize (exactMean (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len)))
    (cycle_clear : ∀ i u v, Orientation.name ((Z.regLoc i).toFun u,
      (Z.regLoc (cycSucc i)).toFun v)∉used) :
    let Requests := (i : Fin Z.l) × (Z.cyclePanel A l3 used i (room i)).Index
    let edge (q : Requests) := ((Z.cyclePanel A l3 used q.1 (room q.1)).bill.physical q.2).val
    (∀ q,edge q∉used) ∧ (∀ {a b},edge a=edge b→a=b) := by
  dsimp only
  constructor
  · rintro ⟨i,e⟩
    rw [Z.cycle_panel_edge_name A l3 used i (room i) e]
    exact Z.cycle_wants_fresh A used cycle_clear (Z.cycle_panel_sound A l3 used i (room i) e)
  · rintro ⟨i,e⟩ ⟨j,f⟩ eq
    by_cases same : i=j
    · subst j
      have k := (Z.cyclePanel A l3 used i (room i)).bill.physical_injective (Subtype.ext eq)
      exact congrArg (Sigma.mk i) k
    · rw [Z.cycle_panel_edge_name A l3 used i (room i) e,
        Z.cycle_panel_edge_name A l3 used j (room j) f] at eq
      exact False.elim (Z.cycle_wants_distinct_blocks A l3 used same
        (Z.cycle_panel_sound A l3 used i (room i) e)
        (Z.cycle_panel_sound A l3 used j (room j) f) eq)

end BHPT.SmallCore.Regular.Layout
