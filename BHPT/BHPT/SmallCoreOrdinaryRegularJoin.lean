module
public import BHPT.SmallCoreOrdinaryPolicy
public import BHPT.SmallCoreRegularCycleRemainder

@[expose] public section

/-! Transfer the ordinary replay's actual host-edge receipts into the
physical noncycle regular remainder. In particular no prior debit is
silently treated as damage from an ordinary guest. -/
namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native BlockEligibility SampleFactorial.Tickets
open OrdinaryPolicy

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

def safeHostPair (safe : Fin Z.l→Fin Z.l→Prop) (x y : Fin (m+1+p)) : Prop :=
  ∃ i j : Fin Z.l,∃ u v : Fin (width n R), (Z.regLoc i).toFun u=x ∧
    (Z.regLoc j).toFun v=y ∧ safe i j

theorem safeHostPair_swap {safe : Fin Z.l→Fin Z.l→Prop} {x y}
    (symm : ∀ i j,safe i j→safe j i) (s : Z.safeHostPair safe x y) :
    Z.safeHostPair safe y x := by
  obtain ⟨i,j,u,v,xu,yv,ok⟩ := s
  exact ⟨j,i,v,u,yv,xu,symm i j ok⟩

noncomputable def safeHost (safe : Fin Z.l→Fin Z.l→Prop) : Graph (m+1+p) := by
  classical
  exact ⟨(Edge.complete _).filter (fun e => decide (Z.safeHostPair safe e.low e.high)),
    (Edge.complete_nodup _).filter _⟩

theorem safe_host_sound {safe : Fin Z.l→Fin Z.l→Prop} {x y}
    (symm : ∀ i j,safe i j→safe j i) (xy : (Z.safeHost safe).Adj x y) :
    Z.safeHostPair safe x y := by
  classical
  obtain ⟨e,em,h | h⟩ := xy
  all_goals have ok : Z.safeHostPair safe e.low e.high := of_decide_eq_true (List.mem_filter.mp em).2
  · exact h.1.symm ▸ h.2.symm ▸ ok
  · exact h.1.symm ▸ h.2.symm ▸ Z.safeHostPair_swap symm ok

theorem safe_host_complete {safe : Fin Z.l→Fin Z.l→Prop} {x y}
    (symm : ∀ i j,safe i j→safe j i) (ne : x≠y) (xy : Z.safeHostPair safe x y) :
    (Z.safeHost safe).Adj x y := by
  classical
  obtain ⟨e,em,h | h⟩ := Graph.adj_complete.mpr ne
  · exact ⟨e,List.mem_filter.mpr ⟨em,decide_eq_true (h.1 ▸ h.2 ▸ xy)⟩,.inl h⟩
  · exact ⟨e,List.mem_filter.mpr
      ⟨em,decide_eq_true (h.1 ▸ h.2 ▸ Z.safeHostPair_swap symm xy)⟩,.inr h⟩

theorem safe_noncycle {safe : Fin Z.l→Fin Z.l→Prop}
    (offCycle : ∀ i j,safe i j→i≠j ∧ j≠cycPred i ∧ j≠cycSucc i)
    {x y} (xy : Z.safeHostPair safe x y) : Z.noncycleRegular x y := by
  obtain ⟨i,j,u,v,xu,yv,ok⟩ := xy
  exact ⟨i,j,u,v,xu,yv,offCycle i j ok⟩

/-- Concrete ordinary replay stock: early occupied edges are deducted,
and the only allowed remaining interblock edges are safe. -/
noncomputable def ordinaryBase (host : Graph (m+1+p)) (earlier : List (Edge (m+1+p)))
    (safe : Fin Z.l→Fin Z.l→Prop) : Graph (m+1+p) :=
  applyTo (debitForest host earlier) Z.fringeLabels (Z.safeHost safe)

private theorem named_edge {w : Nat} (e : Edge w) :
    Orientation.name (e.low,e.high)=e.val := by
  have le : e.low.val≤e.high.val := Nat.le_of_lt e.property
  rw [Orientation.name,ite_eq_left le]
  rfl

theorem paid_name_iff {w : Nat} (H : Graph w) (x y : Fin w) :
    Orientation.name (x,y)∈H.edges.map Subtype.val ↔ H.Adj x y := by
  constructor
  · intro h
    obtain ⟨e,em,k⟩ := List.mem_map.mp h
    rw [←named_edge] at k
    rcases Leaf.sorted_name_inj k with t | t
    · exact ⟨e,em,.inl ⟨t.1.symm,t.2.symm⟩⟩
    · exact ⟨e,em,.inr ⟨t.2.symm,t.1.symm⟩⟩
  · rintro ⟨e,em,t | t⟩
    · exact List.mem_map.mpr ⟨e,em,by rw [t.1,t.2,named_edge]⟩
    · exact List.mem_map.mpr ⟨e,em,by rw [t.1,t.2]; exact (named_edge e).symm.trans (Orientation.name_swap (e.low,e.high)).symm⟩

theorem ordinary_named_damage {host : Graph (m+1+p)} {earlier : List (Edge (m+1+p))}
    {safe : Fin Z.l→Fin Z.l→Prop} (symm : ∀ i j,safe i j→safe j i)
    {zone : List (Fin (m+1+p))} {K c : Nat}
    (T : OrdinaryDebit (Z.ordinaryBase host earlier safe) zone K c)
    {x y} (hx : x∉Z.fringeLabels) (hy : y∉Z.fringeLabels)
    (hit : Orientation.name (x,y)∈T.spent.edges.map Subtype.val) :
    Z.safeHostPair safe x y :=
  Z.safe_host_sound symm (paid_safe T hx hy ((paid_name_iff T.spent x y).mp hit))

theorem normal_row_only_safe {host : Graph (m+1+p)} {earlier : List (Edge (m+1+p))}
    {safe : Fin Z.l→Fin Z.l→Prop} (symm : ∀ i j,safe i j→safe j i)
    {zone : List (Fin (m+1+p))} {K c : Nat}
    (T : OrdinaryDebit (Z.ordinaryBase host earlier safe) zone K c)
    (i j : Fin Z.l) (u v : Fin (width n R))
    (xy : T.spent.Adj ((Z.regLoc i).toFun u) ((Z.regLoc j).toFun v)) : safe i j := by
  have hh := Z.ordinary_named_damage symm T (Z.reg_addr_fringe i u)
      (Z.reg_addr_fringe j v) ((paid_name_iff T.spent _ _).mpr xy)
  obtain ⟨a,b,u',v',ha,hb,use⟩ := hh
  have ea := Z.reg_addr_pairwise ha
  have eb := Z.reg_addr_pairwise hb
  exact ea ▸ eb ▸ use

/-- With the actual pre-panel fringe and internal receipts, the
residual is exactly the previously unspent noncycle regular graph
minus the ordinary debit. Its ordinary missing edges have physical
origin and are only on safe pairs. -/
theorem ordinary_remaining_edge_iff {W : Fin Z.l→Int} (A : CycleChoice W (width n R))
    (l3 : 3≤Z.l) (room : Z.PanelRoom)
    {host : Graph (m+1+p)} {earlier : List (Edge (m+1+p))}
    {safe : Fin Z.l→Fin Z.l→Prop}
    {zone : List (Fin (m+1+p))} {K c : Nat}
    (T : OrdinaryDebit (Z.ordinaryBase host earlier safe) zone K c)
    (rest : List (Orientation.Arc (m+1+p)))
    (fringeDone : ∀ x∈Z.fringeLabels,∀ y∈Z.fringeLabels,x≠y→
      Orientation.name (x,y)∈rest++T.spent.edges.map Subtype.val)
    (internalDone : ∀ i : Fin Z.l,∀ u v : Fin (width n R),u≠v→
      Orientation.name ((Z.regLoc i).toFun u,(Z.regLoc i).toFun v)∈rest++T.spent.edges.map Subtype.val)
    {x y} (ne : x≠y) :
    let used := rest++T.spent.edges.map Subtype.val
    (Orientation.name (x,y)∉used ∧ ¬Z.newPanelEdge A l3 used room (Orientation.name (x,y))) ↔
      (Z.noncycleRegular x y ∧ Orientation.name (x,y)∉rest ∧ ¬T.spent.Adj x y) := by
  dsimp only
  rw [Z.remaining_edge_iff A l3 _ room fringeDone internalDone ne]
  simp only [List.mem_append,paid_name_iff]
  grind

end BHPT.SmallCore.Regular.Layout
