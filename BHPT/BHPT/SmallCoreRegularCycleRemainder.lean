module
public import BHPT.SmallCoreRegularCyclePhysical

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native BlockEligibility SampleFactorial.Tickets
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {W : Fin Z.l→Int} (A : CycleChoice W (width n R))

/-- Every physical host is one of the fringe labels or an original
local label in a particular regular block. -/
theorem host_cover (y : Fin (m+1+p)) :
    y∈Z.fringeLabels ∨ ∃ i : Fin Z.l,∃ u,(Z.regLoc i).toFun u=y := by
  by_cases left : y.val<m+1
  · let x : Fin (m+1) := ⟨y.val,left⟩
    have eq : activeHost p x=y := Fin.ext rfl
    have full := Z.regular_split.mem_iff.mpr (List.mem_finRange x)
    rcases List.mem_append.mp full with ex|regular
    · exact Or.inl (List.mem_append_left _ (List.mem_map.mpr ⟨x,ex,eq⟩))
    · obtain ⟨B,bm,xm⟩ := List.mem_flatten.mp regular
      obtain ⟨i,rfl⟩ := List.get_of_mem bm
      obtain ⟨u,ux⟩ := List.get_of_mem xm
      let v := Fin.cast (Z.regRow i).len u
      have vu : Fin.cast (Z.regRow i).len.symm v=u := Fin.ext rfl
      refine Or.inr ⟨i,v,?_⟩
      change activeHost p ((Z.regBlock i).get (Fin.cast (Z.regRow i).len.symm v))=y
      rw [vu,ux,eq]
  · let j : Fin p := ⟨y.val-(m+1),by have z := y.isLt;omega⟩
    have eq : j.natAdd (m+1)=y := by
      apply Fin.ext
      change (m+1)+(y.val-(m+1))=y.val
      omega
    exact Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_finRange _,eq⟩))

def PanelRoom :=
  ∀ i : Fin Z.l,
    Z.allowance≤reserveSize (exactMean (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len))

def newPanelEdge (l3 : 3≤Z.l) (used : List (Orientation.Arc (m+1+p)))
    (room : Z.PanelRoom) (e : Orientation.Arc (m+1+p)) : Prop :=
  ∃ i : Fin Z.l,∃ j : (Z.cyclePanel A l3 used i (room i)).Index,
    ((Z.cyclePanel A l3 used i (room i)).bill.physical j).val=e

def noncycleRegular (x y : Fin (m+1+p)) : Prop :=
  ∃ i j : Fin Z.l,∃ u v : Fin (width n R),
    (Z.regLoc i).toFun u=x ∧ (Z.regLoc j).toFun v=y ∧
    i≠j ∧ j≠cycPred i ∧ j≠cycSucc i

theorem noncycle_swap {x y : Fin (m+1+p)} (q : Z.noncycleRegular x y) : Z.noncycleRegular y x := by
  obtain ⟨i,j,u,v,rfl,rfl,ne,jp,js⟩ := q
  refine ⟨j,i,v,u,rfl,rfl,ne.symm,?_ ,?_⟩
  · intro e
    apply js
    rw [e,cyc_succ_pred]
  · intro e
    apply jp
    rw [e,cyc_pred_succ]

theorem panel_edge_not_noncycle (l3 : 3≤Z.l) (used : List (Orientation.Arc (m+1+p)))
    (room : Z.PanelRoom) {x y : Fin (m+1+p)} (side : Z.noncycleRegular x y) :
    ¬Z.newPanelEdge A l3 used room (Orientation.name (x,y)) := by
  rintro ⟨k,e,eq⟩
  rw [Z.cycle_panel_edge_name A l3 used k (room k) e] at eq
  have h := Z.cycle_panel_sound A l3 used k (room k) e
  let P := Z.cyclePanel A l3 used k (room k)
  have block (x y : Fin (m+1+p)) (side : Z.noncycleRegular x y)
      (origin : P.origin e=x) (target : P.target e=y) : False := by
    obtain ⟨i,j,u,v,xu,yv,ne,jp,js⟩ := side
    have ok : (Z.regLoc k).toFun (P.index e).2=x := origin
    have same := Z.reg_addr_pairwise (ok.trans xu.symm)
    subst i
    rw [target] at h
    rcases h with f|⟨w,eq,_⟩|⟨w,eq,_⟩
    · exact Z.reg_addr_fringe j v (yv.symm ▸ f.1)
    · exact js (Z.reg_addr_pairwise (eq.trans yv.symm)).symm
    · exact jp (Z.reg_addr_pairwise (eq.trans yv.symm)).symm
  rcases Leaf.sorted_name_inj eq with ⟨a,b⟩|⟨a,b⟩
  · exact block x y side a b
  · exact block y x (Z.noncycle_swap side) a b

/-- Paid edges on fringe/fringe and within a regular block are receipts
from earlier stages. Once they are supplied, the exact physical unpaid
edge predicate is the old work's damaged noncycle interblock graph. -/
theorem remaining_edge_iff (l3 : 3≤Z.l) (used : List (Orientation.Arc (m+1+p)))
    (room : Z.PanelRoom)
    (fringeDone : ∀ x∈Z.fringeLabels,∀ y∈Z.fringeLabels,x≠y→Orientation.name (x,y)∈used)
    (internalDone : ∀ i : Fin Z.l,∀ u v : Fin (width n R),u≠v→
      Orientation.name ((Z.regLoc i).toFun u,(Z.regLoc i).toFun v)∈used)
    {x y : Fin (m+1+p)} (ne : x≠y) :
    (Orientation.name (x,y)∉used ∧ ¬Z.newPanelEdge A l3 used room (Orientation.name (x,y))) ↔
      (Z.noncycleRegular x y ∧ Orientation.name (x,y)∉used) := by
  constructor
  · rintro ⟨old,new⟩
    refine ⟨?_,old⟩
    rcases Z.host_cover x with sx|⟨i,u,rfl⟩
    · rcases Z.host_cover y with sy|⟨j,v,rfl⟩
      · exact False.elim (old (fringeDone x sx y sy ne))
      · have revOld : Orientation.name ((Z.regLoc j).toFun v,x)∉used := by
          exact (Orientation.name_swap (x,(Z.regLoc j).toFun v)).symm ▸ old
        obtain ⟨k,ke,kf⟩ := Z.physical_fringe_covered A l3 used room j v x sx revOld
        apply False.elim
        apply new
        refine ⟨j,k,?_⟩
        rw [Z.cycle_panel_edge_name A l3 used j (room j) k,ke,kf]
        exact Orientation.name_swap (x,(Z.regLoc j).toFun v)
    · rcases Z.host_cover y with sy|⟨j,v,rfl⟩
      · obtain ⟨k,ke,kf⟩ := Z.physical_fringe_covered A l3 used room i u y sy old
        apply False.elim
        apply new
        refine ⟨i,k,?_⟩
        rw [Z.cycle_panel_edge_name A l3 used i (room i) k,ke,kf]
      · have different : i≠j := by
          intro eq
          subst j
          exact old (internalDone i u v (fun e => ne (congrArg (Z.regLoc i).toFun e)))
        have next (jNext : j=cycSucc i) : False := by
          subst j
          rcases Z.physical_cycle_covered A l3 used room i u v with ⟨k,ke,kf⟩|⟨k,ke,kf⟩
          · apply new
            refine ⟨i,k,?_⟩
            rw [Z.cycle_panel_edge_name A l3 used i (room i) k,ke,kf]
          · apply new
            refine ⟨cycSucc i,k,?_⟩
            rw [Z.cycle_panel_edge_name A l3 used (cycSucc i) (room _) k,ke,kf]
            exact Orientation.name_swap ((Z.regLoc i).toFun u,(Z.regLoc (cycSucc i)).toFun v)
        have prev (jPrev : j=cycPred i) : False := by
          have iNext : i=cycSucc j := by rw [jPrev,cyc_succ_pred]
          subst i
          rcases Z.physical_cycle_covered A l3 used room j v u with ⟨k,ke,kf⟩|⟨k,ke,kf⟩
          · apply new
            refine ⟨j,k,?_⟩
            rw [Z.cycle_panel_edge_name A l3 used j (room j) k,ke,kf]
            exact Orientation.name_swap ((Z.regLoc (cycSucc j)).toFun u,(Z.regLoc j).toFun v)
          · apply new
            refine ⟨cycSucc j,k,?_⟩
            rw [Z.cycle_panel_edge_name A l3 used (cycSucc j) (room _) k,ke,kf]
        exact ⟨i,j,u,v,rfl,rfl,different,prev,next⟩
  · rintro ⟨side,old⟩
    exact ⟨old,Z.panel_edge_not_noncycle A l3 used room side⟩

end BHPT.SmallCore.Regular.Layout
