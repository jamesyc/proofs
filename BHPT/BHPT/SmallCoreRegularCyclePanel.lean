module
public import BHPT.SmallCoreRegularCycleAddresses
public import BHPT.SmallCoreExternalStock

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native BlockEligibility SampleFactorial.Tickets
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {W : Fin Z.l→Int} (A : CycleChoice W (width n R))

/-- Actual request on the global host set. Fringe edges are requested
only if not already paid; every cycle edge has exactly its allocated
payer, assuming the reserved cycle was undamaged. -/
def wants (used : List (Orientation.Arc (m+1+p))) (i : Fin Z.l)
    (u : Fin (width n R)) (y : Fin (m+1+p)) : Prop :=
  (y∈Z.fringeLabels ∧ Orientation.name ((Z.regLoc i).toFun u,y)∉used) ∨
  (∃ v,(Z.regLoc (cycSucc i)).toFun v=y ∧ (u,v)∈A.pairFirst i) ∨
  (∃ v,(Z.regLoc (cycPred i)).toFun v=y ∧ (v,u)∈A.pairSecond (cycPred i))

theorem wants_is_head (used : List (Orientation.Arc (m+1+p))) (i : Fin Z.l)
    {u : Fin (width n R)} {y : Fin (m+1+p)} (wanted : Z.wants A used i u y) :
    y∈Z.cycleHeads i := by
  rcases wanted with f|⟨v,vy,_⟩|⟨v,vy,_⟩
  · exact List.mem_append_left _ f.1
  · exact List.mem_append_right _ (List.mem_append_left _ (Z.mem_reg_hosts.mpr ⟨v,vy⟩))
  · exact List.mem_append_right _ (List.mem_append_right _ (Z.mem_reg_hosts.mpr ⟨v,vy⟩))

noncomputable def cycleRequests (used : List (Orientation.Arc (m+1+p))) (i : Fin Z.l) :
    List (Fin (Z.cycleHeads i).length × Fin (width n R)) := by
  classical
  exact ((List.finRange (Z.cycleHeads i).length).flatMap
    (fun h => (List.finRange (width n R)).map (fun u => (h,u)))).filter
    (fun r => decide (Z.wants A used i r.2 ((Z.cycleHeads i).get r.1)))

theorem request_iff (used : List (Orientation.Arc (m+1+p))) (i : Fin Z.l)
    (q : Fin (Z.cycleHeads i).length × Fin (width n R)) :
    q∈Z.cycleRequests A used i ↔ Z.wants A used i q.2 ((Z.cycleHeads i).get q.1) := by
  classical
  unfold cycleRequests
  rw [List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨List.mem_flatMap.mpr
    ⟨q.1,List.mem_finRange _,List.mem_map.mpr ⟨q.2,List.mem_finRange _,rfl⟩⟩,h⟩⟩

theorem requests_nodup (used : List (Orientation.Arc (m+1+p))) (i : Fin Z.l) :
    (Z.cycleRequests A used i).Nodup := by
  unfold cycleRequests
  apply List.Pairwise.filter
  apply List.pairwise_flatMap.mpr
  refine ⟨fun x _ => List.Pairwise.map _ (fun _ _ ne e => ne (congrArg Prod.snd e))
    (List.nodup_finRange _),?_⟩
  apply (List.nodup_finRange _).imp
  intro x y xy u um v vm eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp um
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp vm
  exact xy (congrArg Prod.fst eq)

noncomputable def cyclePanel (l3 : 3≤Z.l) (used : List (Orientation.Arc (m+1+p))) (i : Fin Z.l)
    (room : Z.allowance≤reserveSize (exactMean (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len))) :
    Panel (Z.regRow i).paid (m+1+p) where
  loc := Z.regLoc i
  heads := Z.cycleHeads i
  unique := Z.cycle_heads_nd l3 i
  room := Z.cycle_heads_length i ▸ room
  requests := Z.cycleRequests A used i
  once := Z.requests_nodup A used i
  outside _q _ u := Z.cycle_heads_outside l3 i (List.get_mem _ _) u

theorem cycle_panel_complete (l3 : 3≤Z.l) (used : List (Orientation.Arc (m+1+p))) (i : Fin Z.l)
    (room : Z.allowance≤reserveSize (exactMean (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len)))
    {u : Fin (width n R)} {y : Fin (m+1+p)} (wanted : Z.wants A used i u y) :
    let P := Z.cyclePanel A l3 used i room
    ∃ e : P.Index,P.origin e=(Z.regLoc i).toFun u ∧ P.target e=y := by
  obtain ⟨h,hy⟩ := List.get_of_mem (Z.wants_is_head A used i wanted)
  have req : (h,u)∈Z.cycleRequests A used i :=
    (Z.request_iff A used i (h,u)).mpr (hy.symm ▸ wanted)
  obtain ⟨j,jh⟩ := List.get_of_mem req
  refine ⟨j,?_,?_⟩
  · change (Z.regLoc i).toFun ((Z.cycleRequests A used i).get j).2=_
    rw [jh]
  · change (Z.cycleHeads i).get ((Z.cycleRequests A used i).get j).1=_
    rw [jh]
    exact hy

theorem cycle_panel_sound (l3 : 3≤Z.l) (used : List (Orientation.Arc (m+1+p))) (i : Fin Z.l)
    (room : Z.allowance≤reserveSize (exactMean (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len)))
    (e : (Z.cyclePanel A l3 used i room).Index) :
    Z.wants A used i ((Z.cyclePanel A l3 used i room).index e).2
      ((Z.cyclePanel A l3 used i room).target e) :=
  (Z.request_iff A used i _).mp (List.get_mem _ _)

theorem cycle_retains_reserve (l3 : 3≤Z.l) (used : List (Orientation.Arc (m+1+p))) (i : Fin Z.l)
    (q : Scale n R δ) (accepted : Accepted G n R (kept F m D))
    (thin : 40*BlockClass.theta R≤β) (cheap : 1000*β≤1) :
    let B := (Z.regRow i).paid
    let t := exactMean (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len)
    let u := Z.unspent q accepted thin cheap (Z.reg_mem i)
    let P := Z.cyclePanel A l3 used i u.1
    ∃ k : Nat, (16:Rat)/25*t≤(k:Rat) ∧
      ∃ R : (residualGraph B.core.frames P.ledger).Reserve k,
        originalReserveIDs _ R=(P.later.take k).flatten := by
  dsimp only
  let B := (Z.regRow i).paid
  let t := exactMean (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len)
  have u := Z.unspent q accepted thin cheap (Z.reg_mem i)
  let P := Z.cyclePanel A l3 used i u.1
  have eh : P.heads.length=Z.allowance := Z.cycle_heads_length i
  refine ⟨reserveSize t-Z.allowance,u.2,P.actual_reserve _ ?_⟩
  rw [eh]
  exact Nat.le_refl _

end BHPT.SmallCore.Regular.Layout
