module
public import BHPT.SmallCoreTerminalDirections

@[expose] public section

/-! The pre-cycle demand is independent of the choice of correction.
The actual panel removes exactly its fringe requests and its exact
cyclic debit, counted on physical addresses. -/
namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native ComplementaryFlow SampleFactorial.Tickets

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {W : Fin Z.l→Int} (A : CycleChoice W (width n R))
variable (l3 : 3≤Z.l) (used : List (Orientation.Arc (m+1+p))) (room : Z.PanelRoom)

noncomputable def fringeRequests (i : Fin Z.l) : List (Fin (m+1+p)×Fin (width n R)) := by
  classical
  exact (Z.fringeLabels.flatMap (fun y => (List.finRange (width n R)).map (fun u => (y,u)))).filter
    (fun q => decide (Orientation.name ((Z.regLoc i).toFun q.2,q.1)∉used))

theorem mem_fringe_requests {i : Fin Z.l} {y : Fin (m+1+p)} {u : Fin (width n R)} :
    (y,u)∈Z.fringeRequests used i↔y∈Z.fringeLabels ∧ Orientation.name ((Z.regLoc i).toFun u,y)∉used := by
  classical
  unfold fringeRequests
  rw [List.mem_filter,decide_eq_true_eq]
  apply and_congr_left'
  constructor
  · intro h
    obtain ⟨x,xm,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨v,_,eq⟩ := List.mem_map.mp hm
    have xy : x=y := congrArg Prod.fst eq
    exact xy ▸ xm
  · intro h
    exact List.mem_flatMap.mpr ⟨y,h,List.mem_map.mpr ⟨u,List.mem_finRange _,rfl⟩⟩

theorem fringe_requests_nd (i : Fin Z.l) : (Z.fringeRequests used i).Nodup := by
  unfold fringeRequests
  apply List.Pairwise.filter
  apply List.pairwise_flatMap.mpr
  refine ⟨fun y _ => List.Pairwise.map _ (fun x u ne eq => ne (congrArg (@Prod.snd (Fin (m+1+p)) (Fin (width n R))) eq))
    (List.nodup_finRange _),?_⟩
  have nd := Z.fringe_nodup
  apply nd.imp
  intro y z ne u um v vm eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp um
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp vm
  exact ne (congrArg Prod.fst eq)

noncomputable def cycleRight (i : Fin Z.l) : List (Fin (m+1+p)×Fin (width n R)) :=
  (A.pairFirst i).map (fun a => ((Z.regLoc (cycSucc i)).toFun a.2,a.1))

noncomputable def cycleLeft (i : Fin Z.l) : List (Fin (m+1+p)×Fin (width n R)) :=
  (A.pairSecond (cycPred i)).map (fun a => ((Z.regLoc (cycPred i)).toFun a.1,a.2))

theorem physical_panel_count (i : Fin Z.l) :
    (Z.suffixPanel A l3 used room i).requests.length=
      (Z.fringeRequests used i).length+A.debit i := by
  let X := Z.suffixPanel A l3 used room i
  let showAddr (a : Fin X.heads.length×Fin (width n R)) := (X.heads.get a.1,a.2)
  let E := Z.fringeRequests used i
  let P := Z.cycleRight A i
  let Q := Z.cycleLeft A i
  have nd : (X.requests.map showAddr).Nodup :=
    List.Pairwise.map _ (fun a b ne eq => ne (Prod.ext
      (Fin.ext (X.unique.getElem_inj.mp (congrArg Prod.fst eq))) (show a.2=b.2 from congrArg (@Prod.snd (Fin (m+1+p)) (Fin (width n R))) eq))) X.once
  have np (a : Fin (m+1+p)×Fin (width n R)) (h : a∈P) :
      ∃ z,(Z.regLoc (cycSucc i)).toFun z=a.1 := by
    obtain ⟨b,_,eq⟩ := List.mem_map.mp h
    exact ⟨b.2,congrArg Prod.fst eq⟩
  have nq (a : Fin (m+1+p)×Fin (width n R)) (h : a∈Q) :
      ∃ z,(Z.regLoc (cycPred i)).toFun z=a.1 := by
    obtain ⟨b,_,eq⟩ := List.mem_map.mp h
    exact ⟨b.1,congrArg Prod.fst eq⟩
  have targetND : (E++(P++Q)).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Z.fringe_requests_nd used i,List.nodup_append.mpr ⟨?_,?_,?_⟩,?_⟩
    · exact List.Pairwise.map _ (fun a b ne eq => ne (Prod.ext (congrArg (@Prod.snd (Fin (m+1+p)) (Fin (width n R))) eq)
        ((Z.regLoc (cycSucc i)).injective (congrArg Prod.fst eq))))
        (List.nodup_append.mp (A.pair_nonduplicating i)).1
    · exact List.Pairwise.map _ (fun a b ne eq => ne (Prod.ext
        ((Z.regLoc (cycPred i)).injective (congrArg Prod.fst eq)) (show a.2=b.2 from congrArg (@Prod.snd (Fin (m+1+p)) (Fin (width n R))) eq)))
        (List.nodup_append.mp (A.pair_nonduplicating (cycPred i))).2.1
    · intro a am b bm eq
      subst b
      obtain ⟨u,up⟩ := np a am
      obtain ⟨v,vq⟩ := nq a bm
      exact (Z.cyc_other l3 i).2.2 (Z.reg_addr_pairwise (vq.trans up.symm))
    · intro a am b bm eq
      subst b
      have ff := (Z.mem_fringe_requests (used:=used)).mp (show (a.1,a.2)∈E from am)
      rcases List.mem_append.mp bm with hm|hm
      · obtain ⟨u,ur⟩ := np a hm
        exact Z.reg_addr_fringe _ u (ur.symm ▸ ff.1)
      · obtain ⟨u,ur⟩ := nq a hm
        exact Z.reg_addr_fringe _ u (ur.symm ▸ ff.1)
  have equiv (u : Fin (width n R)) (y : Fin (m+1+p)) :
      (y,u)∈E++(P++Q)↔Z.wants A used i u y := by
    simp only [List.mem_append]
    change ((y,u)∈Z.fringeRequests used i ∨ _)↔_
    unfold wants
    apply or_congr (Z.mem_fringe_requests (used:=used))
    apply or_congr
    · constructor
      · intro h
        obtain ⟨a,am,eq⟩ := List.mem_map.mp h
        have key : a.1=u := congrArg (@Prod.snd (Fin (m+1+p)) (Fin (width n R))) eq
        exact ⟨a.2,congrArg Prod.fst eq,key ▸ am⟩
      · rintro ⟨v,eq,m⟩
        exact List.mem_map.mpr ⟨(u,v),m,Prod.ext eq rfl⟩
    · constructor
      · intro h
        obtain ⟨a,am,eq⟩ := List.mem_map.mp h
        have key : a.2=u := congrArg (@Prod.snd (Fin (m+1+p)) (Fin (width n R))) eq
        exact ⟨a.1,congrArg Prod.fst eq,key ▸ am⟩
      · rintro ⟨v,eq,m⟩
        exact List.mem_map.mpr ⟨(v,u),m,Prod.ext eq rfl⟩
  have exactRows : (X.requests.map showAddr).Perm (E++(P++Q)) := by
    apply (List.perm_ext_iff_of_nodup nd targetND).mpr
    rintro ⟨y,u⟩
    rw [equiv]
    constructor
    · intro h
      obtain ⟨⟨j,k⟩,jm,eq⟩ := List.mem_map.mp h
      have H := (Z.request_iff A used i (j,k)).mp jm
      have hh : (Z.cycleHeads i).get j=y := congrArg Prod.fst eq
      have rr : k=u := congrArg (@Prod.snd (Fin (m+1+p)) (Fin (width n R))) eq
      exact hh ▸ rr ▸ H
    · intro h
      obtain ⟨j,jy⟩ := List.get_of_mem (Z.wants_is_head A used i h)
      exact List.mem_map.mpr ⟨(j,u),(Z.request_iff A used i (j,u)).mpr (jy.symm ▸ h),Prod.ext jy rfl⟩
  have total := exactRows.length_eq
  have cyc := A.physical_debit_count i
  simp only [List.length_map,List.length_append,P,Q,cycleRight,cycleLeft] at total
  exact total.trans (congrArg ((Z.fringeRequests used i).length+·) cyc)

noncomputable def demandBeforeCycle (i : Fin Z.l) : Nat :=
  (residualIDs (Z.regRow i).paid.core.frames ((Z.regRow i).paid.paid.map Prod.fst)).length-
    (Z.fringeRequests used i).length

theorem suffix_demand_measured (i : Fin Z.l) :
    (Z.suffixPanel A l3 used room i).remainder.length+A.debit i= Z.demandBeforeCycle used i := by
  have eq := (Z.suffixPanel A l3 used room i).accounting
  have h := Z.physical_panel_count A l3 used room i
  unfold demandBeforeCycle
  omega

end BHPT.SmallCore.Regular.Layout
