module
public import BHPT.SmallCoreTerminalQuantitative

@[expose] public section

/-! The global partition is on actual physical edge names. It holds
before constructing any terminal coloring, and proves the required
pre-cycle mass identity by subtracting prior proved payments. -/
namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native ComplementaryFlow SampleFactorial.Tickets

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {W : Fin Z.l→Int} (A : CycleChoice W (width n R))
variable (l3 : 3≤Z.l) (used : List (Orientation.Arc (m+1+p))) (room : Z.PanelRoom)

noncomputable def newPanelNames : List (Orientation.Arc (m+1+p)) :=
  (List.finRange Z.l).flatMap fun i =>
    (Z.suffixPanel A l3 used room i).bill.spent.map Subtype.val

theorem new_panel_mem {e : Orientation.Arc (m+1+p)} :
    e∈Z.newPanelNames A l3 used room↔Z.newPanelEdge A l3 used room e := by
  unfold newPanelNames newPanelEdge BipartiteCopies.LeafBill.spent
  simp only [List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,List.map_map,Function.comp_def]

theorem new_panel_valid
    (cycleClear : ∀ i u v,Orientation.name ((Z.regLoc i).toFun u,(Z.regLoc (cycSucc i)).toFun v)∉used) :
    (Z.newPanelNames A l3 used room).Nodup ∧
      ∀ x∈Z.newPanelNames A l3 used room,x∉used := by
  have Q := Z.cycle_panel_edges_join A l3 used room cycleClear
  dsimp only at Q
  let Req := (i : Fin Z.l)×(Z.suffixPanel A l3 used room i).Index
  let edge (a : Req) := ((Z.suffixPanel A l3 used room a.1).bill.physical a.2).val
  have inj (a b : Req) (eq : edge a=edge b) : a=b := Q.2 eq
  constructor
  · unfold newPanelNames BipartiteCopies.LeafBill.spent
    apply List.pairwise_flatMap.mpr
    refine ⟨?_,?_⟩
    · intro i _
      rw [List.map_map]
      exact List.Pairwise.map _ (fun e f ne eq => ne (eq_of_heq
        (Sigma.mk.inj (inj ⟨i,e⟩ ⟨i,f⟩ eq)).2)) (List.nodup_finRange _)
    · apply (List.nodup_finRange _).imp
      intro i j ne x xm y ym eq
      rw [List.map_map] at xm ym
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp xm
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp ym
      exact ne (congrArg Sigma.fst (inj ⟨i,e⟩ ⟨j,f⟩ eq))
  · intro x hx
    obtain ⟨i,e,he⟩ := (Z.new_panel_mem A l3 used room).mp hx
    exact he ▸ Q.1 ⟨i,e⟩

theorem exact_host_partition
    (cycleClear : ∀ i u v,Orientation.name ((Z.regLoc i).toFun u,(Z.regLoc (cycSucc i)).toFun v)∉used)
    (fringe : ∀ x∈Z.fringeLabels,∀ y∈Z.fringeLabels,x≠y→Orientation.name (x,y)∈used)
    (inside : ∀ i u v,u≠v→Orientation.name ((Z.regLoc i).toFun u,(Z.regLoc i).toFun v)∈used)
    (oldND : used.Nodup)
    (oldReal : ∀ x∈used,∃ e : Edge (m+1+p),e.val=x) :
    (used++Z.newPanelNames A l3 used room++(Z.physicalNoncycle used).edges.map Subtype.val).Perm
      ((Edge.complete (m+1+p)).map Subtype.val) := by
  let P := Z.newPanelNames A l3 used room
  let H := Z.physicalNoncycle used
  have panel := Z.new_panel_valid A l3 used room cycleClear
  have nd : (used++P++H.edges.map Subtype.val).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨oldND,panel.1,?_⟩,
      List.Pairwise.map _ (fun _ _ ne eq => ne (Subtype.ext eq)) H.nodup,?_⟩
    · intro x xm y ym eq
      subst y
      exact panel.2 x ym xm
    · intro x xm y ym eq
      subst y
      obtain ⟨e,em,rfl⟩ := List.mem_map.mp ym
      have notUsed := (Z.exact_panel_remainder A l3 used room fringe inside e).mpr em
      exact (List.mem_append.mp xm).elim notUsed.1 (fun p => notUsed.2 ((Z.new_panel_mem A l3 used room).mp p))
  have allND : ((Edge.complete (m+1+p)).map Subtype.val).Nodup :=
    List.Pairwise.map _ (fun _ _ ne eq => ne (Subtype.ext eq)) (Edge.complete_nodup _)
  apply (List.perm_ext_iff_of_nodup nd allND).mpr
  intro x
  constructor
  · intro xm
    rcases List.mem_append.mp xm with hm|hm
    · rcases List.mem_append.mp hm with h|h
      · obtain ⟨e,ex⟩ := oldReal x h
        exact List.mem_map.mpr ⟨e,Edge.mem_complete _,ex⟩
      · obtain ⟨i,e,ex⟩ := (Z.new_panel_mem A l3 used room).mp h
        exact List.mem_map.mpr ⟨_,Edge.mem_complete _,ex⟩
    · obtain ⟨e,_,rfl⟩ := List.mem_map.mp hm
      exact List.mem_map.mpr ⟨e,Edge.mem_complete _,rfl⟩
  · rintro xm
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp xm
    by_cases a : e.val∈used
    · exact List.mem_append_left _ (List.mem_append_left _ a)
    · by_cases b : e.val∈P
      · exact List.mem_append_left _ (List.mem_append_right _ b)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨e,
          (Z.exact_panel_remainder A l3 used room fringe inside e).mp
            ⟨a,fun h => b ((Z.new_panel_mem A l3 used room).mpr h)⟩,rfl⟩)

private theorem series_mass {l : Nat} (f : Fin l→Nat) :
    Series f=mass (List.finRange l) f := by
  simp [Series,mass,List.finRange,List.map_ofFn,Function.comp_def]

theorem panel_names_count :
    (Z.newPanelNames A l3 used room).length=
      Series (fun i => (Z.fringeRequests used i).length)+Z.l*(width n R*width n R) := by
  unfold newPanelNames
  rw [List.length_flatMap]
  simp only [List.length_map,BipartiteCopies.LeafBill.spent,List.length_finRange]
  change mass (List.finRange Z.l) (fun i => (Z.suffixPanel A l3 used room i).requests.length)=_
  have eq := funext (Z.physical_panel_count A l3 used room)
  rw [eq,mass_add,←series_mass,←series_mass,A.total_debit]

include l3 room in
theorem physical_mass_conservation (b0 : 0<width n R)
    (cycleClear : ∀ i u v,Orientation.name ((Z.regLoc i).toFun u,(Z.regLoc (cycSucc i)).toFun v)∉used)
    (fringe : ∀ x∈Z.fringeLabels,∀ y∈Z.fringeLabels,x≠y→Orientation.name (x,y)∈used)
    (inside : ∀ i u v,u≠v→Orientation.name ((Z.regLoc i).toFun u,(Z.regLoc i).toFun v)∈used)
    (oldND : used.Nodup)
    (oldReal : ∀ x∈used,∃ e : Edge (m+1+p),e.val=x)
    (priorInvoice : used.length+
      Series (fun i => (residualIDs (Z.regRow i).paid.core.frames ((Z.regRow i).paid.paid.map Prod.fst)).length)=
      (Edge.complete (m+1+p)).length) :
    Series (Z.demandBeforeCycle used)=
      (Z.physicalNoncycle used).edges.length+Z.l*(width n R*width n R) := by
  let A : CycleChoice (fun _ : Fin Z.l => 0) (width n R) := ⟨fun _ => 0,fun _ => b0,fun _ => rfl⟩
  have partition := (Z.exact_host_partition A l3 used room cycleClear fringe inside oldND oldReal).length_eq
  rw [List.length_append,List.length_append,List.length_map,List.length_map,Z.panel_names_count A l3 used room] at partition
  have before : (fun i => Z.demandBeforeCycle used i+(Z.fringeRequests used i).length)=
      (fun i => (residualIDs (Z.regRow i).paid.core.frames ((Z.regRow i).paid.paid.map Prod.fst)).length) := by
    funext i
    have eq := (Z.suffixPanel A l3 used room i).accounting
    have h := Z.physical_panel_count A l3 used room i
    apply Nat.sub_add_cancel
    omega
  rw [←before,series_add] at priorInvoice
  omega

end BHPT.SmallCore.Regular.Layout
