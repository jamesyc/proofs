module
public import BHPT.SmallCoreOwnerState
public import BHPT.SmallCoreGiantLeaves

@[expose] public section

/-! The weight used by the diffuse owner selection is the integer
number of actual degree-one leaf tips attached to the original
vertex. The same list is recovered from the eventual native frame. -/
namespace BHPT.SmallCore.DiffuseOwner
open BlockEligibility
variable {b : Nat}

abbrev tipCount (T : Tree) (u : Fin T.order) : Nat := (withheldLeaves T.graph u).length

theorem tip_membership {G : Graph v} {r x : Fin v} :
    x∈withheldLeaves G r ↔ G.degree x=1 ∧ G.Adj r x := by
  refine ⟨withheld_degree G r x,?_⟩
  rintro ⟨deg,e,he,hr|hr⟩
  · obtain ⟨rfl,rfl⟩ := hr
    have h : e∈spokes G e.low := (mem_spokes G _ _).mpr ⟨he,.inl rfl⟩
    have h' : other e.low e=e.high := by simp [other]
    exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨h,by simpa [h'] using deg⟩,h'⟩
  · obtain ⟨rfl,rfl⟩ := hr
    have h : e∈spokes G e.high := (mem_spokes G _ _).mpr ⟨he,.inr rfl⟩
    have h' : other e.high e=e.low := by simp [other,Ne.symm e.low_ne_high]
    exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨h,by simpa [h'] using deg⟩,h'⟩

theorem core_root (T : Tree) (large : 2≤T.size) : ∃ r,r∈T.coreLabels := by
  classical
  apply Classical.byContradiction
  intro none
  let all := List.finRange T.order
  have deg (r : Fin T.order) : T.graph.degree r≤1 := by
    have n : r∉T.coreLabels := fun h => none ⟨r,h⟩
    rw [Tree.mem_coreLabels] at n
    omega
  have sum := T.graph.degree_sum all (List.nodup_finRange _) (fun e _ => ⟨List.mem_finRange _,List.mem_finRange _⟩)
  have bound := DegreeLedger.sum_map_le all T.graph.degree (fun _ => 1) (fun x _ => deg x)
  change mass all T.graph.degree≤mass all (fun _ => 1) at bound
  rw [mass_const] at bound
  change mass all T.graph.degree=2*T.size at sum
  rw [sum,Nat.one_mul,List.length_finRange] at bound
  have size := T.order_eq_size_add_one
  omega

/-- Measured core cost and original leaf stock form an exact edge
partition. A one-edge guest is normalized separately. -/
theorem tip_partition (T : Tree) (large : 2≤T.size) :
    mass T.coreLabels (tipCount T)+T.coreGraph.edges.length=T.size := by
  classical
  obtain ⟨r,hr⟩ := core_root T large
  let L := (List.finRange T.order).filter (fun x => decide (x∉T.coreLabels))
  let parent (x : Fin T.order) := if no : x∉T.coreLabels then Classical.choose
    (tree_leaf_toward_live T _ r hr (fun z h => (T.mem_coreLabels z).mpr h) x no) else r
  have in_L (x : Fin T.order) : x∈L↔x∉T.coreLabels := by simp [L]
  have near (x : Fin T.order) (h : x∈L) :
      parent x∈T.coreLabels ∧ T.graph.Adj x (parent x) ∧
        ∀ y,T.graph.Adj x y→y=parent x := by
    unfold parent
    rw [dite_eq_left ((in_L x).mp h)]
    exact Classical.choose_spec
      (tree_leaf_toward_live T _ r hr (fun z h => (T.mem_coreLabels z).mpr h) x ((in_L x).mp h))
  have haveLeaf (x : Fin T.order) (h : x∈L) : T.graph.degree x=1 := by
    have pos := T.graph.degree_pos_of_adj (near x h).2.1
    have no := (in_L x).mp h
    rw [Tree.mem_coreLabels] at no
    omega
  have exact (z : Fin T.order) :
      (bucket L parent z).Perm (withheldLeaves T.graph z) := by
    have d : (bucket L parent z).Nodup := ((List.nodup_finRange _).filter _).filter _
    apply (List.perm_ext_iff_of_nodup d (withheld_distinct T.graph z)).mpr
    intro x
    simp only [bucket,List.mem_filter,decide_eq_true_eq,tip_membership]
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨haveLeaf x h,T.graph.adj_symm (near x h).2.1⟩
    · rintro ⟨degree,edge⟩
      have l : x∈L := (in_L _).mpr (fun inside => by
        have p := (T.mem_coreLabels x).mp inside
        omega)
      exact ⟨l,((near x l).2.2 z (T.graph.adj_symm edge)).symm⟩
  have by_row := mass_bucket T.coreLabels ((List.nodup_finRange _).filter _) L parent
  have all : L.filter (fun x => decide (parent x∈T.coreLabels))=L :=
    List.filter_eq_self.mpr (fun x h => decide_eq_true (near x h).1)
  rw [all] at by_row
  have row_eq : (fun z => (bucket L parent z).length)=tipCount T :=
    funext (fun z => (exact z).length_eq)
  rw [row_eq] at by_row
  have two := Graph.length_filter_split (List.finRange T.order) (fun x => decide (2≤T.graph.degree x))
  have comp : (List.finRange T.order).filter
      (fun x => !decide (2≤T.graph.degree x))=L := by
    apply List.filter_congr
    intro x _
    by_cases h : 2≤T.graph.degree x
    · simp [Tree.mem_coreLabels,h]
    · simp [Tree.mem_coreLabels,h]
  rw [comp,List.length_finRange] at two
  change T.coreCount + L.length=T.order at two
  have ct := T.core_edge_count hr
  have size := T.order_eq_size_add_one
  omega

/-- In the complete core frame no original degree-one tip was placed,
so its literal pending list at this parent is exactly its original fan. -/
theorem native_tip_exact {F : Family b} (S : State F)
    (root : (i : Fin b)→Fin (F i).order) (anchor : ∀ i,root i∈S.live i)
    (branch : ∀ i x,2≤(F i).graph.degree x→x∈S.live i)
    (onlyCore : ∀ i x,x∈S.live i→2≤(F i).graph.degree x)
    (i : Fin b) (u : Fin (F i).order) :
    (bucket (S.pending i) (S.toFrames root anchor branch i).parent u).Perm
      (withheldLeaves (F i).graph u) := by
  let P := S.toFrames root anchor branch i
  have nd : (bucket (S.pending i) P.parent u).Nodup := P.pendingND.filter _
  apply (List.perm_ext_iff_of_nodup nd (withheld_distinct (F i).graph u)).mpr
  intro x
  simp only [bucket,List.mem_filter,decide_eq_true_eq,tip_membership]
  constructor
  · rintro ⟨hx,h⟩
    have e := P.parentEdge x hx
    rw [h] at e
    exact ⟨S.nativePending_leaf i (root i) (anchor i) (branch i) x hx,(F i).graph.adj_symm e⟩
  · rintro ⟨de,e⟩
    have px : x∈S.pending i := (S.pending_iff i x).mpr (fun live => by
      have h := onlyCore i x live
      omega)
    exact ⟨px,(P.onlyParent x px u ((F i).graph.adj_symm e)).symm⟩

end BHPT.SmallCore.DiffuseOwner
