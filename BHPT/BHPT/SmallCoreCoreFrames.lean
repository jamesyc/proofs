module
public import BHPT.SmallCoreOrdinaryStock
public import BHPT.SmallCoreLeafFinish

@[expose] public section

/-! Produce the actual pending-leaf frames from the completed
physical core state. Only the original anchor and all vertices with
degree at least two need to be live; no leaf parent certificate is
provided by the caller. -/
namespace BHPT.SmallCore.BlockEligibility
open SafePairs
variable {F : Family b}

theorem tree_leaf_toward_live (T : Tree) (L : List (Fin T.order)) (root : Fin T.order)
    (anchor : root∈L) (branch : ∀ z,2≤T.graph.degree z→z∈L) (x : Fin T.order) (out : x∉L) :
    ∃ y,y∈L ∧ T.graph.Adj x y ∧ ∀ z,T.graph.Adj x z→z=y := by
  let walk := Classical.choice (T.connected x root)
  cases h : walk.tail with
  | nil =>
    have x0 : x=root := by simpa [h] using walk.endpoint
    exact False.elim (out (x0 ▸ anchor))
  | cons y rest =>
    have ed := walk.isWalk
    rw [h] at ed
    have e : T.graph.Adj x y := ed.1
    have placed : y∈L := by
      cases rest with
      | nil =>
        have e : y=root := by simpa [h] using walk.endpoint
        exact e ▸ anchor
      | cons z rest =>
        have ed2 : T.graph.Adj y z := ed.2.1
        have distinct := walk.distinct
        rw [h] at distinct
        have notSeen := (List.nodup_cons.mp distinct).1
        have different : x≠z := fun eq => notSeen (by simp [eq])
        exact branch y (T.graph.degree_two_of_distinct_neighbors (T.graph.adj_symm e) ed2 different)
    refine ⟨y,placed,e,fun z ez => ?_⟩
    by_cases eq : z=y
    · exact eq
    · exact False.elim (out (branch x (T.graph.degree_two_of_distinct_neighbors ez e eq)))

namespace State
variable (S : State F)

def pending (i : Fin b) : List (Fin (F i).order) :=
  (List.finRange (F i).order).filter (fun x => decide (x∉S.live i))

theorem pending_iff (i : Fin b) (x : Fin (F i).order) :
    x∈S.pending i↔x∉S.live i := by simp [pending]

noncomputable def toFrames (root : (i : Fin b)→Fin (F i).order)
    (anchor : ∀ i,root i∈S.live i) (branch : ∀ i x,2≤(F i).graph.degree x→x∈S.live i) :
    MultiLeaf.Frames F (Edge.graphComplete b) := by
  intro i
  let parent (x : Fin (F i).order) :=
    if out : x∉S.live i then Classical.choose
      (tree_leaf_toward_live (F i) _ (root i) (anchor i) (branch i) x out) else root i
  have hit (x : Fin (F i).order) (h : x∈S.pending i) :
      parent x∈S.live i ∧ (F i).graph.Adj x (parent x) ∧
        ∀ z,(F i).graph.Adj x z→z=parent x := by
    have out := (S.pending_iff i x).mp h
    unfold parent
    rw [dite_eq_left out]
    exact Classical.choose_spec (tree_leaf_toward_live (F i) _ (root i) (anchor i) (branch i) x out)
  refine ⟨S.live i,S.pending i,S.placement i,(List.nodup_finRange _).filter _,?_,?_,parent,?_,?_,?_⟩
  · intro x yes no
    exact (S.pending_iff i x).mp no yes
  · intro x
    by_cases h : x∈S.live i
    · exact .inl h
    · exact .inr ((S.pending_iff i x).mpr h)
  · exact fun x h => (hit x h).1
  · exact fun x h => (hit x h).2.1
  · exact fun x h => (hit x h).2.2

theorem nativePending_leaf (i : Fin b) (root : Fin (F i).order)
    (anchor : root∈S.live i) (branch : ∀ x,2≤(F i).graph.degree x→x∈S.live i)
    (x : Fin (F i).order) (h : x∈S.pending i) : (F i).graph.degree x=1 := by
  have no := (S.pending_iff i x).mp h
  obtain ⟨y,hy,e,unique⟩ := tree_leaf_toward_live (F i) _ root anchor branch x no
  have yes := (F i).graph.degree_pos_of_adj e
  by_cases bigger : 2≤(F i).graph.degree x
  · exact False.elim (no (branch x bigger))
  · omega

theorem original_frame_core_distinct (root : (i : Fin b)→Fin (F i).order)
    (anchor : ∀ i,root i∈S.live i) (branch : ∀ i x,2≤(F i).graph.degree x→x∈S.live i)
    (unique : S.DistinctOriginal) : (MultiLeaf.oldNames (S.toFrames root anchor branch)).Nodup := by
  classical
  let P := S.toFrames root anchor branch
  unfold MultiLeaf.oldNames
  apply List.pairwise_map.mpr
  refine ((Leaf.occurrences_unique F).filter _).imp_of_mem (fun {x y} hx hy ne e => ?_)
  have fx := List.mem_filter.mp hx
  have fy := List.mem_filter.mp hy
  have sx : S.IsInternal x := (MultiLeaf.retained_spec (P:=P)).mp fx.2
  have sy : S.IsInternal y := (MultiLeaf.retained_spec (P:=P)).mp fy.2
  exact ne (unique x y fx.1 fy.1 sx sy e)

theorem original_frame_core_reserved (root : (i : Fin b)→Fin (F i).order)
    (anchor : ∀ i,root i∈S.live i) (branch : ∀ i x,2≤(F i).graph.degree x→x∈S.live i)
    (reserved : S.Reserved) (x : Orientation.Arc b)
    (used : x∈MultiLeaf.oldNames (S.toFrames root anchor branch)) : ∃ e∈S.used.edges,e.val=x := by
  classical
  obtain ⟨o,live,rfl⟩ := List.mem_map.mp used
  obtain ⟨occ,inter⟩ := List.mem_filter.mp live
  have h : S.IsInternal o := (MultiLeaf.retained_spec (P:=S.toFrames root anchor branch)).mp inter
  exact S.old_is_paid reserved o occ h

end State
end BHPT.SmallCore.BlockEligibility
