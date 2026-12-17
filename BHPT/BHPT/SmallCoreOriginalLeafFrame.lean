module
public import BHPT.SmallCoreOwnerLeafStock
public import BHPT.SmallCoreExceptionalSpreadResume
public import BHPT.SmallCoreLeafPlan

@[expose] public section

namespace BHPT.SmallCore.MultiLeaf.Frame
open DiffuseOwner SampleFactorial.Tickets BlockEligibility
variable {T : Tree} {H : Graph w} {live : List (Fin T.order)}
  (f : PartialEmbedding T.graph H live) (r : Fin T.order) (rm : r∈live)
  (covers : T.coreLabels⊆live)

/-- Create the original pending-leaf frame from the already placed
original core and any subset of actually paid tips. Pending is the
literal complement of this source embedding, not a new tree. -/
noncomputable def from_anchor : Frame T (Edge.graphComplete w) := by
  classical
  let rest := (List.finRange T.order).filter (fun u => decide (u∉live))
  let nears (u : Fin T.order) (off : u∉live) :=
    tree_leaf_toward_live T live r rm (fun z h => covers ((T.mem_coreLabels z).mpr h)) u off
  let parent : Fin T.order→Fin T.order :=
    fun u => if h : u∉live then Classical.choose (nears u h) else r
  have rest_iff (u : Fin T.order) : u∈rest ↔ u∉live := by simp [rest]
  have close (u : Fin T.order) (h : u∈rest) :
      parent u∈live ∧ T.graph.Adj u (parent u) ∧ ∀ y,T.graph.Adj u y→y=parent u := by
    have off := (rest_iff u).mp h
    simp only [parent,dite_eq_left off]
    exact Classical.choose_spec (nears u off)
  exact ⟨live,rest,f.overComplete,(List.nodup_finRange _).filter _,
    fun u um h => (rest_iff u).mp h um,fun u => (Classical.em (u∈live)).imp id (rest_iff u).mpr,
    parent,fun u h => (close u h).1,fun u h => (close u h).2.1,fun u h => (close u h).2.2⟩

@[simp] theorem from_anchor_live : (from_anchor f r rm covers).live=live := rfl

@[simp] theorem from_anchor_image (u : Fin T.order) :
    (from_anchor f r rm covers).placed.image u=f.image u := rfl

@[simp] theorem from_anchor_pending {u : Fin T.order} :
    u∈(from_anchor f r rm covers).pending↔u∉live := by
  change u∈(List.finRange T.order).filter (fun x => decide (x∉live))↔_
  simp

theorem from_anchor_old :
    (from_anchor f r rm covers).placed.payment (fun _ => true)=f.payment (fun _ => true) :=
  rfl

/-- Exact remaining fan at an original parent. Every already installed
original tip is subtracted by its name; duplicate numeric piles never
stand in for distinct guest leaves. -/
theorem from_anchor_fan (u : Fin T.order) :
    let P := from_anchor f r rm covers
    (bucket P.pending P.parent u).Perm
      ((withheldLeaves T.graph u).filter (fun x => decide (x∉live))) := by
  let P := from_anchor f r rm covers
  have lhs : (bucket P.pending P.parent u).Nodup := P.pendingND.filter _
  have rhs : ((withheldLeaves T.graph u).filter (fun x => decide (x∉live))).Nodup :=
    (withheld_distinct T.graph u).filter _
  change (bucket P.pending P.parent u).Perm _
  apply (List.perm_ext_iff_of_nodup lhs rhs).mpr
  intro x
  simp only [bucket,List.mem_filter,decide_eq_true_eq,tip_membership]
  constructor
  · rintro ⟨h,eq⟩
    have notPlaced := (from_anchor_pending f r rm covers).mp h
    have notCore : x∉T.coreLabels := fun xCore => notPlaced (covers xCore)
    have edge := P.parentEdge x h
    have deg := T.graph.degree_pos_of_adj edge
    rw [Tree.mem_coreLabels] at notCore
    exact ⟨⟨by omega,eq ▸ T.graph.adj_symm edge⟩,notPlaced⟩
  · rintro ⟨⟨_,adj⟩,notPlaced⟩
    have h := (from_anchor_pending f r rm covers).mpr notPlaced
    exact ⟨h,(P.onlyParent x h u (T.graph.adj_symm adj)).symm⟩

variable (large : 2≤T.size) (coverAll : T.coreLabels⊆live)

/-- For a tree of size at least two, a real covered core vertex
supplies the anchor. The anchored API also supports the size-one case. -/
noncomputable def from_full_core : Frame T (Edge.graphComplete w) :=
  from_anchor f (Classical.choose (core_root T large))
    (coverAll (Classical.choose_spec (core_root T large))) coverAll

@[simp] theorem from_full_core_live : (from_full_core f large coverAll).live=live := rfl

@[simp] theorem from_full_core_image (u : Fin T.order) :
    (from_full_core f large coverAll).placed.image u=f.image u := rfl

@[simp] theorem from_full_core_pending {u : Fin T.order} :
    u∈(from_full_core f large coverAll).pending↔u∉live := from_anchor_pending ..

theorem from_full_core_old :
    (from_full_core f large coverAll).placed.payment (fun _ => true)=f.payment (fun _ => true) := rfl

theorem from_full_core_fan (u : Fin T.order) :
    let P := from_full_core f large coverAll
    (bucket P.pending P.parent u).Perm
      ((withheldLeaves T.graph u).filter (fun x => decide (x∉live))) :=
  from_anchor_fan f _ _ coverAll u

end BHPT.SmallCore.MultiLeaf.Frame
