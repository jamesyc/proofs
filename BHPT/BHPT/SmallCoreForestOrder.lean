module
public import BHPT.SmallCoreForestLoad

@[expose] public section

/-! Sorting low labels in the original rooting preserves their exact
membership, length and actual forbidden/fixed-label separation. -/
namespace BHPT.SmallCore

noncomputable def orderedForest (T : Tree) (root : Fin T.order) (L : List (Fin T.order)) :
    List (Fin T.order) :=
  L.mergeSort (fun x y => decide (T.graph.depth root x≤T.graph.depth root y))

theorem orderedForest_perm (T : Tree) (root : Fin T.order) (L : List (Fin T.order)) :
    (orderedForest T root L).Perm L := by
  exact List.mergeSort_perm _ _

theorem orderedForest_ordered (T : Tree) (root : Fin T.order) (L : List (Fin T.order)) :
    (orderedForest T root L).Pairwise (fun x y => T.graph.depth root x≤T.graph.depth root y) := by
  let comp (x y : Fin T.order) := decide (T.graph.depth root x≤T.graph.depth root y)
  have h := List.pairwise_mergeSort (le:=comp)
    (fun a b c ab bc => decide_eq_true (Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc)))
    (fun a b => by
      show (decide (T.graph.depth root a≤T.graph.depth root b) ||
        decide (T.graph.depth root b≤T.graph.depth root a)) = true
      rcases Nat.le_total (T.graph.depth root a) (T.graph.depth root b) with e | e <;> simp [e])
    L
  exact h.imp (fun e => of_decide_eq_true e)

/-- Unlike componentwise rooting, this is usable directly on the
original vertex roster. The optional seed is a single private anchor. -/
theorem forest_append_anchor_order (T : Tree) (anchor : Fin T.order) (L : List (Fin T.order)) :
    (anchor::orderedForest T anchor L).Pairwise
      (fun x y => T.graph.depth anchor x≤T.graph.depth anchor y) := by
  let p : T.graph.Path anchor anchor := ⟨[],trivial,rfl,by simp⟩
  have zero := Graph.depth_eq T.acyclic p
  change T.graph.depth anchor anchor=0 at zero
  apply List.pairwise_cons.mpr
  exact ⟨fun y _ => by rw [zero]; exact Nat.zero_le _,orderedForest_ordered T anchor L⟩

end BHPT.SmallCore
