module
public import BHPT.PhysicalPosted
public import BHPT.TerminalPinScaffoldCharge
public import BHPT.TerminalScaffoldDemand

@[expose] public section

/-! The static anchor chart charges only the occupied names of the
same guest and the realized skeleton neighbors of the same host. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor
variable {v g c : Nat} (P : NativeAnchorPaint v g c)
    (O : Fin g→List (Fin v)) (E : List (Edge v))

theorem NativeAnchorPaint.static_slot_loss (openSlot : ∀ i y,P.staticSlot i y=true) (i : Fin g) :
    anchorReject ((P.blockSkeleton O E).staticSlot i)≤(O i).length := by
  unfold anchorReject
  apply List.Nodup.length_le_of_subset ((List.nodup_finRange v).filter _)
  intro y m
  apply Classical.byContradiction
  intro hn
  have h := (List.mem_filter.mp m).2
  simp [NativeAnchorPaint.blockSkeleton,openSlot,hn] at h

theorem NativeAnchorPaint.static_edge_loss (openEdge : ∀ e,P.staticEdge e=true) (x : Fin v) :
    anchorReject ((P.blockSkeleton O E).queryEdge x)≤(oldNeighbors E x).length+1 := by
  unfold anchorReject
  rw [←List.length_cons (a:=x)]
  apply List.Nodup.length_le_of_subset ((List.nodup_finRange v).filter _)
  intro y m
  by_cases h : x=y
  · subst y
    exact List.mem_cons_self
  apply List.mem_cons_of_mem
  apply old_neighbors_cover E x y h
  apply Classical.byContradiction
  intro hn
  have too := (List.mem_filter.mp m).2
  simp [NativeAnchorPaint.queryEdge,NativeAnchorPaint.blockSkeleton,h,openEdge,hn] at too

end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.Decomp.Stage
open PinMerge AtomDecomposition
variable {v g K w l c : Nat} {F : Family g} (S : Stage F K w l v)
    (X : S.uncut.Scaffold v) (P : NativeAnchorPaint v g c)

theorem uncut_skeleton_small (i : Fin g) :
    (S.uncut i).skeleton.length≤skeletonPerGuest v w K :=
  Nat.le_trans (S.plans i).skeleton_bound
    (Nat.mul_le_mul_left 4 (Nat.succ_le_succ (S.priced i).hubCount))

theorem uncut_static_slot_loss (openSlot : ∀ i y,P.staticSlot i y=true) (i : Fin g) :
    anchorReject ((P.blockSkeleton X.occupied X.skeletonEdges).staticSlot i)≤
      4*(hubQuota w K v+1) := by
  apply Nat.le_trans (P.static_slot_loss X.occupied X.skeletonEdges openSlot i)
  simpa only [Scaffold.occupied,List.length_map,skeletonPerGuest] using S.uncut_skeleton_small i

theorem uncut_static_edge_loss (openEdge : ∀ e,P.staticEdge e=true) (x : Fin v) :
    anchorReject ((P.blockSkeleton X.occupied X.skeletonEdges).queryEdge x)≤
      X.columnCap*skeletonPerGuest v w K+1 :=
  Nat.le_trans (P.static_edge_loss X.occupied X.skeletonEdges openEdge x)
    (Nat.succ_le_succ (X.physical_skeleton_degree _ S.uncut_skeleton_small x))

end BHPT.AtomPrep.Decomp.Stage
