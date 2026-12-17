module
public import BHPT.TerminalPhysicalStock
public import BHPT.AtomAnchorRunFromTape
public import BHPT.SolStaticAnchorLoss

@[expose] public section

/-! Opposite side of the earlier physical stock comparison.  All
prior edges are covered by real paid pins, skeleton edges or direct
links of the final anchor history. No arbitrary density assumption
about the unspent host graph is required. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open FamilyAnchorState PinMerge Binary Coins Nibble
variable {v g K : Nat} {F : Family g} {U D : AtomDecomposition F K}

private theorem old_degree_count (L : List (Edge v)) (x : Fin v) :
    (L.filter (Graph.incident x)).length=(oldNeighbors L x).length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    unfold oldNeighbors at ih ⊢
    by_cases h : x=a.low
    · simpa [List.filter_cons,Graph.incident,h] using ih
    · by_cases k : x=a.high
      · simpa [List.filter_cons,Graph.incident,h,k,a.low_ne_high.symm] using ih
      · simpa [List.filter_cons,Graph.incident,h,k] using ih

theorem physical_list_cost (L : List (Edge v)) (nd : L.Nodup)
    (b : Nat) (cost : ∀ x,(oldNeighbors L x).length≤b) : 2*L.length≤v*b := by
  let G : Graph v := ⟨L,nd⟩
  have eq := G.degree_sum (List.finRange v) (List.nodup_finRange _)
    (fun _ _ => ⟨List.mem_finRange _,List.mem_finRange _⟩)
  have bound := DegreeLedger.sum_map_le (List.finRange v) G.degree (fun _ => b)
    (fun x _ => Nat.le_trans (Nat.le_of_eq (old_degree_count L x)) (cost x))
  rwa [eq,DegreeLedger.sum_map_const,List.length_finRange,Nat.mul_comm b v] at bound

variable (X : U.Scaffold v) {Z : List (Fin v)} {r : Nat}
    (O : ActualHubAllocation X.hub (X.actualPinPool Z r))
    (Y : NativeAnchorState D v (X.oldSlots O) (X.oldEdges O))

theorem prior_physical_cost (valid : D.Sound) (done : Y.cur.done)
    {reach pair load charge : Nat} (status : Y.ShortReady X.hub reach pair load charge)
    (s : Nat) (small : ∀ i,(U i).skeleton.length≤s) :
    2*D.prior.length ≤ 2*(X.hub.map HubPlacement.pins).sum + v*(X.columnCap*s+load+charge) := by
  have used := D.nd_prior.length_le_of_subset (l₂:=Y.physical.book.map Prod.fst) (fun a m => by
    have p := D.mem_prior.mp m
    obtain ⟨e,h,_⟩ := Y.physical.covers a
      ⟨p.1,(Y.cur.full_placed done _).symm ▸ p.2.1,(Y.cur.full_placed done _).symm ▸ p.2.2⟩
    exact List.mem_map.mpr ⟨_,h,rfl⟩)
  have eq := congrArg List.length Y.physical.exact
  rw [List.length_map] at used
  change (Y.physical.book.map Prod.snd).length=((X.skeletonEdges++O.physicalEdges)++Y.cur.S.liveDirect).length at eq
  rw [List.length_map,List.length_append,List.length_append,O.physical_count] at eq
  have sk := physical_list_cost _ X.skeleton_edges_nd _ (X.physical_skeleton_degree s small)
  have dir := physical_list_cost _ (List.nodup_append.mp Y.cur.edges).2.1 _
    (fun y => (status.1.raw_degrees valid y).2)
  rw [status.2.2.2.2.2.2,Nat.mul_add] at dir
  rw [Nat.mul_add,Nat.mul_add]
  omega

end BHPT.AtomPrep.AtomDecomposition.Scaffold
