module
public import BHPT.AtomAnchorPredecessorRows

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g c : Nat}

def ActualHubAllocation.paidSites {H : List (HubPlacement v g)}
    {M : HubPlacement v g→Fin v→Bool} (A : ActualHubAllocation H M) (i : Fin g) : List (Fin v) :=
  (H.attach.filter fun h => decide (h.val.guest=i)).flatMap
    (fun h => (List.finRange h.val.pins).map (fun j => (A.assigned h j).tip))

theorem ActualHubAllocation.paid_sites_back {H : List (HubPlacement v g)}
    {M : HubPlacement v g→Fin v→Bool} (A : ActualHubAllocation H M) (i : Fin g) (y : Fin v)
    (m : y∈A.paidSites i) :
    ∃ (h : {h : HubPlacement v g // h∈H}) (j : Fin h.val.pins),
      (A.assigned h j).guest=i ∧ (A.assigned h j).tip=y := by
  obtain ⟨h,hm,pay⟩ := List.mem_flatMap.mp m
  have g := of_decide_eq_true (List.mem_filter.mp hm).2
  obtain ⟨j,_,eq⟩ := List.mem_map.mp pay
  exact ⟨h,j,(A.guest h j).trans g,eq⟩

def NativeAnchorPaint.blockSkeleton (P : NativeAnchorPaint v g c)
    (hosts : Fin g→List (Fin v)) (edges : List (Edge v)) : NativeAnchorPaint v g c :=
  { P with
    staticSlot := fun i y => P.staticSlot i y && decide (y∉hosts i)
    staticEdge := fun e => P.staticEdge e && decide (e∉edges) }

/-- The old stock is the actual union of skeleton receipts and
selected pin prefixes. Its zeros come from the same matching
and colors, not an additional compatibility hypothesis. -/
theorem NativeAnchorPaint.block_paid_prior (P : NativeAnchorPaint v g c)
    (H : List (HubPlacement v g)) (B : NativeBank v g) (names : B.named (rosterHome H))
    (n d : Nat) (keep : NativePort v g→Bool) (ω : PlanAddress (B.prepared n keep).colored.length→Bool)
    (σ : ColorAddress (NativePort v g) c→Bool) (hosts : Fin g→List (Fin v)) (edges : List (Edge v))
    (M : HubPlacement v g→Fin v→Bool) (A : ActualHubAllocation H M)
    (prov : ∀ h j,∃ k∈nativeHubSelectedCopies B n d keep ω h.val,
      A.assigned h j=B.fiberName (rosterHome H) names n keep k) :
    let Q := P.blockSkeleton hosts edges
    let st := fun u => B.portState n d keep u ω
    let T := Q.tags st σ
    (∀ i y,y∈hosts i++A.paidSites i→T.slot i y=0) ∧
    (∀ x y,∀ (ne : x≠y),Edge.ofDistinct x y ne∈edges++A.physicalEdges→T.direct x y=0) := by
  let Q := P.blockSkeleton hosts edges
  let st := fun u => B.portState n d keep u ω
  let T := Q.tags st σ
  have blocked (h : {h : HubPlacement v g // h∈H}) (j : Fin h.val.pins) :
      T.slot (A.assigned h j).guest (A.assigned h j).tip=0 ∧
        T.direct (A.assigned h j).host (A.assigned h j).tip=0 := by
    obtain ⟨k,m,eq⟩ := prov h j
    rw [eq]
    exact Q.selected_pins_block_both H B names n d keep ω σ h.val m
  refine ⟨?_,?_⟩
  · intro i y m
    rcases List.mem_append.mp m with old|p
    · have no : Q.staticSlot i y=false := by simp [Q,NativeAnchorPaint.blockSkeleton,old]
      exact Q.slot_zero_fixed st σ i y no
    · obtain ⟨h,j,hg,hy⟩ := A.paid_sites_back i y p
      have f := (blocked h j).1
      rwa [hg,hy] at f
  · intro x y neq e
    rcases List.mem_append.mp e with old|p
    · have no : Q.staticEdge (Edge.ofDistinct x y neq)=false := by simp [Q,NativeAnchorPaint.blockSkeleton,old]
      exact Q.edge_zero_fixed st σ x y neq no
    · obtain ⟨h,_,m⟩ := List.mem_flatMap.mp p
      obtain ⟨j,_,f⟩ := List.mem_map.mp m
      let r : PinName v g := ⟨x,y,(A.assigned h j).guest,neq⟩
      have ee : (A.assigned h j).edge=r.edge := f
      have law := (blocked h j).2
      rcases physical_name_exact ee with o|o
      · have x' : (A.assigned h j).host=x := o.1
        have y' : (A.assigned h j).tip=y := o.2
        rw [x',y'] at law
        exact law
      · have y' : (A.assigned h j).host=y := o.1
        have x' : (A.assigned h j).tip=x := o.2
        rw [y',x'] at law
        exact (Q.direct_symmetric st σ x y).trans law

end BHPT.AtomPrep.PinMerge
