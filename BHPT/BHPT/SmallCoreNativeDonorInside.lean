module
public import BHPT.SmallCoreNativeCrossRates

@[expose] public section

/-! The internal donor fee is exactly the original named block ledger.
The proof works with real edge incidences in both directions to identify
the clique ledger, not just to compare its cardinality. -/
namespace BHPT.SmallCore.Regular
open SafePairs SafePairs.Native MultiLeaf SampleFactorial.Tickets BlockEligibility Assisted
namespace Layout
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

def donorInsideNames (i : Fin Z.chosen.donors.length) : List (Orientation.Arc (m+1+p)) :=
  (Edge.complete (width n R)).map fun e =>
    Orientation.name ((Z.donorLoc i).toFun e.low,(Z.donorLoc i).toFun e.high)

theorem donor_inside_nodup :
    ((List.finRange Z.chosen.donors.length).flatMap Z.donorInsideNames).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    refine List.pairwise_map.mpr ((Edge.complete_nodup _).imp ?_)
    intro a b diff eq
    apply diff
    apply Leaf.map_edge_inj (Z.donorLoc i)
    apply Subtype.ext
    unfold Edge.map
    rw [Leaf.name_ofDistinct,Leaf.name_ofDistinct]
    exact eq
  · apply (List.nodup_finRange _).imp
    intro i j diff a ha b hb eq
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hb
    rcases Leaf.sorted_name_inj eq with h|h
    · exact diff (Z.donor_addr_pairwise h.1)
    · exact diff (Z.donor_addr_pairwise h.1)

theorem donor_inside_edge (i : Fin Z.chosen.donors.length)
    (x y : Fin (width n R)) (ne : x≠y) :
    Edge.ofDistinct ((Z.donorLoc i).toFun x) ((Z.donorLoc i).toFun y)
      (fun h => ne ((Z.donorLoc i).injective h))∈Z.fringeInternalDebits := by
  have xf (a : Fin (width n R)) : (Z.donorLoc i).toFun a∈Z.fringeLabels :=
    (Hall.mem_without.mp (Z.donor_sub_outer (Z.donor_loc_iff.mpr ⟨i,a,rfl⟩))).1
  refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨Edge.mem_complete _,decide_eq_true ?_⟩,decide_eq_true ?_⟩
  · let block : {B // B∈Z.selected} := ⟨Z.donorBlock i,Z.donor_mem i⟩
    apply List.mem_flatMap.mpr
    refine ⟨block,List.mem_attach _ _,List.mem_map.mpr
      ⟨(Edge.ofDistinct x y ne).val,(Z.donorRow i).paid.partition.mem_iff.mpr
      (List.mem_map.mpr ⟨_,Edge.mem_complete _,rfl⟩),?_⟩⟩
    refine Eq.trans ?_ (Leaf.name_ofDistinct _).symm
    change Orientation.name ((Z.donorLoc i).toFun (Edge.ofDistinct x y ne).low,
      (Z.donorLoc i).toFun (Edge.ofDistinct x y ne).high)=_
    unfold Edge.ofDistinct
    split
    · rfl
    · exact Orientation.name_swap ((Z.donorLoc i).toFun x,(Z.donorLoc i).toFun y)
  · unfold Edge.ofDistinct
    split
    · exact ⟨xf _,xf _⟩
    · exact ⟨xf _,xf _⟩

theorem donor_inside_exact :
    ((List.finRange Z.chosen.donors.length).flatMap Z.donorInsideNames).Perm
      (Z.fringeInternalDebits.map Subtype.val) := by
  have nd : (Z.fringeInternalDebits.map Subtype.val).Nodup :=
    List.pairwise_map.mpr ((Z.internal_debits_nodup.filter _).imp
      (fun ne eq => ne (Subtype.ext eq)))
  apply (List.perm_ext_iff_of_nodup Z.donor_inside_nodup nd).mpr
  intro a
  constructor
  · intro h
    obtain ⟨i,_,em⟩ := List.mem_flatMap.mp h
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp em
    exact List.mem_map.mpr ⟨_,Z.donor_inside_edge i e.low e.high e.low_ne_high,Leaf.name_ofDistinct _⟩
  · intro h
    obtain ⟨e,em,rfl⟩ := List.mem_map.mp h
    let e : Edge (m+1+p) := e
    have sides : e.low∈Z.fringeLabels ∧ e.high∈Z.fringeLabels :=
      of_decide_eq_true (List.mem_filter.mp em).2
    have nm : Orientation.name (e.low,e.high)=e.val := by
      rw [Orientation.name,ite_eq_left (show e.low.val≤e.high.val from Nat.le_of_lt e.property)]
      rfl
    obtain ⟨B,bm,u,um,v,vm,ux,vy⟩ := Z.internal_support
      (Z.hit_internal_name (List.mem_map.mpr ⟨e,Z.fringe_internal_sub em,nm.symm⟩))
    rcases List.mem_append.mp bm with donor|reg
    · obtain ⟨i,rfl⟩ := List.get_of_mem donor
      obtain ⟨x,ex⟩ := List.get_of_mem um
      obtain ⟨y,ey⟩ := List.get_of_mem vm
      let X := Fin.cast (Z.donorRow i).len x
      let Y := Fin.cast (Z.donorRow i).len y
      have l : (Z.donorLoc i).toFun X=e.low := (congrArg (activeHost p) ex).trans ux
      have r : (Z.donorLoc i).toFun Y=e.high := (congrArg (activeHost p) ey).trans vy
      have ne : X≠Y := fun eq => e.low_ne_high (l.symm.trans (eq.symm ▸ r))
      refine List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr
        ⟨Edge.ofDistinct X Y ne,Edge.mem_complete _,?_⟩⟩
      unfold Edge.ofDistinct
      split
      · exact (congrArg Orientation.name (Prod.ext l r)).trans nm
      · exact (Orientation.name_swap ((Z.donorLoc i).toFun X,(Z.donorLoc i).toFun Y)).trans
          ((congrArg Orientation.name (Prod.ext l r)).trans nm)
    · obtain ⟨i,rfl⟩ := List.get_of_mem reg
      obtain ⟨x,ex⟩ := List.get_of_mem um
      let X := Fin.cast (Z.regRow i).len x
      have l : (Z.regLoc i).toFun X=e.low := (congrArg (activeHost p) ex).trans ux
      exact False.elim (Z.reg_addr_fringe i X (l.symm ▸ sides.1))

end Layout
end BHPT.SmallCore.Regular
