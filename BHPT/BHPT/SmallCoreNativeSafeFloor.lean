module
public import BHPT.SmallCoreOrdinaryRegularJoin
public import BHPT.SmallCoreSafeCycle

@[expose] public section

/-! Use the actual chosen noncycle safe pairs as the ordinary forest's
palette, both for ambient adjacency and for its minimum frontier. -/
namespace BHPT.SmallCore.SafePairs.Native

variable {l : Nat}

theorem partner_cycle {e : Edge l} {x y : Fin l}
    (ep : (e.low=x ∧ e.high=y) ∨ (e.high=x ∧ e.low=y))
    (partner : y=cycPred x ∨ y=cycSucc x) : cycleEdge e := by
  have order : e.low.val<e.high.val := e.property
  rcases ep with ⟨hx,hy⟩|⟨hx,hy⟩
  · rcases partner with pr|su
    · have h := congrArg Fin.val pr
      change y.val=(if x.val=0 then l-1 else x.val-1) at h
      rw [←hx,←hy] at h
      by_cases z : e.low.val=0
      · exact .inr ⟨z,by simpa [z] using h⟩
      · rw [ite_eq_right z] at h
        omega
    · have h := congrArg Fin.val su
      change y.val=(if x.val+1=l then 0 else x.val+1) at h
      rw [←hx,←hy] at h
      by_cases z : e.low.val+1=l
      · rw [ite_eq_left z] at h
        omega
      · exact .inl (by simpa [z] using h)
  · rcases partner with pr|su
    · have h := congrArg Fin.val pr
      change y.val=(if x.val=0 then l-1 else x.val-1) at h
      rw [←hx,←hy] at h
      have z : e.high.val≠0 := by omega
      rw [ite_eq_right z] at h
      exact .inl (by omega)
    · have h := congrArg Fin.val su
      change y.val=(if x.val+1=l then 0 else x.val+1) at h
      rw [←hx,←hy] at h
      by_cases z : e.high.val+1=l
      · rw [ite_eq_left z] at h
        exact .inr ⟨h,by omega⟩
      · rw [ite_eq_right z] at h
        omega

namespace NativeChoice

variable (H : Graph l) {q : Fin H.edges.length→Rat}
  {lo : ∀ e,0≤q e} {hi : ∀ e,q e≤1}
variable (C : (nativeShares H q lo hi).Choice)

def pairSafe (i j : Fin l) : Prop :=
  ∃ e : Fin H.edges.length,C.safe e ∧
    (((H.edges.get e).low=i ∧ (H.edges.get e).high=j) ∨
     ((H.edges.get e).high=i ∧ (H.edges.get e).low=j))

theorem pair_symm {i j : Fin l} (ok : pairSafe H C i j) : pairSafe H C j i := by
  obtain ⟨e,mem,ends⟩ := ok
  exact ⟨e,mem,ends.elim (fun h => .inr ⟨h.2,h.1⟩) (fun h => .inl ⟨h.2,h.1⟩)⟩

theorem pair_ne {i j : Fin l} (ok : pairSafe H C i j) : i≠j := by
  obtain ⟨e,_,t | t⟩ := ok
  · exact t.1 ▸ t.2 ▸ (H.edges.get e).low_ne_high
  · exact t.1 ▸ t.2 ▸ (H.edges.get e).low_ne_high.symm

theorem pair_noncycle (Hc : H.edges⊆(withoutCycle l).edges) {i j : Fin l}
    (ok : pairSafe H C i j) : i≠j ∧ j≠cycPred i ∧ j≠cycSucc i := by
  have ne := pair_ne H C ok
  obtain ⟨e,_,ends⟩ := ok
  have good := (without_cycle_mem (H.edges.get e)).mp (Hc (List.get_mem H.edges e))
  exact ⟨ne,fun eq => good (partner_cycle ends (.inl eq)),
    fun eq => good (partner_cycle ends (.inr eq))⟩

theorem safe_neighbors {i j : Fin l} (mem : j∈neighbors H C i) : pairSafe H C i j :=
  (neighbors_legal H C i j mem).2

end NativeChoice
end BHPT.SmallCore.SafePairs.Native

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

def blockLabels (J : List (Fin Z.l)) : List (Fin (m+1+p)) :=
  J.flatMap (fun j => (List.finRange (width n R)).map (Z.regLoc j).toFun)

theorem block_labels_mem {J : List (Fin Z.l)} {y : Fin (m+1+p)} :
    y∈Z.blockLabels J ↔ ∃ j∈J,∃ z,(Z.regLoc j).toFun z=y := by
  unfold blockLabels
  simp only [List.mem_flatMap,List.mem_map,List.mem_finRange,true_and]

theorem block_labels_nd {J : List (Fin Z.l)} (nd : J.Nodup) : (Z.blockLabels J).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun j _ => List.Pairwise.map _ (fun _ _ ne eq => ne ((Z.regLoc j).injective eq))
    (List.nodup_finRange _),?_⟩
  apply nd.imp
  intro i j ne x xm y ym eq
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp xm
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp ym
  exact ne (Z.reg_addr_pairwise eq)

theorem block_labels_size (J : List (Fin Z.l)) : (Z.blockLabels J).length=J.length*width n R := by
  unfold blockLabels
  rw [List.length_flatMap]
  simp only [List.length_map,List.length_finRange]
  rw [DegreeLedger.sum_map_const,Nat.mul_comm]

variable {q : Fin (withoutCycle Z.l).edges.length→Rat} {lo : ∀ e,0≤q e} {hi : ∀ e,q e≤1}
variable (C : (nativeShares (withoutCycle Z.l) q lo hi).Choice)

abbrev selectedPair : Fin Z.l→Fin Z.l→Prop := pairSafe (withoutCycle Z.l) C

theorem selected_pair_legal (i j : Fin Z.l) (m : Z.selectedPair C i j) :
    i≠j ∧ j≠cycPred i ∧ j≠cycSucc i :=
  pair_noncycle _ C (fun _ h => h) m

theorem selected_safe_floor (large : 100000≤Z.l) (i : Fin Z.l) (x : Fin (width n R)) :
    (53*Z.l)*width n R≤100*(forestNeighbors
      (Z.safeHost (Z.selectedPair C)) (Z.blockLabels (List.finRange Z.l)) ((Z.regLoc i).toFun x)).length := by
  let H := withoutCycle Z.l
  let J := neighbors H C i
  let K := Z.blockLabels J
  let A := Z.blockLabels (List.finRange Z.l)
  let y := (Z.regLoc i).toFun x
  let Safe := Z.safeHost (Z.selectedPair C)
  have dn := Z.block_labels_nd (unique_neighbors H C i)
  have inside : K⊆forestNeighbors Safe A y := by
    intro a am
    obtain ⟨j,jm,u,rfl⟩ := Z.block_labels_mem.mp am
    have ok := safe_neighbors H C jm
    have ne : y≠(Z.regLoc j).toFun u := fun e => pair_ne H C ok (Z.reg_addr_pairwise e)
    exact mem_forestNeighbors.mpr ⟨Z.block_labels_mem.mpr ⟨j,List.mem_finRange _,u,rfl⟩,
      Z.safe_host_complete (fun _ _ h => pair_symm H C h) ne ⟨i,j,x,u,rfl,rfl,ok⟩⟩
  have fit := dn.length_le_of_subset inside
  rw [Z.block_labels_size] at fit
  have bcount := native_safe_degree H C large without_cycle_degree i
  have bprod := Nat.mul_le_mul_right (width n R) bcount
  rw [Nat.mul_assoc 100 (neighbors H C i).length (width n R)] at bprod
  exact Nat.le_trans bprod (Nat.mul_le_mul_left 100 fit)

end BHPT.SmallCore.Regular.Layout
