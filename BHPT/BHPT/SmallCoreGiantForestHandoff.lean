module
public import BHPT.SmallCoreGiantForestFront

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} {Z : Layout G F D n R δ β p qual}
variable {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
variable {C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice}
variable {J : Family k}
  {fixed low : (i : Fin k) → List (Fin (J i).order)}
  {start : (i : Fin k) → PartialEmbedding (J i).graph (Edge.graphComplete (m+1+p)) (fixed i)}
  {base : List (Edge (m+1+p))} {threshold cut : Nat}
  {bin : Fin k→Fin (m+1+p)} {P : List (Fin (m+1+p))} {all : List (Fin k)}
  (S : Z.GiantForestState C fixed low start base threshold cut bin P all)

abbrev GiantForestState.ledger :=
  Z.giantPaid C fixed low start base S.history

theorem GiantForestState.fringe_only {x y : Fin (m+1+p)}
    (xOut : x∉Z.regLabels) (yOut : y∉Z.regLabels) :
    Orientation.name (x,y)∈S.ledger.map Subtype.val ↔ Orientation.name (x,y)∈base.map Subtype.val := by
  change Orientation.name (x,y)∈(base++S.history.flatMap _).map Subtype.val ↔ _
  rw [List.map_append,List.mem_append]
  refine ⟨fun h => h.resolve_right ?_,Or.inl⟩
  intro h
  obtain ⟨e,em,eq⟩ := List.mem_map.mp h
  obtain ⟨r,_,rm⟩ := List.mem_flatMap.mp em
  exact r.2.embedding.low_payment_outside r.2.regular xOut yOut
    (List.mem_map.mpr ⟨e,rm,eq⟩)

theorem GiantForestState.safe_cap (j : Fin Z.l) (u : Fin (width n R)) :
    (Z.priorSafeDamage C S.ledger S.unique).degree ((Z.regLoc j).toFun u)≤threshold+cut :=
  Nat.le_trans (S.damage _ (Z.block_labels_mem.mpr ⟨j,List.mem_finRange _,u,rfl⟩)) (S.charged _)

/-- Disjoint fringe positions stay adjacent to every regular address.
For private anchors the same is true even at a giant seed position.
The prior list is the actual selected affine forest ledger. -/
theorem GiantForestState.cross_fresh
    (baseFringe : ∀ e∈base,Edge.low e∈Z.fringeLabels ∧ Edge.high e∈Z.fringeLabels)
    {a y : Fin (m+1+p)} (ar : a∈Z.regLabels) (ys : y∈Z.fringeLabels)
    (free : a∈P ∨ ∀ i∈all,y∉(fixed i).map (start i).image) :
    (Z.ordinaryStock C S.ledger).Adj a y := by
  obtain ⟨j,_,r,ax⟩ := Z.block_labels_mem.mp ar
  have ne : a≠y := fun eq => Z.reg_addr_fringe j r (ax.symm ▸ eq.symm ▸ ys)
  have out : y∉Z.regLabels := by
    intro h
    obtain ⟨j,_,u,v⟩ := Z.block_labels_mem.mp h
    exact Z.reg_addr_fringe j u (v.symm ▸ ys)
  have unpaid : Orientation.name (a,y)∉S.ledger.map Subtype.val := by
    change Orientation.name (a,y)∉(base++S.history.flatMap _).map Subtype.val
    rw [List.map_append,List.mem_append]
    rintro (old|new)
    · exact Z.no_base_regular_contact base baseFringe ar old
    obtain ⟨e,em,eq⟩ := List.mem_map.mp new
    obtain ⟨row,rm,pay⟩ := List.mem_flatMap.mp em
    obtain ⟨ra,ry⟩ := row.2.contact out (List.mem_map.mpr ⟨e,pay,eq⟩)
    rcases free with privateAddress|separate
    · exact S.reservedFree row rm a ra privateAddress
    · exact separate _ (S.keys ▸ List.mem_map.mpr ⟨row,rm,rfl⟩) ry
  let e := Edge.ofDistinct a y ne
  have nd : e∉S.ledger := fun h => unpaid (List.mem_map.mpr ⟨e,h,Leaf.name_ofDistinct ne⟩)
  have ways : (a=e.low ∧ y=e.high) ∨ (a=e.high ∧ y=e.low) := by
    unfold e Edge.ofDistinct
    split
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
  have adj : (debitForest (Edge.graphComplete (m+1+p)) S.ledger).Adj a y :=
    ⟨e,mem_debitForest.mpr ⟨Edge.mem_complete _,nd⟩,ways⟩
  exact OrdinaryPolicy.adj_policy.mpr ⟨adj,Or.inr (Or.inl ys)⟩

theorem GiantForestState.zone_cross
    (baseFringe : ∀ e∈base,Edge.low e∈Z.fringeLabels ∧ Edge.high e∈Z.fringeLabels)
    (zone : List (Fin (m+1+p))) (fringe : zone⊆Z.fringeLabels)
    (clear : ∀ y∈zone,∀ i∈all,y∉(fixed i).map (start i).image) :
    ∀ y∈zone,∀ x∈Z.regLabels,(Z.ordinaryStock C S.ledger).Adj y x :=
  fun y ym _x xm => Graph.adj_symm _ (S.cross_fresh baseFringe xm (fringe ym) (.inr (clear y ym)))

end BHPT.SmallCore.Regular.Layout
