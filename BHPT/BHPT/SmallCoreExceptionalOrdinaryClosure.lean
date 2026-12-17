module
public import BHPT.SmallCoreOrdinaryWholePhase
public import BHPT.SmallCoreRegularFringeReplay
public import BHPT.SmallCoreAssistedPanelOwnership

@[expose] public section

namespace BHPT.SmallCore
open Assisted

theorem clique_join_covered (Q : List (Fin v)) (E used : List (Edge v)) (H : Graph v)
    (rem : ∀ e,e∈(debitForest (cliqueZone Q) E).edges ↔ e∈H.edges) (settled : H.edges⊆used) :
    ∀ x∈Q,∀ y∈Q,x≠y→Orientation.name (x,y)∈(E++used).map Subtype.val := by
  intro x xm y ym ne
  let e := Edge.ofDistinct x y ne
  have name : e.val=Orientation.name (x,y) := Leaf.name_ofDistinct ne
  by_cases h : e∈E
  · exact List.mem_map.mpr ⟨e,List.mem_append_left _ h,name⟩
  · have loc : onPanel Q e := by
      have one : e.low=x ∨ e.low=y := by unfold e Edge.ofDistinct; split <;> simp [Edge.low]
      have two : e.high=x ∨ e.high=y := by unfold e Edge.ofDistinct; split <;> simp [Edge.high]
      exact ⟨one.elim (fun a => a.symm ▸ xm) (fun a => a.symm ▸ ym),
        two.elim (fun a => a.symm ▸ xm) (fun a => a.symm ▸ ym)⟩
    have available : e∈(debitForest (cliqueZone Q) E).edges :=
      mem_debitForest.mpr ⟨clique_iff_onPanel.mpr loc,h⟩
    exact List.mem_map.mpr ⟨e,List.mem_append_right _ (settled ((rem e).mp available)),name⟩

namespace Regular.Layout
open SafePairs SafePairs.Native
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {q : Fin (withoutCycle Z.l).edges.length→Rat}
  {lo : ∀ e,0≤q e} {hi : ∀ e,q e≤1}
  (C : (nativeShares (withoutCycle Z.l) q lo hi).Choice)
variable {O : Family c} {spare I T e : Nat}
    {raw : RawLedger O n spare (n/(2*I)) T (gap e)}
variable {H : Graph (m+1+p)} (B : PhysicalOrdinaryInput raw H)
variable {earlier : List (Edge (m+1+p))} {zone : List (Fin (m+1+p))} {cut : Nat}
variable (bank : Z.OrdinaryBank C B earlier zone cut)

/-- The current ordinary run pays exactly the previously residual
exceptional/passive panel. This is the explicit exDone boundary
for the later full fringe rejoin. It uses the actual chronological
ordinary state, not a second independent embedding of the rows. -/
theorem ordinary_closes_exceptional
    {own : (i : Fin raw.ordinaryCount)→Edge (raw.ordinary i).order→Bool}
    {threshold : Nat}
    {U : WholeState (Z:=Z) (C:=C) (B:=B) (earlier:=earlier) (zone:=zone) own raw.ordinaryCount}
    (complete : WholeInvariant own bank threshold raw.ordinaryCount U)
    (ownsRows : ∀ i e,e∈(B.slots i).slots→own i e=true) (npos : 0<n)
    {physicalException : List (Edge (m+1+p))}
    (sub : physicalException⊆earlier)
    (rem : ∀ e,e∈(debitForest (cliqueZone Z.exceptionAndPassive) physicalException).edges ↔
      e∈H.edges) :
    ∀ x∈Z.exceptionAndPassive,∀ y∈Z.exceptionAndPassive,x≠y→
      Orientation.name (x,y)∈(earlier++U.debit.spent.edges).map Subtype.val := by
  intro x xm y ym ne
  have h := clique_join_covered Z.exceptionAndPassive physicalException U.debit.spent.edges H
    rem (WholeInvariant.rows_finish bank own complete ownsRows npos) x xm y ym ne
  obtain ⟨e,em,name⟩ := List.mem_map.mp h
  refine List.mem_map.mpr ⟨e,?_,name⟩
  exact (List.mem_append.mp em).elim (fun q => List.mem_append_left _ (sub q)) (List.mem_append_right _)

/-- Apply the closure directly to the installed small assisted
history. Its forbidden donor home stock is not counted as payment:
only the native peel, new core and actual covered star edges enter
the exceptional phase ledger. -/
theorem ordinary_closes_small_history
    {own : (i : Fin raw.ordinaryCount)→Edge (raw.ordinary i).order→Bool}
    {threshold : Nat}
    {U : WholeState (Z:=Z) (C:=C) (B:=B) (earlier:=earlier) (zone:=zone) own raw.ordinaryCount}
    (complete : WholeInvariant own bank threshold raw.ordinaryCount U)
    (ownsRows : ∀ i e,e∈(B.slots i).slots→own i e=true) (npos : 0<n)
    {J : Fin (m+1+p)→Tree} {P E Q W : List (Fin (m+1+p))}
    {peelEdges forbidden : List (Edge (m+1+p))}
    {b K : Nat}
    {M : IterationParameters (P++Q) W (P++Q).length n b Q.length}
    {L : List (ClosedGuest J (P++Q).length K n b)}
    {first : IterationStock M L 0}
    {last : IterationStock M ([] : List (ClosedGuest J (P++Q).length K n b)) Q.length}
    (trace : ClosedTransfers M first last) (beg : first.ledger.core=forbidden)
    (peel : PeelRun J P E Q peelEdges) (en : (E++P).Nodup)
    (sep : ∀ x∈W,x∉E++P) (off : ∀ e∈forbidden,onPanel W e)
    (guards : pairHeads (roundArcs L)⊆P++Q)
    (same : (E++P).Perm Z.exceptionAndPassive)
    (graph : H=last.ledger.physical.residual)
    (sub : peelEdges++(trace.newCore++last.ledger.physical.paid)⊆earlier) :
    ∀ x∈Z.exceptionAndPassive,∀ y∈Z.exceptionAndPassive,x≠y→
      Orientation.name (x,y)∈(earlier++U.debit.spent.edges).map Subtype.val := by
  have h := trace.split_forbidden beg peel en sep off guards
  apply Z.ordinary_closes_exceptional C B bank complete ownsRows npos sub
  intro e
  rw [graph,←h.2.2 e]
  simp only [mem_debitForest,clique_iff_onPanel,onPanel,same.mem_iff]


end Regular.Layout
end BHPT.SmallCore
