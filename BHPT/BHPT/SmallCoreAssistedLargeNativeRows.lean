module
public import BHPT.SmallCoreAssistedLargeFinish
public import BHPT.SmallCoreRegularFringeReplay

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.LargeStock
open Assisted
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {Q C W : List (Fin (m+1+p))} {b K q z : Nat} {A : Fin (m+1+p)→Tree}
  (M : Z.LargeRates Q C W b K)

/-- Routed large-assisted rows: the returned row graph lives inside
the real host after every original early payment, not just inside the
standalone cut. Every row edge visits the stipulated original
exceptional/passive palette. -/
theorem native_rows (B : Z.LargeStock (A:=A) (q:=q) (z:=z) M C [])
    (both : (Q++C).Nodup) (zone : (Q++C)⊆Z.exceptionAndPassive) :
    ∃ H : Graph (m+1+p),Nonempty (PassiveRows H p) ∧
      H.edges⊆(debitForest Z.hostGraph (Z.internalDebits++B.prev)).edges ∧
      (∀ e∈H.edges,e.low∈Z.exceptionAndPassive ∧ e.high∈Z.exceptionAndPassive) ∧
      H=B.cut.physical.residual := by
  have le : p≤(Q++C).length := by simp only [List.length_append,M.qLen]; omega
  let P : AssistedPayments (cutZone Q C) Q C.length (Q++C).length :=
    ⟨B.cut.physical.systems,B.cut.physical.count,
     fun L h => Nat.le_trans (B.cut.physical.eachSize L h) le,B.cut.physical.eachHits,
     B.cut.physical.disjoint,B.cut.physical.physical⟩
  have p0 : 0<Q.length := by rw [M.qLen]; have h := M.big; omega
  have rc : 8*C.length≤Q.length := by rw [M.qLen]; have h := M.groups; omega
  have rows := large_assisted_rows Q C both p0 rc P B.cut.charged
  have eq : P.residual=B.cut.physical.residual := rfl
  refine ⟨P.residual,?_ ,?_,?_,eq⟩
  · simpa only [M.qLen] using rows
  · intro e h
    have here := mem_debitForest.mp h
    refine mem_debitForest.mpr ⟨Edge.mem_complete _,?_⟩
    intro old
    rcases List.mem_append.mp (B.named.mem_iff.mp old) with skip|active
    · have on := clique_iff_onPanel.mp (mem_debitForest.mp here.1).1
      exact B.ignoredOff e skip ⟨List.mem_append_left _ on.1,List.mem_append_left _ on.2⟩
    · exact (List.mem_append.mp active).elim (fun k => B.off e k here.1) here.2
  · intro e h
    have ends := clique_iff_onPanel.mp (mem_debitForest.mp (mem_debitForest.mp h).1).1
    exact ⟨zone ends.1,zone ends.2⟩

end BHPT.SmallCore.Regular.Layout.LargeStock
