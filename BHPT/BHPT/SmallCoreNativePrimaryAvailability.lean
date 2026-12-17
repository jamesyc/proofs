module
public import BHPT.SmallCorePrimaryForestProvenance

@[expose] public section

namespace BHPT.SmallCore

theorem debit_adj_of_fresh_name {v : Nat} (E : List (Edge v)) {x y : Fin v} (ne : x≠y)
    (fresh : Orientation.name (x,y)∉E.map Subtype.val) :
    (debitForest (Edge.graphComplete v) E).Adj x y := by
  let e := Edge.ofDistinct x y ne
  have ep : endpoint e x := ofDistinct_incident ne
  have ey : endpoint e y := by rw [←other_ofDistinct ne]; exact other_is_endpoint x e
  apply edge_from_both _ _ ep ey ne
  apply mem_debitForest.mpr
  refine ⟨Edge.mem_complete e,?_⟩
  intro h
  exact fresh (List.mem_map.mpr ⟨e,h,Leaf.name_ofDistinct ne⟩)

namespace Regular.Layout
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

variable {J : Family k} {d : Nat} {pivot : (i : Fin k)→Option (Fin (J i).order)}
  {roots : (i : Fin k)→Fin (J i).order} {Y₀ Y₁ : List (Fin (m+1+p))}
variable (P : HighPivotPlacement J d pivot roots Y₀ Y₁)
variable {H : Graph (m+1+p)} (fallback : Fin (m+1+p))
variable (highFree : ∀ x∈Y₀,∀ y∈Y₁,H.Adj x y)
variable (pivotFree : ∀ i x,pivot i=some x→∀ y∈Y₀++Y₁,H.Adj (P.bin i) y)
variable {sz : Fin j→Nat} {Src : (i : Fin j)→Graph (sz i)}
variable {low fixed : (i : Fin j)→List (Fin (sz i))}
variable (loc : (i : Fin j)→PartialEmbedding (Src i) H (low i++fixed i))

/-- Physically accumulated earlier payments, exact high/pivot seed
payments, and the actual owned edges of every low-forest placement. -/
noncomputable def prePrimaryLedger (prior : List (Edge (m+1+p))) :
    List (Edge (m+1+p)) :=
  prior++P.seedPayments fallback highFree pivotFree++
    (List.finRange j).flatMap (fun i => (loc i).lowPayment)

/-- The preprimary native rows discharge the whole seed/forest part of
the required skip test. Only the supplied *earlier* paid edges require
separate exceptional and partner provenance. -/
theorem native_skip (prior : List (Edge (m+1+p))) (K : Fin (m+1)→List (Fin (m+1+p)))
    (seedOutside : ∀ x∈excluded F m D,activeHost p x∉Y₀++Y₁)
    (seedK : ∀ x∈excluded F m D,P.pivotHighLabels (activeHost p x)⊆K x)
    (inR : ∀ i u,u∈low i→(loc i).image u∈Z.ordinaryLabels)
    (priorK : ∀ x∈excluded F m D,∀ y∈Z.fringeLabels,
      Orientation.name (activeHost p x,y)∈prior.map Subtype.val→y∈K x)
    {x : Fin (m+1)} (xU : x∈excluded F m D) {y : Fin (m+1+p)} (yS : y∈Z.fringeLabels)
    (hit : Orientation.name (activeHost p x,y)∈
      (prePrimaryLedger P fallback highFree pivotFree loc prior).map Subtype.val) :
    y∈K x := by
  simp only [prePrimaryLedger,List.map_append,List.mem_append] at hit
  rcases hit with (old|seed)|later
  · exact priorK x xU y yS old
  · exact seedK x xU (P.seed_primary_skip fallback highFree pivotFree (seedOutside x xU) seed)
  · obtain ⟨e,em,name⟩ := List.mem_map.mp later
    obtain ⟨i,_,paid⟩ := List.mem_flatMap.mp em
    have never : Orientation.name (activeHost p x,y)∉(loc i).lowPayment.map Subtype.val := by
      intro h
      have result := (Z.actual_low_payment_preserves_primary (loc i) (inR i) xU yS []).mp
        (by simpa using h)
      exact List.not_mem_nil result
    exact False.elim (never (List.mem_map.mpr ⟨e,paid,name⟩))

theorem native_primary_neighbors (prior : List (Edge (m+1+p))) (Q : binQuota n F m D)
    (K : Fin (m+1)→List (Fin (m+1+p))) (sub : ∀ x,K x⊆Z.donorLabels)
    (seedOutside : ∀ x∈excluded F m D,activeHost p x∉Y₀++Y₁)
    (seedK : ∀ x∈excluded F m D,P.pivotHighLabels (activeHost p x)⊆K x)
    (inR : ∀ i u,u∈low i→(loc i).image u∈Z.ordinaryLabels)
    (priorK : ∀ x∈excluded F m D,∀ y∈Z.fringeLabels,
      Orientation.name (activeHost p x,y)∈prior.map Subtype.val→y∈K x)
    {x : Fin (m+1)} (xU : x∈excluded F m D) {y : Fin (m+1+p)}
    (pay : y∈Z.paymentHeads Q x (K x)) :
    (debitForest (Edge.graphComplete (m+1+p))
      (prePrimaryLedger P fallback highFree pivotFree loc prior)).Adj (activeHost p x) y := by
  have valid := Z.payment_heads_valid Q xU (sub x) pay
  exact debit_adj_of_fresh_name _ valid.2.1.symm (fun hit =>
    valid.2.2 (Z.native_skip P fallback highFree pivotFree loc prior K
      seedOutside seedK inR priorK xU valid.1 hit))

end Regular.Layout
end BHPT.SmallCore
