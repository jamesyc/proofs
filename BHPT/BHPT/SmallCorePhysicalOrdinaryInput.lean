module
public import BHPT.SmallCoreAssistedRows
public import BHPT.SmallCoreOrdinaryRows

@[expose] public section

namespace BHPT.SmallCore
open Regular SlotJoin

variable {F : Family g} {n spare I T e : Nat}

/-- The handed-off rows are literal physical residual edges, attached
to actual ordinary guests and their selected low-degree original slots. -/
structure PhysicalOrdinaryInput (C : RawLedger F n spare (n/(2*I)) T (gap e))
    (H : Graph w) where
  rows : PassiveRows H (passive (totalEdges C.ordinary) n)
  slots : ∀ i : Fin C.ordinaryCount,
    OrdinarySlots (C.ordinary i) (64*I) (C.row rows.rows i).length
  physical : ∀ i,physicalMatching (C.row rows.rows i)
  distinct : ∀ i,(C.row rows.rows i).Nodup
  available : ∀ i,C.row rows.rows i⊆H.edges

theorem PhysicalOrdinaryInput.make (C : RawLedger F n spare (n/(2*I)) T (gap e))
    {H : Graph w} (rows : PassiveRows H (passive (totalEdges C.ordinary) n))
    (ipos : 0<I) (eRoom : 2*slotDen I≤e) (nRoom : 2*slotDen I≤n) :
    Nonempty (PhysicalOrdinaryInput C H) := by
  classical
  have supplied := C.ordinary_rows ipos eRoom nRoom rows.rows rows.fit
  refine ⟨⟨rows,fun i => Classical.choice (supplied i),?_,?_,?_⟩⟩
  · intro i
    unfold RawLedger.row
    split
    · exact rows.matching _
    · intro a ha; simp at ha
  · intro i
    unfold RawLedger.row
    split
    · exact rows.nodup _
    · simp
  · intro i
    unfold RawLedger.row
    split
    · exact rows.toBalancedRows.inside _
    · simp

theorem PhysicalOrdinaryInput.of_small_assist
    (C : RawLedger F n spare (n/(2*I)) T (gap e)) (P D : List (Fin w))
    (nd : (P++D).Nodup) (p0 : 0<P.length) (exactP : P.length=passive (totalEdges C.ordinary) n)
    (ratio : 8*D.length≤P.length)
    (A : AssistedPayments (cliqueZone (P++D)) (P++D) D.length (P++D).length)
    (ipos : 0<I) (eRoom : 2*slotDen I≤e) (nRoom : 2*slotDen I≤n) :
    Nonempty (PhysicalOrdinaryInput C A.residual) := by
  obtain ⟨R⟩ := small_assisted_rows P D nd p0 ratio A
  exact PhysicalOrdinaryInput.make C (exactP ▸ R) ipos eRoom nRoom

theorem PhysicalOrdinaryInput.of_large_assist
    (C : RawLedger F n spare (n/(2*I)) T (gap e)) (P D : List (Fin w))
    (nd : (P++D).Nodup) (p0 : 0<P.length) (exactP : P.length=passive (totalEdges C.ordinary) n)
    (ratio : 8*D.length≤P.length)
    (A : AssistedPayments (cutZone P D) P D.length (P++D).length)
    (outsidePaid : ∀ x∈D,∃ e∈A.paid,endpoint e x)
    (ipos : 0<I) (eRoom : 2*slotDen I≤e) (nRoom : 2*slotDen I≤n) :
    Nonempty (PhysicalOrdinaryInput C A.residual) := by
  obtain ⟨R⟩ := large_assisted_rows P D nd p0 ratio A outsidePaid
  exact PhysicalOrdinaryInput.make C (exactP ▸ R) ipos eRoom nRoom

end BHPT.SmallCore
