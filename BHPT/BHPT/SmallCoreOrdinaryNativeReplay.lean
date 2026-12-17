module
public import BHPT.SmallCoreOrdinaryReplay

@[expose] public section

/-! Instantiate the sequential replay on the actual balanced residual
and normalized ordinary guest IDs. Row disjointness and late extras
are consequences of the counted physical table. -/
namespace BHPT.SmallCore
open SlotJoin Regular

theorem BalancedRows.apart {H : Graph w} {p : Nat} (B : BalancedRows H p) (i j : Fin p)
    (ne : i≠j) (e : Edge w) (hi : e∈B.rows i) (hj : e∈B.rows j) : False := by
  have nd := B.exact.nodup_iff.mpr H.nodup
  have pair := (List.pairwise_flatMap.mp nd).2
  have fi : i.val<(List.finRange p).length := by simp
  have fj : j.val<(List.finRange p).length := by simp
  have I : (List.finRange p)[i.val]'fi=i := by rw [List.getElem_finRange]; exact Fin.ext rfl
  have J : (List.finRange p)[j.val]'fj=j := by rw [List.getElem_finRange]; exact Fin.ext rfl
  rcases Nat.lt_or_gt_of_ne (fun h => ne (Fin.ext h)) with lt|lt
  · have h := List.Pairwise.rel_getElem_of_lt fi fj pair lt
    rw [I,J] at h
    exact h e hi e hj rfl
  · have h := List.Pairwise.rel_getElem_of_lt fj fi pair lt
    rw [I,J] at h
    exact h e hj e hi rfl

namespace PhysicalOrdinaryInput
variable {F : Family g} {n spare I T e : Nat}
    {C : RawLedger F n spare (n/(2*I)) T (gap e)} {H : Graph w}
    (B : PhysicalOrdinaryInput C H)

theorem extras (i : Fin C.ordinaryCount) (late : passive (totalEdges C.ordinary) n≤i.val) :
    (C.row B.rows.rows i).length=0 := by
  unfold RawLedger.row
  rw [dite_eq_right (Nat.not_lt_of_ge late)]
  rfl

theorem apart (i j : Fin C.ordinaryCount) (ne : i≠j) (e : Edge w)
    (hi : e∈C.row B.rows.rows i) (hj : e∈C.row B.rows.rows j) : False := by
  unfold RawLedger.row at hi hj
  split at hi
  next h =>
    split at hj
    next g =>
      exact B.rows.toBalancedRows.apart ⟨i.val,h⟩ ⟨j.val,g⟩
        (fun eq => ne (Fin.ext (congrArg (fun a : Fin (passive (totalEdges C.ordinary) n) => a.val) eq)))
        e hi hj
    next _ => exact List.not_mem_nil hj
  next _ => exact List.not_mem_nil hi

/-- Execute the actual Case C ordinary list. The remaining premise is
the next geometric setup and preservation of its requested invariant,
not a row matcher, completed guest embedding, or probability bound. -/
theorem replay (base : Graph w) (zone : List (Fin w))
    (rowLive : H.edges⊆base.edges)
    (rowZone : ∀ e∈H.edges,e.low∈zone ∧ e.high∈zone)
    (ipos : 0<I) (own : (i : Fin C.ordinaryCount) → Edge (C.ordinary i).order→Bool)
    (Inv : ∀ s,OrdinaryReplay.State (p:=passive (totalEdges C.ordinary) n)
      base zone (C.row B.rows.rows) B.slots own s → Prop)
    (inv0 : Inv 0 (OrdinaryReplay.start (fun i _ h => rowLive (B.available i h))))
    (prepare : ∀ s (Q : OrdinaryReplay.State (p:=passive (totalEdges C.ordinary) n)
        base zone (C.row B.rows.rows) B.slots own s), Inv s Q → ∀ hi : s<C.ordinaryCount,
      ∃ A : (B.slots ⟨s,hi⟩).StepSetup Q.debit (C.row B.rows.rows ⟨s,hi⟩)
          (passive (totalEdges C.ordinary) n),
        ∀ Z : (B.slots ⟨s,hi⟩).StepResult Q.debit (C.row B.rows.rows ⟨s,hi⟩) A,
          Inv (s+1) (OrdinaryReplay.advance Q hi (fun hu => B.extras ⟨s,hi⟩ hu)
            (fun j a ha => by
              obtain ⟨e,he,hit⟩ := mem_vertices.mp ha
              have inside := rowZone e (B.available _ he)
              rcases hit with rfl | rfl
              · exact inside.1
              · exact inside.2)
            (fun i j hn e hi hj => B.apart i j hn e hi hj) Z)) :
    ∃ Q : OrdinaryReplay.State (p:=passive (totalEdges C.ordinary) n)
      base zone (C.row B.rows.rows) B.slots own C.ordinaryCount, Inv C.ordinaryCount Q := by
  have support (j : Fin C.ordinaryCount) : vertices (C.row B.rows.rows j)⊆zone := by
    intro a ha
    obtain ⟨edge,he,hit⟩ := mem_vertices.mp ha
    have inside := rowZone edge (B.available _ he)
    rcases hit with rfl | rfl
    · exact inside.1
    · exact inside.2
  exact OrdinaryReplay.build (fun i _ h => rowLive (B.available i h)) (Nat.mul_pos (by decide) ipos)
    (C.row_fit B.rows.rows B.rows.fit)
    (fun i large => B.large_or_extra (by omega) i) B.extras
    B.distinct B.physical support B.apart Inv inv0 prepare

end PhysicalOrdinaryInput
end BHPT.SmallCore
