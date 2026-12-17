module
public import BHPT.PathChestProbeCounts

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.AtomPrep BHPT.Binary BHPT.Nibble NativeSplit WeightedSplit

variable {v g j K c d : Nat} {S : Fin j → AtomTemplate v g}
  {T : List (AtomChoice S)} {w : Fin T.length → Rat}
  {D μ τ h e E ε : Rat} {ω : BulkSite v g j → Bool}

variable {ι : Type}

namespace Wire
variable {Y : List ι} {Z : List (Wire v g j ι)}

open BHPT.SmallCore


theorem other_mem (x y : Fin v) (E : List (Edge v)) :
    y∈others x E ↔ ∃ e∈E,(x=e.low ∧ y=e.high) ∨ (x=e.high ∧ y=e.low) := by
  rw [others,List.mem_filterMap]
  apply exists_congr
  intro e
  apply and_congr_right
  intro _
  by_cases p : x=e.low
  · simp [p,e.low_ne_high,eq_comm (a:=e.high)]
  by_cases q : x=e.high
  · simp [q,e.low_ne_high.symm,eq_comm (a:=e.low)]
  simp [p,q]

theorem other_nd (x : Fin v) (E : List (Edge v)) (u : E.Nodup) :
    (others x E).Nodup := by
  induction E with
  | nil => exact List.nodup_nil
  | cons e L ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp u
    have p (y : Fin v) (r : (x=e.low ∧ y=e.high) ∨ (x=e.high ∧ y=e.low)) :
        y∉others x L := by
      intro m
      have a : Graph.Adj ⟨L,nd⟩ x y := (other_mem _ _ _).mp m
      rcases r with r|r <;> rw [r.1,r.2] at a
      · have w := Graph.mem_edge_of_adj e.low_ne_high a
        rw [e.canonical_low_high] at w
        exact ne w
      · have w := Graph.mem_edge_of_adj e.low_ne_high.symm a
        rw [e.canonical_high_low] at w
        exact ne w
    have k := ih nd
    unfold others
    rw [List.filterMap_cons]
    by_cases a : x=e.low
    · rw [ite_eq_left a]
      exact List.nodup_cons.mpr ⟨p _ (.inl ⟨a,rfl⟩),k⟩
    rw [ite_eq_right a]
    by_cases b : x=e.high
    · rw [ite_eq_left b]
      exact List.nodup_cons.mpr ⟨p _ (.inr ⟨b,rfl⟩),k⟩
    rw [ite_eq_right b]
    exact k

end Wire


end BHPT.PathCase.StageG
