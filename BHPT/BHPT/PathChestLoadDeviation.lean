module
public import BHPT.PathChestPhysicalPacking
public import BHPT.PathCaseMenuVacancyTransfer
public import BHPT.PathCaseStarPayment

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.AtomPrep BHPT.Binary BHPT.Nibble NativeSplit WeightedSplit

variable {v g j K c d : Nat} {S : Fin j → AtomTemplate v g}
  {T : List (AtomChoice S)} {w : Fin T.length → Rat}
  {D μ τ h e E ε : Rat} {ω : BulkSite v g j → Bool}


private theorem change_denom (m a : Rat) (e0 : 0 ≤ e)
    (e1 : 0 < 1-e) (a1 : a ≤ 1)
    (r : m/(1+e) ≤ a ∧ a ≤ m/(1-e)) :
    Box (a-m) e := by
  have hh : 0 < 1+e := by grind
  have lo := Rat.mul_le_mul_of_nonneg_right r.1 (Rat.le_of_lt hh)
  have hi := Rat.mul_le_mul_of_nonneg_right r.2 (Rat.le_of_lt e1)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hh)] at lo
  rw [Rat.div_mul_cancel (Rat.ne_of_gt e1)] at hi
  have f := Rat.mul_le_mul_of_nonneg_right a1 e0
  exact ⟨by grind only,by grind only⟩

/-- Track all three differences explicitly: per-job normalization,
the common-reserve price, and the measured row error. -/
theorem load_deviation (m a z : Rat) (e0 : 0 ≤ e) (e1 : 0 < 1-e)
    (h0 : 0 ≤ h) (hp : 0 < 1-h) (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (r : m/(1+e) ≤ a ∧ a ≤ m/(1-e))
    (quote : Box ((1-h)*m-z) e) : Box ((1-a)-(1-z)) (h+2*e) := by
  have p := change_denom _ _ e0 e1 a1 r
  have p1 : Box (1-h) 1 := ⟨by grind, by grind⟩
  have x := p1.mul p
  have q := Rat.mul_le_mul_of_nonneg_left a1 h0
  have t := Rat.mul_nonneg h0 a0
  have m1 := x.1
  have m2 := x.2
  have n := quote.1
  have l := quote.2
  exact ⟨by grind only,by grind only⟩

theorem vacancy_bounds (T : List (AtomChoice S)) (w : Fin T.length → Rat)
    (w0 : ∀ i,0 ≤ w i) (x : BulkSite v g j)
    (a : baseLoad T w x ≤ 1) :
    0 ≤ 1-baseLoad T w x ∧ 1-baseLoad T w x ≤ 1 := by
  have p (A : List (Fin T.length)) : 0 ≤ (A.map w).sum := by
    induction A with
    | nil => exact Rat.le_refl
    | cons i L ih => rw [List.map_cons,List.sum_cons];exact Rat.add_nonneg (w0 _) ih
  have k : 0 ≤ baseLoad T w x := p _
  exact ⟨by grind,by grind⟩

end BHPT.PathCase.StageG
