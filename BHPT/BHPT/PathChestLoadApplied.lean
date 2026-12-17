module
public import BHPT.PathChestLoadTransfer

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.AtomPrep BHPT.Binary BHPT.Nibble NativeSplit WeightedSplit

variable {v g j K c d : Nat} {S : Fin j → AtomTemplate v g}
  {T : List (AtomChoice S)} {w : Fin T.length → Rat}
  {D μ τ h e E ε : Rat} {ω : BulkSite v g j → Bool}

namespace TapePrice

variable (a : TapePrice T w h e ω)
include a


theorem narrow_job (i : Fin j) :
    1-e ≤ atomRawMass (table T ω true) i (rawWeight T w ω (1-h) true) ∧
      atomRawMass (table T ω true) i (rawWeight T w ω (1-h) true) ≤ 1+e := by
  have p := (a.measured i).1
  have q := (a.measured i).2
  exact ⟨by grind,by grind⟩

theorem paid_job (i : Fin j) :
    0 < atomRawMass (table T ω true) i (rawWeight T w ω (1-h) true) :=
  by have := a.narrow; have := (a.narrow_job i).1; grind

theorem units (x : BulkSite v g j) :
    (0 ≤ atTape T w h ω x ∧ atTape T w h ω x ≤ 1) ∧
    (0 ≤ remain T w x ∧ remain T w x ≤ 1) :=
  ⟨vacancy_bounds _ _ (normalized_atom_weight_nonneg _ _ a.raw0 a.paid_job) x (a.cap x),
    vacancy_bounds T w a.positive x (a.base x)⟩

theorem local_drift (x : BulkSite v g j) (on : ω x=true) :
    Box (atTape T w h ω x - remain T w x) (h+2*e) := by
  by_cases r : ∃ i,x=jobToken i
  · obtain ⟨i,rfl⟩ := r
    have p := normalized_atom_stock T w
      (fun z => by rw [a.unit];decide) i
    rw [unit_normalization T w a.unit] at p
    rw [atTape,remain,remain,baseLoad,baseLoad,p,normalized_atom_stock _ _ a.paid_job]
    have := a.h0
    have := a.e0
    exact ⟨by grind,by grind⟩
  have u := (a.units x).1.2
  unfold atTape remain at u
  exact load_deviation _ _ _ a.e0 a.narrow a.h0 a.ordinary
    (by grind) (a.cap x)
    (row_normalize_bounds _ _ a.raw0 (1-e) (1+e) a.narrow a.narrow_job x)
    (a.live x (fun i he => r ⟨i,he⟩) on)

end TapePrice

end BHPT.PathCase.StageG
