module
public import BHPT.AtomPositionLaw
public import BHPT.NibblePadRankTests
public import BHPT.BinaryVacancies

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble Binary
variable {v g j : Nat} {S : Fin j→AtomTemplate v g}

theorem AtomRealization.exact_job {a : Fin j} (R : AtomRealization (S a)) (b : Fin j) :
    jobToken (v := v) (g := g) b∈R.footprint a ↔ b=a := by
  constructor
  · intro h
    rcases List.mem_cons.mp h with k|k
    · exact job_token_inj k
    · rcases List.mem_append.mp k with h|h
      · obtain ⟨e,_,eq⟩ := List.mem_map.mp h
        exact False.elim (job_physical_distinct b e eq.symm)
      · obtain ⟨x,_,eq⟩ := List.mem_map.mp h
        exact False.elim (job_slot_distinct b (S a).guest x eq.symm)
  · rintro rfl
    exact List.mem_cons_self ..

def jobCandidateIDs (T : List (AtomChoice S)) (a : Fin j) : List (Fin T.length) :=
  (List.finRange T.length).filter (fun f => decide (a=T[f.val].1))

def atomRawMass (T : List (AtomChoice S)) (a : Fin j) (w : Fin T.length→Rat) : Rat :=
  ((jobCandidateIDs T a).map w).sum

/-- Normalize each actual demanded-atom row separately. There is no
padding token in the denominator and no outer averaging over jobs. -/
def normalizedAtomWeight (T : List (AtomChoice S)) (w : Fin T.length→Rat) (f : Fin T.length) : Rat :=
  w f/atomRawMass T T[f.val].1 w

theorem normalized_atom_weight_nonneg (T : List (AtomChoice S)) (w : Fin T.length→Rat)
    (nonnegative : ∀ f,0≤w f) (rowPositive : ∀ a,0<atomRawMass T a w) (f : Fin T.length) :
    0≤normalizedAtomWeight T w f :=
  Rat.mul_nonneg (nonnegative f) (Rat.le_of_lt (Rat.inv_pos.mpr (rowPositive T[f.val].1)))

theorem normalized_atom_stock (T : List (AtomChoice S)) (w : Fin T.length→Rat)
    (rowPositive : ∀ a,0<atomRawMass T a w) (a : Fin j) :
    rowStock (initial (atomChoiceHypergraph T)) (jobToken a) (normalizedAtomWeight T w)=1 := by
  have E : tracked (initial (atomChoiceHypergraph T)) (jobToken (v := v) (g := g) a)=jobCandidateIDs T a := by
    rw [tracked_initial_support]
    apply List.filter_congr
    intro f _
    exact Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]
      exact T[f.val].2.exact_job a)
  unfold rowStock
  rw [E]
  have M (f : Fin T.length) (hf : f∈jobCandidateIDs T a) :
      normalizedAtomWeight T w f=(atomRawMass T a w)⁻¹*w f := by
    have r := of_decide_eq_true (List.mem_filter.mp hf).2
    unfold normalizedAtomWeight
    rw [←r,Rat.div_def,Rat.mul_comm]
  rw [List.map_congr_left M,rat_sum_map_scale]
  change (atomRawMass T a w)⁻¹*atomRawMass T a w=1
  exact Rat.inv_mul_cancel _ (Rat.ne_of_gt (rowPositive a))

theorem candidate_weight_le_of_atom_stock (T : List (AtomChoice S)) (w : Fin T.length→Rat)
    (w0 : ∀ f,0≤w f)
    (raw : ∀ a,0<atomRawMass T a w) (f : Fin T.length) :
    normalizedAtomWeight T w f≤1 := by
  let P := jobCandidateIDs T T[f.val].1
  have h : f∈P := List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true rfl⟩
  have e : w f≤atomRawMass T T[f.val].1 w := one_mem_le_sum P _ (fun f _ => w0 f) h
  have a := raw T[f.val].1
  have C := Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt (Rat.inv_pos.mpr a))
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt a)] at C
  exact C

def emptyAtomFactor (T : List (AtomChoice S)) (a : Fin j) : Factor (AtomResourceCount j v g) T.length :=
  {vacancyFactor (jobToken a) with ref := 0}

def atomVacancyTest (T : List (AtomChoice S)) (C : Fin j→Bool) :
    ProductTest (AtomResourceCount j v g) T.length :=
  ((List.finRange j).filter C).map (fun a => [emptyAtomFactor T a])

theorem atom_vacancy_prediction (T : List (AtomChoice S)) (w : Fin T.length→Rat)
    (rowPositive : ∀ a,0<atomRawMass T a w) (C : Fin j→Bool) :
    ∀ B∈atomVacancyTest T C,∀ f∈B,f.ref=originalObservation (atomChoiceHypergraph T)
      (normalizedAtomWeight T w) f := by
  intro B hB f hf
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hB
  have e : f=emptyAtomFactor T a := List.mem_singleton.mp hf
  subst f
  change 0=originalObservation (atomChoiceHypergraph T) (normalizedAtomWeight T w) (vacancyFactor (jobToken a))
  rw [vacancy_reference,normalized_atom_stock T w rowPositive]
  grind

theorem atom_vacancy_reference_zero (T : List (AtomChoice S)) (C : Fin j→Bool) :
    referenceTest (atomVacancyTest T C)=0 := by
  unfold referenceTest atomVacancyTest
  rw [List.map_map]
  have e : (referenceProduct ∘ (fun a : Fin j => [emptyAtomFactor T a]))=fun _ => (0:Rat) := by
    funext a
    simp [referenceProduct,emptyAtomFactor]
  rw [e,rat_sum_const,Rat.mul_zero]

theorem actual_atom_vacancy (T : List (AtomChoice S)) (A : State (atomChoiceHypergraph T)) (C : Fin j→Bool) :
    actualTest A (atomVacancyTest T C)=(count (uncoveredAtomJobs T A) C:Rat) := by
  have e : actualTest A (atomVacancyTest T C)=actualTest A (vacancyTests ((List.finRange j).filter C) jobToken) := by
    unfold actualTest atomVacancyTest vacancyTests
    simp only [List.map_map,Function.comp_def]
    rfl
  rw [e,vacancy_actual A ((List.finRange j).filter C) jobToken (fun f => T[f.val].1)
      (fun a f => T[f.val].2.exact_job a),vacancy_filtered_list]
  simp only [uncoveredAtomJobs,paidChoices,count,List.map_map,Function.comp_def]

/-- The mixed matching theorem's approximation of a unit-stock job
vacancy row is an exact count of jobs left over. The same row works
for all prescribed guest slices and for all attached-host slices. -/
theorem actual_atom_vacancy_bound (T : List (AtomChoice S)) (A : State (atomChoiceHypergraph T))
    (C : Fin j→Bool) (B : Rat)
    (hit : Box (actualTest A (atomVacancyTest T C)-referenceTest (atomVacancyTest T C)) B) :
    (count (uncoveredAtomJobs T A) C:Rat)≤B := by
  rw [actual_atom_vacancy,atom_vacancy_reference_zero] at hit
  simp only [Rat.sub_eq_add_neg,Rat.neg_zero,Rat.add_zero] at hit
  exact hit.2

end BHPT.AtomPrep
