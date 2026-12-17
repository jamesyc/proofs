module
public import BHPT.AtomTupleCredit

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble Binary
variable {v g j : Nat} {S : Fin j→AtomTemplate v g}

theorem atom_tracked_jobs_exact (T : List (AtomChoice S)) (a : Fin j) :
    tracked (initial (atomChoiceHypergraph T)) (jobToken (v := v) (g := g) a)=jobCandidateIDs T a := by
  rw [tracked_initial_support]
  apply List.filter_congr
  intro f _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact T[f.val].2.exact_job a

private theorem atom_raw_row_contains_choice (T : List (AtomChoice S)) (a : Fin j) (w : Fin T.length→Rat)
    (positive : 0<atomRawMass T a w) : Nonempty (AtomRealization (S a)) := by
  have good : jobCandidateIDs T a≠[] := by
    intro e
    simp [atomRawMass,e] at positive
  obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil _ good
  have eq : a=T[f.val].1 := of_decide_eq_true (List.mem_filter.mp hf).2
  exact ⟨eq.symm ▸ T[f.val].2⟩

noncomputable def candidateAtJob (T : List (AtomChoice S)) (a : Fin j) (w : Fin T.length→Rat)
    (positive : 0<atomRawMass T a w) (f : Fin T.length) : AtomRealization (S a) :=
  if e : T[f.val].1=a then e ▸ T[f.val].2
  else Classical.choice (atom_raw_row_contains_choice T a w positive)

theorem candidate_at_job_exact (T : List (AtomChoice S)) (a : Fin j) (w : Fin T.length→Rat)
    (positive : 0<atomRawMass T a w) {f : Fin T.length} (hf : f∈jobCandidateIDs T a) :
    T[f.val]=(⟨a,candidateAtJob T a w positive f⟩ : AtomChoice S) := by
  have E : T[f.val].1=a := (of_decide_eq_true (List.mem_filter.mp hf).2).symm
  unfold candidateAtJob
  rw [dite_eq_left E]
  generalize T[f.val]=x at E ⊢
  obtain ⟨b,R⟩ := x
  change b=a at E
  subst b
  rfl

theorem tuple_power_credit {v d r : Nat} (v0 : 0<v) (rd : r≤d) (C A : Rat)
    (small : ((v^d:Nat):Rat)*C≤A) : ((v^(d-r):Nat):Rat)*C≤A/((v^r:Nat):Rat) := by
  have t : 0<((v^r:Nat):Rat) := Rat.natCast_pos.mpr (Nat.pow_pos v0)
  have E : ((v^d:Nat):Rat)=((v^(d-r):Nat):Rat)*((v^r:Nat):Rat) := by
    conv => lhs; rw [show d=(d-r)+r by omega,Nat.pow_add,Rat.natCast_mul]
  rw [E] at small
  have c := Rat.mul_le_mul_of_nonneg_right small (Rat.le_of_lt (Rat.inv_pos.mpr t))
  have a := Rat.mul_inv_cancel _ (Rat.ne_of_gt t)
  show _≤A*((v^r:Nat):Rat)⁻¹
  grind

theorem normalized_tuple_upper (T : List (AtomChoice S)) (a : Fin j) (w : Fin T.length→Rat)
    (w0 : ∀ f,0≤w f) (L μ : Rat) (μ0 : 0<μ) (stock : μ≤atomRawMass T a w)
    (h : ∀ f∈jobCandidateIDs T a, ((v^(S a).free:Nat):Rat)*w f≤L)
    (f : Fin T.length) (hf : f∈jobCandidateIDs T a) :
    ((v^(S a).free:Nat):Rat)*normalizedAtomWeight T w f≤L/μ := by
  have eq : a=T[f.val].1 := of_decide_eq_true (List.mem_filter.mp hf).2
  have step := div_le_of_denominator (w0 f) μ0 stock
  have e := Rat.mul_le_mul_of_nonneg_left step (show 0≤((v^(S a).free:Nat):Rat) from Rat.natCast_nonneg)
  have lim := Rat.mul_le_mul_of_nonneg_right (h f hf) (Rat.le_of_lt (Rat.inv_pos.mpr μ0))
  unfold normalizedAtomWeight
  rw [←eq]
  exact Rat.le_trans e (by simpa only [Rat.div_def,Rat.mul_assoc] using lim)

private theorem normalize_candidate_point_bound (T : List (AtomChoice S)) (a : Fin j) (w : Fin T.length→Rat)
    (w0 : ∀ f,0≤w f) (L μ : Rat) (μ0 : 0<μ) (stock : μ≤atomRawMass T a w)
    (h : ∀ f∈jobCandidateIDs T a,((v^(S a).free:Nat):Rat)*w f≤L)
    (v0 : 0<v) (f : Fin T.length) (hf : f∈jobCandidateIDs T a) :
    normalizedAtomWeight T w f≤(L/μ)/((v^(S a).free:Nat):Rat) := by
  have e := tuple_power_credit v0 (Nat.le_refl (S a).free) _
    (L/μ) (normalized_tuple_upper T a w w0 L μ μ0 stock h f hf)
  simpa only [Nat.sub_self,Nat.pow_zero,Rat.natCast_ofNat,Rat.one_mul] using e

/-- Exact point and pair laws of the native, normalized candidate
row. Upper pointwise weights and the lower total raw mass are the
only analytical inputs. Two prescribed free roles cost two full
powers of host order, without assuming independent used labels. -/
noncomputable def normalized_position_law (T : List (AtomChoice S)) (a : Fin j)
    (t : T.Nodup) (w : Fin T.length→Rat) (w0 : ∀ f,0≤w f)
    (L μ : Rat) (L0 : 0≤L) (μ0 : 0<μ) (stock : ∀ b,μ≤atomRawMass T b w)
    (v0 : 0<v) (point : ∀ f∈jobCandidateIDs T a,((v^(S a).free:Nat):Rat)*w f≤L) :
    AtomPositionLaw T a ((L/μ)/(v:Rat)) ((L/μ)/((v*v:Nat):Rat)) := by
  have rows (b : Fin j) : 0<atomRawMass T b w := by have m := stock b; grind
  let R := candidateAtJob T a w (rows a)
  let ids := jobCandidateIDs T a
  let p := normalizedAtomWeight T w
  let C := (L/μ)/((v^(S a).free:Nat):Rat)
  have C0 : 0≤C := Rat.mul_nonneg (Rat.mul_nonneg L0 (Rat.le_of_lt (Rat.inv_pos.mpr μ0)))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pow_pos v0))))
  have shape : ∀ f∈ids,T[f.val]=(⟨a,R f⟩ : AtomChoice S) :=
    fun f h => candidate_at_job_exact T a w (rows a) h
  have cap : ∀ f∈ids,p f≤C := normalize_candidate_point_bound T a w w0 L μ μ0 (stock a) point v0
  have mass : (ids.map p).sum=1 := by
    have z := normalized_atom_stock T w rows a
    rw [rowStock,atom_tracked_jobs_exact] at z
    exact z
  have Nd : ids.Nodup := (List.nodup_finRange _).filter _
  have fullC : ((v^(S a).free:Nat):Rat)*C≤L/μ := by
    have e : 0<((v^(S a).free:Nat):Rat) := Rat.natCast_pos.mpr (Nat.pow_pos v0)
    have q := Rat.div_mul_cancel (a := L/μ) (Rat.ne_of_gt e)
    rw [Rat.mul_comm] at q
    rw [q]
    exact Rat.le_refl
  refine ⟨ids,p,R,shape,fun f _ => normalized_atom_weight_nonneg T w w0 rows f,mass,?_,?_⟩
  · intro x z
    have b := actual_tuple_one_credit T a ids R Nd t shape p C C0 cap x z
    have e := tuple_power_credit v0 (Nat.succ_le_of_lt (Nat.zero_lt_of_lt x.isLt)) C (L/μ) fullC
    exact Rat.le_trans b (by simpa only [Nat.pow_one] using e)
  · intro x y ne z z'
    have b := actual_tuple_two_credit T a ids R Nd t shape p C C0 cap x y ne z z'
    have short : 2≤(S a).free := by
      have U := x.isLt
      have V := y.isLt
      have H : x.val≠y.val := fun eq => ne (Fin.ext eq)
      omega
    have e := tuple_power_credit v0 short C (L/μ) fullC
    exact Rat.le_trans b (by simpa only [Nat.pow_two] using e)

end BHPT.AtomPrep
