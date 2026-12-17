module
public import BHPT.PathCaseNativeSplit
public import BHPT.AtomBulkFinishVacancyPaid

@[expose] public section

/-! Simultaneous reserve/ordinary preparation from a true unit-mass
unthinned path table. The weighted incidence hypotheses for its coin
tape are consequences of its actual pressure and pair-support cap,
not independent concentration axioms for the retabled assignment. -/
namespace BHPT.PathCase.NativeSplit
open BHPT.AtomPrep BHPT.Binary BHPT.Coins BHPT.Nibble BHPT.PathCase.WeightedSplit

variable {v g j : Nat} {S : Fin j→AtomTemplate v g}
variable (T : List (AtomChoice S)) (w : Fin T.length→Rat)

abbrev RowID (v g j : Nat) := (Fin j×Bool) ⊕ BulkSite v g j

def prelist (v g j : Nat) : List (RowID v g j) :=
  (List.finRange j).flatMap (fun a => [.inl (a,true),.inl (a,false)]) ++
    (List.finRange (AtomResourceCount j v g)).map Sum.inr

@[simp] theorem row_mem (x : RowID v g j) : x∈prelist v g j := by
  cases x with
  | inl x =>
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨x.1,List.mem_finRange _,
      by obtain ⟨a,b⟩ := x; cases b <;> simp⟩)
  | inr x => exact List.mem_append_right _ (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩)

def nativeRow (x : RowID v g j) : WeightedSplit.Row (BulkSite v g j) (Fin T.length) :=
  match x with
  | .inl (a,b) => ⟨b,jobCandidateIDs T a,none⟩
  | .inr x => ⟨true,locate T (uses x),some x⟩

def baseLoad (x : BulkSite v g j) : Rat :=
  rowStock (initial (atomChoiceHypergraph T)) x w

theorem mean_retained (x : BulkSite v g j) : ((locate T (uses x)).map w).sum=baseLoad T w x := by
  rw [baseLoad,rowStock,tracked_initial_support]
  rfl

private theorem invOne : (1:Rat)⁻¹=1 := by
  have q := Rat.inv_mul_cancel (1:Rat) (by decide)
  rwa [Rat.mul_one] at q

theorem unit_normalization (unit : ∀ a,atomRawMass T a w=1) : normalizedAtomWeight T w=w := by
  funext f
  rw [normalizedAtomWeight,unit,Rat.div_def,invOne,Rat.mul_one]

private theorem omit_missing (L : List (BulkSite v g j)) (a : BulkSite v g j) :
    a∉omitSite L (some a) := by
  intro x
  exact (SmallCore.Hall.mem_without.mp x).2 (by simp)

theorem row_pair_bound {K c : Nat} {D μ : Rat} (R : BulkPressures T w K c D μ)
    (unit : ∀ a,atomRawMass T a w=1) (u : RowID v g j) (x : BulkSite v g j) :
    ((((nativeRow T u).choices.filter fun f =>
      decide (x∈omitSite (support T f) (nativeRow T u).ignore)).map w).sum)≤8*R.price := by
  classical
  let Q := (nativeRow T u).choices.filter fun f =>
    decide (x∈omitSite (support T f) (nativeRow T u).ignore)
  let y := Sum.elim (fun a => jobToken a.1) id u
  have qND : Q.Nodup := by
    cases u with
    | inl a =>
      exact ((List.nodup_finRange _).filter _).filter _
    | inr r =>
      exact ((List.nodup_finRange _).filter _).filter _
  have seen (f : Fin T.length) (m : f∈Q) : x≠y ∧ bulkUses T x f ∧ bulkUses T y f := by
    have e := List.mem_filter.mp m
    have h : x∈omitSite (support T f) (nativeRow T u).ignore := of_decide_eq_true e.2
    have h1 := (support_contains T).mp (omit_subset _ _ h)
    refine ⟨?_,h1.1,?_⟩
    · cases u with
      | inl a =>
        have p : a.1=T[f.val].1 := of_decide_eq_true (List.mem_filter.mp e.1).2
        change x≠jobToken a.1
        rw [p]
        exact h1.2
      | inr a =>
        change x≠a
        intro eq
        subst x
        exact omit_missing _ _ h
    · cases u with
      | inl a =>
        exact bulkJob.mpr (of_decide_eq_true (List.mem_filter.mp e.1).2)
      | inr a =>
        have p : uses a (T.get f)=true := (List.mem_filter.mp e.1).2
        have e' : a∈(T.get f).2.footprint (T.get f).1 := of_decide_eq_true p
        exact e'
  have e := R.pairEvent (fun f => f∈Q) x y seen
  rw [show bulkMass T w (fun f => f∈Q)=
      (((List.finRange T.length).filter fun f => decide (f∈Q)).map w).sum by
        unfold bulkMass eventMass
        rw [unit_normalization T w unit,sum_filter_as_ite]
        apply congrArg List.sum
        apply List.map_congr_left
        intro a _
        by_cases aQ : a∈Q <;> simp [aQ]] at e
  have per : ((List.finRange T.length).filter fun f => decide (f∈Q)).Perm Q :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) qND).mpr
      (fun x => by simp)
  rw [rat_sum_perm per w] at e
  exact e

theorem support_rank {K : Nat} (rank : ∀ a,(S a).free≤K) (f : Fin T.length) :
    (support T f).length≤2*K+1 := by
  have h := (T.get f).2.footprint_rank (T.get f).1
  change (((T.get f).2.footprint (T.get f).1).tail).length≤_
  simp only [AtomRealization.footprint,List.tail_cons,List.length_cons] at h ⊢
  have a := rank (T.get f).1
  omega

theorem fit_points {K : Nat} {D μ : Rat} (R : BulkPoints T w K D μ)
    (ω : BulkSite v g j→Bool) (p e : Rat) (b : Bool) (E : Rat)
    (positive : 0<matchingBit p b) (amp : ∀ r,r≤2*K+1 → ((matchingBit p b)^r)⁻¹≤E)
    (e1 : 0<1-e) (stock : ∀ a,1-e≤atomRawMass (table T ω b) a (rawWeight T w ω p b)) :
    BulkPoints (table T ω b) (rawWeight T w ω p b) K (D*E) (1-e) := by
  have E0 : 0≤E := Rat.le_trans (by decide : (0:Rat)≤(1:Rat)) (by
    simpa only [Rat.pow_zero,invOne] using amp 0 (Nat.zero_le _))
  refine ⟨R.order,Rat.mul_nonneg R.constant E0,e1,table_nodup T R.nd ω b,
    raw_nonneg T w R.nonnegative ω p b positive,stock,R.rank,?_⟩
  intro a f m
  let z := sourceAt T ω b f
  have e : a=(T.get z).1 := by
    have h := of_decide_eq_true (List.mem_filter.mp m).2
    change a=((table T ω b).get f).1 at h
    rw [table_at] at h
    exact h
  have zm : z∈jobCandidateIDs T a := List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true e⟩
  have u := R.point a z zm
  change ((v^(S a).free:Nat):Rat)*(w z / (matchingBit p b)^(support T z).length)≤D*E
  rw [Rat.div_def,←Rat.mul_assoc]
  exact TerminalMoments.rat_mul_le_pair u (amp _ (support_rank T R.rank z))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos positive))) R.constant

theorem measured_prices {K c : Nat} {D μ : Rat} (R : BulkPressures T w K c D μ)
    (unit : ∀ a,atomRawMass T a w=1) (p E ε X : Rat)
    (pRange : 0≤p ∧ p≤1) (p0 : ∀ b,0<matchingBit p b)
    (E0 : 0≤E) (ε0 : 0<ε) (X0 : 0≤X)
    (Xlim : 8*R.price≤X/(v:Rat))
    (amp : ∀ b r,r≤2*K+1 → ((matchingBit p b)^r)⁻¹≤E)
    (K0 : Nat) (big : rawCutoff K0 ε (exposure (E*X) (E*1) (2*K+1))≤v)
    (many : (prelist v g j).length≤v^K0) :
    ∃ ω∈outcomes (List.finRange (AtomResourceCount j v g)),
      (∀ a b,Box (atomRawMass (table T ω b) a (rawWeight T w ω p b)-1) ε) ∧
      ∀ x,(∀ a,x≠jobToken a) → ω x=true →
      Box (p*rowStock (initial (atomChoiceHypergraph (table T ω true))) x
        (rawWeight T w ω p true)-baseLoad T w x) ε := by
  obtain ⟨ω,ho,H⟩ := sample_rows (support T) w R.nonnegative v K0 (2*K+1) p X 1 E ε
    pRange p0 X0 (by decide) E0 ε0 amp big (List.finRange (AtomResourceCount j v g))
    (prelist v g j) (nativeRow T) (List.nodup_finRange _) (support_nd T)
    (fun f _ _ => List.mem_finRange _) (support_rank T R.rank) many (by
      intro x _
      cases x with
      | inl a =>
        change atomRawMass T a.1 w≤1
        rw [unit]
        exact Rat.le_refl
      | inr x =>
        rw [nativeRow,mean_retained,baseLoad,←unit_normalization T w unit]
        exact R.degree x) (by
      intro t _ a _
      exact Rat.le_trans (row_pair_bound T w R unit t a) Xlim)
  refine ⟨ω,ho,?_,?_⟩
  · intro a b
    have e := H (.inl (a,b)) (row_mem _)
    change -ε<score (terms (support T) w R.nonnegative p ⟨b,jobCandidateIDs T a,none⟩ p0) ω-
      atomRawMass T a w ∧
       score (terms (support T) w R.nonnegative p ⟨b,jobCandidateIDs T a,none⟩ p0) ω-
      atomRawMass T a w<ε at e
    rw [←raw_job_mass T w R.nonnegative,unit] at e
    exact ⟨Rat.le_of_lt e.1,Rat.le_of_lt e.2⟩
  · intro x xj on
    have e := H (.inr x) (row_mem _)
    rw [nativeRow,mean_retained] at e
    have p := stock_color T w R.nonnegative ω p true p0 x xj
    rw [ite_eq_left on] at p
    change _ * _ = score (terms (support T) w R.nonnegative _ ⟨true,locate T (uses x),some x⟩ p0) ω at p
    rw [←p] at e
    exact ⟨Rat.le_of_lt e.1,Rat.le_of_lt e.2⟩

end BHPT.PathCase.NativeSplit
