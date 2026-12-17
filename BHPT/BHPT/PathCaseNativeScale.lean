module
public import BHPT.PathCaseNativePayment

@[expose] public section

namespace BHPT.PathCase.NativeSplit
open BHPT.AtomPrep BHPT.Binary BHPT.Coins BHPT.Nibble BHPT.PathCase.WeightedSplit BHPT.AtomPrep.PinMerge
variable {v g j : Nat} {S : Fin j→AtomTemplate v g}
variable (T : List (AtomChoice S)) (w : Fin T.length→Rat)

theorem measured_prices_at {K c : Nat} {D μ : Rat} (R : BulkPressures T w K c D μ)
    (unit : ∀ a,atomRawMass T a w=1) (p E ε X : Rat)
    (pRange : 0≤p ∧ p≤1) (p0 : ∀ b,0<matchingBit p b)
    (E0 : 0≤E) (ε0 : 0<ε) (X0 : 0≤X)
    (Q : Nat) (Xlim : 8*R.price≤X/(Q:Rat))
    (amp : ∀ b r,r≤2*K+1 → ((matchingBit p b)^r)⁻¹≤E)
    (K0 : Nat) (big : rawCutoff K0 ε (exposure (E*X) (E*1) (2*K+1))≤Q)
    (many : (prelist v g j).length≤Q^K0) :
    ∃ ω∈outcomes (List.finRange (AtomResourceCount j v g)),
      (∀ a b,Box (atomRawMass (table T ω b) a (rawWeight T w ω p b)-1) ε) ∧
      ∀ x,(∀ a,x≠jobToken a) → ω x=true →
      Box (p*rowStock (initial (atomChoiceHypergraph (table T ω true))) x
        (rawWeight T w ω p true)-baseLoad T w x) ε := by
  obtain ⟨ω,ho,H⟩ := sample_rows (support T) w R.nonnegative Q K0 (2*K+1) p X 1 E ε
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


theorem pair_at_sample {K c : Nat} {D μ : Rat} (R : BulkPressures T w K c D μ)
    (Q : Nat) (Q0 : 0<Q) (scale : (c+1)*Q≤v) :
    8*R.price ≤ 8*((K:Rat)+(K:Rat)*K+2*(K:Rat)*K*K)*(D/μ)/(Q:Rat) := by
  have q0 : 0<(Q:Rat) := Rat.natCast_pos.mpr Q0
  have v0 : 0<(v:Rat) := Rat.natCast_pos.mpr R.order
  have b : (((c+1:Nat):Rat))*(Q:Rat)≤(v:Rat) := by
    simpa only [Rat.natCast_mul] using Rat.natCast_le_natCast.mpr scale
  have qv : (Q:Rat)≤(v:Rat) := Rat.natCast_le_natCast.mpr (Nat.le_trans
    (by have z : 1≤c+1 := Nat.succ_pos _; simpa only [Nat.one_mul] using Nat.mul_le_mul_right Q z) scale)
  have e := bulk_price_scaled R.order K c (D/μ)
  change R.price*(v:Rat)=_ at e
  apply Rat.le_of_mul_le_mul_right _ q0
  rw [Rat.div_mul_cancel (Rat.ne_of_gt q0)]
  apply Rat.le_of_mul_le_mul_right _ v0
  have k0 : 0≤(K:Rat) := Rat.natCast_nonneg
  let x := (K:Rat)
  let m := D/μ
  have q1 : (((c+1:Nat):Rat))*(Q:Rat)*x*m≤(v:Rat)*x*m :=
    Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right b k0) R.scale
  have q2 : (Q:Rat)*x*x*m≤(v:Rat)*x*x*m :=
    Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_right qv k0) k0) R.scale
  have nq : 0≤2*x*x*x*m := Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) k0) k0) k0) R.scale
  have q3 : (Q:Rat)*2*x*x*x*m≤(v:Rat)*2*x*x*x*m := by
    have h := Rat.mul_le_mul_of_nonneg_right qv nq
    grind
  have H := rat_add_le (rat_add_le q1 q2) q3
  have e0 : (8*R.price*(Q:Rat))*(v:Rat)=
      8*((((c+1:Nat):Rat))*(Q:Rat)*x*m+(Q:Rat)*x*x*m+(Q:Rat)*2*x*x*x*m) := by
    rw [show 8*R.price*(Q:Rat)*(v:Rat)=8*(Q:Rat)*(R.price*(v:Rat)) by grind,e]
    simp only [Rat.natCast_add,Rat.natCast_ofNat]
    dsimp [x,m]
    grind
  have e1 : ((8*(x+x*x+2*x*x*x)*m)*(v:Rat))=
      8*((v:Rat)*x*m+(v:Rat)*x*x*m+(v:Rat)*2*x*x*x*m) := by grind
  change 8*R.price*(Q:Rat)*(v:Rat)≤8*(x+x*x+2*x*x*x)*m*(v:Rat)
  rw [e0,e1]
  exact Rat.mul_le_mul_of_nonneg_left H (by decide)

theorem sample_pair_room (v c : Nat) (v16 : 16≤v) (cap : c+1≤sampleScale v ^ 2) :
    (c+1)*sampleScale v≤v := by
  have Q0 := sample_scale_pos v
  refine Nat.le_trans (Nat.mul_le_mul_right _ cap) ?_
  rw [←Nat.pow_succ]
  exact Nat.le_trans (Nat.pow_le_pow_right Q0 (by decide : 3≤4))
    (sample_scale_fourth _ (by omega))

theorem realize_from_menu_at {T : List (AtomChoice S)} {w : Fin T.length→Rat}
    {K c : Nat} {D μ : Rat} (R : BulkPressures T w K c D μ)
    (unit : ∀ a,atomRawMass T a w=1) (τ h e E X ε : Rat)
    (τ0 : 0<τ) (τ1 : τ≤1) (h0 : 0≤h) (e0 : 0<e)
    (hc : h≤τ/8) (ec : e≤τ/8) (E0 : 0≤E) (X0 : 0≤X) (ε0 : 0<ε)
    (pos : ∀ b,0<matchingBit (1-h) b)
    (amp : ∀ b r,r≤2*K+1 → ((matchingBit (1-h) b)^r)⁻¹≤E)
    (slack : ∀ x,(∀ a,x≠jobToken a) → baseLoad T w x≤1-τ)
    (Samp : Nat) (price : 8*R.price≤X/(Samp:Rat))
    (degree : ∀ t∈T,∀ x,count t.2.edges (fun a => backupTouches a x)≤
      (if x∈t.2.slots then K+1 else 0)+(if x∈backupFixed (S:=S) t.1 then 2 else 0))
    (K0 d k : Nat) (dp : 1≤d)
    (split : rawCutoff K0 e (exposure (E*X) (E*1) (2*K+1))≤Samp)
    (rows : (prelist v g j).length≤Samp^K0) (cap : c*v.log2^3≤v)
    (big : bulkVacancyCutoff K d k (D*E) (1-e) (D*E) (1-e) ε≤v)
    (tests : List (BulkVacancy S)) (bound : ∀ W∈tests,W.Bound d) (many : tests.length≤v^k) :
    ∃ ω,∃ P : PaidOrdinaryAtoms S,P.choices⊆T ∧
      ∀ W∈tests,Box (W.actual P.choices-
        W.mean (table T ω true) (normalizedAtomWeight (table T ω true) (rawWeight T w ω (1-h) true)))
        (ε*(v:Rat)) := by
  have pc := reserve_ordinary_room τ h e τ0 τ1 h0 (Rat.le_of_lt e0) hc ec
  have pRange : 0≤(1-h:Rat) ∧ 1-h≤1 := ⟨Rat.le_of_lt pc.2.1,by grind⟩
  obtain ⟨ω,hω,B,Q⟩ := measured_prices_at T w R unit (1-h) E e X pRange pos E0 e0 X0 Samp price amp K0 split rows
  obtain ⟨pressure,⟨reserve⟩⟩ := after_sampling R τ h e E τ0 τ1 h0 (Rat.le_of_lt e0) hc ec E0 pos amp
    slack ω B Q degree
  obtain ⟨A,P,tested⟩ := realize_vacancy_tables (T:=table T ω true)
    K d k (D*E) (1-e) (D*E) (1-e) ε dp (Rat.mul_nonneg R.constant E0) pc.1 ε0 big cap
    pressure tests bound many (table T ω false) reserve
  exact ⟨ω,P.paid,all_paid_from_split P,tested⟩


end BHPT.PathCase.NativeSplit
