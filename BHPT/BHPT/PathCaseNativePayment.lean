module
public import BHPT.PathCaseNativeLaunch
public import BHPT.PathCaseSignedVacancy

@[expose] public section

/-! The same measured reserve tape funds an actual ordinary matching
and its repairs; each signed witness is read on that single paid
ledger. In particular the originally admitted path candidates stay
legal after both stages. -/
namespace BHPT.PathCase.NativeSplit
open BHPT.AtomPrep BHPT.Binary BHPT.Coins BHPT.Nibble BHPT.PathCase.WeightedSplit

variable {v g j : Nat} {S : Fin j→AtomTemplate v g}

theorem after_sampling {T : List (AtomChoice S)} {w : Fin T.length→Rat}
    {K c : Nat} {D μ : Rat} (R : BulkPressures T w K c D μ)
    (τ h e E : Rat) (τ0 : 0<τ) (τ1 : τ≤1) (h0 : 0≤h) (e0 : 0≤e)
    (hc : h≤τ/8) (ec : e≤τ/8) (_E0 : 0≤E)
    (pos : ∀ b,0<matchingBit (1-h) b)
    (amp : ∀ b r,r≤2*K+1 → ((matchingBit (1-h) b)^r)⁻¹≤E)
    (slack : ∀ x,(∀ a,x≠jobToken a) → baseLoad T w x≤1-τ)
    (ω : BulkSite v g j→Bool)
    (jobs : ∀ a b,Box (atomRawMass (table T ω b) a (rawWeight T w ω (1-h) b)-1) e)
    (units : ∀ x,(∀ a,x≠jobToken a) → ω x=true →
      Box ((1-h)*rowStock (initial (atomChoiceHypergraph (table T ω true))) x
        (rawWeight T w ω (1-h) true)-baseLoad T w x) e)
    (degree : ∀ t∈T,∀ x,count t.2.edges (fun a => backupTouches a x)≤
      (if x∈t.2.slots then K+1 else 0)+(if x∈backupFixed (S:=S) t.1 then 2 else 0)) :
    BulkPressures (table T ω true) (rawWeight T w ω (1-h) true) K c (D*E) (1-e) ∧
      Nonempty (BulkReserve (table T ω true) (table T ω false) K (D*E) (1-e)) := by
  have pc := reserve_ordinary_room τ h e τ0 τ1 h0 e0 hc ec
  have low (a : Fin j) (b : Bool) :
      1-e≤atomRawMass (table T ω b) a (rawWeight T w ω (1-h) b) := by
    have e := (jobs a b).1
    grind
  have high (a : Fin j) (b : Bool) :
      atomRawMass (table T ω b) a (rawWeight T w ω (1-h) b)≤1+e := by
    have e := (jobs a b).2
    grind
  have fT := fit_points T w R.toBulkPoints ω (1-h) e true E (pos true) (amp true) pc.1
    (fun a => low a true)
  have fU := fit_points T w R.toBulkPoints ω (1-h) e false E (pos false) (amp false) pc.1
    (fun a => low a false)
  refine ⟨pressured _ _ K c _ _ fT τ h e τ0 τ1 h0 e0 hc ec
    (fun a => ⟨low a true,high a true⟩) ?_ R.attached R.incident R.fixed R.guests R.boundary,
    ⟨fittedReserve T w R.nonnegative ω (1-h) K _ _ (pos false) R.nd fU.stock fU.point R.fixed R.incident degree⟩⟩
  intro x xj
  let mass := rowStock (initial (atomChoiceHypergraph (table T ω true))) x (rawWeight T w ω (1-h) true)
  by_cases live : ω x=true
  · have s := slack x xj
    have d := (units x xj live).2
    have v : mass*(1-h)≤1-τ+e := by change (1-h)*mass-baseLoad T w x≤e at d; grind
    apply Rat.le_of_mul_le_mul_right _ pc.2.1
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt pc.2.1)]
  · have f := stock_color T w R.nonnegative ω (1-h) true pos x xj
    rw [ite_eq_right live] at f
    change (matchingBit (1-h) true)*mass=0 at f
    have p : matchingBit (1-h) true=1-h := rfl
    have z : mass=0 := by rw [p] at f; grind
    have hq : 0≤1-τ+e := by grind
    change mass≤_
    rw [z]
    exact Rat.mul_nonneg hq (Rat.le_of_lt (Rat.inv_pos.mpr pc.2.1))

theorem all_paid_from_split {T : List (AtomChoice S)} {ω : BulkSite v g j→Bool}
    {A : State (atomChoiceHypergraph (table T ω true))} {M : Nat}
    (P : BulkReceipt (table T ω true) (table T ω false) A M) : P.paid.choices⊆T := by
  intro a ha
  rw [P.exactChoices,List.mem_append] at ha
  rcases ha with ha|ha
  · exact table_origin T ω true (bulk_paid_from_table _ _ ha)
  · exact table_origin T ω false (P.fromReserve ha)

theorem realize_from_menu {T : List (AtomChoice S)} {w : Fin T.length→Rat}
    {K c : Nat} {D μ : Rat} (R : BulkPressures T w K c D μ)
    (unit : ∀ a,atomRawMass T a w=1) (τ h e E X ε : Rat)
    (τ0 : 0<τ) (τ1 : τ≤1) (h0 : 0≤h) (e0 : 0<e)
    (hc : h≤τ/8) (ec : e≤τ/8) (E0 : 0≤E) (X0 : 0≤X) (ε0 : 0<ε)
    (pos : ∀ b,0<matchingBit (1-h) b)
    (amp : ∀ b r,r≤2*K+1 → ((matchingBit (1-h) b)^r)⁻¹≤E)
    (slack : ∀ x,(∀ a,x≠jobToken a) → baseLoad T w x≤1-τ)
    (price : 8*R.price≤X/(v:Rat))
    (degree : ∀ t∈T,∀ x,count t.2.edges (fun a => backupTouches a x)≤
      (if x∈t.2.slots then K+1 else 0)+(if x∈backupFixed (S:=S) t.1 then 2 else 0))
    (K0 d k : Nat) (dp : 1≤d)
    (split : rawCutoff K0 e (exposure (E*X) (E*1) (2*K+1))≤v)
    (rows : (prelist v g j).length≤v^K0) (cap : c*v.log2^3≤v)
    (big : bulkVacancyCutoff K d k (D*E) (1-e) (D*E) (1-e) ε≤v)
    (tests : List (BulkVacancy S)) (bound : ∀ W∈tests,W.Bound d) (many : tests.length≤v^k) :
    ∃ ω,∃ P : PaidOrdinaryAtoms S,P.choices⊆T ∧
      ∀ W∈tests,Box (W.actual P.choices-
        W.mean (table T ω true) (normalizedAtomWeight (table T ω true) (rawWeight T w ω (1-h) true)))
        (ε*(v:Rat)) := by
  have pc := reserve_ordinary_room τ h e τ0 τ1 h0 (Rat.le_of_lt e0) hc ec
  have pRange : 0≤(1-h:Rat) ∧ 1-h≤1 := ⟨Rat.le_of_lt pc.2.1,by grind⟩
  obtain ⟨ω,hω,B,Q⟩ := measured_prices T w R unit (1-h) E e X pRange pos E0 e0 X0 price amp K0 split rows
  obtain ⟨pressure,⟨reserve⟩⟩ := after_sampling R τ h e E τ0 τ1 h0 (Rat.le_of_lt e0) hc ec E0 pos amp
    slack ω B Q degree
  obtain ⟨A,P,tested⟩ := realize_vacancy_tables (T:=table T ω true)
    K d k (D*E) (1-e) (D*E) (1-e) ε dp (Rat.mul_nonneg R.constant E0) pc.1 ε0 big cap
    pressure tests bound many (table T ω false) reserve
  exact ⟨ω,P.paid,all_paid_from_split P,tested⟩

end BHPT.PathCase.NativeSplit
