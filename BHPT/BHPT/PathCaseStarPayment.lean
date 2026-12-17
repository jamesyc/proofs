module
public import BHPT.PathCaseNativeStars

@[expose] public section

/-! The exact paying receipt retains the same resource tape for both
wanted job masses and reserve-hit census. No second resampling occurs
after the matching outcome has been fixed. -/
namespace BHPT.PathCase.NativeSplit
open BHPT.AtomPrep BHPT.Binary BHPT.Coins BHPT.Nibble BHPT.PathCase.WeightedSplit

variable {v g j : Nat} {S : Fin j→AtomTemplate v g}

structure SplitPayment (T : List (AtomChoice S)) (w : Fin T.length→Rat)
    (h e ε : Rat) (tests : List (BulkVacancy S)) where
  ω : BulkSite v g j→Bool
  tape : ω∈outcomes (List.finRange (AtomResourceCount j v g))
  jobs : ∀ a b,Box (atomRawMass (table T ω b) a (rawWeight T w ω (1-h) b)-1) e
  units : ∀ x,(∀ a,x≠jobToken a) → ω x=true →
    Box ((1-h)*rowStock (initial (atomChoiceHypergraph (table T ω true))) x
      (rawWeight T w ω (1-h) true)-baseLoad T w x) e
  stars : ∀ s,(reserveStarCount ω s:Rat)≤(2*h+e)*(v:Rat)
  paid : PaidOrdinaryAtoms S
  legal : paid.choices⊆T
  read : ∀ W∈tests, Box (W.actual paid.choices-
      W.mean (table T ω true) (normalizedAtomWeight (table T ω true) (rawWeight T w ω (1-h) true)))
      (ε*(v:Rat))

theorem realize_from_menu_and_stars {T : List (AtomChoice S)} {w : Fin T.length→Rat}
    {K c : Nat} {D μ : Rat} (R : BulkPressures T w K c D μ)
    (unit : ∀ a,atomRawMass T a w=1) (τ h e E X ε : Rat)
    (τ0 : 0<τ) (τ1 : τ≤1) (h0 : 0≤h) (e0 : 0<e)
    (hc : h≤τ/8) (ec : e≤τ/8) (E0 : 0≤E) (X0 : 1≤X) (ε0 : 0<ε)
    (pos : ∀ b,0<matchingBit (1-h) b)
    (amp : ∀ b r,r≤2*K+1 → ((matchingBit (1-h) b)^r)⁻¹≤E)
    (slack : ∀ x,(∀ a,x≠jobToken a) → baseLoad T w x≤1-τ)
    (Samp : Nat) (sampleSmall : Samp≤v) (guestSmall : g≤2*v)
    (price : 8*R.price≤X/(Samp:Rat))
    (degree : ∀ t∈T,∀ x,count t.2.edges (fun a => backupTouches a x)≤
      (if x∈t.2.slots then K+1 else 0)+(if x∈backupFixed (S:=S) t.1 then 2 else 0))
    (K0 d k : Nat) (dp : 1≤d)
    (split : rawCutoff K0 e (exposure (E*X) (E*1) (2*K+1))≤Samp)
    (rows : (prelistStars v g j).length≤Samp^K0) (cap : c*v.log2^3≤v)
    (big : bulkVacancyCutoff K d k (D*E) (1-e) (D*E) (1-e) ε≤v)
    (tests : List (BulkVacancy S)) (bound : ∀ W∈tests,W.Bound d) (many : tests.length≤v^k) :
    Nonempty (SplitPayment T w h e ε tests) := by
  have pc := reserve_ordinary_room τ h e τ0 τ1 h0 (Rat.le_of_lt e0) hc ec
  have hh : h≤(1:Rat)/2 := by grind
  obtain ⟨ω,hω,B,Q,M⟩ := measured_prices_and_stars T w R unit h E e X h0 hh pos E0 e0 X0
    Samp sampleSmall guestSmall price amp K0 split rows
  obtain ⟨pressure,⟨reserve⟩⟩ := after_sampling R τ h e E τ0 τ1 h0 (Rat.le_of_lt e0) hc ec E0 pos amp
    slack ω B Q degree
  obtain ⟨A,P,tested⟩ := realize_vacancy_tables (T:=table T ω true)
    K d k (D*E) (1-e) (D*E) (1-e) ε dp (Rat.mul_nonneg R.constant E0) pc.1 ε0 big cap
    pressure tests bound many (table T ω false) reserve
  exact ⟨⟨ω,hω,B,Q,M,P.paid,all_paid_from_split P,tested⟩⟩

end BHPT.PathCase.NativeSplit
