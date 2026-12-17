module
public import BHPT.PathChestProbeEvaluation

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.AtomPrep BHPT.Binary BHPT.Nibble NativeSplit WeightedSplit

variable {v g j K c d : Nat} {S : Fin j → AtomTemplate v g}
  {T : List (AtomChoice S)} {w : Fin T.length → Rat}
  {D μ τ h e E ε : Rat} {ω : BulkSite v g j → Bool}


open BHPT.AtomPrep.PinMerge

theorem measure_menu {T : List (AtomChoice S)} {w : Fin T.length→Rat}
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
    Nonempty (PaidReading T w tests (transferError d h e ε)) := by
  obtain ⟨P⟩ := realize_from_menu_and_stars R unit τ h e E X ε
    τ0 τ1 h0 e0 hc ec E0 X0 ε0 pos amp slack Samp sampleSmall guestSmall price
    degree K0 d k dp split rows cap big tests bound many
  exact ⟨⟨P.paid,P.legal,observe_split P
    (paid_quote R unit τ0 τ1 h0 (Rat.le_of_lt e0) hc ec E0 pos amp slack
      P.jobs P.units degree) bound⟩⟩

end BHPT.PathCase.StageG
