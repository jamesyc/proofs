module
public import BHPT.AtomBulkFinishCutoff
public import BHPT.AtomBulkFinishWatch

@[expose] public section

/-! A single ordinary matching satisfying every marked and physical test
and the same guest/anchor miss ledger. -/

namespace BHPT.AtomPrep
open Coins Nibble Binary
variable {v g j : Nat} {S : Fin j → AtomTemplate v g}

abbrev BulkIndex (S : Fin j → AtomTemplate v g) := Sum (AtomDeficit v g) (BulkWatch S)

def bulkRows (L : List (BulkWatch S)) : List (BulkIndex S) :=
  (atomDeficitLabels v g).map Sum.inl ++ L.map Sum.inr

def bulkTest (T : List (AtomChoice S)) (w : Fin T.length → Rat) :
    BulkIndex S → ProductTest (AtomResourceCount j v g) T.length
  | .inl i => atomVacancyTest T (atomDeficitMask S i)
  | .inr W => BulkWatch.test T w W

def bulkSites (S : Fin j → AtomTemplate v g) : BulkIndex S → List (BulkSite v g j)
  | .inl i => atomDeficitSites S i
  | .inr W => W.sites

theorem bulk_row_left {L : List (BulkWatch S)} {i : AtomDeficit v g}
    (h : Sum.inl i ∈ bulkRows L) : i ∈ atomDeficitLabels v g := by
  simpa [bulkRows] using h

theorem bulk_row_right {L : List (BulkWatch S)} {W : BulkWatch S}
    (h : Sum.inr W ∈ bulkRows L) : W ∈ L := by simpa [bulkRows] using h

theorem bulkCertificate (T : List (AtomChoice S)) (w : Fin T.length → Rat)
    (w0 : ∀ f,0≤w f) (pos : ∀ a,0 < atomRawMass T a w)
    (B : Nat) (B1 : 1 ≤ B) (C : Rat) (C1 : 1 ≤ C)
    (cap : ∀ x,rowStock (initial (atomChoiceHypergraph T)) x (normalizedAtomWeight T w) ≤ 1)
    (L : List (BulkWatch S)) (bound : ∀ W ∈ L,W.bounded C) :
    FractionalTests (atomChoiceHypergraph T) (normalizedAtomWeight T w) B 1 C
      (BulkIndex S) (bulkRows L) (bulkTest T (normalizedAtomWeight T w)) (bulkSites S) := by
  let H := atom_deficit_fractional_tests T w pos B B1
  let J := BulkWatch.certificate T (normalizedAtomWeight T w) B B1 C (by grind)
    (normalized_atom_weight_nonneg T w w0 pos) cap L bound
  constructor
  · rintro (i|W) h t ht f hf
    · have q := H.boxed i (bulk_row_left h) t ht f hf
      exact ⟨q.1.weaken C1,q.2.1.weaken C1,fun e => (q.2.2 e).weaken C1⟩
    · exact J.boxed W (bulk_row_right h) t ht f hf
  · rintro (i|W) h
    · exact H.initial i (bulk_row_left h)
    · exact J.initial W (bulk_row_right h)
  · rintro (i|W) h
    · exact H.shape i (bulk_row_left h)
    · exact J.shape W (bulk_row_right h)
  · rintro (i|W) h
    · exact H.degree i (bulk_row_left h)
    · exact J.degree W (bulk_row_right h)
  · rintro (i|W) h
    · exact H.covers i (bulk_row_left h)
    · exact J.covers W (bulk_row_right h)
  · rintro (i|W) h
    · exact H.nd i (bulk_row_left h)
    · exact J.nd W (bulk_row_right h)

def bulkDimension (T : List (AtomChoice S)) (a : Fin T.length → Rat)
    (K : Nat) (L : List (BulkWatch S)) : Nat :=
  (fractionRows (atomChoiceHypergraph T) a (bulkRows L) (bulkTest T a)).length +
    T.length*(2*K+2) + 2*(bulkRows L).length

/-- The prediction is a sum over normalized, native tuples. Its realization
is the literal sum over the purchases, using the same state as the deficit rows. -/
theorem choose_watched_atoms_explicit (K degreePower : Nat) (P Q C η : Rat)
    (P0 : 0≤P) (Q0 : 0≤Q) (C1 : 1≤C) (η0 : 0<η) :
    ∀ v≥matchingCutoff (2*K+2) 1 degreePower C Q Q P η,∀ {g j : Nat} (S : Fin j→AtomTemplate v g)
      (T : List (AtomChoice S)) (w : Fin T.length→Rat) (L : List (BulkWatch S)) (_nonnegative : ∀ f,0≤w f)
      (_stock : ∀ a,0<atomRawMass T a w)
      (_rank : ∀ a,(S a).free≤K)
      (_individual : ∀ f, normalizedAtomWeight T w f≤P/(v.log2:Rat)^3)
      (_degrees : ∀ x,rowStock (initial (atomChoiceHypergraph T)) x (normalizedAtomWeight T w)≤1)
      (_pairs : ∀ x y,pairMass (List.finRange T.length) (addressIncidence (initial (atomChoiceHypergraph T)))
        (normalizedAtomWeight T w) x y≤P/(v.log2:Rat)^3)
      (_size : ∀ i : AtomDeficit v g, (count (List.finRange j) (atomDeficitMask S i):Rat)≤Q*(v:Rat))
      (_bound : ∀ W∈L,W.bounded C) (_width : ∀ W∈L,(W.sites.length:Rat)≤Q*(v:Rat))
      (_many : bulkDimension T (normalizedAtomWeight T w) K L ≤ v^degreePower),
      ∃ A : State (atomChoiceHypergraph T),
        (∀ i,(count (uncoveredAtomJobs T A) (atomDeficitMask S i):Rat) ≤ η*(v:Rat)) ∧
        ∀ W∈L,Box (W.cost (paidChoices T A) - W.mean T (normalizedAtomWeight T w)) (η*(v:Rat)) := by
  have b : 1≤2*K+2 := by omega
  have choose := bounded_rank_matching_at_cutoff (2*K+2) 1 degreePower b C Q Q P η
    C1 Q0 Q0 P0 η0
  intro v vv g j S T w L w0 stock ranks individual degrees pairs size bound width many
  let p := normalizedAtomWeight T w
  have cap (f : Fin T.length) : ((atomChoiceHypergraph T).support f).length≤2*K+2 := by
    have o := T[f.val].2.footprint_rank T[f.val].1
    have d := ranks T[f.val].1
    exact Nat.le_trans o (by omega)
  have sizes (u : BulkIndex S) (h : u∈bulkRows L) :
      ((bulkTest T p u).length:Rat)≤Q*(v:Rat) ∧ ((bulkSites S u).length:Rat)≤Q*(v:Rat) := by
    cases u with
    | inl i =>
      simpa only [bulkTest,bulkSites,atomVacancyTest,atomDeficitSites,List.length_map,count]
        using And.intro (size i) (size i)
    | inr W =>
      have hw := width W (bulk_row_right h)
      simpa only [bulkTest,bulkSites,BulkWatch.test,List.length_map] using And.intro hw hw
  obtain ⟨A,_,done⟩ := choose v vv (atomChoiceHypergraph T) p (bulkRows L) (bulkTest T p)
    (bulkSites S) cap (bulkCertificate T w w0 stock _ b C C1 degrees L bound)
    (fun f => ⟨normalized_atom_weight_nonneg T w w0 stock f,
      candidate_weight_le_of_atom_stock T w w0 stock f,individual f⟩) degrees pairs sizes many
  refine ⟨A,?_,?_⟩
  · intro i
    exact actual_atom_vacancy_bound T A (atomDeficitMask S i) _ (done (.inl i)
      (List.mem_append_left _ (List.mem_map.mpr ⟨i,any_deficit_label i,rfl⟩)))
  · intro W h
    have ok := done (.inr W) (List.mem_append_right _ (List.mem_map.mpr ⟨W,h,rfl⟩))
    change Box (actualTest A (BulkWatch.test T p W) - referenceTest (BulkWatch.test T p W)) _ at ok
    rwa [W.actual,W.reference] at ok

theorem choose_watched_atoms (K degreePower : Nat) (P Q C η : Rat)
    (P0 : 0≤P) (Q0 : 0≤Q) (C1 : 1≤C) (η0 : 0<η) :
    ∃ v₀ : Nat,∀ v≥v₀,∀ {g j : Nat} (S : Fin j→AtomTemplate v g)
      (T : List (AtomChoice S)) (w : Fin T.length→Rat) (L : List (BulkWatch S)) (_nonnegative : ∀ f,0≤w f)
      (_stock : ∀ a,0<atomRawMass T a w)
      (_rank : ∀ a,(S a).free≤K)
      (_individual : ∀ f, normalizedAtomWeight T w f≤P/(v.log2:Rat)^3)
      (_degrees : ∀ x,rowStock (initial (atomChoiceHypergraph T)) x (normalizedAtomWeight T w)≤1)
      (_pairs : ∀ x y,pairMass (List.finRange T.length) (addressIncidence (initial (atomChoiceHypergraph T)))
        (normalizedAtomWeight T w) x y≤P/(v.log2:Rat)^3)
      (_size : ∀ i : AtomDeficit v g, (count (List.finRange j) (atomDeficitMask S i):Rat)≤Q*(v:Rat))
      (_bound : ∀ W∈L,W.bounded C) (_width : ∀ W∈L,(W.sites.length:Rat)≤Q*(v:Rat))
      (_many : bulkDimension T (normalizedAtomWeight T w) K L ≤ v^degreePower),
      ∃ A : State (atomChoiceHypergraph T),
        (∀ i,(count (uncoveredAtomJobs T A) (atomDeficitMask S i):Rat) ≤ η*(v:Rat)) ∧
        ∀ W∈L,Box (W.cost (paidChoices T A) - W.mean T (normalizedAtomWeight T w)) (η*(v:Rat)) := by
  exact ⟨_,choose_watched_atoms_explicit K degreePower P Q C η P0 Q0 C1 η0⟩

end BHPT.AtomPrep
