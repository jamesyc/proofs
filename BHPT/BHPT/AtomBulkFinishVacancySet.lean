module
public import BHPT.AtomBulkFinishVacancy

@[expose] public section

namespace BHPT.AtomPrep.VacancyRun
open Coins Nibble Binary
variable {v g j K d : Nat} {S : Fin j → AtomTemplate v g}

abbrev Index (S : Fin j → AtomTemplate v g) := Sum (AtomDeficit v g) (BulkVacancy S)

def rows (L : List (BulkVacancy S)) : List (Index S) :=
  (atomDeficitLabels v g).map Sum.inl ++ L.map Sum.inr

def test (T : List (AtomChoice S)) (w : Fin T.length → Rat) :
    Index S → ProductTest (AtomResourceCount j v g) T.length
  | .inl i => atomVacancyTest T (atomDeficitMask S i)
  | .inr W => BulkVacancy.test T w W

def sites (S : Fin j → AtomTemplate v g) : Index S → List (BulkSite v g j)
  | .inl i => atomDeficitSites S i
  | .inr W => W.sites

theorem row_left {L : List (BulkVacancy S)} {i : AtomDeficit v g}
    (h : Sum.inl i ∈ rows L) : i ∈ atomDeficitLabels v g := by
  simpa [rows] using h

theorem row_right {L : List (BulkVacancy S)} {W : BulkVacancy S}
    (h : Sum.inr W ∈ rows L) : W ∈ L := by simpa [rows] using h


theorem certificate (T : List (AtomChoice S)) (w : Fin T.length → Rat)
    (w0 : ∀ f,0≤w f) (pos : ∀ a,0<atomRawMass T a w) (dp : 1≤d)
    (cap : ∀ x,rowStock (initial (atomChoiceHypergraph T)) x (normalizedAtomWeight T w) ≤ 1)
    (L : List (BulkVacancy S)) (bound : ∀ W ∈ L,W.Bound d) :
    FractionalTests (atomChoiceHypergraph T) (normalizedAtomWeight T w) (2*K+2+d) d 1
      (Index S) (rows L) (test T (normalizedAtomWeight T w)) (sites S) := by
  let B := 2*K+2+d
  let H := atom_deficit_fractional_tests T w pos B (by unfold B; omega)
  let J := BulkVacancy.certificate T (normalizedAtomWeight T w) B (by unfold B; omega : d≤B)
    (normalized_atom_weight_nonneg T w w0 pos) cap L bound
  constructor
  · rintro (i|W) h
    · exact H.boxed i (row_left h)
    · exact J.boxed W (row_right h)
  · rintro (i|W) h
    · exact H.initial i (row_left h)
    · exact J.initial W (row_right h)
  · rintro (i|W) h
    · exact H.shape i (row_left h)
    · exact J.shape W (row_right h)
  · rintro (i|W) h
    · exact fun x => Nat.le_trans (H.degree i (row_left h) x) dp
    · exact J.degree W (row_right h)
  · rintro (i|W) h
    · exact H.covers i (row_left h)
    · exact J.covers W (row_right h)
  · rintro (i|W) h
    · exact H.nd i (row_left h)
    · exact J.nd W (row_right h)

theorem sizes (T : List (AtomChoice S)) (w : Fin T.length → Rat)
    (dp : 1≤d)
    (size : ∀ i : AtomDeficit v g,count (List.finRange j) (atomDeficitMask S i)≤v)
    (L : List (BulkVacancy S)) (bound : ∀ W∈L,W.Bound d) (i : Index S) (m : i∈rows L) :
    (test T w i).length≤d*d*v ∧ (sites S i).length≤d*d*v := by
  have a : v≤d*d*v := Nat.le_mul_of_pos_left v (Nat.mul_pos dp dp)
  cases i with
  | inl i =>
    have s := Nat.le_trans (size i) a
    simpa only [test,sites,atomVacancyTest,atomDeficitSites,List.length_map,count]
      using And.intro s s
  | inr W =>
    have q := bound W (row_right m)
    have h := Nat.le_trans q.length
      (Nat.mul_le_mul_right v (Nat.le_mul_of_pos_left d dp))
    simpa only [test,sites,BulkVacancy.test,List.length_map] using And.intro h (W.width q)

/-- Row features count factor occurrences, not just the number of inspection
lists. Here a term of length d contributes d tracked coefficients. -/
theorem dimension (e : Nat) (T : List (AtomChoice S)) (nd : T.Nodup) (a : Fin T.length→Rat)
    (L : List (BulkVacancy S))
    (v8 : 8≤v) (gv : g≤2*v) (jv : j≤g*v) (rank : ∀ a,(S a).free≤K)
    (Bv : 2*K+2+d≤v) (Lv : L.length≤v^e)
    (data : FractionalTests (atomChoiceHypergraph T) a (2*K+2+d) d 1
      (Index S) (rows L) (test T a) (sites S))
    (sizes : ∀ i∈rows L,(test T a i).length≤d*d*v) :
    (fractionRows (atomChoiceHypergraph T) a (rows L) (test T a)).length+
      T.length*(2*K+2+d)+2*(rows L).length≤v^(K+e+8) := by
  have v0 : 0<v := by omega
  have W : (rows L).length≤v^(e+2) := by
    have p := Nat.mul_le_mul_left v (Nat.pow_pos (n:=e) v0)
    have q := Nat.mul_le_mul_left (v^e) (show 1≤v by omega)
    have r := Nat.mul_le_mul_right (v^e*v) v8
    rw [Nat.mul_comm v (v^e)] at p
    simp only [rows,atomDeficitLabels,List.length_append,List.length_map,List.length_finRange]
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm (v^e*v)]
    omega
  have gv' := Nat.mul_le_mul_right v gv
  rw [Nat.mul_assoc] at gv'
  have b := Nat.mul_le_mul_right (v*v) v8
  have edge : (Edge.complete v).length≤v*v := by
    rw [Edge.length_complete]
    have h := Edge.twice_capacity v
    have p := Nat.mul_le_mul_left v (show v-1≤v by omega)
    omega
  have E : AtomResourceCount j v g≤v^3 := by
    rw [Nat.pow_succ,Nat.pow_two,Nat.mul_comm (v*v)]
    unfold AtomResourceCount
    omega
  let p := K+e+7
  have E' := Nat.le_trans E (Nat.pow_le_pow_right v0 (show 3≤p by unfold p; omega))
  have N : j≤v^3 := Nat.le_trans (by unfold AtomResourceCount; omega) E
  have T0 : T.length*(2*K+2+d) ≤ v^p := by
    apply Nat.le_trans (Nat.mul_le_mul (Nat.le_trans (bulk_table_count T nd rank v0)
      (Nat.mul_le_mul_right (v^K) N)) Bv)
    rw [←Nat.pow_add,←Nat.pow_succ]
    exact Nat.pow_le_pow_right v0 (by unfold p; omega)
  have W0 : 2*(rows L).length ≤ v^p := by
    apply Nat.le_trans (Nat.mul_le_mul (show 2≤v by omega) W)
    rw [Nat.mul_comm,←Nat.pow_succ]
    exact Nat.pow_le_pow_right v0 (by unfold p; omega)
  have D : d*d*v≤v^3 := by
    rw [Nat.pow_succ,Nat.pow_two]
    exact Nat.mul_le_mul_right v (Nat.mul_le_mul (by omega) (by omega))
  unfold fractionRows
  simp only [List.length_append,List.length_map,List.length_finRange]
  have J (i : Index S) (mi : i∈rows L) :
      ((test T a i).flatMap (fun t => t.map (fun f => (f.site,factorWeight a f)))).length≤v^4 := by
    apply Nat.le_trans (flatMap_length_bound _ _ (2*K+2+d) ?_)
    · rw [Nat.pow_succ]
      exact Nat.mul_le_mul (Nat.le_trans (sizes i mi) D) Bv
    · intro t mt
      rw [List.length_map]
      exact (data.shape i mi t mt).1
  have A := Nat.le_trans (flatMap_length_bound (rows L) _ (v^4) J) (Nat.mul_le_mul_right (v^4) W)
  rw [←Nat.pow_add] at A
  have H := Nat.le_trans A (Nat.pow_le_pow_right v0 (show e+2+4≤p by unfold p; omega))
  have total := Nat.mul_le_mul_right (v^p) v8
  change _≤v^(p+1)
  rw [Nat.pow_succ,Nat.mul_comm (v^p)]
  omega

end BHPT.AtomPrep.VacancyRun
