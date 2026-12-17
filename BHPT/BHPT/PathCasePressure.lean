module
public import BHPT.AtomBulkFinishTriples
public import BHPT.PathCaseSplitRows

@[expose] public section

/-! Exact row normalization and two-sided price transfer on the genuine
ordinary candidate list. A job token is normalized to one separately;
a tested physical or guest-slot token is not a job token. -/

namespace BHPT.PathCase
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary

variable {v g j : Nat} {S : Fin j→AtomTemplate v g}

private theorem ratio_compare (a A b B : Rat) (B0 : 0<B) (d : B≤b)
    (n : a≤A) (A0 : 0≤A) : a/b≤A/B := by
  have b0 : 0<b := by grind
  have h := Rat.mul_le_mul_of_nonneg_left d
    (Rat.mul_nonneg A0 (Rat.le_of_lt (Rat.inv_pos.mpr B0)))
  apply Rat.le_of_mul_le_mul_right _ b0
  rw [Rat.div_mul_cancel (Rat.ne_of_gt b0)]
  change (A/B)*B≤(A/B)*b at h
  rw [Rat.div_mul_cancel (Rat.ne_of_gt B0)] at h
  exact Rat.le_trans n h

theorem row_normalize_bounds (T : List (AtomChoice S)) (w : Fin T.length→Rat)
    (w0 : ∀ f,0≤w f) (low high : Rat) (pos : 0<low)
    (rows : ∀ a,low≤atomRawMass T a w ∧ atomRawMass T a w≤high)
    (x : Fin (AtomResourceCount j v g)) :
    rowStock (initial (atomChoiceHypergraph T)) x w/high ≤
      rowStock (initial (atomChoiceHypergraph T)) x (normalizedAtomWeight T w) ∧
    rowStock (initial (atomChoiceHypergraph T)) x (normalizedAtomWeight T w) ≤
      rowStock (initial (atomChoiceHypergraph T)) x w/low := by
  let L := tracked (initial (atomChoiceHypergraph T)) x
  have pl (f : Fin T.length) : 0<atomRawMass T T[f.val].1 w := by
    have h := (rows T[f.val].1).1
    grind
  have h1 := rat_sum_map_le L (fun f => w f/high) (normalizedAtomWeight T w)
    (fun f _ => ratio_compare _ _ _ _ (pl f) (rows _).2 Rat.le_refl (w0 f))
  have h2 := rat_sum_map_le L (normalizedAtomWeight T w) (fun f => w f/low)
    (fun f _ => ratio_compare _ _ _ _ pos (rows _).1 Rat.le_refl (w0 f))
  have d (b : Rat) : (L.map fun f => w f/b).sum= (L.map w).sum/b := by
    change (L.map fun f => w f*b⁻¹).sum = _
    simp only [Rat.div_def]
    have e : (fun f => w f*b⁻¹)=(fun f => b⁻¹*w f) := by funext f; rw [Rat.mul_comm]
    rw [e,rat_sum_map_scale,Rat.mul_comm]
  change (L.map w).sum/high≤_ ∧ _≤(L.map w).sum/low
  rw [←d high,←d low]
  exact ⟨h1,h2⟩

theorem reserve_ordinary_room (τ h e : Rat) (τ0 : 0<τ) (τ1 : τ≤1)
    (h0 : 0≤h) (e0 : 0≤e) (hb : h≤τ/8) (eb : e≤τ/8) :
    0<1-e ∧ 0<1-h ∧ (1-τ+e)/(1-h)/(1-e)≤1 := by
  have a : 0<1-h := by grind
  have b : 0<1-e := by grind
  refine ⟨b,a,?_⟩
  apply Rat.le_of_mul_le_mul_right _ b
  rw [Rat.div_mul_cancel (Rat.ne_of_gt b),Rat.one_mul]
  apply Rat.le_of_mul_le_mul_right _ a
  rw [Rat.div_mul_cancel (Rat.ne_of_gt a)]
  have hl := Rat.mul_nonneg h0 e0
  grind

/-- Lower job mass and measured ordinary nonjob loads are enough for
the real native pressure interface. The proof alone does not assert
these initially measured bounds for a D or E stock. -/
theorem pressured (T : List (AtomChoice S)) (w : Fin T.length→Rat) (K t : Nat) (D μ : Rat)
    (P : BulkPoints T w K D μ) (τ h e : Rat) (τ0 : 0<τ) (τ1 : τ≤1)
    (h0 : 0≤h) (e0 : 0≤e) (hb : h≤τ/8) (eb : e≤τ/8)
    (job : ∀ a,1-e≤atomRawMass T a w ∧ atomRawMass T a w≤1+e)
    (nonjob : ∀ x,(∀ a,x≠jobToken a) →
      rowStock (initial (atomChoiceHypergraph T)) x w ≤ (1-τ+e)/(1-h))
    (attached : ∀ a,(S a).attached) (incident : ∀ a,(S a).freeIncident)
    (fixed : ∀ a,(S a).fixed≤2) (guests : g≤2*v) (boundary : BulkBoundaryCap S t) :
    BulkPressures T w K t D μ := by
  have H := reserve_ordinary_room τ h e τ0 τ1 h0 e0 hb eb
  refine ⟨P,attached,incident,fixed,?_,guests,boundary⟩
  intro x
  by_cases z : ∃ a,x=jobToken a
  · obtain ⟨a,rfl⟩ := z
    rw [normalized_atom_stock T w P.pos a]
    exact Rat.le_refl
  · have guard (a) : x≠jobToken a := fun eq => z ⟨a,eq⟩
    have u := (row_normalize_bounds T w P.nonnegative (1-e) (1+e) H.1 job x).2
    refine Rat.le_trans u (Rat.le_trans ?_ H.2.2)
    exact Rat.mul_le_mul_of_nonneg_right (nonjob x guard)
      (Rat.le_of_lt (Rat.inv_pos.mpr H.1))

end BHPT.PathCase
