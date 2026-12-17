module
public import BHPT.PathCaseRawCutoff
public import BHPT.AtomSampleScale

@[expose] public section

/-! The independent preliminary side bits in the patched direct
C argument. A fixed label may contribute to many guest tests; the
square budget uses total mass times maximum actual read multiplicity. -/

namespace BHPT.PathCase
open Coins Nibble TerminalMoments AtomPrep.PinMerge

theorem repeated_exposure_bound {α : Type} [DecidableEq α]
    (L : List α) (p : α→Rat) (N k b R U : Nat) (N0 : 0<N) (U0 : 0<U)
    (less : R*U≤N) (nd : L.Nodup) (law : ∀ a∈L,0≤p a ∧ p a≤1)
    (T : List (TestTerm α)) (size : T.length≤b*N)
    (small : ∀ t∈T,t.weight≤1/(N:Rat) ∧ t.bits.length≤k)
    (reads : ∀ a∈L,(T.filter (·.inspects a)).length≤R) :
    Nonempty (ExposureBound L p ((U:Rat)⁻¹) (1+(k:Rat)*b) (score T)) := by
  let D := (N:Rat)⁻¹
  let W := (U:Rat)⁻¹
  have D0 : 0≤D := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr N0))
  have W0 : 0≤W := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr U0))
  have den : (N:Rat)*D=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr N0))
  have Qn : (U:Rat)≠0 := Rat.ne_of_gt (Rat.natCast_pos.mpr U0)
  have rel : (R:Rat)*D≤W := by
    have h := Rat.natCast_le_natCast.mpr less
    rw [Rat.natCast_mul] at h
    have u := Rat.mul_le_mul_of_nonneg_right h D0
    rw [den] at u
    have z := Rat.mul_le_mul_of_nonneg_right u W0
    have q := Rat.mul_inv_cancel (U:Rat) Qn
    change ((R:Rat)*(U:Rat)*D)*W≤1*W at z
    rw [Rat.one_mul,show ((R:Rat)*(U:Rat)*D)*W=(R:Rat)*D*((U:Rat)*W) by grind,q,Rat.mul_one] at z
    exact z
  have nr : 0≤(k:Rat)*b := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
  have big : W≤(1+(k:Rat)*b)*W := by
    have c := Rat.mul_nonneg nr W0
    rw [Rat.add_mul,Rat.one_mul]
    grind
  have wt : ∀ a∈T,a.weight≤D := fun a ha => by
    simpa only [D,Rat.div_def,Rat.one_mul] using (small a ha).1
  refine ⟨⟨sensitivity T,?_,?_⟩⟩
  · intro a ha
    exact ⟨score_has_width T a,Rat.le_trans (sensitivity_cardinal T a D0 wt (reads a ha))
      (Rat.le_trans rel big)⟩
  · have active t (ht : t∈T) : ((L.filter fun a => t.inspects a).map p).sum≤(k:Rat) := by
      have h := rat_sum_map_le (L.filter t.inspects) p (fun _ => 1)
        (fun a ma => (law a (List.mem_filter.mp ma).1).2)
      rw [rat_sum_const,Rat.mul_one] at h
      exact Rat.le_trans h (Rat.natCast_le_natCast.mpr (test_term_read_count L nd t k (small t ht).2))
    have t := weighted_incidence_variance L T p TestTerm.weight (fun a b => b.inspects a)
      R (k:Rat) D Rat.natCast_nonneg (fun a ha => (law a ha).1)
      (fun t ht => ⟨t.nonneg,wt t ht⟩) reads active
    simp only [←sensitivity_filter] at t
    have h := rat_sum_map_le T TestTerm.weight (fun _ => D) wt
    rw [rat_sum_const] at h
    have d := Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr size) D0)
    rw [Rat.natCast_mul,Rat.mul_assoc,den,Rat.mul_one] at d
    have nonneg : 0≤(R:Rat)*(k:Rat)*D := Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) D0
    have z := Rat.le_trans t (Rat.mul_le_mul_of_nonneg_left d nonneg)
    have y := Rat.mul_le_mul_of_nonneg_right rel nr
    change _ ≤ (1+(k:Rat)*b)*W
    grind

def sidesCutoff (K k b : Nat) (z : Rat) : Nat :=
  max 16 (2^(4*rawCutoff (8*K) z (1+(k:Rat)*b)))

theorem choose_repeated_at_cutoff (K k b : Nat) (z : Rat) (z0 : 0<z) (N : Nat)
    (big : sidesCutoff K k b z≤N) {α ι : Type} [DecidableEq α]
    (L : List α) (p : α→Rat) (T : List ι) (rows : ι→List (TestTerm α))
    (nd : L.Nodup) (law : ∀ a∈L,0≤p a ∧ p a≤1) (tests : T.length≤N^K)
    (terms : ∀ t∈T,(rows t).length≤b*N)
    (rank : ∀ t∈T,∀ w∈rows t,w.weight≤1/(N:Rat) ∧ w.bits.length≤k)
    (imageCap : ∀ t∈T,∀ a∈L,((rows t).filter (·.inspects a)).length≤(sampleScale N)^2) :
    ∃ ω∈outcomes L,∀ t∈T,
      -z<score (rows t) ω-expectation p L (score (rows t)) ∧
        score (rows t) ω-expectation p L (score (rows t))<z := by
  let U := sampleScale N
  let A : Rat := 1+(k:Rat)*b
  let D := rawCutoff (8*K) z A
  have ap : 0≤A := Rat.add_nonneg (by decide) (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
  obtain ⟨h16,hcut⟩ := Nat.max_le.mp big
  have nz : 0<N := by omega
  have u0 : 0<U := sample_scale_pos _
  have ok : D≤U := by
    change 2^(4*D)≤N at hcut
    have k := (Nat.le_log2 (Nat.ne_of_gt nz)).mpr hcut
    have v := Nat.pow_le_pow_right (by decide : 0<2) (show D≤N.log2/4 by omega)
    exact Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := D))) v
  have w : U^2*U≤N := by
    rw [←Nat.pow_succ]
    exact Nat.le_trans (Nat.pow_le_pow_right u0 (by decide : 3≤4)) (sample_scale_fourth N nz)
  have dx := sample_scale_test_count N T.length K h16 tests
  have Ex (t : ι) (ht : t∈T) := repeated_exposure_bound L p N k b (U^2) U nz u0 w nd law
    (rows t) (terms t ht) (rank t ht) (imageCap t ht)
  let X t ht := Classical.choice (Ex t ht)
  classical
  let r t := if ht : t∈T then (X t ht).width else fun _ => 0
  apply chooseRawExplicit (8*K) A z ap z0 U ok L p T (fun t => score (rows t)) r nd law dx
  · intro t ht a ha
    simpa only [r,dite_eq_left ht,Rat.div_def] using (X t ht).each a ha
  · intro t ht
    simpa only [r,dite_eq_left ht,Rat.div_def] using (X t ht).square

end BHPT.PathCase
