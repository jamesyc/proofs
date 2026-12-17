module
public import BHPT.PathChestRoster

@[expose] public section

/-! Uniform common-link estimates relative to the original
density, tested against every ordered list of at most eight
physically distinct centres. On an outer annulus the centres
are allowed to be anywhere in the parent, not just the annulus. -/

namespace BHPT.PathCase.Engine
variable {b a : Nat} {E : ArcStock b} {M I O V : List (Fin b)} {p d : Rat}

def Regular (E : ArcStock b) (M V : List (Fin b)) (p d : Rat) :=
  ∀ c B, Admissible c B → B ⊆ sites M →
    Near (hits E c B V) (p^B.length * (V.length:Rat)) (d*V.length)

theorem sub_sites (s : I ⊆ M) : sites I ⊆ sites M :=
  fun _ m => at_site.mpr (s (at_site.mp m))

theorem Regular.restrict (q : Regular E M V p d) (s : I ⊆ M) :
    Regular E I V p d := fun c B h m => q c B h (List.Subset.trans m (sub_sites s))

theorem Regular.weaken (q : Regular E M V p d) {e : Rat} (h : d ≤ e) :
    Regular E M V p e :=
  fun c B l s => (q c B l s).grow
    (Rat.mul_le_mul_of_nonneg_right h Rat.natCast_nonneg)

theorem power01 (p : Rat) (hp : 0 ≤ p ∧ p ≤ 1) (n : Nat) :
    0 ≤ p^n ∧ p^n ≤ 1 := by
  induction n with
  | zero => rw [Rat.pow_zero];decide +kernel
  | succ n ih =>
    rw [Rat.pow_succ]
    refine ⟨Rat.mul_nonneg ih.1 hp.1,?_⟩
    have z := Rat.mul_le_mul_of_nonneg_left hp.2 ih.1
    rw [Rat.mul_one] at z
    exact Rat.le_trans z ih.2

namespace Fraction
variable (q : Fraction E a M I O)
include q

theorem sub : I ⊆ M := fun _ m => q.part.mem_iff.mp (List.mem_append.mpr (.inl m))
theorem outer : O ⊆ M := fun _ m => q.part.mem_iff.mp (List.mem_append.mpr (.inr m))

theorem halves' (ha : 4 ≤ a) : 2*I.length ≤ M.length := halves ha q.upper

theorem split : I.length + O.length = M.length := by
  simpa only [List.length_append] using q.part.length_eq

theorem small (ha : 4 ≤ a) (positive : 0 < M.length) : I.length < M.length := by
  have e := q.halves' ha; omega

theorem positive (mp : 0 < M.length) : 0 < I.length := by
  have e := q.ratio
  by_cases eq : I.length = 0
  · rw [eq,Nat.mul_zero] at e;omega
  · omega

theorem prepare (nd : M.Nodup) :
    I.Nodup ∧ O.Nodup ∧ ∀ x ∈ I, x ∉ O := by
  obtain ⟨h,g,a⟩ := List.nodup_append.mp (q.part.symm.nodup nd)
  exact ⟨h,g,fun x hx ho => a x hx x ho rfl⟩

theorem size :
    Near I.length ((a:Rat)⁻¹ * M.length) (stepError a M.length * M.length) := by
  have w := q.exact .x [] (by simp) (List.nil_subset _)
  rw [hits_blank,hits_blank] at w;exact w

theorem parent_step (ha : 4 ≤ a) (big : shrinkCut a ≤ M.length)
    (ip : 1 ≤ I.length.log2) (hp : 0 ≤ p ∧ p ≤ 1)
    (hd : 0 ≤ d ∧ d ≤ 1/2)
    (base : Regular E M M p (d+toll M.length)) :
    Regular E M I p (d+toll I.length) ∧ Regular E M O p (d+toll I.length) := by
  let r := stepError a M.length * M.length
  let u := (a:Rat)⁻¹
  have a1 : 1 ≤ a := by omega
  have p0 := Rat.natCast_pos.mpr (show 0 < a from a1)
  have u0 : 0 ≤ u := Rat.le_of_lt (Rat.inv_pos.mpr p0)
  have u1 : u ≤ 1 := by
    apply Rat.le_of_mul_le_mul_left _ p0
    unfold u
    rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt p0),Rat.mul_one]
    exact Rat.natCast_le_natCast.mpr a1
  have r0 : 0 ≤ r := Rat.mul_nonneg (Rat.le_of_lt (err_pos a1 big)) Rat.natCast_nonneg
  have old := toll_limit (by decide : 0 < 2)
    (Nat.le_trans (by decide) (dyadic_index a1 big).2.1)
  have size : 0 ≤ d+toll M.length ∧ d+toll M.length ≤ 1 := by
    have h0 := hd.1;have h1 := hd.2;have u := old.1
    have y : toll M.length ≤ 1/2 := by rw [Rat.div_def,Rat.one_mul];exact old.2
    constructor <;> grind
  have pay := toll_shift a1 big ip q.ratio (q.halves' ha)
  have inside : 3*r ≤ ((d+toll I.length)-(d+toll M.length)) * I.length := by
    rw [show (d+toll I.length)-(d+toll M.length) = toll I.length-toll M.length by grind]
    exact pay
  have compare : I.length ≤ O.length := by have s := q.split;have h := q.halves' ha;omega
  have rise : 0 ≤ (d+toll I.length)-(d+toll M.length) := by
    have di := strict_toll (Nat.lt_of_lt_of_le ip (Nat.log2_le_self _)) (q.halves' ha)
    have h := inv_less (Rat.natCast_pos.mpr (show 0 < I.length.log2 from ip))
      (Rat.natCast_le_natCast.mpr (show I.length.log2 ≤ M.length.log2 by omega))
    change toll M.length ≤ toll I.length at h
    grind
  have outside := Rat.le_trans inside (Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr compare) rise)
  constructor
  · intro c B h s
    exact Near.rescale (q.exact c B h.1 s) q.size u0 (base c B h s)
      (power01 p hp _) size r0 inside
  · intro c B h s
    have s0 : 0 ≤ 1-u := by grind
    have lengths : (I.length:Rat) + O.length = M.length := by
      rw [←Rat.natCast_add,q.split]
    have counts : (hits E c B I:Rat) + hits E c B O = hits E c B M := by
      rw [←Rat.natCast_add,hit_split q.part]
    exact Near.rescale ((q.exact c B h.1 s).outside counts) (q.size.outside lengths)
      s0 (base c B h s) (power01 p hp _) size r0 outside

end Fraction
end BHPT.PathCase.Engine
