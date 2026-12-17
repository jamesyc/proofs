module
public import BHPT.PathChestSubscale

@[expose] public section

/-! At a restriction step only intersections centred on the
current physical labels are needed. The roster length is
polynomial in that *current* size; in particular it does not
depend on the initial number of labels or guests. -/

namespace BHPT.PathCase.Engine
variable {b a : Nat}

def colours : List Role := [.x,.y,.z]

theorem colours_all (c : Role) : c ∈ colours := by cases c <;> simp [colours]

def sites (M : List (Fin b)) := grid colours M

theorem at_site {M : List (Fin b)} {z : Site b} :
    z ∈ sites M ↔ z.2 ∈ M :=
  grid_mem.trans (and_iff_right (colours_all _))

theorem site_size (M : List (Fin b)) : (sites M).length = 3*M.length :=
  grid_size .. 

theorem site_nd {M : List (Fin b)} (nd : M.Nodup) : (sites M).Nodup :=
  grid_simple (by decide) nd

def queries (M : List (Fin b)) :=
  grid colours (ShortWords.words (sites M) 8)

def primaryBook (E : ArcStock b) (M : List (Fin b)) :=
  (queries M).map fun p => canSee E p.1 p.2

theorem roster_size (E : ArcStock b) (M : List (Fin b)) (big : 10 ≤ M.length) :
    (primaryBook E M).length ≤ M.length^20 := by
  rw [primaryBook,List.length_map,queries,grid_size]
  have h : (sites M).length+1 ≤ M.length^2 := by
    have z := Nat.mul_le_mul_right M.length big
    rw [site_size,Nat.pow_two];omega
  calc
    _ ≤ 3 * (M.length^2)^8 := Nat.mul_le_mul_left _ (Nat.le_trans
      (ShortWords.cardinal _ _) (Nat.pow_le_pow_left h _))
    _ ≤ M.length^4 * (M.length^2)^8 := Nat.mul_le_mul_right _ (Nat.le_trans
      (show 3 ≤ 10^4 by decide) (Nat.pow_le_pow_left big _))
    _ = M.length^20 := by rw [←Nat.pow_mul,←Nat.pow_add]

theorem roster_mem (E : ArcStock b) (M : List (Fin b)) (c : Role)
    (B : List (Site b)) (n : B.length ≤ 8) (s : B ⊆ sites M) :
    canSee E c B ∈ primaryBook E M :=
  List.mem_map.mpr ⟨(c,B),grid_mem.mpr ⟨colours_all c,
    (ShortWords.mem_words _ _ _).mpr ⟨n,s⟩⟩,rfl⟩

def hits (E : ArcStock b) (c : Role) (B : List (Site b)) (M : List (Fin b)) :=
  M.countP (canSee E c B)

theorem hits_blank (E : ArcStock b) (c : Role) (L : List (Fin b)) :
    hits E c [] L = L.length := by
  simp [hits,canSee]

theorem hit_split {I O M : List (Fin b)} (part : (I++O).Perm M)
    (E : ArcStock b) (c : Role) (B : List (Site b)) :
    hits E c B I + hits E c B O = hits E c B M := by
  unfold hits
  rw [←List.countP_append]
  simp only [List.countP_eq_length_filter]
  exact (part.filter _).length_eq

structure Fraction (E : ArcStock b) (a : Nat) (M I O : List (Fin b)) : Prop where
  part : (I++O).Perm M
  ratio : M.length ≤ 2*a*I.length
  upper : a*I.length ≤ 2*M.length
  exact : ∀ c (B : List (Site b)), B.length ≤ 8 → B ⊆ sites M →
    Near (hits E c B I) ((a:Rat)⁻¹ * hits E c B M)
      (stepError a M.length * M.length)

theorem select_fraction (E : ArcStock b) (ha : 1 ≤ a) (M : List (Fin b))
    (nd : M.Nodup) (big : shrinkCut a ≤ M.length) :
    ∃ I O, Fraction E a M I O := by
  have mn := (dyadic_index ha big).2.2
  obtain ⟨ω,g⟩ := choose_block ha M nd big (primaryBook E M) (roster_size E M (by omega))
  have size := g _ (roster_mem E M .x [] (by simp) (List.nil_subset _))
  change Near (hits E .x [] (M.filter ω)) ((a:Rat)⁻¹ * hits E .x [] M) _ at size
  rw [hits_blank,hits_blank] at size
  have bounds := sample_size ha big size
  exact ⟨_,_,List.filter_append_perm ω M,bounds.1,bounds.2,
    fun c B n s => g _ (roster_mem E M c B n s)⟩

end BHPT.PathCase.Engine
