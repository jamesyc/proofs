module
public import BHPT.PathChestTransport

@[expose] public section

/-! Quantitative common links above the current level, including
tests with repeated *identical* centres. Physical identity across
different roles is never silently discarded. -/

namespace BHPT.PathCase.Engine
open Linear
variable {b k : Nat} {E : ArcStock b} {M L V : List (Fin b)} {p d u : Rat}

def Rich (E : ArcStock b) (M V : List (Fin b)) (u : Rat) :=
  ∀ c B, Admissible c B → B ⊆ sites M →
    mass V ≤ u * capacity V (canSee E c B)

theorem Regular.rich (g : Regular E M V p d) (hp : 0 ≤ p ∧ p ≤ 1)
    (thick : 1 ≤ k*p) (small : 2*((k^8:Nat):Rat)*d ≤ 1) :
    Rich E M V (2*((k^8:Nat):Rat)) := by
  intro c B h s
  have l := (g c B h s).down
  have m := lower_power p hp k thick h.1
  have a := Rat.mul_le_mul_of_nonneg_right m (mass0 V)
  have e := Rat.mul_le_mul_of_nonneg_right small (mass0 V)
  have q := Rat.mul_le_mul_of_nonneg_left l (Rat.natCast_nonneg (a:=k^8))
  have h1 : capacity V (canSee E c B) = (hits E c B V:Rat) := by
    rw [hits,List.countP_eq_length_filter];rfl
  rw [h1];unfold mass at *;grind

theorem distinct_link {x y : Site b} (v : Valid E) (f : linked E x y = true) :
    x.2 ≠ y.2 := by
  rw [linked,decide_eq_true_eq] at f
  exact f.elim (fun h => (v _ h).2) (fun h => Ne.symm (v _ h).2)

theorem thin_list {α : Type} (L : List α) :
    ∃ D : List α, D ⊆ L ∧ L ⊆ D ∧ D.Nodup ∧ D.length ≤ L.length := by
  induction L with
  | nil => exact ⟨[],fun _ h => h,fun _ h => h,List.nodup_nil,Nat.le_refl _⟩
  | cons x L ih =>
    obtain ⟨D,h,k,n,w⟩ := ih
    by_cases q : x ∈ D
    · exact ⟨D,fun a ha => List.mem_cons_of_mem _ (h ha),List.cons_subset.mpr
        ⟨q,k⟩,n,Nat.le_succ_of_le w⟩
    · exact ⟨x::D,List.cons_subset.mpr
        ⟨List.mem_cons_self ..,fun _ ha => List.mem_cons_of_mem _ (h ha)⟩,
        List.cons_subset.mpr ⟨List.mem_cons_self ..,fun _ ha => List.mem_cons_of_mem _ (k ha)⟩,
        List.nodup_cons.mpr ⟨q,n⟩,Nat.succ_le_succ w⟩

theorem Rich.with_repeats (g : Rich E M V u)
    (c : Role) (B : List (Site b)) (sz : B.length ≤ 8) (s : B ⊆ sites M)
    (roles : ∀ y ∈ B, c ≠ y.1)
    (single : ∀ x ∈ B, ∀ y ∈ B, x.2 = y.2 → x = y) :
    mass V ≤ u * capacity V (canSee E c B) := by
  obtain ⟨D,h,k,n,w⟩ := thin_list B
  have e : canSee E c D = canSee E c B := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simp only [canSee,List.all_eq_true]
    exact ⟨fun a x hx => a x (k hx),fun a x hx => a x (h hx)⟩
  rw [←e]
  exact g c D ⟨Nat.le_trans w sz,nodup_key n (fun x hx y hy =>
    single x (h hx) y (h hy)),fun _ hy => roles _ (h hy)⟩ (List.Subset.trans h s)

def fieldOf (E : ArcStock b) (X : List (Fin b)) (c : Role) (B : List (Site b)) :=
  X.filter (canSee E c B)

def contact (E : ArcStock b) (c d : Role) (x y : Fin b) :=
  linked E (c,x) (d,y)

theorem field_sub (c : Role) (B : List (Site b)) :
    fieldOf E L c B ⊆ L := fun _ m => (List.mem_filter.mp m).1

theorem field_size (X : List (Fin b)) (c : Role) (B : List (Site b)) :
    mass (fieldOf E X c B) ≤ mass X :=
  Rat.natCast_le_natCast.mpr (List.length_filter_le ..)

theorem field_hit (X : List (Fin b)) (E : ArcStock b) (c : Role) (B : List (Site b)) :
    mass (fieldOf E X c B) = (hits E c B X:Rat) := by
  rw [hits,List.countP_eq_length_filter];rfl

end BHPT.PathCase.Engine
