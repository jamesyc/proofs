module
public import BHPT.PathChestLinkSpace

@[expose] public section

/-! Extending a flow on a link rectangle to both whole classes.
Outside the actual neighbourhoods every added weight is exactly
zero. This permits summing independent link corrections over
vertices of the third class with no change of ambient index. -/

namespace BHPT.PathCase.Engine
open Linear
variable {b : Nat} {E : ArcStock b} {M X Y : List (Fin b)}
  {c d : Role} {B : List (Site b)} {u e : Rat}
  {r s : Fin b → Rat}

def agrees (E : ArcStock b) (B : List (Site b)) (c d : Role) (x y : Fin b) :=
  canSee E c B x && (canSee E d B y && contact E c d x y)

def gate (E : ArcStock b) (B : List (Site b)) (c d : Role)
    (f : Fin b → Fin b → Rat) (x y : Fin b) : Rat :=
  if canSee E c B x then (if canSee E d B y then f x y else 0) else 0

theorem skip_missing {f : Fin b → Rat}
    (drop : ∀ x ∈ X, canSee E c B x ≠ true → f x = 0) :
    total (fieldOf E X c B) f = total X f := by
  rw [fieldOf,total_filter]
  apply total_eq;intro x hx
  split
  · rfl
  · exact (drop _ hx (by assumption)).symm

theorem narrow (q : Arena E M u X c B) (p : Arena E M u Y d B)
    (e0 : 0 ≤ e) (h : Demand X Y r s e)
    (rx : ∀ x ∈ X, canSee E c B x ≠ true → r x = 0)
    (sy : ∀ y ∈ Y, canSee E d B y ≠ true → s y = 0) :
    Demand (fieldOf E X c B) (fieldOf E Y d B) r s (u*e) := by
  constructor
  · rw [skip_missing rx,skip_missing sy,h.balanced]
  · intro x hx
    apply (h.rows x (field_sub _ _ hx)).absorb
    rw [scale_permute (mass _) u,←Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_right p.card e0
  · intro y hy
    apply (h.cols y (field_sub _ _ hy)).absorb
    rw [scale_permute (mass _) u,←Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_right q.card e0

theorem broaden {W : Fin b → Fin b → Rat}
    (h : Solution (fieldOf E X c B) (fieldOf E Y d B) (contact E c d) r s e W)
    (e0 : 0 ≤ e) (rx : ∀ x ∈ X, canSee E c B x ≠ true → r x = 0)
    (sy : ∀ y ∈ Y, canSee E d B y ≠ true → s y = 0) :
    Solution X Y (agrees E B c d) r s e (gate E B c d W) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro x hx
    by_cases a : canSee E c B x = true
    · have k := h.margins.rows x (List.mem_filter.mpr ⟨hx,a⟩)
      rw [fieldOf,total_filter] at k
      rw [←k]; exact total_eq fun y _ => by simp [gate,a]
    · rw [rx _ hx a]; exact total_zero fun y _ => by simp [gate,a]
  · intro y hy
    by_cases a : canSee E d B y = true
    · have k := h.margins.cols y (List.mem_filter.mpr ⟨hy,a⟩)
      rw [fieldOf,total_filter] at k
      rw [←k];exact total_eq fun x _ => by simp [gate,a]
    · rw [sy _ hy a];exact total_zero fun x _ => by simp [gate,a]
  · intro x hx y hy no
    unfold gate
    split
    · rename_i a
      split
      · rename_i z
        exact h.edges x (List.mem_filter.mpr ⟨hx,a⟩)
          y (List.mem_filter.mpr ⟨hy,z⟩) (fun g => no (by simp [agrees,a,z,g]))
      · rfl
    · rfl
  · intro x hx y hy
    unfold gate
    split
    · rename_i a
      split
      · rename_i z
        exact h.small x (List.mem_filter.mpr ⟨hx,a⟩) y (List.mem_filter.mpr ⟨hy,z⟩)
      · exact Small.zero e0
    · exact Small.zero e0

theorem link_route (q : Arena E M u X c B) (p : Arena E M u Y d B)
    (dif : c ≠ d) (small : B.length ≤ 6)
    (xp : 0 < mass X) (yp : 0 < mass Y) (u0 : 0 ≤ u) (e0 : 0 ≤ e)
    (h : Demand X Y r s e)
    (rx : ∀ x ∈ X, canSee E c B x ≠ true → r x = 0)
    (sy : ∀ y ∈ Y, canSee E d B y ≠ true → s y = 0) :
    ∃ f, Solution X Y (agrees E B c d) r s (9*(u*e)*(u*u)) f := by
  obtain ⟨W,t⟩ := q.solve p dif small u0 xp yp (narrow q p e0 h rx sy)
  have z := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat) ≤ 9)
    (Rat.mul_nonneg u0 e0)) (Rat.mul_nonneg u0 u0)
  exact ⟨_,broaden t z rx sy⟩

end BHPT.PathCase.Engine
