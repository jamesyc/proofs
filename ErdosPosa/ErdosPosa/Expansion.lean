module
public import Std

@[expose] public section
namespace ErdosPosa

/-- The optimization calculation in §2, expressed without fractions.
The orders of F, S, and its closed neighborhood are m, s, and b,
the (possibly scaled) score penalties are fM and fB. Edge counts may be
ordinary or doubled; the proof only needs the displayed inequalities. -/
theorem expansion_from_score {m s b fM fB e eN eR : Nat}
    (hm : s ≤ m) (hb : s ≤ b) (hf : fB ≤ fM) (he : 0 < e)
    (edge_partition : e ≤ eN+eR)
    (rest_density : eR*m ≤ e*(m-s))
    (neighborhood_score : eN*m*fM ≤ e*b*fB) :
    s*(fM-fB) ≤ (b-s)*fB := by
  have hs : s+(m-s)=m := by omega
  have hE := Nat.mul_le_mul_right m edge_partition
  rw [Nat.add_mul] at hE
  have hd : e*s+e*(m-s)=e*m := by rw [←Nat.mul_add, hs]
  have hdens : e*s ≤ eN*m := by omega
  have hs' := Nat.mul_le_mul_right fM hdens
  have hcancel : e*(s*fM) ≤ e*(b*fB) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.le_trans hs' neighborhood_score
  have hsb : s*fM ≤ b*fB := Nat.le_of_mul_le_mul_left hcancel he
  have h1 : s*(fM-fB)+s*fB=s*fM := by
    rw [←Nat.mul_add, show fM-fB+fB=fM by omega]
  have h2 : (b-s)*fB+s*fB=b*fB := by
    rw [←Nat.add_mul, show b-s+s=b by omega]
  omega

/-- One robust growth step. At most W deleted vertices are lost from the
external neighborhood if A is disjoint from the deletions. -/
theorem robust_step {a n deleted next p q : Nat}
    (expands : p*a ≤ q*n) (canDelete : 2*q*deleted ≤ p*a)
    (survives : a+n ≤ next+deleted) :
    (2*q+p)*a ≤ (2*q)*next := by
  have hn := Nat.mul_le_mul_left (2*q) survives
  rw [Nat.mul_add, Nat.mul_add] at hn
  have he : 2*(p*a) ≤ (2*q)*n := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 expands
  rw [Nat.add_mul]
  omega

/-- Iteration while all intermediate sizes are below the expansion
threshold. This is the exact multiplicative part of ball growth in §2. -/
theorem robust_growth_iterate {size : Nat → Nat} {p q t : Nat}
    (grow : ∀ i < t, (q+p)*size i ≤ q*size (i+1)) :
    (q+p)^t*size 0 ≤ q^t*size t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have old := ih (fun i hi => grow i (by omega))
    have next := grow t (by omega)
    have c₁ := Nat.mul_le_mul_left (q+p) old
    have c₂ := Nat.mul_le_mul_left (q^t) next
    calc
      (q+p)^(t+1)*size 0 = (q+p)*((q+p)^t*size 0) := by
        rw [Nat.pow_succ]; ac_rfl
      _ ≤ (q+p)*(q^t*size t) := c₁
      _ = q^t*((q+p)*size t) := by ac_rfl
      _ ≤ q^t*(q*size (t+1)) := c₂
      _ = q^(t+1)*size (t+1) := by rw [Nat.pow_succ, Nat.mul_assoc]

theorem ball_exceeds_threshold {size : Nat → Nat} {p q t limit : Nat}
    (grow : ∀ i < t, size i ≤ limit → (q+p)*size i ≤ q*size (i+1))
    (enough : q^t*limit < (q+p)^t*size 0) :
    ∃ i, i ≤ t ∧ limit < size i := by
  classical
  by_cases yes : ∃ i, i ≤ t ∧ limit < size i
  · exact yes
  · exact False.elim (by
      have h : ∀ i, i ≤ t → size i ≤ limit := by
        intro i hi
        exact Nat.le_of_not_gt (fun hc => yes ⟨i,hi,hc⟩)
      have lower := robust_growth_iterate (fun i hi => grow i hi (h i (by omega)))
      have upper := Nat.mul_le_mul_left (q^t) (h t (Nat.le_refl t))
      exact Nat.not_lt_of_ge (Nat.le_trans lower upper) enough)

end ErdosPosa
