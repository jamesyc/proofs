module
public import Spiro.Paths

/-!
# Ordered rectangles and the double-star comparison polynomial

`rect f s t` uses every ordered pair in the indicated Cartesian product,
including any diagonal. `block` is a signing's cost on a single vertex set.
-/
@[expose] public section
namespace Spiro
open SimpleGraph Finset

variable {V : Type} {s t u : Finset V}

def mass (s : Finset V) : ℤ := s.card

@[simp] theorem mass_empty : mass (∅ : Finset V) = 0 := by simp [mass]
@[simp] theorem mass_one (i : V) : mass {i} = 1 := by simp [mass]
@[simp] theorem mass_univ (n : ℕ) : mass (univ : Finset (Fin n)) = n := by simp [mass]
theorem mass_nonneg (s : Finset V) : 0 ≤ mass s := by unfold mass; omega
theorem mass_mono (h : s ⊆ t) : mass s ≤ mass t := by
  unfold mass
  exact_mod_cast card_le_card h

theorem mass_join [DecidableEq V] (h : Disjoint s t) : mass (s ∪ t) = mass s + mass t := by
  simp [mass, card_union_of_disjoint h]

theorem mass_eq_zero : mass s = 0 ↔ s = ∅ := by simp [mass]

theorem sum_value {f : V → ℤ} {a : ℤ} (h : ∀ i ∈ s, f i = a) :
    ∑ i ∈ s, f i = mass s * a := by rw [sum_eq_card_nsmul h, Int.nsmul_eq_mul]; rfl

theorem sum_cap {f : V → ℤ} {a : ℤ} (h : ∀ i ∈ s, f i ≤ a) :
    ∑ i ∈ s, f i ≤ mass s * a := by
  calc
    _ ≤ ∑ _ ∈ s, a := sum_le_sum h
    _ = _ := sum_value fun _ _ => rfl

def rect (f : V → V → ℤ) (s t : Finset V) : ℤ := ∑ i ∈ s, ∑ j ∈ t, f i j

section Rect
variable {f g : V → V → ℤ}

theorem rect_congr (h : ∀ i ∈ s, ∀ j ∈ t, f i j = g i j) : rect f s t = rect g s t :=
  sum_congr rfl fun i hi => sum_congr rfl (h i hi)

theorem rect_mono (h : ∀ i ∈ s, ∀ j ∈ t, f i j ≤ g i j) : rect f s t ≤ rect g s t :=
  sum_le_sum fun i hi => sum_le_sum (h i hi)

theorem rect_value {a : ℤ} (h : ∀ i ∈ s, ∀ j ∈ t, f i j = a) :
    rect f s t = mass s * mass t * a := by
  rw [mul_assoc]
  exact sum_value fun i hi => sum_value (h i hi)

theorem rect_cap {a : ℤ} (h : ∀ i ∈ s, ∀ j ∈ t, f i j ≤ a) :
    rect f s t ≤ mass s * mass t * a := by
  rw [mul_assoc]
  exact sum_cap fun i hi => sum_cap (h i hi)

@[simp] theorem rect_singleton_left (i : V) (t : Finset V) :
    rect f {i} t = ∑ j ∈ t, f i j := by simp [rect]

@[simp] theorem rect_singleton_right (i : V) (s : Finset V) :
    rect f s {i} = ∑ j ∈ s, f j i := by simp [rect]

theorem rect_sym (hs : ∀ i j, f i j = f j i) (s t : Finset V) : rect f s t = rect f t s := by
  unfold rect
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => hs i j

theorem rect_left [DecidableEq V] (h : Disjoint s t) :
    rect f (s ∪ t) u = rect f s u + rect f t u := sum_union h

theorem rect_right [DecidableEq V] (h : Disjoint s t) :
    rect f u (s ∪ t) = rect f u s + rect f u t := by
  unfold rect
  simp_rw [sum_union h, sum_add_distrib]

theorem rect_join [DecidableEq V] (hs : ∀ i j, f i j = f j i) (h : Disjoint s t) :
    rect f (s ∪ t) (s ∪ t) = rect f s s + rect f t t + 2 * rect f s t := by
  rw [rect_left h, rect_right h, rect_right h, rect_sym hs t s]; ring

theorem rect_diag [DecidableEq V] {d : ℤ} (hd : ∀ i ∈ s, f i i = 0)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j = g i j)
    (he : ∀ i ∈ s, g i i = d) :
    rect f s s = rect g s s - mass s * d := by
  calc
    _ = rect (fun i j => g i j - if i = j then d else 0) s s := by
      apply rect_congr
      intro i hi j hj
      by_cases hij : i = j
      · subst j; simp [hd i hi, he i hi]
      · simp [hij, h i hi j hj hij]
    _ = _ := by
      unfold rect
      simp only [sum_sub_distrib, sum_ite_eq]
      congr 1
      exact sum_value fun i hi => ite_eq_left hi

theorem rect_offdiag [DecidableEq V] {d : ℤ} (hd : ∀ i ∈ s, f i i = 0)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j ≤ d) :
    rect f s s ≤ (mass s ^ 2 - mass s) * d := by
  calc
    _ ≤ rect (fun i j => d - if i = j then d else 0) s s := by
      apply rect_mono
      intro i hi j hj
      by_cases hij : i = j
      · subst j; simp [hd i hi]
      · simpa [hij] using h i hi j hj hij
    _ = _ := by
      unfold rect
      simp only [sum_sub_distrib, sum_ite_eq]
      rw [sum_value (a := d) (s := s) (f := fun i => if i ∈ s then d else 0)
          (fun _ hi => ite_eq_left hi)]
      simp [mass]
      ring

theorem rect_product (a b : V → ℤ) (s t : Finset V) :
    rect (fun i j => 1 + a i * b j) s t =
      mass s * mass t + (∑ i ∈ s, a i) * ∑ j ∈ t, b j := by
  unfold rect
  rw [sum_mul_sum]
  simp [sum_add_distrib, mass]

theorem rect_affine (a b p q : V → ℤ) (s t : Finset V) :
    rect (fun i j => 1 + a i + b j + 2*p i*q j) s t =
      mass s*mass t + (∑ i ∈ s, a i)*mass t + mass s*(∑ j ∈ t, b j) +
        2*(∑ i ∈ s, p i)*(∑ j ∈ t, q j) := by
  unfold rect
  simp only [sum_add_distrib, sum_const, Int.nsmul_eq_mul, ← mul_sum, ← sum_mul, mass]
  ring

end Rect

def negBit (z : ℤ) : ℤ := if z < 0 then 1 else 0

theorem sign_values (b : Bool) : sign b = 1 ∨ sign b = -1 := by cases b <;> decide

theorem unit_cross {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    |a+b| = 1 + a*b := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem bridge_cross {a b : ℤ} (ha : a = 0 ∨ a = 1 ∨ a = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1) :
    |a+1+b| = 1 + a + b + 2*negBit a*negBit b := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

theorem sum_signs {a : V → ℤ} (ha : ∀ i ∈ s, a i = 1 ∨ a i = -1) :
    (∑ i ∈ s, a i) = mass s - 2 * (∑ i ∈ s, negBit (a i)) := by
  have h := sum_value (a := 1) (s := s) (f := fun i => a i + 2 * negBit (a i)) (by
    intro i hi
    rcases ha i hi with h|h <;> rw [h] <;> decide)
  rw [sum_add_distrib, ← mul_sum, mul_one] at h
  omega

def oddRef (a x : ℤ) : ℤ := a^2 + (2*x-a)^2 - 2*a

def sideBound (a x C g j : ℤ) : ℤ :=
  oddRef a x - 2*g + 2*(C^2-C-j) + 2*((C+1)*a + 2*C*x)

def bridgeBound (a x C b y D : ℤ) : ℤ :=
  (a+C+1)*(b+D+1) + (2*x-a)*(b+D+1) + (a+C+1)*(2*y-b) + 2*(a-x)*(b-y)

theorem bridge_identity {n A B a b C D : ℤ} (hn : A+B = n) (ha : A = b+C+1)
    (hb : B = a+D+1) (x y g l j k : ℤ) :
    sideBound a x C g j + sideBound b y D l k + 2*bridgeBound a x C b y D =
      2*Arith.cost n A B (a-x) (b-y) - 2*(g+l) - 4*(C+D+C*D) - 2*(j+k) := by
  subst n A B
  unfold sideBound oddRef bridgeBound Arith.cost
  ring

variable {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree) (σ : Sym2 (Fin n) → Bool)

noncomputable def block (s : Finset (Fin n)) : ℤ := rect (fee h σ) s s

@[simp] theorem block_singleton (i : Fin n) : block h σ {i} = 0 := by simp [block]

theorem block_join {s t : Finset (Fin n)} (hd : Disjoint s t) :
    block h σ (s ∪ t) = block h σ s + block h σ t + 2 * rect (fee h σ) s t :=
  rect_join (fee_sym h σ) hd

theorem score_join {s t : Finset (Fin n)} (hd : Disjoint s t) (hu : s ∪ t = univ) :
    (score h σ : ℤ) = block h σ s + block h σ t + 2 * rect (fee h σ) s t := by
  rw [← block_join h σ hd, hu, score_int]; rfl

theorem bridge_sum {s t : Finset (Fin n)} {i j : Fin n}
    (hs : ∀ p ∈ s, pathSum h σ i p = 0 ∨ pathSum h σ i p = 1 ∨ pathSum h σ i p = -1)
    (ht : ∀ p ∈ t, pathSum h σ j p = 0 ∨ pathSum h σ j p = 1 ∨ pathSum h σ j p = -1)
    (hc : ∀ p ∈ s, ∀ q ∈ t, pathSum h σ p q = pathSum h σ i p + 1 + pathSum h σ j q) :
    rect (fee h σ) s t = mass s*mass t + (∑ p ∈ s, pathSum h σ i p)*mass t +
      mass s*(∑ q ∈ t, pathSum h σ j q) +
      2*(∑ p ∈ s, negBit (pathSum h σ i p))*(∑ q ∈ t, negBit (pathSum h σ j q)) := by
  rw [← rect_affine (pathSum h σ i) (pathSum h σ j) (fun p => negBit (pathSum h σ i p))
    (fun q => negBit (pathSum h σ j q)) s t]
  apply rect_congr
  intro p hp q hq
  rw [fee, hc p hp q hq, bridge_cross (hs p hp) (ht q hq)]

end Spiro
