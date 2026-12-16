module
public import Spiro.Statement
public import Spiro.Arithmetic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Simple path sums

We work with integer costs internally.  The last two lemmas justify returning
to the natural floor in the public theorem; the parity is proved, not assumed.
-/
@[expose] public section
namespace Spiro

open SimpleGraph Finset

variable {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree)
variable (σ : Sym2 (Fin n) → Bool) {i j k : Fin n}

theorem route_path (i j : Fin n) : (route h i j).IsPath :=
  (h.existsUnique_path i j).exists.choose_spec

theorem route_eq {p : G.Walk i j} (hp : p.IsPath) : route h i j = p :=
  (h.existsUnique_path i j).unique (route_path h _ _) hp

@[simp] theorem route_self (i : Fin n) : route h i i = .nil :=
  route_eq h Walk.IsPath.nil

theorem route_sym (i j : Fin n) : route h i j = (route h j i).reverse :=
  route_eq h (route_path h _ _).reverse

theorem route_via (hv : k ∈ (route h i j).support) :
    route h i j = (route h i k).append (route h k j) := by
  rw [route_eq h ((route_path h _ _).takeUntil hv),
      route_eq h ((route_path h _ _).dropUntil hv)]
  exact ((route h i j).take_spec hv).symm

@[simp] theorem pathSum_self (i : Fin n) : pathSum h σ i i = 0 := by simp [pathSum]

theorem pathSum_sym (i j : Fin n) : pathSum h σ i j = pathSum h σ j i := by
  unfold pathSum
  rw [route_sym h i j, Walk.edges_reverse, List.map_reverse, List.sum_reverse]

theorem pathSum_via (hv : k ∈ (route h i j).support) :
    pathSum h σ i j = pathSum h σ i k + pathSum h σ k j := by
  unfold pathSum
  rw [route_via h hv, Walk.edges_append, List.map_append, List.sum_append]

theorem pathSum_edge (ha : G.Adj i j) : pathSum h σ i j = sign (σ s(i,j)) := by
  have hp : (Walk.cons ha Walk.nil).IsPath :=
    Walk.IsPath.nil.cons (by simpa using ha.ne)
  simp [pathSum, route_eq h hp]

theorem pathSum_congr {τ : Sym2 (Fin n) → Bool}
    (ha : ∀ e ∈ (route h i j).edges, σ e = τ e) :
    pathSum h σ i j = pathSum h τ i j := by
  unfold pathSum
  exact congrArg List.sum (List.map_congr_left fun e he => congrArg sign (ha e he))

theorem score_congr {τ : Sym2 (Fin n) → Bool}
    (ha : ∀ e ∈ G.edgeSet, σ e = τ e) : score h σ = score h τ := by
  unfold score
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [pathSum_congr h σ (τ := τ) fun e he => ha e ((route h i j).edges_subset_edgeSet he)]

def flip (σ : Sym2 (Fin n) → Bool) (e : Sym2 (Fin n)) : Bool := !(σ e)

@[simp] theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> decide

@[simp] theorem pathSum_flip (i j : Fin n) : pathSum h (flip σ) i j = -pathSum h σ i j := by
  unfold pathSum
  generalize (route h i j).edges = es
  induction es with
  | nil => simp
  | cons e es ih => simp only [List.map_cons, List.sum_cons, ih]; simp only [flip, sign_not]; ring

@[simp] theorem score_flip : score h (flip σ) = score h σ := by
  simp [score]

noncomputable def fee (i j : Fin n) : ℤ := |pathSum h σ i j|

theorem fee_sym (i j : Fin n) : fee h σ i j = fee h σ j i := by
  unfold fee
  rw [pathSum_sym h σ i j]

@[simp] theorem fee_self (i : Fin n) : fee h σ i i = 0 := by simp [fee]

theorem fee_edge (ha : G.Adj i j) : fee h σ i j = 1 := by
  rw [fee, pathSum_edge h σ ha]
  cases σ s(i,j) <;> decide

noncomputable def unordered (h : G.IsTree) (σ : Sym2 (Fin n) → Bool) : ℤ :=
  ∑ i, ∑ j, if i < j then fee h σ i j else 0

theorem score_int : (score h σ : ℤ) = ∑ i, ∑ j, fee h σ i j := by
  simp only [score, Nat.cast_sum, Int.natCast_natAbs, fee]

theorem score_twice : (score h σ : ℤ) = 2 * unordered h σ := by
  rw [score_int, two_mul]
  unfold unordered
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij | hij | hij
  · simp [hij, not_lt.mpr hij.le]
  · subst j; simp
  · simp [hij, not_lt.mpr hij.le, fee_sym h σ i j]

theorem target_eq (hn : 5 ≤ n) : (target n : ℤ) = Arith.numerator n / 12 := by
  have hn' : 5 ≤ (n : ℤ) := by omega
  have hp : (20:ℤ)*n ≤ 7*n^2+24 := by nlinarith
  have ht : 20*n ≤ 7*n^2+24 := by exact_mod_cast hp
  unfold target Arith.numerator
  rw [Int.natCast_ediv, Int.natCast_sub ht]
  simp
  congr 1
  ring

theorem upper_of_bound (hn : 5 ≤ n) (hw : 6 * (score h σ : ℤ) ≤ Arith.numerator n) :
    score h σ ≤ 2 * target n := by
  have := score_twice h σ
  have := target_eq hn
  omega

theorem lower_of_bound (hn : 5 ≤ n) (hw : Arith.numerator n - 6 * (score h σ : ℤ) ≤ 11) :
    2 * target n ≤ score h σ := by
  have := score_twice h σ
  have := target_eq hn
  omega

end Spiro
