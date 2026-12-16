module
public import Std

/-!
# Integer estimates for the signed-tree bound

This module uses only the Lean standard library. Scores in the combinatorial
argument will count ordered pairs. The polynomial `cost` below counts each pair
once; the explicit conversion is needed only at the final comparison.
-/

@[expose] public section
namespace Spiro.Arith

def numerator (n : Int) : Int := 7*n^2 - 20*n + 24

def cost (n A B X Y : Int) : Int :=
  (n-1)*(n-2) + A*B + 2*(X^2 + X*Y + Y^2 - (n-1)*(X+Y))

theorem cost_swap (n A B X Y : Int) :
    cost n A B X Y = cost n B A Y X := by
  unfold cost
  grind

theorem cost_identity {n A B : Int} (h : A+B = n) (X Y : Int) :
    let s := 3*X-(n-1)
    let t := 3*Y-(n-1)
    3 * (numerator n - 12 * cost n A B X Y) =
      24 + 9*(A-B)^2 - 8*(s^2 + s*t + t^2) := by
  subst n
  unfold numerator cost
  grind

theorem quadratic_nonneg (s t : Int) : 0 ≤ s^2 + s*t + t^2 := by
  have hs := Int.sq_nonneg s
  have ht := Int.sq_nonneg t
  have hm := Int.sq_nonneg (s+t)
  have he : 2*(s^2+s*t+t^2)=(s+t)^2+s^2+t^2 := by grind
  omega

/-- No lattice minimization is needed for the lower witness. -/
theorem balanced_lower {n A B : Int} (h : A+B = n)
    (h₁ : A-B ≤ 1) (h₂ : B-A ≤ 1) (X Y : Int) :
    numerator n - 12 * cost n A B X Y ≤ 11 := by
  have hd : (A-B)^2 ≤ 1 := by
    have : A-B = -1 ∨ A-B = 0 ∨ A-B = 1 := by omega
    rcases this with h | h | h <;> rw [h] <;> decide
  have hi := cost_identity h X Y
  have hq := quadratic_nonneg (3*X-(n-1)) (3*Y-(n-1))
  dsimp only at hi
  omega

theorem forward_upper {n A B K : Int} (h : A+B = n)
    (h₁ : 3*K ≤ n) (h₂ : n ≤ 3*K+2) :
    12 * cost n A B K K ≤ numerator n := by
  have hi := cost_identity h K K
  dsimp only at hi
  have hq : (3*K-(n-1))^2 + (3*K-(n-1))*(3*K-(n-1)) + (3*K-(n-1))^2 ≤ 3 := by
    have : 3*K-(n-1) = -1 ∨ 3*K-(n-1) = 0 ∨ 3*K-(n-1) = 1 := by omega
    rcases this with h | h | h <;> rw [h] <;> decide
  have := Int.sq_nonneg (A-B)
  omega

theorem cost_difference (n A B X X₀ Y : Int) :
    2 * (cost n A B X Y - cost n A B X₀ Y) =
      (2*X-(n-1-Y))^2 - (2*X₀-(n-1-Y))^2 := by
  unfold cost
  grind

theorem parity_sq (z : Int) : z % 2 ≤ z^2 := by
  by_cases hz : z = 0
  · subst z; decide
  · have h₀ := Int.sq_nonneg z
    have h₁ : z^2 ≠ 0 := by
      rw [show z^2=z*z by grind]
      exact Int.mul_ne_zero hz hz
    omega

theorem sign_flip {a x r : Int} (hr : r ≤ a) (hx : a ≤ 2*x) :
    (2*(a-x)-r)^2 ≤ (2*x-r)^2 := by
  have h := Int.mul_nonneg (show 0 ≤ a-r by omega) (show 0 ≤ 2*x-a by omega)
  have h' : (2*x-r)^2 - (2*(a-x)-r)^2 = 4*((a-r)*(2*x-a)) := by grind
  omega

theorem heavy_gain {a m t x r g g' : Int} (ha : a = m+t)
    (ht : 0 ≤ t) (hr : r ≤ a) (hg : g' + 2*t*(m-2*x) ≤ g)
    (hi : (2*x-(r-2*t))^2 - 2*g' ≤ (r-2*t) % 2) :
    (2*x-r)^2 - 2*g ≤ r % 2 := by
  have p := Int.mul_nonneg ht (show 0 ≤ a-r by omega)
  have h : (2*x-(r-2*t))^2 + 2*(2*t*(m-2*x)) = (2*x-r)^2 + 4*(t*(a-r)) := by
    subst a; grind
  omega

theorem target_cost {n A B a x X₀ Y r g : Int}
    (hr : r = 2*a-(n-1-Y)) (hg : (2*x-r)^2 - 2*g ≤ r%2) :
    cost n A B (a-x) Y - g ≤ cost n A B X₀ Y := by
  have hd := cost_difference n A B (a-x) X₀ Y
  have hs : (2*(a-x)-(n-1-Y))^2 = (2*x-r)^2 := by subst r; grind
  have hp := parity_sq (2*X₀-(n-1-Y))
  omega

theorem odd_light {a r g : Int} (ha : r ≤ a) (hr : 0 ≤ r)
    (hg : a*r ≤ 2*g) :
    (2*0-r)^2 - 2*g ≤ r % 2 := by
  have hp := Int.mul_nonneg (show 0 ≤ a-r by omega) hr
  have hi : (2*0-r)^2 = a*r - (a-r)*r := by grind
  omega


/-- For a list of masses, `j` counts ordered pairs in different parts.
Appending the next mass preserves both lower bounds. -/
theorem append_part {m C b j : Int} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hb' : b ≤ m) (hj : 0 ≤ j) (hp : 2*m*(C-m) ≤ j) :
    0 ≤ j+2*b*C ∧ 2*m*(b+C-m) ≤ j+2*b*C := by
  constructor
  · have h := Int.mul_nonneg (show 0 ≤ 2*b by omega) hC
    omega
  by_cases hc : C ≤ m
  · have h := Int.mul_nonneg (show 0 ≤ m-C by omega) (show 0 ≤ m-b by omega)
    have h' : 2*b*C - 2*m*(b+C-m) = 2*((m-C)*(m-b)) := by grind
    omega
  · have h := Int.mul_nonneg hb (show 0 ≤ C-m by omega)
    have h' : 2*b*C - 2*m*(b+C-m) = 2*(b*(C-m)) - 2*m*(C-m) := by grind
    omega

/-- Endpoint A = 2 in the reverse orientation. -/
theorem reverse_two {n k : Int} (hk : 2 ≤ k) (h₁ : 3*k ≤ n) (h₂ : n ≤ 3*k+2) :
    0 ≤ -5*n^2 + 12*2*(n-2) + 16*n - 24 + 24*(k-1)*(n-2-k) := by
  have h₀ := Int.sq_nonneg k
  have h₃ := Int.mul_nonneg (show 0 ≤ 2-(n-3*k) by omega) (show 0 ≤ k by omega)
  have h₄ := Int.mul_nonneg (show 0 ≤ n-3*k by omega) (show 0 ≤ 16-5*(n-3*k) by omega)
  have hi : -5*n^2 + 12*2*(n-2) + 16*n - 24 + 24*(k-1)*(n-2-k) =
      3*k^2 + 12*(k-2) + 6*((2-(n-3*k))*k) + (n-3*k)*(16-5*(n-3*k)) := by grind
  omega

theorem reverse_ordered {n k A B p q : Int} (hn : 5 ≤ n) (hab : A+B = n)
    (ha : 2 ≤ A) (ho : A ≤ B) (h₁ : 3*k ≤ n) (h₂ : n ≤ 3*k+2)
    (hp : 0 ≤ p) (hp' : 2*(k-1)*(A-k) ≤ p) (hq' : 2*(k-1)*(B-k) ≤ q) :
    0 ≤ -5*n^2 + 12*A*B + 16*n - 24 + 12*(p+q) := by
  by_cases hk : 2 ≤ k
  · have hb := reverse_two hk h₁ h₂
    have hB : B = n - A := by omega
    subst B
    have hstep : ∀ z : Int, 2 ≤ z → z ≤ k →
        0 ≤ -5*n^2 + 12*z*(n-z) + 16*n - 24 + 12*(2*(k-1)*(n-z-k)) := by
      intro z hz hz'
      have hpz := Int.mul_nonneg (show 0 ≤ z-2 by omega) (show 0 ≤ n-z-2*k by omega)
      have hi : -5*n^2 + 12*z*(n-z) + 16*n - 24 + 12*(2*(k-1)*(n-z-k)) =
          (-5*n^2 + 12*2*(n-2) + 16*n - 24 + 24*(k-1)*(n-2-k)) +
          12*((z-2)*(n-z-2*k)) := by grind
      omega
    by_cases hc : A ≤ k
    · have := hstep A ha hc
      omega
    · have hbase := hstep k hk (by omega)
      have hxa := Int.mul_nonneg (show 0 ≤ A-k by omega) (show 0 ≤ n-A-k by omega)
      have hi : -5*n^2 + 12*A*(n-A) + 16*n - 24 +
            12*(2*(k-1)*(A-k)+2*(k-1)*(n-A-k)) =
          (-5*n^2 + 12*k*(n-k) + 16*n - 24 + 12*(2*(k-1)*(n-k-k))) +
          12*((A-k)*(n-A-k)) := by grind
      omega
  · have hn' : n = 5 := by omega
    have ha' : A = 2 := by omega
    have hb' : B = 3 := by omega
    have hk' : k = 1 := by omega
    subst n A B k
    omega

theorem reverse_bound {n k A B p q : Int} (hn : 5 ≤ n) (hab : A+B = n)
    (ha : 2 ≤ A) (hb : 2 ≤ B) (h₁ : 3*k ≤ n) (h₂ : n ≤ 3*k+2)
    (hp : 0 ≤ p) (hp' : 2*(k-1)*(A-k) ≤ p) (hq : 0 ≤ q) (hq' : 2*(k-1)*(B-k) ≤ q) :
    0 ≤ -5*n^2 + 12*A*B + 16*n - 24 + 12*(p+q) := by
  by_cases ho : A ≤ B
  · exact reverse_ordered hn hab ha ho h₁ h₂ hp hp' hq'
  · have h := reverse_ordered hn (show B+A = n by omega) hb (show B ≤ A by omega)
      h₁ h₂ hq hq' hp'
    have hi : 12*A*B = 12*B*A := by grind
    omega

theorem reverse_cost {n A B a b C D j l : Int} (hn : A+B = n)
    (ha : A = b+C+1) (hb : B = a+D+1)
    (h : 0 ≤ -5*n^2 + 12*A*B + 16*n - 24 + 12*((j+2*b*C)+(l+2*a*D))) :
    6*(2*cost n A B a b - 4*(C+D+C*D) - 2*(j+l)) ≤ numerator n := by
  have hi : numerator n - 6*(2*cost n A B a b - 4*(C+D+C*D) - 2*(j+l)) =
      -5*n^2 + 12*A*B + 16*n - 24 + 12*((j+2*b*C)+(l+2*a*D)) := by
    subst n A B
    unfold numerator cost
    grind
  omega


/-- At a vertex with no outgoing arrow. The score is doubled, and the
imbalance `d` is permitted to be negative. -/
theorem sink_bound {n A B e d w : Int} (hn : A + B = n) (ha : 2 ≤ A)
    (he₁ : 3*e ≤ (A-1)*(n-3)) (he₂ : e ≤ (A-1)^2) (hd : 9*d^2 ≤ B^2)
    (hw : w ≤ 2*A*B + B^2 + d^2 + 2*e - 2*n + 2) :
    6*w ≤ numerator n := by
  by_cases hz : n ≤ 3*A
  · have hs := Int.sq_nonneg (4*A-n)
    have hi : 3*numerator n - 18*(2*A*B + B^2 + d^2 + 2*e - 2*n + 2) =
        (4*A-n)^2 + 36*A - 12*n + 2*(B^2-9*d^2) + 12*((A-1)*(n-3)-3*e) := by
      subst n
      unfold numerator
      grind
    omega
  · have hs : 0 ≤ A^2 + (10*A-24)*(n-3*A) + (n-3*A)^2 := by
      by_cases hm : A = 2
      · subst A
        have t := Int.sq_nonneg ((n-3*2)-2)
        have hi : (2:Int)^2 + (10*2-24)*(n-3*2) + (n-3*2)^2 = ((n-3*2)-2)^2 := by grind
        omega
      · have hp := Int.mul_nonneg (show 0 ≤ 10*A-24 by omega) (show 0 ≤ n-3*A by omega)
        have := Int.sq_nonneg A
        have := Int.sq_nonneg (n-3*A)
        omega
    have hi : 3*numerator n - 18*(2*A*B + B^2 + d^2 + 2*e - 2*n + 2) =
        A^2 + (10*A-24)*(n-3*A) + (n-3*A)^2 +
          2*(B^2-9*d^2) + 36*((A-1)^2-e) := by
      subst n
      unfold numerator
      grind
    omega

theorem star_bound {n d w : Int} (hn : 5 ≤ n) (hd : d^2 ≤ 1)
    (hd' : n = 5 → d = 0) (hw : w ≤ (n-1)^2 + d^2) :
    6*w ≤ numerator n := by
  by_cases h : n = 5
  · rw [hd' h, h] at hw
    rw [h]
    unfold numerator
    omega
  · have hn := Int.mul_nonneg (show 0 ≤ n-2 by omega) (show 0 ≤ n-6 by omega)
    have hi : numerator n - 6*((n-1)^2+1) = (n-2)*(n-6) := by unfold numerator; grind
    omega

/-- Outside the feasible interval for the continuous optimum, choose the
all-negative assignment. -/
theorem boundary_cost {n A B a X₀ Y : Int} (hx : X₀ ≤ a) (hr : 2*a ≤ n-1-Y) :
    cost n A B a Y ≤ cost n A B X₀ Y := by
  have hp := Int.mul_nonneg (show 0 ≤ a-X₀ by omega) (show 0 ≤ n-1-Y-a-X₀ by omega)
  have hi : cost n A B X₀ Y - cost n A B a Y = 2*((a-X₀)*(n-1-Y-a-X₀)) := by
    unfold cost
    grind
  omega

end Spiro.Arith
