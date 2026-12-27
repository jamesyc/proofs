module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Pinching in a fixed round annulus

Theorem 1.1 of the accompanying note contradicts Lemma A.3 on p. 286
of M. Lyubich, Dynamics of quadratic polynomials, I–II (1997).
We use log radii throughout, so a round annulus with log radii a,b has
modulus b − a. A curve is represented by two injective paths. The
pinching inequality is witnessed by their endpoints. The modulus lower
bound tests all holomorphic lifts of degree one, including any lifted
uniformization, without assuming or proving a uniformization theorem.
-/

@[expose] public section
noncomputable section
open Set Real Metric
namespace LyubichPinching

def ray (a : ℝ) : ℂ := Circle.exp a
def polar (a s : ℝ) : ℂ := (Real.exp s : ℂ) * ray a
def ringDomain (a b : ℝ) : Set ℂ := {z | Real.exp a < ‖z‖ ∧ ‖z‖ < Real.exp b}
def width (G : Set ℂ) := Metric.diam ((fun z : ℂ => Real.log ‖z‖) '' G)

/-- Simple arcs p to q with disjoint interiors. Traversing the second
backwards gives a loop whose continuous argument increases by 2π in total. -/
def splitJordan (H C : Set ℂ) (p q : ℂ) : Prop :=
  ∃ (b d : ℝ) (f g : ℝ → ℂ) (u v : ℝ → ℝ),
    0 < b ∧ 0 < d ∧ p ≠ q ∧
    ContinuousOn f (Icc 0 b) ∧ ContinuousOn g (Icc 0 d) ∧
    InjOn f (Icc 0 b) ∧ InjOn g (Icc 0 d) ∧
    f 0 = p ∧ f b = q ∧ g 0 = p ∧ g d = q ∧
    H = f '' Icc 0 b ∧ C = g '' Icc 0 d ∧ H ∩ C = {p,q} ∧
    ContinuousOn u (Icc 0 b) ∧ ContinuousOn v (Icc 0 d) ∧
    (∀ x ∈ Icc 0 b, f x = (‖f x‖ : ℂ) * ray (u x)) ∧
    (∀ x ∈ Icc 0 d, g x = (‖g x‖ : ℂ) * ray (v x)) ∧
    u b - u 0 - (v d - v 0) = 2 * π

def pinched (G : Set ℂ) (k ε : ℝ) : Prop :=
  ∃ H C p q, G = H ∪ C ∧ splitJordan H C p q ∧
    k * diam G ≤ diam H ∧ k * diam G ≤ diam C ∧ dist p q < ε

def collars (G : Set ℂ) (L μ : ℝ) : Prop :=
  G ⊆ ringDomain (-L) L ∧
  ∃ a b : ℝ, μ < a - (-L) ∧ μ < L - b ∧
    ∀ z ∈ G, Real.exp a ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp b

/-- A degree-one holomorphic map from an annular domain to a round annulus
of log modulus m, in logarithmic coordinates on the universal cover of ℂ*. -/
def stripMap (U : Set ℂ) (m : ℝ) (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F (Complex.exp ⁻¹' U) ∧
  ∀ z, Complex.exp z ∈ U → 0 < (F z).re ∧ (F z).re < m ∧
    F (z + ↑(2*π : ℝ) * Complex.I) = F z + ↑(2*π : ℝ) * Complex.I

/-- Every such target has modulus at least μ. A lifted uniformization is
one such map. We also require the family of maps to be nonempty. -/
def modAtLeast (U : Set ℂ) (μ : ℝ) : Prop :=
  (∃ m F, stripMap U m F) ∧ ∀ m F, stripMap U m F → μ ≤ m

def sides (G : Set ℂ) (L μ : ℝ) : Prop :=
  ∃ x y : ℝ, -L < x ∧ x < y ∧ y < L ∧
    (∀ z ∈ G, Real.exp x < ‖z‖ ∧ ‖z‖ < Real.exp y) ∧
    connectedComponentIn (ringDomain (-L) L \ G) (Complex.exp x) ≠
      connectedComponentIn (ringDomain (-L) L \ G) (Complex.exp y) ∧
    modAtLeast (connectedComponentIn (ringDomain (-L) L \ G) (Complex.exp x)) μ ∧
    modAtLeast (connectedComponentIn (ringDomain (-L) L \ G) (Complex.exp y)) μ

/- Independent statements. All three proof holes are intentional. -/
/-- Theorem 1.1, including convergence to the unit circle. -/
theorem hairpins (μ : ℝ) (hμ : 0 < μ) :
    ∃ (L : ℝ) (G : ℝ → Set ℂ), 0 < L ∧
      Filter.Tendsto (fun t => hausdorffDist (G t) (sphere (0 : ℂ) 1))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      ∀ t : ℝ, 0 < t → t < 1/2 →
        collars (G t) L μ ∧ sides (G t) L μ ∧ width (G t) = 2*t ∧
        diam (G t) = 2 * Real.exp (2*t) ∧
        ∃ H C, G t = H ∪ C ∧ splitJordan H C 1 (ray t) ∧
          diam H = diam (G t) ∧ diam C = 2 ∧ dist 1 (ray t) < t ∧
          ∀ k : ℝ, 0 < k → k ≤ Real.exp (-(2*t)) → pinched (G t) k t := by
  sorry

/-- No positive width bound survives arbitrarily strong pinching. -/
theorem counterexample (μ k : ℝ) (hμ : 0 < μ) (hk : 0 < k) (hk' : k < 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ w ε : ℝ, 0 < w → 0 < ε →
      ∃ G : Set ℂ, collars G L μ ∧ sides G L μ ∧
        pinched G k ε ∧ width G < w ∧ 2 ≤ diam G := by
  sorry

/-- Ordinary arc decomposition, with no winding or position requirement. -/
def arcPair (A B : Set ℂ) (p q : ℂ) : Prop :=
  ∃ (b d : ℝ) (f g : ℝ → ℂ),
    0 < b ∧ 0 < d ∧ p ≠ q ∧
    ContinuousOn f (Icc 0 b) ∧ ContinuousOn g (Icc 0 d) ∧
    InjOn f (Icc 0 b) ∧ InjOn g (Icc 0 d) ∧
    f 0 = p ∧ f b = q ∧ g 0 = p ∧ g d = q ∧
    A = f '' Icc 0 b ∧ B = g '' Icc 0 d ∧ A ∩ B = {p,q}

/-- Proposition 3.1 for each admissible pair, even for continuous surjections. -/
theorem traversal (G : Set ℂ) (f : ℂ → ℂ) (δ k : ℝ)
    (hf : ContinuousOn f (sphere 0 1)) (onto : f '' sphere 0 1 = G)
    (move : ∀ u ∈ sphere (0 : ℂ) 1, dist (f u) u ≤ δ)
    (A B : Set ℂ) (p q : ℂ) (hG : G = A ∪ B) (j : arcPair A B p q)
    (hA : k * diam G ≤ diam A) (hB : k * diam G ≤ diam B) :
    k * diam G - 4*δ ≤ dist p q := by
  sorry

end LyubichPinching
