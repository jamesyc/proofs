module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.MetricSpace.HausdorffDistance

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

end LyubichPinching
