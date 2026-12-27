# A counterexample to Lyubich’s pinching lemma for Jordan curves

James Chang · [Project page](https://jamesyc.github.io/proofs/lyubich-pinching/) · [Manuscript PDF](lyubich-pinching.pdf) · [LaTeX source](lyubich-pinching.tex) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25673363) · [Hexagon](https://hexagonmath.org/2612.08937v1) · [aiXiv](https://aixiv.online/abs/2612.11074v1)

## The result

[Lemma A.3 of Lyubich’s *Dynamics of quadratic polynomials, I–II*, p. 286](https://www.math.stonybrook.edu/~mlyubich/papers/acta.pdf#page=102)
asserts that sufficiently strong pinching forces a positive lower bound on
the width of a Jordan curve when the annuli on both sides have modulus
bounded below.

Theorem 1.1 gives a counterexample in a fixed round annulus. For any
$\mu>0$, both complementary moduli stay above $\mu$ while the curves
satisfy

$$
\operatorname{width}(\Gamma_t\mid A)=2t,\qquad
\xi_k(\Gamma_t)<t\quad (0<k\le e^{-2t}).
$$

For each fixed $0<k<1$, both quantities tend to zero as $t$ decreases
to zero. The curves converge to the unit circle in Hausdorff distance.
The two arcs witnessing pinching converge to the upper semicircle and
the entire circle, respectively. Their limits overlap.

The note addresses Lemma A.3 as stated. It draws no conclusion about
the dynamical theorems in Lyubich’s paper.

## Lean formalization

The [Lean 4.37.0 development](Solution.lean) uses Mathlib. The
[independent Challenge](Challenge.lean) states the three results selected
by [Comparator](comparator.json).

| Declaration in `LyubichPinching` | Result |
| --- | --- |
| `hairpins` | Theorem 1.1 and Hausdorff convergence to the unit circle |
| `counterexample` | In one fixed annulus, both width and pinching beat any positive tolerances |
| `traversal` | Proposition 3.1 for each qualifying pair under a continuous surjection |

The [lift](LyubichPinching/Lift.lean) parametrizes the five segments of
the detour. [Jordan](LyubichPinching/Jordan.lean) checks injectivity, the
two intersections, and one turn around zero. [Geometry](LyubichPinching/Geometry.lean)
proves the exact diameters and width. [Separation](LyubichPinching/Separation.lean)
places the collars in distinct connected components of the complement.

The [modulus proof](LyubichPinching/Modulus.lean) integrates a periodic
holomorphic function around a rectangle. It bounds the target width of
every degree-one holomorphic strip map on each side, including a degree-one lift
of a conformal uniformization. Lean exhibits a map on each side. The
existence of a uniformization and the classification of all complementary
components are outside the formalization. See the
[metadata](formalization.yaml) for scope and verification details.

## Build and check

Run these commands from `LyubichPinching/`.

```sh
lake exe cache get Challenge Solution
lake build
lake env lean Audit.lean
```

The independent `lake build Challenge` emits three intentional placeholder
warnings. The solution contains no proof placeholders. CI runs the shared
sandboxed comparison.

## Build the paper

Run `tectonic lyubich-pinching.tex` from this folder. Both TikZ figures
and the bibliography are included in the source.
