# A resolution of Spiro’s signed-tree conjecture

James Chang · [Project page](https://jamesyc.github.io/proofs/spiro/) · [Manuscript PDF](docs/spiro.pdf) · [TeX source](docs/spiro.tex) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25471920) · [Hexagon](https://hexagonmath.org/2612.05272v1) · [aiXiv](https://aixiv.online/abs/2612.07857v1) · [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000122&version=1)

## The result

Assign each edge of a tree $T$ a sign $+1$ or $-1$. For each unordered pair
of vertices, take the absolute value of the sum of signs along its path.
The minimum signed Wiener index $W_\ast(T)$ is the least possible total
over all signings. Theorem 1.1 proves that for $n \ge 5$,

$$
\max_{|V(T)|=n} W_\ast(T) = \left\lfloor\frac{7n^2-20n+24}{12}\right\rfloor.
$$

The **balanced double star** attains the maximum. It has two adjacent
centers, with the remaining vertices split as evenly as possible between
them as leaves. For $n \ge 8$ it is the unique maximizer up to isomorphism.

| Vertices | Maximum | All maximizers up to isomorphism |
| --- | --- | --- |
| 1, 2, 3 | 0, 1, 2 | The only tree at each order |
| 4 | 5 | Star (the path has index 4) |
| 5, 6 | 8, 13 | Balanced double star and star |
| 7 | 18 | Balanced double star, star, and double star with 1 and 4 leaves |

This proves the upper inequality in [Spiro’s Conjecture 6.4](https://arxiv.org/html/2106.11869v1#S6.Thmthm4)
at every order. [Orden](https://aixiv.online/abs/2612.05118) proved the formula
for double stars and verified the lower inequality for all trees through
order 29. [Guo, Wang, and Wang](https://arxiv.org/abs/2208.01984) gave
counterexamples to the lower inequality at every larger order.

## Proof outline

Cutting an edge gives two rooted trees. The proof compares the cost of a signing
on the original tree with the cost on a double star with the same bipartition.
The double star’s cost is a quadratic in the
numbers of negative leaf edges at the two centers. A [rooted signing lemma](Spiro/Targeting.lean)
offsets errors in those counts with savings on paths inside each component.
The [edge comparison](Spiro/EdgeComparison.lean) and [choice of an edge or root](Spiro/Orientation.lean)
give the bound and isolate the equality cases.

## Lean formalization

The [Lean 4.37.0 development](Solution.lean) uses Mathlib. It proves the
upper bound and all equality cases. The lower-bound results in Corollary 1.2
are cited separately. Lean counts ordered pairs, so its
[score](Spiro/Paths.lean) is twice the paper’s index.

| Claim | Declarations in `Spiro` |
| --- | --- |
| Sharp upper bound and attainment | `upper`, `attained` |
| Uniqueness for $n \ge 8$ | `unique_maximizer`, `maximizers_iso` |
| Smaller orders and ties | `below_four`, `four`, `small_ties` |
| Star formula and exceptional examples | `stars`, `small_witnesses` |

Palomar v1 verifies `Spiro.upper` and `Spiro.attained`. The current
development adds uniqueness and the classification of small cases.

The [Challenge](Challenge.lean) states the nine results independently.
CI uses [Comparator](comparator.json) to check the solution against them
with Lean’s kernel, con-ron, and NanoDa. See the [verification record](docs/checks.md)
and [project metadata](formalization.yaml) for scope and provenance.

## Build and check

From `Spiro/`, fetch the pinned Mathlib artifacts, build the proof, and
inspect its axiom dependencies.

```sh
lake exe cache get Challenge Solution
lake build
lake env lean Audit.lean
```

## Citation

```bibtex
@misc{chang2026spiro,
  author       = {Chang, James},
  title        = {A resolution of {Spiro}'s signed-tree conjecture},
  year         = {2026},
  howpublished = {Zenodo},
  note         = {Preprint, version 1},
  doi          = {10.5281/zenodo.25471920},
  url          = {https://doi.org/10.5281/zenodo.25471920}
}
```

## Build the paper

Run `pdflatex spiro.tex` twice from `Spiro/docs/`. The TeX source includes
all three diagrams and the bibliography.
