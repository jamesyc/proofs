# Polynomial dependence in the Erdős–Pósa theorem for planar minors

For a nonempty planar graph $H$ on $h$ vertices and any finite simple
undirected graph $G$, let $k$ be the largest number of pairwise
vertex-disjoint $H$-minor models in $G$. Theorem 1.1 gives a set of at
most $C h^{127} k \log_2(k+1)$ vertices meeting every $H$-model, for an
absolute constant $C$. For $H=K_3$, this is the cycle packing and
feedback vertex set problem.

[Project page](https://jamesyc.github.io/proofs/erdos-posa/) · [Revised manuscript](erdos-posa.pdf) · [TeX source](erdos-posa.tex) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25309237) · [Hexagon](https://hexagonmath.org/2612.03711v1)

The bound addresses the question of whether the coefficient of
$k \log(k+1)$ can be taken polynomial in the pattern order.
[Cames van Batenburg, Huynh, Joret and Raymond, §2](https://www.advancesincombinatorics.com/article/10807-a-tight-erdos-posa-function-for-planar-minors)

## What Lean checks

CI compares `ErdosPosa.Paper.cover_bound` in `Solution.lean` with the
independent Challenge statement of Theorem 1.1.
[Comparator configuration](comparator.json) · [Solution](Solution.lean)

The theorem works with an enumerated finite region of a host graph and
any $k$ for which a packing of size $k+1$ is impossible. It bounds the
length of a covering list using `Nat.log2 (k + 1)`, the floor of the
binary logarithm. The solution applies
`ErdosPosa.erdos_posa_revised_paper_bound` from the proof development.
[Proof of Theorem 1.1](ErdosPosa/Revised.lean)

The statement defines the packing and covering semantics and supplies
three literature results as hypotheses. [Lean definitions](ErdosPosa/Statement.lean)

- `GridUniversality` gives containment of a planar $h$-vertex pattern as
  a minor of a square grid of side $2h+1$. [Robertson, Seymour and Thomas, (1.3)–(1.4)](https://doi.org/10.1006/jctb.1994.1073)
- `NinthExcludedGridBound B p` bounds bag size by
  `B * (g + 1)^9 * (Nat.log2 (g + 1) + 1)^p` if a square grid of side $g$ is
  excluded. [Chuzhoy and Tan, Theorem 1.1](https://doi.org/10.1016/j.jctb.2020.09.010)
- `AlonBound` gives a cover of size at most `2 * w * h^2 * k` for
  bag size at most `w`. [Alon, Theorem 1.2](https://doi.org/10.1016/S0012-365X(02)00427-2)

Three supporting results in the Lean development find a small subgraph
of large treewidth, localize density to a bounded number of vertices, and
construct a separation to remove a model. The separation may have an empty
interior. [Dense witness](ErdosPosa/DyadicClusters.lean) · [Density localization](ErdosPosa/Localization.lean) · [Separation](ErdosPosa/ExchangeTheorem.lean)

The fourteenth-power separation estimate combines with the ninth-power
grid bound. An extra factor of $h$ absorbs the fixed powers of $\log h$.
[Formalization metadata](formalization.yaml)

## Build and check

Run these commands from `ErdosPosa` with the pinned Lean 4.37.0 toolchain.

```sh
lake build
lake env lean Audit.lean
```

The Challenge imports only Lean's standard library and states the graph
definitions and hypotheses in full. Its one proof placeholder is intentional.
[Challenge.lean](Challenge.lean)

The Solution applies the existing main theorem to the same square-grid
adjacency and transfers the tree decompositions field by field.
CI checks the Challenge's direct imports and uses Comparator to replay the
proof with Lean's kernel, con-ron, and NanoDa.

## Build the paper

Run `tectonic erdos-posa.tex` from `ErdosPosa` to rebuild the PDF.
