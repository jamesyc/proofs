# Pivot Gray codes for spanning trees

[Project page](https://jamesyc.github.io/proofs/pivot-gray-codes/) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25308006) · [Hexagon](https://hexagonmath.org/abs/2612.03113v1)

Fix any root in a finite connected undirected graph and orient each spanning
tree toward that root. The paper proves that all spanning trees can be listed
exactly once so that each step changes the parent edge of exactly one vertex.
The result also holds for multigraphs with distinguishable parallel edges.

The old and new edges share the vertex whose parent changes, so every step is
a *pivot*. This answers a question of Bonamy, Hoffmann, Legrand-Duchesne, and
Rote about the existence of pivot Gray codes. Equivalently, the listing is a
Hamilton path in the graph of spanning trees joined by these rooted pivots.

For example, root a triangle at vertex `0`. Writing the parents of vertices
`1` and `2` as a pair, the listing is `(0, 1) → (0, 0) → (2, 0)`.

- [Paper (PDF)](pivot-gray-codes.pdf)
- [LaTeX source](pivot-gray-codes.tex)

## Proof outline

The proof works with rooted spanning forests so it can induct on the number of
nonroot vertices. It fixes the parent choices outside a path and groups the
remaining assignments into rows. Each row reduces to a bidirected path with
an exit at each end. The line theorem lists the valid assignments between two
prescribed endpoints, letting consecutive rows join at matching choices along
the path. In proving the line theorem itself, the induction sets aside states
from exceptional rows and visits them as detours from other rows.

In Lean, the [line assembly](Pivot/Chain/Assembly.lean) uses the prescribed
endpoint results for lines [with a right exit](Pivot/Chain/FullClock.lean) and
[without one](Pivot/Local/OneClock.lean). The [graph reduction](Pivot/Segment.lean)
uses the line theorem on the simple support. The [multigraph proof](Pivot/MultiGraph.lean)
then expands the listing to include distinguishable parallel edge copies.

## Lean formalization

The [Lean 4.37.0 library](Pivot.lean) uses the Lean standard library. The
development follows manuscript v8. The bundled v10 paper has the same main
statements. See the [project metadata](formalization.yaml) for the scope and
provenance.

| Claim | Declarations in `Pivot` |
| --- | --- |
| Theorem 1.1, fixed-root pivot listings | `rootedTreeGrayCode`, `rootedMultiTreeGrayCode` |
| Undirected pivot listings | `spanningTreeGrayCode`, `multiTreeGrayCode` |
| Theorem 1.2, line listings with prescribed endpoints | `lineTheorem` |

The [Challenge](Challenge.lean) states these results independently. CI uses
the [Comparator configuration](comparator.json) to match them against the
proof and replay it with Lean’s kernel, con-ron, and NanoDa.

From `PivotGray`, run `lake build` for the local kernel check. To inspect
axiom dependencies in Lean, import `Pivot` and use `#print axioms` on the
declarations above.

## Build the paper

To rebuild the paper, run `pdflatex pivot-gray-codes.tex` twice from this folder.
