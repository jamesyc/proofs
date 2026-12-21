# The sharp upper bound for signed trees

For a signed tree, add the ±1 edge signs on the unique simple path between
two vertices, take the absolute value, then sum over distinct unordered pairs.
For **every n ≥ 5**, the maximum over trees of the minimum over edge signings
is **⌊(7n² − 20n + 24)/12⌋**. For **n ≥ 8**, the balanced double star is
the unique maximizer up to isomorphism. Its two adjacent centers have leaf
counts differing by at most one.

| Vertices | Maximum | All maximizers up to isomorphism |
|---|---:|---|
| 1, 2, 3 | 0, 1, 2 | The only tree at each order |
| 4 | 5 | Star (the path has index 4) |
| 5, 6 | 8, 13 | Balanced double star and star |
| 7 | 18 | Balanced double star, star, and double star with 1 and 4 leaves |

Four is the only positive order where the formula misses the maximum.

This proves the upper half of Spiro’s conjecture for n ≥ 5. [Conjecture 6.4](https://arxiv.org/html/2106.11869v1#S6.Thmthm4)

Orden proves the same formula for the maximum among double stars and checks the
upper bound over all trees for 5 ≤ n ≤ 28 by exhaustive search. [Orden’s preprint](https://aixiv.online/abs/2612.05118)

Guo, Wang, and Wang give counterexamples to the lower half for n ≥ 30. [Disproof of the lower bound](https://arxiv.org/abs/2208.01984)

## What the code proves

- `Spiro.upper` supplies a signing for *each* Mathlib tree on `Fin n`.
- `Spiro.attained` constructs a tree with adjacent centers and balanced leaf
  populations *before* quantifying over all its signings, and proves each
  signing costs at least the bound. Applying the first theorem to that witness
  proves equality.
- `Spiro.unique_maximizer` proves the equivalence for n ≥ 8.
  `Spiro.maximizers_iso` constructs a graph isomorphism between any two
  maximizers by matching centers and then their leaf sets.
- `Spiro.small_ties`, `Spiro.four`, and `Spiro.below_four` classify the
  smaller orders. `Spiro.stars` proves existence and the exact star formula.
  `Spiro.small_witnesses` exhibits the four-vertex path and the extra
  seven-vertex double star.

`MinIndex h k` means some signing has score 2k and every signing has score
at least 2k. The classification applies to arbitrary labeled trees.

The public definitions use `SimpleGraph.IsTree`, a total Boolean signing on
`Sym2 (Fin n)`, and Mathlib's unique simple walk. True means +1. Nonedges
do not matter. The public score is **twice** the paper's index because it
sums ordered pairs, including the zero diagonal. `Spiro.score_twice` proves
the factor. The floor is taken on the original index. No assertion is made
about the other half of the conjecture.

## Build and check

From `Spiro`, use the official Lean **4.37.0** distribution and the exact
dependencies in `lake-manifest.json`. Prefetch Mathlib for a faster first build.

```sh
lake exe cache get Challenge Solution
lake build
```

Run `lake env lean Audit.lean` after building to inspect the axioms. CI builds
`Challenge` and `Solution` separately, compares the statements using
`comparator.json`, and checks the solution with Lean’s kernel, con-ron, and
NanoDa. The nine placeholders in `Challenge.lean` mark the statements to prove.

## Proof guide

1. [Statement](Spiro/Statement.lean), [paths](Spiro/Paths.lean), and
   [pair sums](Spiro/PairSums.lean) set up the exact semantics. The
   [arithmetic](Spiro/Arithmetic.lean) imports only the standard library.
2. [DoubleStar](Spiro/DoubleStar.lean) and [Attainment](Spiro/Attainment.lean)
   construct a balanced witness, compute its cost exactly, and bound it
   without enumerating a lattice of candidate optimizers.
3. [Regions](Spiro/Regions.lean), [Colors](Spiro/Colors.lean), and
   [Glue](Spiro/Glue.lean) partition genuine trees into path-closed branches
   and combine edge signings. [Profiles](Spiro/Profiles.lean),
   [Join](Spiro/Join.lean), [Uniform](Spiro/Uniform.lean), and
   [Targeting](Spiro/Targeting.lean) prove the targeted-signing lemma.
   Instead of defining an LCA, the induction uses the exact path through
   the hub between distinct branches and preserves child paths otherwise.
4. [Side](Spiro/Side.lean) and [EdgeComparison](Spiro/EdgeComparison.lean)
   assemble the bridge estimate and select the two counts in sequence.
   [Shapes](Spiro/Shapes.lean) and [Equality](Spiro/Equality.lean) show how
   a tight estimate forces two adjacent centers to cover every edge.
5. [Sink](Spiro/Sink.lean), [Star](Spiro/Star.lean), and
   [Orientation](Spiro/Orientation.lean) track strict savings and isolate
   the ties. [Small](Spiro/Small.lean) proves the remaining small cases.
   [Isomorphism](Spiro/Isomorphism.lean) handles relabeling.
   [Solution](Solution.lean) exports the nine results.

James Chang used ChatGPT to generate the mathematical proof and the Lean
formalization. See the [working proof](docs/proof.md),
[verification record](docs/checks.md), and [provenance](formalization.yaml).
