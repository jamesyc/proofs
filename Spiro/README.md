# The sharp upper bound for signed trees

For a signed tree, add the ±1 edge signs on the unique simple path between
two vertices, take the absolute value, then sum over distinct unordered pairs.
For **every n ≥ 5**, the maximum over trees of the minimum over edge signings
is **⌊(7n² − 20n + 24)/12⌋**. A balanced double star attains it.

This proves the upper half of Spiro’s conjecture for n ≥ 5. [Conjecture 6.4](https://arxiv.org/html/2106.11869v1#S6.Thmthm4)

Orden proves the same formula for the maximum among double stars and checks the
upper bound over all trees for 5 ≤ n ≤ 28 by exhaustive search. [Orden’s preprint](https://aixiv.online/abs/2612.05118)

Guo, Wang, and Wang give counterexamples to the lower half for n ≥ 30. [Disproof of the lower bound](https://arxiv.org/abs/2208.01984)

## What the code proves

- `Spiro.upper` supplies a signing for *each* Mathlib tree on `Fin n`.
- `Spiro.attained` constructs a tree with adjacent centers and balanced leaf
  populations *before* quantifying over all its signings, and proves each
  signing costs at least the bound. Applying the first theorem to that witness
  proves equality. No fixed input ordering, root or coloring is assumed.

The public definitions use `SimpleGraph.IsTree`, a total Boolean signing on
`Sym2 (Fin n)`, and Mathlib's unique simple walk. True means +1. Nonedges
do not matter. The public score is **twice** the paper's index because it
sums ordered pairs, including the zero diagonal. `Spiro.score_twice` proves
the factor; the floor is taken on the original index. No assertion is made
about the other half of the conjecture.

## Build and check

Use the official Lean **4.37.0** distribution, Python 3.10+ for the optional
check harness, and the exact dependencies in `lake-manifest.json`. From the
project root, with the matching Lean binaries on PATH:

```sh
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake build Challenge
lake build Solution
lake env lean Audit.lean
python3 verify.py
```

`lake build` defaults to the proof, not the statement skeleton. Challenge
and Solution are **separate roots**: do not import both together. The two
intentional `sorry` placeholders in `Challenge.lean` are precisely the goals;
the solution neither imports Challenge nor uses any placeholders or custom
axioms. `Spiro/Statement.lean` mirrors the definitions independently.

`python3 verify.py --source-only` checks the textual interface, pins, and
small regression examples (not proofs). The full script also checks the
axioms, exports exactly the two named theorems and their dependencies,
replays the solution using both bundled Lean checkers, then runs
`con-ron` and `con-leche` in verified comparison mode. It requires the
official distribution with these executables. The JSON file records the
interface and permitted axioms; the script runs the bundled checkers
directly and does not require a separate comparator wrapper.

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
   [Sink](Spiro/Sink.lean) and [Orientation](Spiro/Orientation.lean) handle
   balanced branches, stars, the five-vertex boundary, and mutual arrows.
   [Solution](Solution.lean) exports both conclusions.

James Chang used ChatGPT to generate the mathematical proof and the Lean
formalization. See the [working proof](docs/proof.md),
[verification record](docs/checks.md), and [provenance](formalization.yaml).
