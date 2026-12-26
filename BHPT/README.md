# Exact tree packings in complete graphs

James Chang · [Project page](https://jamesyc.github.io/proofs/exact-tree-packings/) · [Revised manuscript PDF](exact-tree-packings.pdf) · [TeX source](exact-tree-packings.tex) · [Hexagon](https://hexagonmath.org/2612.03706v1) · [Zenodo v1 DOI](https://doi.org/10.5281/zenodo.25312605)

## The result

The Lean formalization proves that for every integer $n$ at or above a fixed,
computable threshold, any finite family of trees with at most $n$ edges per
tree and at most $n(2n+1)$ edges in total packs edge-disjointly into
$K_{2n+1}$. Trees may have arbitrary maximum degree within the size cap, and
each is embedded injectively. At the full edge budget
$n(2n+1)=\binom{2n+1}{2}$, the images partition the host edges.

The revised manuscript's Theorem 1.1 gives a conditional packing statement
at the candidate cutoff $n\ge 10^{2498}$, assuming the quantitative core,
exposure, matching, and terminal estimates in Section 6. The eight named
arguments and their source concordance are included in Appendices F, G, and I.
Independent verification of the full quantitative chain is still outstanding.

## From Ringel to BHPT

Ringel's conjecture asks for a decomposition of $K_{2n+1}$ into $2n+1$
copies of a single prescribed $n$-edge tree. Montgomery, Pokrovskiy, and
Sudakov proved the conjecture for sufficiently large $n$. Keevash and
Staden independently proved it in a more general setting of quasirandom
hosts. [Montgomery–Pokrovskiy–Sudakov](https://doi.org/10.1007/s00039-021-00576-2) ·
[Keevash–Staden](https://arxiv.org/abs/2004.09947)

Böttcher, Hladký, Piguet, and Taraz (BHPT) proposed allowing all the guest
trees to vary in size and shape while keeping Ringel's host and edge
budget. Their conjecture recovers Ringel's by taking $2n+1$ copies of the
same $n$-edge tree. The Lean proof establishes the large-order form of this
broader packing problem. [BHPT, Conjecture 43](https://arxiv.org/pdf/1404.0697#page=36)

A neighboring problem is the Gyárfás–Lehel Tree Packing Conjecture, which
prescribes one tree of each order from $1$ to $m$ and asks for a
decomposition of $K_m$. Its largest guest spans the host.
[BHPT, Conjecture 1](https://arxiv.org/pdf/1404.0697#page=1)

## Proof outline

Section 2 shows that every input family has at least one of three
properties. Its total nonleaf core is small, it has many vertices adjacent
to leaves, or it has many vertex-disjoint 17-edge paths whose vertices
all have degree two. Given the required packing estimates, each applicable
case gives a construction for the whole family.

The leaf-parent and bare-path cases share a randomized placement step
that tracks unused host edges and unused vertices for each guest
separately. They then complete the packing by assigning the reserved
leaves or routing the prescribed paths. Section 6 and the technical
appendices describe the estimates behind the candidate cutoff and the two
order ranges used in the conditional assembly.

## Lean formalization

The [Lean 4.37.0 development](BHPT/VerifiedBHPT.lean) proves packing of the
original unrestricted family for every $n$ at or above
`BHPT.explicitBHPTCutoff`. Each embedding is injective and the image edges
are pairwise disjoint across guests. The [formal cutoff](Numeric-Cutoff.md)
is a computable natural number defined by the three branch requirements.
This threshold is strictly larger than the manuscript’s conditional
$10^{2498}$ cutoff. The Lean development verifies the unrestricted
large-order theorem at its own threshold.

| Declaration | Result |
| --- | --- |
| `BHPT.bhptAtExplicitCutoff` | Packing at the formal cutoff in guest-edge units. |
| `BHPT.packOriginalAtExplicitHostOrder` | The same result in host-vertex units. |
| `BHPT.largeOrderBHPT` | Existence of a single threshold for all families. |
| `BHPT.Paper.decomposes` | A packing that fills the edge budget covers each host edge once. |

The [Challenge](Challenge.lean) states the eventual packing and decomposition
results using only Lean’s standard library. The [Solution](Solution.lean)
exports the proof and CI compares the named declarations with
[Comparator](comparator.json). The [project metadata](formalization.yaml)
records the manuscript alignment, archive provenance, and verification status.

Run the local kernel check and declaration audit from `BHPT/` with the
pinned toolchain. Lake passes a 4096 MiB per-process memory limit to Lean.

```sh
lake build
lake env lean Audit.lean
```

## Citation

```bibtex
@misc{chang2026exacttreepackings,
  author       = {Chang, James},
  title        = {Exact tree packings in complete graphs for large size caps},
  year         = {2026},
  month        = dec,
  howpublished = {Hexagon},
  note         = {Preprint, hexagon:2612.03706v1},
  url          = {https://hexagonmath.org/2612.03706v1}
}
```

## Build

Build the PDF with three runs of `pdflatex exact-tree-packings.tex`.
