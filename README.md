# Proofs

This repository is a collection of mathematical proofs.

- [A counterexample to Lyubich’s pinching lemma for Jordan curves](LyubichPinching/README.md) (Lean 4.37.0) · [Project page](https://jamesyc.github.io/proofs/lyubich-pinching/) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25673363) · [Hexagon](https://hexagonmath.org/2612.08937v1) · [aiXiv](https://aixiv.online/abs/2612.11074v1)
- [A resolution of Spiro’s signed-tree conjecture](Spiro/README.md) (Lean 4.37.0) · [Project page](https://jamesyc.github.io/proofs/spiro/) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25471920) · [Hexagon](https://hexagonmath.org/2612.05272v1) · [aiXiv](https://aixiv.online/abs/2612.07857v1) · [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000122&version=1)
- [Pivot Gray codes for spanning trees](PivotGray/README.md) (Lean 4.37.0) · [Project page](https://jamesyc.github.io/proofs/pivot-gray-codes/) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25308006) · [Hexagon](https://hexagonmath.org/abs/2612.03113v1)
- [Polynomial dependence in the Erdős–Pósa theorem for planar minors](ErdosPosa/README.md) (Lean 4.37.0) · [Project page](https://jamesyc.github.io/proofs/erdos-posa/) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25309237) · [Hexagon](https://hexagonmath.org/2612.03711v1)
- [Exact tree packings in complete graphs](BHPT/README.md) (Lean 4.37.0) · [Project page](https://jamesyc.github.io/proofs/exact-tree-packings/) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25312605) · [Hexagon](https://hexagonmath.org/abs/2612.03706v1)

## Checking proofs

Run `lake build` in a proof folder for the regular local check. CI runs
sandboxed Comparator with Lean’s kernel, con-ron, and NanoDa. Push and pull
request runs cache compiled modules and their Lake traces. Mathlib projects
also cache their targeted dependency downloads.

Choose **Actions → CI → Run workflow** for a cold verification of all proofs.
Manual runs rebuild project modules from source and fetch fresh, pinned Mathlib
artifacts for projects with Mathlib prefetch configured.

## Adding a Lean proof

Give each proof its own Lake project and `lean-toolchain` file. Start every Lean
proof source with `module` on its first line. Give the project a `comparator.json`
and add its folder to the [CI matrix](.github/workflows/ci.yml). CI scans the
repository’s Lean sources once per run.

For a Mathlib project, set `mathlib-cache-targets` to the space-separated Lean
targets whose dependencies to prefetch.

Licensed under the [MIT License](LICENSE).
