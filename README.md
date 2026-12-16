# Proofs

This repository is a collection of mathematical proofs.

- [The sharp upper bound for signed trees](Spiro/README.md) (Lean 4.37.0)

## Checking proofs

Run `lake build` in a proof folder for the regular local check. CI runs
sandboxed Comparator with Lean’s kernel, con-ron, and NanoDa. Push and pull
request runs cache compiled modules and their Lake traces. Mathlib projects
also cache their targeted dependency downloads.

Choose **Actions → CI → Run workflow** for a cold verification.
Manual runs rebuild the project modules from source and fetch pinned Mathlib
artifacts fresh for Spiro.

## Adding a Lean proof

Give each proof its own Lake project and `lean-toolchain` file. Start every Lean
proof source with `module` on its first line. Give the project a `comparator.json`
and add its folder to the [CI matrix](.github/workflows/ci.yml). CI scans the
repository’s Lean sources once per run.

For a Mathlib project, set `mathlib-cache-targets` to the space-separated Lean
targets whose dependencies to prefetch.

Licensed under the [MIT License](LICENSE).
