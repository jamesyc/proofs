# Verification record

## December 20 manuscript revision, including uniqueness and small orders

Checked on 2026-12-21 UTC on macOS arm64 with Lean 4.37.0
(`8ace68f13a4e75a6379035dc8cb6366221ca8c1d`) and the pinned dependencies.

- A cold project build with `lake build Challenge Solution` passed after
  removing the project build cache and retaining third-party artifacts.
  The only warnings were the nine intentional placeholders in Challenge.
  The default `lake build` also passed.
- `lake env lean Audit.lean` checked all nine signatures and reported
  exactly `propext`, `Classical.choice`, and `Quot.sound` for each theorem.
- The repository source scan passed. The Challenge definitions and theorem
  headers matched the solution sources. The names in the audit, Comparator
  configuration, and formalization metadata agreed.

The local verification used Lean’s standard kernel. The CI workflow runs
sandboxed Comparator with the additional kernels. No result from that
workflow is claimed here for the nine-theorem version.

## Historical verification of the original bound and attainment

The checks and export hashes below cover the December 15 version with
only `Spiro.upper` and `Spiro.attained`.

Checked 2026-12-16 UTC on Linux x86-64, official Lean 4.37.0
(`8ace68f13a4e75a6379035dc8cb6366221ca8c1d`) and the exact Mathlib
revision in the manifest. All local Lean files begin with `module`.

- Clean project build, reusing only the matching third-party dependencies:
  `lake build Challenge` succeeded with exactly the two expected placeholder
  warnings. `lake build Solution` succeeded with no warnings.
- `lake env lean Audit.lean`: both `Spiro.upper` and `Spiro.attained`
  depend on exactly `propext`, `Classical.choice` and `Quot.sound`.
- Each exported file was made by `leanexport MODULE -- Spiro.upper Spiro.attained`
  under the project environment, replacing MODULE by Challenge or Solution.
  The export includes the transitive proof closure, not every declaration
  in the Mathlib source tree.
- Both `leanchecker --from-export Solution.ndjson` and
  `leanchecker-paranoid --from-export Solution.ndjson` accepted (exit 0).
- `con-ron --verified --jobs=4 --compare Challenge.ndjson Solution.ndjson`
  and the corresponding `con-leche` command both accepted (exit 0):
  11,563 solution declarations, 7,151 challenge declarations, both
  challenge goals justified by name.
- No separate Comparator wrapper or Nanoda result is claimed. The optional
  lean4lean binary did not read these compiled modules (incompatible header)
  and did not accept a file via `--from-export`; it is not counted as a pass.

For the current CI commands, see [Build and check](../README.md#build-and-check).

### SHA-256 of the original checked exports

```
fded0505322031f869696a6bc61d6dd160c067950a101eaa989f4cc1463786b3  Challenge.ndjson
4aa52de28e09a744dcafffd8e98b8853919bece85fabc7cd70cc0a48f82606c8  Solution.ndjson
```

These identify the original checked files, not a promise of byte-for-byte
matching output across machines or different parallel build schedules.
