# Verification record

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

The verification script reproduces the commands and also checks the public
definition and theorem text. Its standalone finite examples are sanity checks,
not part of the formal argument. The archive omits third-party packages,
toolchains, generated modules and export files.

## SHA-256 of the checked exports

```
fded0505322031f869696a6bc61d6dd160c067950a101eaa989f4cc1463786b3  Challenge.ndjson
4aa52de28e09a744dcafffd8e98b8853919bece85fabc7cd70cc0a48f82606c8  Solution.ndjson
```

These identify the original checked files, not a promise of byte-for-byte
matching output across machines or different parallel build schedules.
