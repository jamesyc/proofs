#!/usr/bin/env python3
"""Run sandboxed Comparator with the toolchain's con-ron and NanoDa."""

import json
from pathlib import Path
import subprocess
import sys
from tempfile import NamedTemporaryFile


config = json.loads(Path("comparator.json").read_bytes())
lean_prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
challenge = Path(*config["challenge_module"].split(".")).with_suffix(".lean")
trusted_source_roots = (lean_prefix.resolve() / "src" / "lean", Path(".lake/packages").resolve())

# Parse the header without elaborating any Challenge code outside Comparator.
imports = subprocess.check_output(
    ["lake", "env", "lean", "--src-deps", str(challenge)], text=True
)
for path in sorted(set(imports.splitlines())):
    source = Path(path).resolve()
    if not source.is_file() or not any(source.is_relative_to(root) for root in trusted_source_roots):
        sys.exit(f"{challenge}: imports a source outside Lean and its Lake dependencies: {source}")

lean_bin = lean_prefix / "bin"
config["external_kernels"] = {
    "con-ron": [str(lean_bin / "con-ron"), "--verified", "--jobs=4"],
    "nanoda": [str(lean_bin / "nanoda_bin")],
}

with NamedTemporaryFile(mode="w", encoding="utf-8", suffix=".json") as temporary:
    json.dump(config, temporary)
    temporary.flush()
    subprocess.run(["lake", "comparator", "--config", temporary.name], check=True)
