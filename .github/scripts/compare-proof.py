#!/usr/bin/env python3
"""Run sandboxed Comparator with the toolchain's con-ron and NanoDa."""

import json
from pathlib import Path
import subprocess
from tempfile import NamedTemporaryFile


config = json.loads(Path("comparator.json").read_bytes())
lean_bin = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
config["external_kernels"] = {
    "con-ron": [str(lean_bin / "con-ron"), "--verified", "--jobs=4"],
    "nanoda": [str(lean_bin / "nanoda_bin")],
}

with NamedTemporaryFile(mode="w", encoding="utf-8", suffix=".json") as temporary:
    json.dump(config, temporary)
    temporary.flush()
    subprocess.run(["lake", "comparator", "--config", temporary.name], check=True)
