#!/usr/bin/env python3
"""Check module headers and size limits across the repository's Lean sources."""

import json
from pathlib import Path
import subprocess
import sys


def main() -> None:
    root = Path(__file__).resolve().parents[2]
    listed = subprocess.check_output(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"], cwd=root
    )
    paths = {Path(name) for name in listed.decode().split("\0") if name}
    sources = {path for path in paths if path.suffix == ".lean"}
    projects = {path.parent for path in paths if path.name in {"lakefile.lean", "lakefile.toml"}}
    challenges = set()
    for project in sorted(projects):
        config = project / "comparator.json"
        if config in paths:
            module = json.loads((root / config).read_bytes())["challenge_module"]
            challenges.add(project / Path(*module.split(".")).with_suffix(".lean"))
    errors = [f"{path}: missing Challenge source" for path in sorted(challenges - sources)]
    for path in sorted(sources):
        file = root / path
        if file.is_symlink() or not file.is_file():
            errors.append(f"{path}: expected a regular Lean source file")
            continue
        source = file.read_bytes()
        lines = source.count(b"\n") + (bool(source) and not source.endswith(b"\n"))
        line_limit = 1000 if path in challenges else 10000
        if lines > line_limit:
            errors.append(f"{path}: {lines} lines exceeds the {line_limit}-line limit")
        if path in challenges and len(source) > 100 * 1024:
            errors.append(f"{path}: Challenge exceeds the 100 KiB limit")
        first_line = source.partition(b"\n")[0].removesuffix(b"\r")
        if path.name != "lakefile.lean" and first_line != b"module":
            errors.append(f"{path}: the first line must be `module`")
    if errors:
        sys.exit("\n".join(errors))
    print(f"Checked {len(sources)} Lean sources, including {len(challenges)} Challenge modules.")


if __name__ == "__main__":
    main()
