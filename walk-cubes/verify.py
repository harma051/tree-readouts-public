"""Rebuild all Lean files in a fresh folder using the standard library."""

import os
import shutil
import subprocess
import sys
from pathlib import Path
from uuid import uuid4


def main():
    root = Path(__file__).resolve().parent
    exe = shutil.which(sys.argv[1] if len(sys.argv) > 1 else "lean")
    if not exe:
        raise SystemExit(
            "Pass the path to Lean 4.19.0 or install the pinned toolchain."
        )
    lean = os.path.abspath(exe)
    build = root / (".lean-" + uuid4().hex)
    build.mkdir()
    try:
        shutil.copyfile(root / "lean-toolchain", build / "lean-toolchain")
        version = subprocess.check_output(
            [lean, "--version"], cwd=build, text=True
        ).strip()
        print(version, flush=True)
        if "version 4.19.0," not in version:
            raise RuntimeError("Need Lean 4.19.0")
        names = "Twin Core Ball Plan Wave Parts Decode Dual Collect Switches Cube Tags Weighted Result Indexing".split()
        for name in names:
            number = {"Twin": 3, "Result": 4, "Indexing": 2}.get(name, 0)
            file = name + ".lean"
            shutil.copyfile(root / file, build / file)
            result = subprocess.run(
                [lean, "-DwarningAsError=true", "-o", name + ".olean", file],
                cwd=build,
                env=dict(os.environ, LEAN_PATH=str(build)),
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                encoding="utf-8",
            )
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            reports = [line for line in result.stdout.splitlines() if "axioms" in line]
            if len(reports) != number:
                raise RuntimeError("Missing axiom reports")
            for line in reports:
                if "does not depend on any axioms" in line:
                    continue
                if "depends on axioms: [" not in line or not set(
                    line.split("[")[1].rstrip("]").split(", ")
                ) <= {"propext", "Quot.sound", "Classical.choice"}:
                    raise RuntimeError(line)
        print("PASS: 15 Lean modules and 9 selected axiom reports")
    finally:
        for file in build.iterdir():
            file.unlink()
        build.rmdir()


if __name__ == "__main__":
    main()
