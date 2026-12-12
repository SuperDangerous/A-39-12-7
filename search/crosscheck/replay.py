"""Alternative enumeration. All generated files reside in a temporary directory."""

from pathlib import Path
from tempfile import TemporaryDirectory
import sys
import os
import subprocess as sp

source = Path(__file__).resolve().parent
with TemporaryDirectory() as temp:

    def execute(args, data=None):
        return sp.run(
            args, cwd=temp, text=True, input=data, capture_output=True, check=True
        )

    for name in ["structures", "search"]:
        execute(
            [
                os.environ.get("CXX", "c++"),
                "-O3",
                "-std=c++20",
                str(source / (name + ".cpp")),
                "-o",
                name,
            ]
        )
    systems = execute(["./structures"]).stdout
    result = execute(["./search"], systems)
    rows = [s.split() for s in result.stderr.splitlines()]
    if result.stdout or len(systems.splitlines()) != 1134 or len(rows) != 1134:
        raise RuntimeError(result.stdout or "incomplete run")
    total = [int(rows[-1][i]) for i in [4, 5, 6]]
    if total[:2] != [17298, 805348]:
        raise RuntimeError(total)
    print(
        f"Cycle: 1134 types, {total[0]} unordered pair systems, {total[1]} cycle assignments, {total[2]} triangle search nodes. No solution."
    )
    for f in ["triangles.py", "alltri.py"]:
        execute([sys.executable, str(source / f)])
    output = execute([sys.executable, str(source / "colors.py")]).stdout
    if "HIT" in output or len(output.splitlines()) != 141:
        raise RuntimeError(output)
    print("Grid: 22 + 119 representative projections. No solution.")
