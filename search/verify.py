"""Offline replay. Requires Python >= 3.10 and a C++20 compiler."""

from pathlib import Path
from itertools import combinations
from tempfile import TemporaryDirectory
from collections import Counter
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def check(ok, message):
    if not ok:
        raise ValueError(message)


def witness(v, size):
    rows = (HERE / f"{size}.txt").read_text().splitlines()
    check(len(rows) == size, "wrong family size")
    check(
        all(len(x) == v and set(x) <= set("01") and x.count("1") == 7 for x in rows),
        "malformed code",
    )
    pairs = [
        p
        for row in rows
        for p in combinations([i for i, b in enumerate(row) if b == "1"], 2)
    ]
    check(len(pairs) == len(set(pairs)), "repeated pair")
    distances = Counter(
        sum(a != b for a, b in zip(x, y)) for x, y in combinations(rows, 2)
    )
    check(min(distances) >= 12, "distance violation")
    print(
        f"Length {v}: {size} codewords, {len(pairs)} distinct pairs, distances {dict(sorted(distances.items()))}.",
        flush=True,
    )


def profiles():
    # Enumerate the surviving line sizes. Track the number
    # of incidences and the sum of (r-3)(r-4)/2, which cannot exceed 3.
    result = []

    def visit(r, left, inc, cost, counts):
        if inc < 0 or inc > r * left or cost > 3:
            return
        if r == 1:
            if inc == left and cost + 3 * left <= 3:
                result.append((left, *counts))
            return
        for n in range(left + 1):
            visit(
                r - 1,
                left - n,
                inc - n * r,
                cost + n * ((r - 3) * (r - 4) // 2),
                [n] + counts,
            )

    # Zero and sizes >= 7 already cost >= 6 individually.
    visit(6, 39, 154, 0, [])
    survivors = []
    for row in result:
        a, b, c, d, e, f = row
        if (e or f) and a + b + c < (6 if f else 5):
            continue
        if b and not a + c + e + f and b == 1:
            continue
        survivors.append(row)
    check(
        sorted(survivors) == [(0, 0, 2, 37, 0, 0), (0, 0, 5, 31, 3, 0)],
        "unexpected profiles",
    )
    print(
        f"{len(result)} arithmetic profiles. Survivors (counts for sizes 1 to 6) {sorted(survivors)}.",
        flush=True,
    )


def run(command, expected):
    s = subprocess.run(
        command, cwd=HERE, check=True, text=True, stdout=subprocess.PIPE
    ).stdout
    print(s, end="", flush=True)
    check(s.strip() == expected.strip(), "unexpected enumeration totals")


if __name__ == "__main__":
    witness(39, 21)
    profiles()
    with TemporaryDirectory() as d:
        binary = str(Path(d) / "cycle")
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-O3",
                "-std=c++20",
                "cycle.cpp",
                "-o",
                binary,
            ],
            cwd=HERE,
            check=True,
        )
        run(
            [binary],
            "Cycle: 4316095 labeled systems, 1134 types, 805348 cycle assignments, 11893179 completion nodes, zero solutions.",
        )
    run(
        [sys.executable, "grid.py"],
        """Grid (None, None, None): 10752 projections, maximum compatible family 5.
Grid (0, 0, 0): 672 projections, maximum compatible family 4.
Grid (0, 0, 1): 480 projections, maximum compatible family 3.
Grid (0, 1, 2): 552 projections, maximum compatible family 5.""",
    )
    print("All checks passed.")
