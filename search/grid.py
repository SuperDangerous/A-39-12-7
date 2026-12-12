"""Enumerate the projections of the 31 four-point lines onto a 3 by 5 grid.
Coordinates 0..4, 5..9, 10..14 form its rows. No input files or dependencies.
"""

from itertools import permutations
from collections import Counter

COLS = range(5)
ALL = (1 << 15) - 1
BITS = [1 << i for i in range(15)]


def projections(singles):
    # For each A point choose its list of triangles (A,B,C). The B and C
    # entries of that list are injective. Precompute possible lists.
    options = []
    for a in COLS:
        row = []
        neighbors = [i for i in COLS if i != a]
        for bmiss in ([None] if a == singles[0] else neighbors):
            if bmiss is not None and bmiss == singles[1]:
                continue
            bs = [b for b in neighbors if b != bmiss]
            for cs in permutations(neighbors, len(bs)):
                if any(b == c for b, c in zip(bs, cs)):
                    continue
                cmiss = next((c for c in neighbors if c not in cs), None)
                if cmiss is not None and cmiss == singles[2]:
                    continue
                bc = sum(1 << (5 * b + c) for b, c in zip(bs, cs))
                doubles = []
                if bmiss is not None:
                    doubles = [BITS[a] | BITS[5 + bmiss], BITS[a] | BITS[10 + cmiss]]
                triangles = [
                    BITS[a] | BITS[5 + b] | BITS[10 + c] for b, c in zip(bs, cs)
                ]
                row.append(
                    (
                        0 if bmiss is None else BITS[bmiss] | BITS[5 + cmiss],
                        bc,
                        doubles + triangles,
                    )
                )
        options.append(row)
    bc_all = sum(1 << (5 * b + c) for b in COLS for c in COLS if b != c)
    # Faster final test: the leftover BC pairs have to match the nonsingle
    # B points bijectively to the nonsingle C points.
    bs = [b for b in COLS if b != singles[1]]
    cs = [c for c in COLS if c != singles[2]]
    matchings = {}
    for p in permutations(cs):
        if all(b != c for b, c in zip(bs, p)):
            edges = sum(1 << (5 * b + c) for b, c in zip(bs, p))
            matchings[edges] = [BITS[5 + b] | BITS[10 + c] for b, c in zip(bs, p)]
    initial = [BITS[5 * i + x] for i, x in enumerate(singles) if x is not None]
    if not initial:
        initial = [0]  # one line consists entirely of outside points

    def extend(a, omitted, free, blocks):
        if a == 5:
            if free in matchings:
                yield blocks + matchings[free]
            return
        for miss, bc, extra in options[a]:
            if not (miss & omitted) and bc & free == bc:
                yield from extend(a + 1, omitted | miss, free ^ bc, blocks + extra)

    yield from extend(0, 0, bc_all, initial)


def classes(blocks):
    # Lines through an outside point partition the 15 grid points into
    # six or seven nonempty sets. If six, include the unique empty trace.
    by_point = [[] for _ in range(15)]
    for j, mask in enumerate(blocks):
        for i, bit in enumerate(BITS):
            if bit & mask:
                by_point[i].append((mask, 1 << j))

    def visit(uncovered, chosen, count):
        if not uncovered:
            if count == 7:
                yield chosen
            if count == 6 and blocks[0] == 0:
                yield chosen | 1
            return
        if count == 7:
            return
        first = (uncovered & -uncovered).bit_length() - 1
        for mask, label in by_point[first]:
            if mask & uncovered == mask:
                yield from visit(uncovered ^ mask, chosen | label, count + 1)

    return list(visit(ALL, 0, 0))


def clique(candidates, needed):
    # Pairwise intersection exactly one. Ignore capacity constraints,
    # giving even more possibilities than an actual design would have.
    while len(candidates) >= needed:
        p = candidates.pop()
        if needed == 1 or clique(
            [q for q in candidates if (p & q).bit_count() == 1], needed - 1
        ):
            return True
    return False


def main():
    if not clique([1 | (1 << i) for i in range(1, 8)], 7):
        raise RuntimeError("failed positive clique control")
    for s in [(None, None, None), (0, 0, 0), (0, 0, 1), (0, 1, 2)]:
        counts = Counter()
        for blocks in projections(s):
            if len(blocks) != 31:
                raise RuntimeError("projection size")
            choices = classes(blocks)
            # Find the largest compatible family up to seven.
            k = min(len(choices), 7)
            while k and not clique(choices.copy(), k):
                k -= 1
            counts[k] += 1
            if k == 7:
                raise RuntimeError(
                    f"compatible family requires further checking {blocks}"
                )
        if not counts:
            raise RuntimeError("empty enumeration")
        print(
            f"Grid {s}: {sum(counts.values())} projections, maximum compatible family {max(counts)}.",
            flush=True,
        )


if __name__ == "__main__":
    main()
