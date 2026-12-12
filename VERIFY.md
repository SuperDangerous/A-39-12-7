# Verifying A(39,12,7) = 21

The [paper](docs/A-39-12-7.pdf) gives the mathematical reduction and search rules. These instructions describe how to reproduce and challenge the computations. All commands start at the repository root.

## 1. Reproduce the searches without Lean

Use Python 3.10 or later and a C++20 compiler with 128-bit integer support. The scripts use `c++` unless you set `CXX`. Run on a 64-bit Unix-like system. This release was tested on Apple silicon with macOS.

```sh
python3 search/verify.py
python3 search/crosscheck/replay.py
```

The first command validates the [witness](search/21.txt) and checks the distance distribution. Of 210 pairs of words, 207 have distance 12 and three have distance 14. It then runs the cycle and grid enumerations. The second command repeats them using different branching rules.

| Quantity | Expected value |
| --- | ---: |
| Labelled systems on seven lines | 4,316,095 |
| Orbits under permutation of the line labels | 1,134 |
| Unordered systems of ordinary pairs | 17,298 |
| Assignments to the cycle | 805,348 |
| Exact-cover search nodes in the first search | 11,893,179 |
| Completed cycles | 0 |
| Grid projections before symmetry reduction | 76,032 |
| Grid orbits under row and column permutations | 141 |
| Maximum compatible family | 5 |

The first grid program fixes the singleton columns. Its four counts expand to 10,752 + 5 × 672 + 60 × 480 + 60 × 552 = 76,032. The compiled Lean program enumerates all labelled projections directly.

## 2. Check the Lean theorems

Install the official [Lean toolchain](https://lean-lang.org/install/) specified by [lean-toolchain](lean-toolchain). With Elan, run `elan toolchain install leanprover/lean4:v4.36.0` if needed. The formalisation uses the Lean standard library.

```sh
lake build
```

| File | What to inspect |
| --- | --- |
| [Packing.lean](lean/Packing.lean) | `Teams.Valid` encodes 39 coordinates, weight seven and pairwise intersection at most one. `Teams.reduction` restricts 22 words to the two profiles. |
| [Lower.lean](lean/Lower.lean) | `Teams.lower` checks the explicit 21-word construction by kernel evaluation. |
| [Bounds.lean](lean/Bounds.lean) | `Teams.upper22` rules out 23. `Teams.upper21_if` assumes both profile exclusions. |
| [Exact.lean](lean/Exact.lean) and [Replay.lean](lean/Replay.lean) | `Exact.sound` and `Cycle.certificate` justify rejecting a cover for a supplied residual graph and table. |
| [Grid.lean](lean/Grid.lean) | `Grid.sound` justifies rejection of a compatible seven-set in a supplied list. |
| [Sparse.lean](lean/Sparse.lean) | Additional reduction for the variant allowing at most seven ones per word. |

## 3. Regenerate and replay the cycle certificate

Make sure `lean` and `leanc` are on PATH. The verifier builds in a temporary directory. It checks the Lean sources again, runs the grid enumeration, generates the cycle certificate, checks the census and tests that a deliberately invalid first pivot is rejected. It then replays all 805,348 roots. A full run can take several minutes.

```sh
python3 verify.py
```

To skip generation, download [cycle.bin](https://github.com/SuperDangerous/A-39-12-7/releases/download/v1.0.0/cycle.bin) and run `python3 verify.py --certificate cycle.bin`. Both paths check the SHA-256 digest before replay.

```text
e06854f6281fcb41e851a852cd1c815e0b4dd0c8a809478e411c237b6f26e348  cycle.bin
```

[produce.cpp](cert/produce.cpp) creates the proof trees. [census.cpp](cert/census.cpp) counts line systems separately, checks that their orbits are disjoint and exhaustive, and compares the listed assignments with the required ones for each representative. The replay reconstructs all legal choices at each pivot.

The binary stream uses the following record types.

- Byte 255 precedes 16 one-byte masks on seven line labels.
- Byte 254 precedes six little-endian 16-bit masks for ordinary pairs, then the preorder list of pivots. A pivot for vertices *i* < *j* has index *j*(*j* − 1)/2 + *i*. The child order is defined by `Cycle.table`.
- Byte 253 ends the stream.

## 4. Additional checks

```sh
sh checks/run.sh
```

This optional run also needs CaDiCaL with LRAT output (tested with 2.1.2), `leanexport` and `nanoda_bin` on PATH. Set `CADICAL` to an alternative solver path if needed. It writes intermediate files under `checks/work/`.

- **Cycle.** [factors.cpp](checks/factors.cpp) allows disconnected cycles and postpones the connectivity test. Among 352 relaxed decompositions, 304 split into components of sizes 4 and 2, and 48 into three components of size 2. None is connected. These counts depend on the chosen representatives.
- **Grid.** [grid_sat.py](checks/grid_sat.py) checks the orbits and encodes the remaining incidences using 217 Boolean variables per projection. All 141 instances are unsatisfiable. A Python checker verifies the contradiction certificates by reverse unit propagation.
- **Lean.** [external.sh](checks/external.sh) exports ten statements and their dependencies for a second type checker, Nanoda. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.

The files `checks/types`, `checks/tri5` and `checks/trifull` hold representatives for these extra tests. The main verifier generates its inputs without reading them.

## What remains to review

The key question is whether every hypothetical packing maps to a tested instance. In particular, check the cycle symmetry reduction, the generation of traces and the candidate lists for outside points. The compiled executions also rely on their compilers and runtimes. The alternative searches share mathematical assumptions and were developed in the same investigation.

## Rebuild the paper

The figures are drawn in LaTeX. With pdfLaTeX installed, run the following twice from the repository root.

```sh
pdflatex -halt-on-error -output-directory=docs docs/A-39-12-7.tex
```
