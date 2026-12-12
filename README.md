# A(39,12,7) = 21

**[Read the two-page paper](docs/A-39-12-7.pdf)** · [LaTeX source](docs/A-39-12-7.tex) · [Lean proofs](lean) · [Verification guide](VERIFY.md)

Can a binary code have **22 words**, each with seven ones in 39 positions, if every pair of words must differ in at least 12 positions?

The proposed answer is **no**. [Brouwer’s table](https://aeb.win.tue.nl/codes/Andw.html#d12) lists 21–22, and a [21-word construction](search/21.txt) is already known. The contribution proposed here is the upper bound of 21.

**Research draft · Brendan Carroll · 12 December 2026.** AI models developed the argument and code. The result awaits independent review. Prior work establishing the same bound would be of interest.

## How the argument works

Two words sharing *t* ones differ in 14 − 2*t* positions. They can therefore share at most one. Think of each word as a team of seven drawn from 39 people. No two people may be teammates twice.

[Stanton, Stone and Ruet d’Auteuil (1991), Lemma 16](https://combinatorialpress.com/article/jcmcc/Volume%2010/vol-10-paper%207.pdf#page=7) reduced a hypothetical 22-word solution to two cases. The paper describes how to search each one.

| Case | What a solution needs | Search result |
| --- | --- | --- |
| Six-cycle | A completion of at least one of 805,348 assignments | No complete cover |
| Three-by-five grid | Seven mutually compatible sets in one of 76,032 projections | At most five |

## What Lean verifies

The Lean kernel checks the [21-word example](lean/Lower.lean), the [reduction to two cases](lean/Packing.lean) and the soundness of the [exact-cover](lean/Exact.lean) and [clique](lean/Grid.lean) checkers. The upper bound of 21 is **conditional in Lean**. See [`Teams.upper21_if`](lean/Bounds.lean) for the two hypotheses.

The paper and executable searches supply the exclusions. A complete formal proof would also need to link every possible packing to the enumerated inputs and certify the computations in the kernel.

## Reproduce the result

From the repository root, with Python 3.10+ and a C++20 compiler, run the two mathematical searches.

```sh
python3 search/verify.py
```

With Lean 4.36.0 installed, check the formal proofs, then regenerate and replay the certificate. No Mathlib or third-party Python packages are needed.

```sh
lake build
python3 verify.py
```

The [verification guide](VERIFY.md) explains the expected counts, alternative searches and certificate format. To report a counterexample, a missing case or an earlier reference, please [open an issue](https://github.com/SuperDangerous/A-39-12-7/issues).

## Sources

- A. E. Brouwer, [Bounds for binary constant weight codes](https://aeb.win.tue.nl/codes/Andw.html#d12). The [21-word code](https://aeb.win.tue.nl/codes/cwc/d12/a39.12.7.21) supplies the example used in this repository.
- R. Montemanni and D. H. Smith, [Heuristic Construction of Constant Weight Binary Codes](https://aris.supsi.ch/server/api/core/bitstreams/6260d047-dbaf-43dd-911b-82661b398a13/content#page=17), IDSIA-12-07 (2007), Table 12.
- R. G. Stanton, D. M. F. Stone and E. A. Ruet d’Auteuil, [Packings in Septuples](https://combinatorialpress.com/article/jcmcc/Volume%2010/vol-10-paper%207.pdf#page=7), JCMCC **10** (1991), 97–104. We use the frequency table on p. 103, with 31 lines of size four in the grid case.
