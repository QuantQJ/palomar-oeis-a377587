# a(13) of OEIS A377587 is 9579717479644589

[A377587](https://oeis.org/A377587): the least odd m > 1 such that m - 2^k is not squarefree for all
1 <= k <= n (Erdős Problem 11). Twelve terms were known, with none further below 2^50 (Hercher).

- **Proved in Lean 4** (`Solution.lean`; `Challenge.lean` holds the statements):
  - the sequence is defined (`OeisA377587.a`), and a(1), ..., a(4) = 11, 29, 533, 849 with minimality;
  - a(n) <= a(n+1) whenever a(n+1) exists;
  - N = 9579717479644589 is admissible for n = 13 (prime-square witnesses 3, 13, 19, 101, 7, 5, 3,
    29, 23, 41, 11, 17, 3), so a(13) exists and a(12) <= a(13) <= N. With Hercher's search this gives
    2^50 < a(13) <= N < 2^53.1, the first published upper bound for a(13);
  - N - 2^14 is squarefree, so the run has length exactly 13.
  The Lean theorems do not assert that N is the least admissible integer.
- **Minimality, by computation:** an exhaustive sieve of every odd integer from 2^50 to N found no
  other example (984,154 intervals, finished December 5, 2026). See `computation/` and
  `paper/a377587-a13.pdf`. This has not been independently repeated.

Note and full archive (including the interval database): https://doi.org/10.5281/zenodo.24889451

Build: `lake build` (Lean 4.35.0, Mathlib v4.35.0). Axioms: `propext`, `Classical.choice`, `Quot.sound`.

`computation/`: `a377587_interval.cpp` (the sieve), `a377587_fleet.py` (the coordinator as run),
`a377587_live.json` (final report), `verify.py` (witness and coverage checks; the interval database
is in the Zenodo record), `a377587_verify.gp` (PARI/GP check of a hit).

For optional [interval replay](computation/README.md#optional-interval-replay),
`computation/a377587_replay.cpp` is a separate C++17 implementation.
`test_replay.py` compares it with the archived sieve and runs the filter
and sieve tests in `replay_masks.cpp` and `replay_marks.cpp`.

Licence: Apache-2.0.

## Feedback

- If you know an earlier statement, proof or formalization of a result here, please [open an issue](https://github.com/QuantQJ/palomar-oeis-a377587/issues/new) with the reference.
- Reports of an error, a gap in a proof, or a statement that does not say what this README claims are welcome the same way.
