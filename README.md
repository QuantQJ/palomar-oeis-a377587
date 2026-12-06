# a(13) of OEIS A377587 is 9579717479644589

[A377587](https://oeis.org/A377587): the least odd m > 1 such that m - 2^k is not squarefree for all
1 <= k <= n (Erdős Problem 11). Twelve terms were known, with none further below 2^50 (Hercher).

- **Upper bound, proved in Lean 4:** `Solution.lean` proves that N = 9579717479644589 is odd and
  N - 2^k is not squarefree for k = 1, ..., 13 (prime-square witnesses 3, 13, 19, 101, 7, 5, 3, 29,
  23, 41, 11, 17, 3). `Challenge.lean` is the statement. The Lean theorem does not assert minimality.
- **Minimality, by computation:** an exhaustive sieve of every odd integer from 2^50 to N found no
  other example (984,154 intervals, finished December 5, 2026). See `computation/` and
  `paper/a377587-a13.pdf`. This has not been independently repeated.

Note and full archive (including the interval database): https://doi.org/10.5281/zenodo.24889451

Build: `lake build` (Lean 4.35.0, Mathlib v4.35.0). Axioms: `propext`, `Classical.choice`, `Quot.sound`.

`computation/`: `a377587_interval.cpp` (the sieve), `a377587_fleet.py` (the coordinator as run),
`a377587_live.json` (final report), `verify.py` (witness and coverage checks; the interval database
is in the Zenodo record), `a377587_verify.gp` (PARI/GP check of a hit).

Licence: Apache-2.0.
