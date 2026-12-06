module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.Group.Nat.Even

public section

/-!
# A 13-fold example for OEIS A377587

The statement uses only natural numbers, `Odd` and `Squarefree`.
-/

/-- **A 13-fold example for OEIS A377587 (Erdős Problem 11).** The odd number
`9579717479644589` has the property that `9579717479644589 - 2^k` is divisible by the square of a
prime, hence is not squarefree, for every `1 ≤ k ≤ 13`. Consequently the 13th term of A377587
(the least odd `m` such that `m - 2^k` is not squarefree for all `1 ≤ k ≤ 13`) is at most
`9579717479644589`.

The statement does not assert minimality. -/
theorem OeisA377587.thirteen_fold_example :
    Odd (9579717479644589 : ℕ) ∧ 2 ^ 13 < (9579717479644589 : ℕ) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 13 → ¬ Squarefree (9579717479644589 - 2 ^ k) := by
  sorry
