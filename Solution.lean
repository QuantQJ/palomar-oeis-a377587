module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.IntervalCases

public section

/-!
# A 13-fold example for OEIS A377587: proof

For each exponent `k` the square of a prime dividing `9579717479644589 - 2^k` is exhibited:
3, 13, 19, 101, 7, 5, 3, 29, 23, 41, 11, 17, 3 for `k = 1, ..., 13`.
-/

private theorem OeisA377587.not_squarefree_of_sq_dvd (n p : ℕ) (hp : 1 < p) (h : p * p ∣ n) :
    ¬ Squarefree n := fun hs => by
  have := Nat.isUnit_iff.mp (hs p h)
  omega

/-- **A 13-fold example for OEIS A377587 (Erdős Problem 11).** The odd number
`9579717479644589` has the property that `9579717479644589 - 2^k` is divisible by the square of a
prime, hence is not squarefree, for every `1 ≤ k ≤ 13`. Consequently the 13th term of A377587
(the least odd `m` such that `m - 2^k` is not squarefree for all `1 ≤ k ≤ 13`) is at most
`9579717479644589`.

The statement does not assert minimality. -/
theorem OeisA377587.thirteen_fold_example :
    Odd (9579717479644589 : ℕ) ∧ 2 ^ 13 < (9579717479644589 : ℕ) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 13 → ¬ Squarefree (9579717479644589 - 2 ^ k) := by
  refine ⟨by decide, by norm_num, fun k h1 h13 => ?_⟩
  interval_cases k
  · exact OeisA377587.not_squarefree_of_sq_dvd _ 3 (by norm_num) (by norm_num)
  · exact OeisA377587.not_squarefree_of_sq_dvd _ 13 (by norm_num) (by norm_num)
  · exact OeisA377587.not_squarefree_of_sq_dvd _ 19 (by norm_num) (by norm_num)
  · exact OeisA377587.not_squarefree_of_sq_dvd _ 101 (by norm_num) (by norm_num)
  · exact OeisA377587.not_squarefree_of_sq_dvd _ 7 (by norm_num) (by norm_num)
  · exact OeisA377587.not_squarefree_of_sq_dvd _ 5 (by norm_num) (by norm_num)
  · exact OeisA377587.not_squarefree_of_sq_dvd _ 3 (by norm_num) (by norm_num)
  · exact OeisA377587.not_squarefree_of_sq_dvd _ 29 (by norm_num) (by norm_num)
  · exact OeisA377587.not_squarefree_of_sq_dvd _ 23 (by norm_num) (by norm_num)
  · exact OeisA377587.not_squarefree_of_sq_dvd _ 41 (by norm_num) (by norm_num)
  · exact OeisA377587.not_squarefree_of_sq_dvd _ 11 (by norm_num) (by norm_num)
  · exact OeisA377587.not_squarefree_of_sq_dvd _ 17 (by norm_num) (by norm_num)
  · exact OeisA377587.not_squarefree_of_sq_dvd _ 3 (by norm_num) (by norm_num)
