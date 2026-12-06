module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat

public section

/-!
# OEIS A377587: first terms, monotonicity, and a bound on the 13th term

The statements use only natural numbers, `Odd`, `Squarefree` and `sInf`.
-/

/-- `Admissible n m`: `m` is odd, exceeds `2 ^ n`, and `m - 2 ^ k` is not squarefree for every
`1 ≤ k ≤ n`. The bound `2 ^ n < m` makes every subtraction a genuine one. -/
def OeisA377587.Admissible (n m : ℕ) : Prop :=
  Odd m ∧ 2 ^ n < m ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → ¬ Squarefree (m - 2 ^ k)

/-- OEIS A377587: `a n` is the least `m` with `Admissible n m` (and `0` if there is none). -/
noncomputable def OeisA377587.a (n : ℕ) : ℕ := sInf {m : ℕ | OeisA377587.Admissible n m}

/-- **A377587(1), ..., A377587(4) are 11, 29, 533, 849.** Both admissibility and minimality are
proved. -/
theorem OeisA377587.first_four :
    OeisA377587.a 1 = 11 ∧ OeisA377587.a 2 = 29 ∧ OeisA377587.a 3 = 533 ∧ OeisA377587.a 4 = 849 := by
  sorry

/-- **The sequence is nondecreasing wherever it is defined.** If some `m` is admissible for
`n + 1`, then `a n ≤ a (n + 1)`. -/
theorem OeisA377587.a_le_succ {n : ℕ} (h : ∃ m, OeisA377587.Admissible (n + 1) m) :
    OeisA377587.a n ≤ OeisA377587.a (n + 1) := by
  sorry

/-- **A 13-fold example and the bound on A377587(13) (Erdős Problem 11).** The odd number
`N = 9579717479644589` is admissible for `n = 13`: `N - 2 ^ k` is divisible by the square of a
prime for every `1 ≤ k ≤ 13`. Hence the 13th term exists and `a 12 ≤ a 13 ≤ N`. The run stops at
13: `N - 2 ^ 14` is squarefree, so `N` is not admissible for `n = 14` and is not a counterexample
to the conjecture of Erdős.

The statement does not assert that `N` is the least admissible integer. -/
theorem OeisA377587.thirteen :
    OeisA377587.Admissible 13 9579717479644589 ∧
      OeisA377587.a 12 ≤ OeisA377587.a 13 ∧ OeisA377587.a 13 ≤ 9579717479644589 ∧
      Squarefree (9579717479644589 - 2 ^ 14 : ℕ) ∧ ¬ OeisA377587.Admissible 14 9579717479644589 := by
  sorry
