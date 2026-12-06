module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

public section

/-!
# OEIS A377587: first terms, monotonicity, and a bound on the 13th term (proofs)

The statements use only natural numbers, `Odd`, `Squarefree` and `sInf`.
-/

/-- `Admissible n m`: `m` is odd, exceeds `2 ^ n`, and `m - 2 ^ k` is not squarefree for every
`1 ≤ k ≤ n`. The bound `2 ^ n < m` makes every subtraction a genuine one. -/
def OeisA377587.Admissible (n m : ℕ) : Prop :=
  Odd m ∧ 2 ^ n < m ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → ¬ Squarefree (m - 2 ^ k)

/-- OEIS A377587: `a n` is the least `m` with `Admissible n m` (and `0` if there is none). -/
noncomputable def OeisA377587.a (n : ℕ) : ℕ := sInf {m : ℕ | OeisA377587.Admissible n m}

namespace OeisA377587

private theorem not_squarefree_of_sq_dvd (n p : ℕ) (hp : 1 < p) (h : p * p ∣ n) :
    ¬ Squarefree n := fun hs => by
  have := Nat.isUnit_iff.mp (hs p h)
  omega

/-- Boolean squarefree test valid below `31 ^ 2`. -/
private def sqTest (n : ℕ) : Bool :=
  n != 0 && [2, 3, 5, 7, 11, 13, 17, 19, 23, 29].all fun p => n % (p * p) != 0

private theorem squarefree_of_sqTest {n : ℕ} (hn : n < 961) (h : sqTest n = true) : Squarefree n := by
  simp only [sqTest, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_cons, List.all_nil,
    Bool.and_true] at h
  obtain ⟨h0, h2, h3, h5, h7, h11, h13, h17, h19, h23, h29⟩ := h
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  have hle : p * p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd
  have hp31 : p < 31 := by nlinarith
  have hm : n % (p * p) = 0 := Nat.mod_eq_zero_of_dvd hd
  interval_cases p <;> first | omega | (exact absurd hp (by norm_num))

/-- For every odd `m` in the range some `k ≤ n` passes the test. -/
private def rangeOK (n lo hi : ℕ) : Bool :=
  (List.range hi).all fun m =>
    m % 2 == 0 || m ≤ lo || (List.range (n + 1)).any fun k => 1 ≤ k && sqTest (m - 2 ^ k)

private theorem not_admissible_of_rangeOK {n hi : ℕ} (hhi : hi ≤ 961) (h : rangeOK n (2 ^ n) hi = true)
    {m : ℕ} (hm : m < hi) : ¬ Admissible n m := by
  rintro ⟨hodd, hlt, hall⟩
  have := List.all_eq_true.mp h m (List.mem_range.mpr hm)
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true] at this
  rcases this with (h2 | h2) | ⟨k, hk, hk1, hk2⟩
  · rcases hodd with ⟨c, rfl⟩; omega
  · omega
  · exact hall k hk1 (by omega)
      (squarefree_of_sqTest (lt_of_le_of_lt (Nat.sub_le _ _) (by omega)) hk2)

private theorem a_eq {n v : ℕ} (hv : Admissible n v) (hmin : ∀ m, m < v → ¬ Admissible n m) : a n = v := by
  apply le_antisymm (Nat.sInf_le hv)
  apply le_csInf ⟨v, hv⟩
  intro m hm
  by_contra hlt
  exact hmin m (by omega) hm

private theorem adm11 : Admissible 1 11 :=
  ⟨by decide, by norm_num, fun k h1 h2 => by
    interval_cases k
    exact not_squarefree_of_sq_dvd _ 3 (by norm_num) (by norm_num)⟩
private theorem adm29 : Admissible 2 29 :=
  ⟨by decide, by norm_num, fun k h1 h2 => by
    interval_cases k
    · exact not_squarefree_of_sq_dvd _ 3 (by norm_num) (by norm_num)
    · exact not_squarefree_of_sq_dvd _ 5 (by norm_num) (by norm_num)⟩
private theorem adm533 : Admissible 3 533 :=
  ⟨by decide, by norm_num, fun k h1 h2 => by
    interval_cases k
    · exact not_squarefree_of_sq_dvd _ 3 (by norm_num) (by norm_num)
    · exact not_squarefree_of_sq_dvd _ 23 (by norm_num) (by norm_num)
    · exact not_squarefree_of_sq_dvd _ 5 (by norm_num) (by norm_num)⟩
private theorem adm849 : Admissible 4 849 :=
  ⟨by decide, by norm_num, fun k h1 h2 => by
    interval_cases k
    · exact not_squarefree_of_sq_dvd _ 11 (by norm_num) (by norm_num)
    · exact not_squarefree_of_sq_dvd _ 13 (by norm_num) (by norm_num)
    · exact not_squarefree_of_sq_dvd _ 29 (by norm_num) (by norm_num)
    · exact not_squarefree_of_sq_dvd _ 7 (by norm_num) (by norm_num)⟩

set_option maxRecDepth 100000 in
/-- **A377587(1), ..., A377587(4) are 11, 29, 533, 849.** Both admissibility and minimality are
proved. -/
theorem first_four :
    a 1 = 11 ∧ a 2 = 29 ∧ a 3 = 533 ∧ a 4 = 849 :=
  ⟨a_eq adm11 fun _ h => not_admissible_of_rangeOK (hi := 11) (by norm_num) (by decide) h,
   a_eq adm29 fun _ h => not_admissible_of_rangeOK (hi := 29) (by norm_num) (by decide) h,
   a_eq adm533 fun _ h => not_admissible_of_rangeOK (hi := 533) (by norm_num) (by decide) h,
   a_eq adm849 fun _ h => not_admissible_of_rangeOK (hi := 849) (by norm_num) (by decide) h⟩

private theorem admissible_of_succ {n m : ℕ} (h : Admissible (n + 1) m) : Admissible n m :=
  ⟨h.1, lt_trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)) h.2.1,
    fun k h1 hk => h.2.2 k h1 (by omega)⟩

/-- **The sequence is nondecreasing wherever it is defined.** If some `m` is admissible for
`n + 1`, then `a n ≤ a (n + 1)`. -/
theorem a_le_succ {n : ℕ} (h : ∃ m, Admissible (n + 1) m) :
    a n ≤ a (n + 1) :=
  Nat.sInf_le (admissible_of_succ (Nat.sInf_mem (s := {m | Admissible (n + 1) m}) h))

private def q : ℕ := 141304188799

set_option maxRecDepth 100000 in
private theorem q_small : ∀ c : ℕ, c < 5210 → 2 ≤ c → q % c ≠ 0 := by decide

private theorem q_squarefree : Squarefree q := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp ⟨c, hc⟩
  have hp2 := hp.two_le
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; simp [q] at hc
    · exact h
  by_cases hsmall : p < 5210
  · exact q_small p hsmall hp2 (by rw [hc]; simp [Nat.mul_assoc])
  · have hc1 : c < 5210 := by
      by_contra hge
      have : 5210 * 5210 * 5210 ≤ p * p * c :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      have hq : q = 141304188799 := rfl
      omega
    have hc2 : c = 1 := by
      by_contra hne
      exact q_small c hc1 (by omega) (by rw [hc]; simp)
    subst hc2
    have hq : p * p = 141304188799 := by simpa [q] using hc.symm
    have h1 : 375904 < p := by by_contra h; have : p * p ≤ 375904 * 375904 := Nat.mul_le_mul (by omega) (by omega); omega
    have h2 : p < 375905 := by by_contra h; have : 375905 * 375905 ≤ p * p := Nat.mul_le_mul (by omega) (by omega); omega
    omega

private theorem sq14 : Squarefree (9579717479644589 - 2 ^ 14 : ℕ) := by
  have h : (9579717479644589 - 2 ^ 14 : ℕ) = 5 * (7 * (13 * (149 * q))) := by norm_num [q]
  rw [h]
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  have p149 : Nat.Prime 149 := by norm_num
  rw [Nat.squarefree_mul_iff]; refine ⟨by norm_num [q], p5.prime.squarefree, ?_⟩
  rw [Nat.squarefree_mul_iff]; refine ⟨by norm_num [q], p7.prime.squarefree, ?_⟩
  rw [Nat.squarefree_mul_iff]; refine ⟨by norm_num [q], p13.prime.squarefree, ?_⟩
  rw [Nat.squarefree_mul_iff]; exact ⟨by norm_num [q], p149.prime.squarefree, q_squarefree⟩

/-- **A 13-fold example and the bound on A377587(13) (Erdős Problem 11).** The odd number
`N = 9579717479644589` is admissible for `n = 13`: `N - 2 ^ k` is divisible by the square of a
prime for every `1 ≤ k ≤ 13`. Hence the 13th term exists and `a 12 ≤ a 13 ≤ N`. The run stops at
13: `N - 2 ^ 14` is squarefree, so `N` is not admissible for `n = 14` and is not a counterexample
to the conjecture of Erdős.

The statement does not assert that `N` is the least admissible integer. -/
theorem thirteen :
    Admissible 13 9579717479644589 ∧
      a 12 ≤ a 13 ∧ a 13 ≤ 9579717479644589 ∧
      Squarefree (9579717479644589 - 2 ^ 14 : ℕ) ∧ ¬ Admissible 14 9579717479644589 := by
  have hadm : Admissible 13 9579717479644589 :=
    ⟨by decide, by norm_num, fun k h1 h13 => by
      interval_cases k
      · exact not_squarefree_of_sq_dvd _ 3 (by norm_num) (by norm_num)
      · exact not_squarefree_of_sq_dvd _ 13 (by norm_num) (by norm_num)
      · exact not_squarefree_of_sq_dvd _ 19 (by norm_num) (by norm_num)
      · exact not_squarefree_of_sq_dvd _ 101 (by norm_num) (by norm_num)
      · exact not_squarefree_of_sq_dvd _ 7 (by norm_num) (by norm_num)
      · exact not_squarefree_of_sq_dvd _ 5 (by norm_num) (by norm_num)
      · exact not_squarefree_of_sq_dvd _ 3 (by norm_num) (by norm_num)
      · exact not_squarefree_of_sq_dvd _ 29 (by norm_num) (by norm_num)
      · exact not_squarefree_of_sq_dvd _ 23 (by norm_num) (by norm_num)
      · exact not_squarefree_of_sq_dvd _ 41 (by norm_num) (by norm_num)
      · exact not_squarefree_of_sq_dvd _ 11 (by norm_num) (by norm_num)
      · exact not_squarefree_of_sq_dvd _ 17 (by norm_num) (by norm_num)
      · exact not_squarefree_of_sq_dvd _ 3 (by norm_num) (by norm_num)⟩
  exact ⟨hadm, a_le_succ ⟨_, hadm⟩, Nat.sInf_le hadm, sq14,
    fun h => h.2.2 14 (by norm_num) le_rfl sq14⟩

end OeisA377587
