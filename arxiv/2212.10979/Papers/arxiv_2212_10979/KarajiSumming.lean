module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Teimoori Faal, "On Gosper-Karaji
   algebraic Identities", arXiv:2212.10979, https://arxiv.org/abs/2212.10979. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify

/-!
# Karaji's L-Summing Method in Two and Three Dimensions

This module formalizes the algebraic and combinatorial core of Section 1 (Introduction) of Hossein
Teimoori Faal, *On Gosper-Karaji algebraic Identities* (`arXiv:2212.10979`,
`GosperKarajiDec2022.tex`, lines 101–169 and 203–230), covering
Karaji's classical cubic sum identity, the 2D and 3D L-summing equations, the univariate and
bivariate specializations, and counterexamples plus repaired theorems for the two algebraic
discrepancies in Section 1 (Eq. (4) and Example 1.3).

## Main declarations

- **2D L-summing, cubic sum, and univariate specialization**:
  `Papers.arxiv_2212_10979.karaji_L_sum_2d`,
  `Papers.arxiv_2212_10979.karaji_L_sum_2d_zero`,
  `Papers.arxiv_2212_10979.karaji_sum_cubes`,
  `Papers.arxiv_2212_10979.karaji_sum_cubes_ring`,
  `Papers.arxiv_2212_10979.karaji_L_sum_univariate`,
  `Papers.arxiv_2212_10979.karaji_L_sum_univariate_mul`,
  `Papers.arxiv_2212_10979.karaji_L_sum_univariate_one`
- **3D L-summing and erratum repairs**:
  `Papers.arxiv_2212_10979.karaji_L_sum_3d`,
  `Papers.arxiv_2212_10979.karaji_L_sum_3d_zero`,
  `Papers.arxiv_2212_10979.erratum1_specialTwoDim_counterexample`,
  `Papers.arxiv_2212_10979.karaji_L_sum_3d_bivariate`,
  `Papers.arxiv_2212_10979.karaji_L_sum_3d_bivariate_mul`,
  `Papers.arxiv_2212_10979.erratum2_binomial_counterexample`,
  `Papers.arxiv_2212_10979.sum_Icc_mul_choose_eq`,
  `Papers.arxiv_2212_10979.sum_Icc_mul_choose_inner_eq`,
  `Papers.arxiv_2212_10979.karaji_L_sum_3d_bivariate_choose`

## Source correspondence

- `GosperKarajiDec2022.tex`, Section 1 (lines 101–169, 203–230):
  - Line 106: `karaji_sum_cubes`, `karaji_sum_cubes_ring`
  - Eq. (1) (`\label{KarajiEq1}`, lines 133–135): `karaji_L_sum_2d`, `karaji_L_sum_2d_zero`
  - Eq. (2) (`\label{KarajiSpecial1}`, lines 162–165): `karaji_L_sum_univariate`,
    `karaji_L_sum_univariate_mul`, `karaji_L_sum_univariate_one`
  - Eq. (3) (`\label{ThreeDimKaraji}`, lines 208–212): `karaji_L_sum_3d`,
    `karaji_L_sum_3d_zero`
  - Eq. (4) (`\label{SpecialtwoDim}`, lines 216–219): `erratum1_specialTwoDim_counterexample`,
    `karaji_L_sum_3d_bivariate`, `karaji_L_sum_3d_bivariate_mul`
  - Example 1.3 (lines 222–230): `erratum2_binomial_counterexample`, `sum_Icc_mul_choose_eq`,
    `sum_Icc_mul_choose_inner_eq`, `karaji_L_sum_3d_bivariate_choose`

## Formalization Notes

1. Eq. (4) (`\label{SpecialtwoDim}`, lines 216–219) omits the cross-sum term
   $\sum_{i=0}^k k f(i, k)$ when specializing the 3D L-summing equation to $a_{ijk} = f(i, j)$;
   witnessed at `n = 1` (`erratum1_specialTwoDim_counterexample`) and repaired in
   `karaji_L_sum_3d_bivariate` and `karaji_L_sum_3d_bivariate_mul`.
2. Example 1.3 (lines 222–230) claims
   $\sum_{k=0}^n \sum_{j=0}^k k \binom{n}{k} = 3 n^2 2^{n-3} + 5 n 2^{n-3}$; the printed LHS
   equals $n (n + 3) 2^{n-2}$ (`10 ≠ 11` at `n = 2`, `erratum2_binomial_counterexample`,
   `sum_Icc_mul_choose_eq`), whereas the printed RHS equals
   $\sum_{k=0}^n \sum_{j=0}^k k \binom{n}{j}$ (`sum_Icc_mul_choose_inner_eq`).
-/

public section

namespace Papers.arxiv_2212_10979

private lemma sum_Icc_zero_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∑ k ∈ Finset.Icc 0 n, f k) = ∑ k ∈ Finset.range (n + 1), f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.zero_le _), ih, ← Finset.sum_range_succ]

/-! ### Two-Dimensional L-Summing Equation and Karaji's Cubic Identity -/

private lemma karaji_L_sum_2d_step {G : Type*} [AddCommGroup G] (a : ℕ → ℕ → G)
    {lo n : ℕ} (hlo : lo ≤ n + 1) :
    (∑ k ∈ Finset.Icc lo (n + 1), ∑ i ∈ Finset.Icc lo (n + 1), a k i) -
        (∑ k ∈ Finset.Icc lo n, ∑ i ∈ Finset.Icc lo n, a k i) =
      (∑ i ∈ Finset.Icc lo (n + 1), a i (n + 1)) +
        (∑ j ∈ Finset.Icc lo (n + 1), a (n + 1) j) - a (n + 1) (n + 1) := by
  have hsucc : ∀ f : ℕ → G, ∑ k ∈ Finset.Icc lo (n + 1), f k =
      (∑ k ∈ Finset.Icc lo n, f k) + f (n + 1) := fun f ↦ Finset.sum_Icc_succ_top hlo f
  rw [hsucc (fun k ↦ ∑ i ∈ Finset.Icc lo (n + 1), a k i)]
  simp_rw [hsucc (fun i ↦ a _ i)]
  rw [Finset.sum_add_distrib, hsucc (fun i ↦ a i (n + 1))]; abel

/-- Two-dimensional Karaji L-summing equation on `{1, ..., n}`: partitioning the square sum
`∑ k ∈ Icc 1 n, ∑ i ∈ Icc 1 n, a k i` into L-shaped gnomons gives
`∑ k ∈ Icc 1 n, (∑ i ∈ Icc 1 k, a i k + ∑ j ∈ Icc 1 k, a k j - a k k)`. -/
theorem karaji_L_sum_2d {G : Type*} [AddCommGroup G] (a : ℕ → ℕ → G) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 n, a k i) =
      ∑ k ∈ Finset.Icc 1 n,
        ((∑ i ∈ Finset.Icc 1 k, a i k) + (∑ j ∈ Finset.Icc 1 k, a k j) - a k k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [eq_add_of_sub_eq' (karaji_L_sum_2d_step a (by omega : 1 ≤ n + 1)), ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)
        (fun k ↦ (∑ i ∈ Finset.Icc 1 k, a i k) + (∑ j ∈ Finset.Icc 1 k, a k j) - a k k)]

/-- Zero-indexed variant of `karaji_L_sum_2d` over `{0, ..., n}`. -/
theorem karaji_L_sum_2d_zero {G : Type*} [AddCommGroup G] (a : ℕ → ℕ → G) (n : ℕ) :
    (∑ k ∈ Finset.Icc 0 n, ∑ i ∈ Finset.Icc 0 n, a k i) =
      ∑ k ∈ Finset.Icc 0 n,
        ((∑ i ∈ Finset.Icc 0 k, a i k) + (∑ j ∈ Finset.Icc 0 k, a k j) - a k k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [eq_add_of_sub_eq' (karaji_L_sum_2d_step a (Nat.zero_le (n + 1))), ih,
      Finset.sum_Icc_succ_top (Nat.zero_le (n + 1))
        (fun k ↦ (∑ i ∈ Finset.Icc 0 k, a i k) + (∑ j ∈ Finset.Icc 0 k, a k j) - a k k)]

private lemma two_mul_sum_Icc_id_int (k : ℕ) :
    2 * ∑ i ∈ Finset.Icc 1 k, (i : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), mul_add, ih]
    push_cast; ring

/-- Karaji's classical cubic sum identity `∑_{k=1}^n k^3 = (∑_{k=1}^n k)^2` in `ℕ`, obtained
from the two-dimensional L-summing equation applied to `a_{i,j} = i j`. -/
theorem karaji_sum_cubes (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, k ^ 3 = (∑ k ∈ Finset.Icc 1 n, k) ^ 2 := by
  zify
  have h := (karaji_L_sum_2d (fun i j : ℕ ↦ (i : ℤ) * (j : ℤ)) n).symm
  have hlhs : (∑ k ∈ Finset.Icc 1 n,
      ((∑ i ∈ Finset.Icc 1 k, (i : ℤ) * (k : ℤ)) +
        (∑ j ∈ Finset.Icc 1 k, (k : ℤ) * (j : ℤ)) - (k : ℤ) * (k : ℤ))) =
      ∑ k ∈ Finset.Icc 1 n, (k : ℤ) ^ 3 :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      linarith [congrArg ((k : ℤ) * ·) (two_mul_sum_Icc_id_int k)]
  have hrhs : (∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 n, (k : ℤ) * (i : ℤ)) =
      (∑ k ∈ Finset.Icc 1 n, (k : ℤ)) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hlhs, hrhs] at h; exact h

/-- Karaji's classical cubic sum identity over any semiring `R`. -/
theorem karaji_sum_cubes_ring {R : Type*} [Semiring R] (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : R) ^ 3 = (∑ k ∈ Finset.Icc 1 n, (k : R)) ^ 2 := by
  simpa only [Nat.cast_sum, Nat.cast_pow] using congrArg (Nat.cast (R := R)) (karaji_sum_cubes n)

/-! ### Univariate Specialization -/

/-- Univariate specialization of Karaji's L-summing equation in any additive commutative monoid:
`∑_{k=0}^n (∑_{i=0}^k f(i) + k • f(k)) = (n + 1) • ∑_{i=0}^n f(i)`. -/
theorem karaji_L_sum_univariate {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∑ k ∈ Finset.Icc 0 n, ((∑ i ∈ Finset.Icc 0 k, f i) + k • f k)) =
      (n + 1) • ∑ i ∈ Finset.Icc 0 n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.zero_le (n + 1)), ih,
      Finset.sum_Icc_succ_top (Nat.zero_le (n + 1)),
      nsmul_add, succ_nsmul' _ (n + 1), succ_nsmul' _ (n + 1)]
    abel

/-- Semiring multiplication form of `karaji_L_sum_univariate`. -/
theorem karaji_L_sum_univariate_mul {R : Type*} [Semiring R] (f : ℕ → R) (n : ℕ) :
    (∑ k ∈ Finset.Icc 0 n, ((∑ i ∈ Finset.Icc 0 k, f i) + (k : R) * f k)) =
      (n + 1 : R) * ∑ i ∈ Finset.Icc 0 n, f i := by
  have h := karaji_L_sum_univariate f n
  simpa only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using h

/-- One-indexed univariate specialization over `[AddCommGroup G]`, obtained directly from
`karaji_L_sum_2d` with `a_{i,j} = f(j)`. -/
theorem karaji_L_sum_univariate_one {G : Type*} [AddCommGroup G] (f : ℕ → G) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, ((∑ i ∈ Finset.Icc 1 k, f i) + k • f k - f k)) =
      n • ∑ i ∈ Finset.Icc 1 n, f i := by
  have h := (karaji_L_sum_2d (fun _ j ↦ f j) n).symm
  have hlhs : (∑ k ∈ Finset.Icc 1 n,
      ((∑ _i ∈ Finset.Icc 1 k, f k) + (∑ j ∈ Finset.Icc 1 k, f j) - f k)) =
      ∑ k ∈ Finset.Icc 1 n, ((∑ i ∈ Finset.Icc 1 k, f i) + k • f k - f k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Finset.sum_const, Nat.card_Icc, add_comm]
  have hrhs : (∑ _k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 n, f i) =
      n • ∑ i ∈ Finset.Icc 1 n, f i := by
    simp [Finset.sum_const, Nat.card_Icc]
  rw [hlhs, hrhs] at h
  exact h

/-! ### Three-Dimensional Karaji L-Summing Equation -/

private lemma karaji_L_sum_3d_step {G : Type*} [AddCommGroup G] (a : ℕ → ℕ → ℕ → G)
    {lo n : ℕ} (hlo : lo ≤ n + 1) :
    (∑ k ∈ Finset.Icc lo (n + 1), ∑ j ∈ Finset.Icc lo (n + 1),
        ∑ i ∈ Finset.Icc lo (n + 1), a i j k) -
      (∑ k ∈ Finset.Icc lo n, ∑ j ∈ Finset.Icc lo n, ∑ i ∈ Finset.Icc lo n, a i j k) =
    ((∑ i ∈ Finset.Icc lo (n + 1), ∑ j ∈ Finset.Icc lo (n + 1), a (n + 1) i j) +
      (∑ i ∈ Finset.Icc lo (n + 1), ∑ j ∈ Finset.Icc lo (n + 1), a i (n + 1) j) +
      (∑ i ∈ Finset.Icc lo (n + 1), ∑ j ∈ Finset.Icc lo (n + 1), a i j (n + 1))) -
    ((∑ j ∈ Finset.Icc lo (n + 1), a (n + 1) j (n + 1)) +
      (∑ j ∈ Finset.Icc lo (n + 1), a (n + 1) (n + 1) j) +
      (∑ i ∈ Finset.Icc lo (n + 1), a i (n + 1) (n + 1))) + a (n + 1) (n + 1) (n + 1) := by
  have hsucc : ∀ f : ℕ → G, ∑ k ∈ Finset.Icc lo (n + 1), f k =
      (∑ k ∈ Finset.Icc lo n, f k) + f (n + 1) := fun f ↦ Finset.sum_Icc_succ_top hlo f
  have htop1 : (∑ i ∈ Finset.Icc lo (n + 1), ∑ j ∈ Finset.Icc lo (n + 1), a (n + 1) i j) =
      (∑ i ∈ Finset.Icc lo n, ∑ j ∈ Finset.Icc lo n, a (n + 1) i j) +
        (∑ i ∈ Finset.Icc lo n, a (n + 1) i (n + 1)) +
        (∑ j ∈ Finset.Icc lo n, a (n + 1) (n + 1) j) + a (n + 1) (n + 1) (n + 1) := by
    rw [hsucc (fun i ↦ ∑ j ∈ Finset.Icc lo (n + 1), a (n + 1) i j)]
    simp_rw [hsucc (fun j ↦ a (n + 1) _ j), Finset.sum_add_distrib]; abel
  have htop2 : (∑ i ∈ Finset.Icc lo (n + 1), ∑ j ∈ Finset.Icc lo (n + 1), a i (n + 1) j) =
      (∑ j ∈ Finset.Icc lo n, ∑ i ∈ Finset.Icc lo (n + 1), a i (n + 1) j) +
        (∑ i ∈ Finset.Icc lo (n + 1), a i (n + 1) (n + 1)) := by
    rw [Finset.sum_comm, hsucc (fun j ↦ ∑ i ∈ Finset.Icc lo (n + 1), a i (n + 1) j)]
  have hsplitL : (∑ k ∈ Finset.Icc lo (n + 1),
      ∑ j ∈ Finset.Icc lo (n + 1), ∑ i ∈ Finset.Icc lo (n + 1), a i j k) =
      (∑ k ∈ Finset.Icc lo n, ∑ j ∈ Finset.Icc lo n, ∑ i ∈ Finset.Icc lo n, a i j k) +
        (∑ k ∈ Finset.Icc lo n, ∑ j ∈ Finset.Icc lo n, a (n + 1) j k) +
        (∑ k ∈ Finset.Icc lo n, ∑ i ∈ Finset.Icc lo (n + 1), a i (n + 1) k) +
        (∑ j ∈ Finset.Icc lo (n + 1), ∑ i ∈ Finset.Icc lo (n + 1), a i j (n + 1)) := by
    rw [hsucc (fun k ↦ ∑ j ∈ Finset.Icc lo (n + 1), ∑ i ∈ Finset.Icc lo (n + 1), a i j k)]
    simp_rw [hsucc (fun j ↦ ∑ i ∈ Finset.Icc lo (n + 1), a i j _), Finset.sum_add_distrib,
      hsucc (fun i ↦ a i _ _), Finset.sum_add_distrib]
  rw [hsplitL, Finset.sum_comm (s := Finset.Icc lo n) (t := Finset.Icc lo n)
      (f := fun k j ↦ a (n + 1) j k),
    htop1, htop2, Finset.sum_comm (s := Finset.Icc lo (n + 1)) (t := Finset.Icc lo (n + 1))
      (f := fun i j ↦ a i j (n + 1)),
    hsucc (fun j ↦ a (n + 1) j (n + 1)), hsucc (fun j ↦ a (n + 1) (n + 1) j)]; abel

/-- Three-dimensional Karaji L-summing equation over `{1, ..., n}^3` by inclusion-exclusion of
the three boundary faces of each cubic shell. -/
theorem karaji_L_sum_3d {G : Type*} [AddCommGroup G] (a : ℕ → ℕ → ℕ → G) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 n, a i j k) =
      ∑ k ∈ Finset.Icc 1 n,
        ((∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k, a k i j) +
          (∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k, a i k j) +
          (∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k, a i j k)) -
      ∑ k ∈ Finset.Icc 1 n,
        ((∑ j ∈ Finset.Icc 1 k, a k j k) +
          (∑ j ∈ Finset.Icc 1 k, a k k j) + (∑ i ∈ Finset.Icc 1 k, a i k k)) +
      ∑ k ∈ Finset.Icc 1 n, a k k k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsucc : ∀ f : ℕ → G, ∑ k ∈ Finset.Icc 1 (n + 1), f k =
        (∑ k ∈ Finset.Icc 1 n, f k) + f (n + 1) := fun f ↦ Finset.sum_Icc_succ_top (by omega) f
    rw [eq_add_of_sub_eq' (karaji_L_sum_3d_step a (Nat.succ_pos n)), ih,
      hsucc (fun k ↦ (∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k, a k i j) +
        (∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k, a i k j) +
        (∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k, a i j k)),
      hsucc (fun k ↦ (∑ j ∈ Finset.Icc 1 k, a k j k) +
        (∑ j ∈ Finset.Icc 1 k, a k k j) + (∑ i ∈ Finset.Icc 1 k, a i k k)),
      hsucc (fun k ↦ a k k k)]; abel

/-- Zero-indexed variant of `karaji_L_sum_3d` over `{0, ..., n}^3`. -/
theorem karaji_L_sum_3d_zero {G : Type*} [AddCommGroup G] (a : ℕ → ℕ → ℕ → G) (n : ℕ) :
    (∑ k ∈ Finset.Icc 0 n, ∑ j ∈ Finset.Icc 0 n, ∑ i ∈ Finset.Icc 0 n, a i j k) =
      ∑ k ∈ Finset.Icc 0 n,
        ((∑ i ∈ Finset.Icc 0 k, ∑ j ∈ Finset.Icc 0 k, a k i j) +
          (∑ i ∈ Finset.Icc 0 k, ∑ j ∈ Finset.Icc 0 k, a i k j) +
          (∑ i ∈ Finset.Icc 0 k, ∑ j ∈ Finset.Icc 0 k, a i j k)) -
      ∑ k ∈ Finset.Icc 0 n,
        ((∑ j ∈ Finset.Icc 0 k, a k j k) +
          (∑ j ∈ Finset.Icc 0 k, a k k j) + (∑ i ∈ Finset.Icc 0 k, a i k k)) +
      ∑ k ∈ Finset.Icc 0 n, a k k k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsucc : ∀ f : ℕ → G, ∑ k ∈ Finset.Icc 0 (n + 1), f k =
        (∑ k ∈ Finset.Icc 0 n, f k) + f (n + 1) := fun f ↦ Finset.sum_Icc_succ_top (Nat.zero_le _) f
    rw [eq_add_of_sub_eq' (karaji_L_sum_3d_step a (Nat.zero_le (n + 1))), ih,
      hsucc (fun k ↦ (∑ i ∈ Finset.Icc 0 k, ∑ j ∈ Finset.Icc 0 k, a k i j) +
        (∑ i ∈ Finset.Icc 0 k, ∑ j ∈ Finset.Icc 0 k, a i k j) +
        (∑ i ∈ Finset.Icc 0 k, ∑ j ∈ Finset.Icc 0 k, a i j k)),
      hsucc (fun k ↦ (∑ j ∈ Finset.Icc 0 k, a k j k) +
        (∑ j ∈ Finset.Icc 0 k, a k k j) + (∑ i ∈ Finset.Icc 0 k, a i k k)),
      hsucc (fun k ↦ a k k k)]; abel

/-! ### Erratum 1: Bivariate Specialization of 3D Karaji -/

/-- Counterexample showing that the bivariate 3D L-summing identity fails when the second
cross-sum term `k • ∑_{i=0}^k f(i, k)` is omitted (witnessed at `n = 1` with `f 0 1 = 1`). -/
theorem erratum1_specialTwoDim_counterexample :
    ∃ (f : ℕ → ℕ → ℤ) (n : ℕ),
      (∑ k ∈ Finset.Icc 0 n, ((∑ i ∈ Finset.Icc 0 k, ∑ j ∈ Finset.Icc 0 k, f i j) +
        ∑ j ∈ Finset.Icc 0 k, (k : ℤ) * f k j - (k : ℤ) * f k k)) ≠
      (n + 1 : ℤ) * ∑ i ∈ Finset.Icc 0 n, ∑ j ∈ Finset.Icc 0 n, f i j := by
  refine ⟨fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0, 1, ?_⟩
  decide

/-- Repaired bivariate specialization of `karaji_L_sum_3d_zero` for `a_{ijk} = f(i, j)`:
both cross-sums `k • ∑_{j=0}^k f(k, j)` and `k • ∑_{i=0}^k f(i, k)` appear. -/
theorem karaji_L_sum_3d_bivariate {G : Type*} [AddCommGroup G] (f : ℕ → ℕ → G) (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n,
      ((∑ i ∈ Finset.Icc 0 k, ∑ j ∈ Finset.Icc 0 k, f i j) +
        k • (∑ j ∈ Finset.Icc 0 k, f k j) +
        k • (∑ i ∈ Finset.Icc 0 k, f i k) - k • f k k) =
      (n + 1) • ∑ i ∈ Finset.Icc 0 n, ∑ j ∈ Finset.Icc 0 n, f i j := by
  have h := (karaji_L_sum_3d_zero (fun i j _ ↦ f i j) n).symm
  have hrhs : (∑ _k ∈ Finset.Icc 0 n, ∑ j ∈ Finset.Icc 0 n, ∑ i ∈ Finset.Icc 0 n, f i j) =
      (n + 1) • ∑ i ∈ Finset.Icc 0 n, ∑ j ∈ Finset.Icc 0 n, f i j := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, Finset.sum_comm]
  rw [hrhs, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (∑ i ∈ Finset.Icc 0 k, ∑ _j ∈ Finset.Icc 0 k, f k i) =
      (k + 1) • ∑ j ∈ Finset.Icc 0 k, f k j := by
    simp_rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, Finset.smul_sum]
  have h2 : (∑ i ∈ Finset.Icc 0 k, ∑ _j ∈ Finset.Icc 0 k, f i k) =
      (k + 1) • ∑ i ∈ Finset.Icc 0 k, f i k := by
    simp_rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, Finset.smul_sum]
  have h3 : (∑ _j ∈ Finset.Icc 0 k, f k k) = (k + 1) • f k k := by
    simp [Finset.sum_const, Nat.card_Icc]
  rw [h1, h2, h3, succ_nsmul, succ_nsmul, succ_nsmul]; abel

/-- Ring multiplication form of `karaji_L_sum_3d_bivariate`. -/
theorem karaji_L_sum_3d_bivariate_mul {R : Type*} [Ring R] (f : ℕ → ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n,
      ((∑ i ∈ Finset.Icc 0 k, ∑ j ∈ Finset.Icc 0 k, f i j) +
        (k : R) * (∑ j ∈ Finset.Icc 0 k, f k j) +
        (k : R) * (∑ i ∈ Finset.Icc 0 k, f i k) - (k : R) * f k k) =
      (n + 1 : R) * ∑ i ∈ Finset.Icc 0 n, ∑ j ∈ Finset.Icc 0 n, f i j := by
  simpa only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using karaji_L_sum_3d_bivariate f n

/-! ### Erratum 2: Example 1.3 Binomial Identities -/

/-- Counterexample at `n = 2` refuting the printed identity
`∑_{k=0}^n ∑_{j=0}^k k * C(n, k) = 3 n^2 2^{n-3} + 5 n 2^{n-3}` (`10 ≠ 11`). -/
theorem erratum2_binomial_counterexample :
    (∑ k ∈ Finset.Icc (0 : ℕ) 2, ∑ _j ∈ Finset.Icc (0 : ℕ) k,
        (k : ℚ) * ((Nat.choose 2 k : ℕ) : ℚ)) ≠
      3 * (2 : ℚ) ^ 2 * (2 : ℚ) ^ ((2 : ℤ) - 3) + 5 * (2 : ℚ) * (2 : ℚ) ^ ((2 : ℤ) - 3) := by
  norm_num [Finset.sum_Icc_succ_top, Nat.choose]

private lemma sum_range_mul_sub_one_choose (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), k * (k - 1) * Nat.choose n k = n * (n - 1) * 2 ^ (n - 2) := by
  rcases n with _ | _ | m
  · simp
  · simp [Finset.sum_range_succ]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.zero_sub, Nat.zero_mul, Nat.mul_zero, add_zero, Nat.sub_self,
      Nat.add_sub_cancel_right]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        (k + 2) * (k + 1) * Nat.choose (m + 2) (k + 2) =
          (m + 2) * (m + 1) * Nat.choose m k := fun k _ ↦ by
      have h1 := Nat.add_one_mul_choose_eq (m + 1) (k + 1)
      have h2 := Nat.add_one_mul_choose_eq m k
      linarith [show (m + 2) * ((m + 1) * Nat.choose m k) =
          (k + 2) * ((k + 1) * Nat.choose (m + 2) (k + 2)) by
        calc (m + 2) * ((m + 1) * Nat.choose m k)
            = (m + 2) * (Nat.choose (m + 1) (k + 1) * (k + 1)) := by rw [h2]
          _ = ((m + 2) * Nat.choose (m + 1) (k + 1)) * (k + 1) := by ring
          _ = (Nat.choose (m + 2) (k + 2) * (k + 2)) * (k + 1) := by rw [h1]
          _ = (k + 2) * ((k + 1) * Nat.choose (m + 2) (k + 2)) := by ring]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Nat.sum_range_choose]; simp

/-- Exact evaluation in `ℚ` for every `n : ℕ`:
`∑_{k=0}^n ∑_{j=0}^k k * C(n, k) = n (n + 3) 2^{n - 2}`. -/
theorem sum_Icc_mul_choose_eq (n : ℕ) :
    (∑ k ∈ Finset.Icc 0 n, ∑ _j ∈ Finset.Icc 0 k, (k : ℚ) * ((Nat.choose n k : ℕ) : ℚ)) =
      (n : ℚ) * ((n : ℚ) + 3) * (2 : ℚ) ^ ((n : ℤ) - 2) := by
  have hnat : ∑ k ∈ Finset.Icc 0 n, ∑ _j ∈ Finset.Icc 0 k, k * Nat.choose n k =
      n * (n - 1) * 2 ^ (n - 2) + 2 * (n * 2 ^ (n - 1)) := by
    simp_rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, smul_eq_mul, sum_Icc_zero_eq_sum_range]
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        (k + 1) * (k * Nat.choose n k) =
          k * (k - 1) * Nat.choose n k + 2 * (k * Nat.choose n k) := fun k _ ↦ by
      rcases k with _ | k; · simp
      · simp only [Nat.add_sub_cancel]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_range_mul_sub_one_choose, Nat.sum_range_mul_choose]
  have hq : (∑ k ∈ Finset.Icc 0 n, ∑ _j ∈ Finset.Icc 0 k, (k : ℚ) * ((Nat.choose n k : ℕ) : ℚ)) =
      ((∑ k ∈ Finset.Icc 0 n, ∑ _j ∈ Finset.Icc 0 k, k * Nat.choose n k : ℕ) : ℚ) := by
    push_cast; rfl
  rw [hq, hnat]
  rcases n with _ | _ | m
  · norm_num
  · norm_num
  · have hm : ((m + 1 + 1 : ℕ) : ℤ) - 2 = (m : ℤ) := by omega
    rw [hm, zpow_natCast]; push_cast; rw [pow_succ']; ring

private lemma two_mul_sum_Icc_id_of_le {j n : ℕ} (hjn : j ≤ n) :
    2 * ∑ k ∈ Finset.Icc j n, k + j * (j - 1) = n * (n + 1) := by
  induction n, hjn using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    rcases j with _ | j; · simp
    · simp only [Nat.add_sub_cancel]; ring
  | succ n hjn ih => rw [Finset.sum_Icc_succ_top (by omega), mul_add]; linarith

/-- Exact evaluation in `ℚ` for every `n : ℕ`:
`∑_{k=0}^n ∑_{j=0}^k k * C(n, j) = 3 n^2 2^{n - 3} + 5 n 2^{n - 3}`. -/
theorem sum_Icc_mul_choose_inner_eq (n : ℕ) :
    (∑ k ∈ Finset.Icc 0 n, ∑ j ∈ Finset.Icc 0 k, (k : ℚ) * ((Nat.choose n j : ℕ) : ℚ)) =
      3 * (n : ℚ) ^ 2 * (2 : ℚ) ^ ((n : ℤ) - 3) + 5 * (n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 3) := by
  have hswap : (∑ k ∈ Finset.Icc 0 n, ∑ j ∈ Finset.Icc 0 k,
      (k : ℚ) * ((Nat.choose n j : ℕ) : ℚ)) =
      ∑ j ∈ Finset.Icc 0 n, ((Nat.choose n j : ℕ) : ℚ) * ∑ k ∈ Finset.Icc j n, (k : ℚ) := by
    have hite : ∀ k ∈ Finset.Icc 0 n,
        (∑ j ∈ Finset.Icc 0 k, (k : ℚ) * ((Nat.choose n j : ℕ) : ℚ)) =
          ∑ j ∈ Finset.Icc 0 n, if j ≤ k then (k : ℚ) * ((Nat.choose n j : ℕ) : ℚ) else 0 := by
      intro k hk; have hk_le := (Finset.mem_Icc.mp hk).2; rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp only [Finset.mem_Icc, Finset.mem_filter]; omega)
        fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl hite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj0 := (Finset.mem_Icc.mp hj).1; rw [← Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr (by ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; omega)
      fun k _ ↦ mul_comm _ _
  have hsum_inner : ∀ j ∈ Finset.Icc 0 n, (∑ k ∈ Finset.Icc j n, (k : ℚ)) =
      ((n : ℚ) * ((n : ℚ) + 1) - (j : ℚ) * ((j : ℚ) - 1)) / 2 := fun j hj ↦ by
    have hq := congrArg (Nat.cast (R := ℚ)) (two_mul_sum_Icc_id_of_le (Finset.mem_Icc.mp hj).2)
    push_cast at hq
    have hj1 : (j : ℚ) * ((j - 1 : ℕ) : ℚ) = (j : ℚ) * ((j : ℚ) - 1) := by
      rcases j with _ | j; · simp
      · push_cast; ring
    rw [hj1] at hq; linarith
  rw [hswap, Finset.sum_congr rfl fun j hj ↦ congrArg _ (hsum_inner j hj)]
  simp_rw [mul_div_assoc']
  rw [← Finset.sum_div,
    Finset.sum_congr rfl (fun j _ ↦ mul_sub ((Nat.choose n j : ℕ) : ℚ) _ _),
    Finset.sum_sub_distrib, ← Finset.sum_mul, sum_Icc_zero_eq_sum_range,
    sum_Icc_zero_eq_sum_range]
  have h0 : (∑ j ∈ Finset.range (n + 1), ((Nat.choose n j : ℕ) : ℚ)) = (2 : ℚ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  have h2 : (∑ j ∈ Finset.range (n + 1), ((Nat.choose n j : ℕ) : ℚ) * ((j : ℚ) * ((j : ℚ) - 1))) =
      ((∑ j ∈ Finset.range (n + 1), j * (j - 1) * Nat.choose n j : ℕ) : ℚ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases j with _ | j; · simp
    · push_cast; ring
  rw [h0, h2, sum_range_mul_sub_one_choose]
  rcases n with _ | _ | m
  · norm_num
  · norm_num
  · have hm : ((m + 1 + 1 : ℕ) : ℤ) - 3 = (m : ℤ) - 1 := by omega
    have hz : (2 : ℚ) ^ (m : ℕ) = 2 * (2 : ℚ) ^ ((m : ℤ) - 1) := by
      rw [← zpow_natCast (2 : ℚ) m]
      conv_lhs =>
        rw [show (m : ℤ) = 1 + ((m : ℤ) - 1) by ring,
          zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
    have hz2 : (2 : ℚ) ^ (m + 1 + 1) = 8 * (2 : ℚ) ^ ((m : ℤ) - 1) := by
      rw [show m + 1 + 1 = m + 2 by omega, pow_add, hz]; norm_num; ring
    rw [hm]; push_cast; rw [hz, hz2]; ring

/-- Exact binomial instantiation of the repaired 3D bivariate L-summing identity
`karaji_L_sum_3d_bivariate` with `f i j = (Nat.choose i j : ℤ)`. -/
theorem karaji_L_sum_3d_bivariate_choose (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, ((2 : ℤ) ^ (k + 1) - 1 + (k : ℤ) * (2 : ℤ) ^ k) =
      ((n : ℤ) + 1) * ((2 : ℤ) ^ (n + 1) - 1) := by
  have h := karaji_L_sum_3d_bivariate (fun i j ↦ (Nat.choose i j : ℤ)) n
  have hrow : ∀ i : ℕ, (∑ j ∈ Finset.Icc 0 i, (Nat.choose i j : ℤ)) = (2 : ℤ) ^ i := fun i ↦ by
    rw [sum_Icc_zero_eq_sum_range]; exact_mod_cast Nat.sum_range_choose i
  have hrow_pad : ∀ m i : ℕ, i ≤ m →
      (∑ j ∈ Finset.Icc 0 m, (Nat.choose i j : ℤ)) = (2 : ℤ) ^ i := fun m i him ↦ by
    rw [← hrow i, ← Finset.sum_subset (Finset.Icc_subset_Icc_right him)]
    intro j hj hnj; rw [Finset.mem_Icc] at hj hnj
    simp [Nat.choose_eq_zero_of_lt (by omega : i < j)]
  have hgeom : ∀ m : ℕ, (∑ i ∈ Finset.Icc 0 m, ∑ j ∈ Finset.Icc 0 m, (Nat.choose i j : ℤ)) =
      (2 : ℤ) ^ (m + 1) - 1 := fun m ↦ by
    rw [Finset.sum_congr rfl fun i hi ↦ hrow_pad m i (Finset.mem_Icc.mp hi).2]
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_Icc_succ_top (Nat.zero_le _), ih, pow_succ]; ring
  have hcol : ∀ k : ℕ, (∑ i ∈ Finset.Icc 0 k, (Nat.choose i k : ℤ)) = 1 := fun k ↦ by
    rw [Finset.sum_eq_single k]; · simp
    · intro i hi _; rw [Finset.mem_Icc] at hi; simp [Nat.choose_eq_zero_of_lt (by omega : i < k)]
    · intro hk; exact absurd (Finset.mem_Icc.mpr ⟨Nat.zero_le k, le_rfl⟩) hk
  have hlhs : (∑ k ∈ Finset.Icc 0 n,
      ((∑ i ∈ Finset.Icc 0 k, ∑ j ∈ Finset.Icc 0 k, (Nat.choose i j : ℤ)) +
        k • (∑ j ∈ Finset.Icc 0 k, (Nat.choose k j : ℤ)) +
        k • (∑ i ∈ Finset.Icc 0 k, (Nat.choose i k : ℤ)) - k • (Nat.choose k k : ℤ))) =
      ∑ k ∈ Finset.Icc 0 n, ((2 : ℤ) ^ (k + 1) - 1 + (k : ℤ) * (2 : ℤ) ^ k) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [hgeom k, hrow k, hcol k, Nat.choose_self]; simp only [nsmul_eq_mul, mul_one]; ring
  have hrhs : (n + 1) • (∑ i ∈ Finset.Icc 0 n, ∑ j ∈ Finset.Icc 0 n, (Nat.choose i j : ℤ)) =
      ((n : ℤ) + 1) * ((2 : ℤ) ^ (n + 1) - 1) := by
    rw [hgeom n, nsmul_eq_mul]; push_cast; rfl
  rw [hlhs, hrhs] at h; exact h

end Papers.arxiv_2212_10979

end
