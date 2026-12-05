module

/- Source paper attribution (adapted work):
   Adapted from: Munesh Kumari, Kalika Prasad, Hrishikesh Mahato,
   "On k-Mersenne and k-Mersenne-Lucas Octonions", arXiv:2207.12243 (2022-07-25),
   https://arxiv.org/abs/2207.12243. Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization; no endorsement by the original authors
   is implied.
-/

public import PaperLib.Algebra.LinearRecurrence.GeneratingFunction
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2207_12243.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# $k$-Mersenne-Lucas Octonions

This module formalizes Section 3 of Kumari, Prasad, and Mahato, *On $k$-Mersenne and
$k$-Mersenne-Lucas Octonions* (`arXiv:2207.12243`, staged 2022-07-25), defining the
$k$-Mersenne-Lucas octonions `Papers.«arxiv-2207.12243».kMersenneLucasOctonion` on
`TauCeti.DivisionOctonionReal` and proving their recurrence, conjugation, norm, Binet formula,
Catalan/Cassini/d'Ocagne/Vajda identities, ordinary and exponential generating functions, and
finite-sum formula.

## Main declarations

* `Papers.«arxiv-2207.12243».kMersenneLucasOctonion`,
  `Papers.«arxiv-2207.12243».kMersenneLucasOctonion_def`,
  `Papers.«arxiv-2207.12243».octCoord_kMersenneLucasOctonion`: the `n`-th `k`-Mersenne-Lucas
  octonion and its coordinate API.
* `Papers.«arxiv-2207.12243».kMersenneLucasOctonion_add_two`,
  `Papers.«arxiv-2207.12243».kMersenneLucasOctonion_one_add_two`: second-order recurrence and its
  `k = 1` specialization.
* `Papers.«arxiv-2207.12243».star_kMersenneLucasOctonion`,
  `Papers.«arxiv-2207.12243».star_kMersenneLucasOctonion_one_one_ne`: octonion conjugate of
  `kMersenneLucasOctonion k n` and counterexample at `k = 1, n = 1` to the unshifted `m_{k,0}`
  scalar term.
* `Papers.«arxiv-2207.12243».norm_sq_kMersenneLucasOctonion`,
  `Papers.«arxiv-2207.12243».norm_kMersenneLucasOctonion`: squared norm and Euclidean norm
  formulas for `8 ≤ 9 * k ^ 2`.
* `Papers.«arxiv-2207.12243».kMersenneLucasOctonion_eq_binet`: closed-form Binet formula in terms
  of `lambda1`, `lambda2`, `alpha`, and `beta`.
* `Papers.«arxiv-2207.12243».kMersenneLucasOctonion_catalan_left`,
  `Papers.«arxiv-2207.12243».kMersenneLucasOctonion_catalan_right`,
  `Papers.«arxiv-2207.12243».kMersenneLucasOctonion_cassini_left`,
  `Papers.«arxiv-2207.12243».kMersenneLucasOctonion_cassini_right`,
  `Papers.«arxiv-2207.12243».kMersenneLucasOctonion_dOcagne`,
  `Papers.«arxiv-2207.12243».kMersenneLucasOctonion_vajda`: non-commutative octonion bilinear
  identities.
* `Papers.«arxiv-2207.12243».powerSeries_kMersenneLucas_ogf`,
  `Papers.«arxiv-2207.12243».powerSeries_octCoord_kMersenneLucasOctonion_ogf`,
  `Papers.«arxiv-2207.12243».hasSum_kMersenneLucasOctonion_ogf`,
  `Papers.«arxiv-2207.12243».tsum_kMersenneLucasOctonion_ogf`,
  `Papers.«arxiv-2207.12243».hasSum_kMersenneLucasOctonion_egf`,
  `Papers.«arxiv-2207.12243».tsum_kMersenneLucasOctonion_egf`: formal power series and analytic
  ordinary and exponential generating functions.
* `Papers.«arxiv-2207.12243».sum_kMersenneLucasOctonion`: closed-form finite sum for `k ≠ 1`.

## Source correspondence

* `main.tex` (`arXiv:2207.12243`, staged 2022-07-25):
  * Section 3, Definition `\ref{kmerlucasoct}` (lines 306–312):
    `Papers.«arxiv-2207.12243».kMersenneLucasOctonion`,
    `Papers.«arxiv-2207.12243».kMersenneLucasOctonion_def`,
    `Papers.«arxiv-2207.12243».octCoord_kMersenneLucasOctonion`.
  * Section 3, `\eqref{k-lucasoctrecursive}` (lines 313–316):
    `Papers.«arxiv-2207.12243».kMersenneLucasOctonion_add_two`.
  * Section 3, `\eqref{lucasoctrecursive}` (lines 317–320):
    `Papers.«arxiv-2207.12243».kMersenneLucasOctonion_one_add_two`.
  * Section 3, conjugate formula (lines 321–324):
    `Papers.«arxiv-2207.12243».star_kMersenneLucasOctonion`,
    `Papers.«arxiv-2207.12243».star_kMersenneLucasOctonion_one_one_ne`.
  * Section 3, norm theorem (lines 325–338):
    `Papers.«arxiv-2207.12243».norm_sq_kMersenneLucasOctonion`,
    `Papers.«arxiv-2207.12243».norm_kMersenneLucasOctonion`.
  * Section 3, `\eqref{binetoctk-lucas}` (lines 339–354):
    `Papers.«arxiv-2207.12243».kMersenneLucasOctonion_eq_binet`.
  * Section 3, `\ref{catalanlucas}` (lines 355–375):
    `Papers.«arxiv-2207.12243».kMersenneLucasOctonion_catalan_left`,
    `Papers.«arxiv-2207.12243».kMersenneLucasOctonion_catalan_right`.
  * Section 3, Cassini's identity (lines 376–390):
    `Papers.«arxiv-2207.12243».kMersenneLucasOctonion_cassini_left`,
    `Papers.«arxiv-2207.12243».kMersenneLucasOctonion_cassini_right`.
  * Section 3, `\ref{d'Ocagnelucas}` (lines 391–406):
    `Papers.«arxiv-2207.12243».kMersenneLucasOctonion_dOcagne`.
  * Section 3, `\ref{Vajdalucas}` (lines 407–424):
    `Papers.«arxiv-2207.12243».kMersenneLucasOctonion_vajda`.
  * Section 3, generating functions (lines 425–448):
    `Papers.«arxiv-2207.12243».powerSeries_kMersenneLucas_ogf`,
    `Papers.«arxiv-2207.12243».powerSeries_octCoord_kMersenneLucasOctonion_ogf`,
    `Papers.«arxiv-2207.12243».hasSum_kMersenneLucasOctonion_ogf`,
    `Papers.«arxiv-2207.12243».tsum_kMersenneLucasOctonion_ogf`,
    `Papers.«arxiv-2207.12243».hasSum_kMersenneLucasOctonion_egf`,
    `Papers.«arxiv-2207.12243».tsum_kMersenneLucasOctonion_egf`.
  * Section 3, finite sum formula (lines 449–466):
    `Papers.«arxiv-2207.12243».sum_kMersenneLucasOctonion`.
-/

@[expose] public section

namespace Papers.arxiv_2207_12243

open scoped PowerSeries

/-! ### Definition, coordinates, recurrence, and conjugation -/

/-- The `n`-th `k`-Mersenne-Lucas octonion
`∑ r : Fin 8, kMersenneLucas k (n + r) • octBasis r`. -/
noncomputable def kMersenneLucasOctonion (k : ℝ) (n : ℕ) : TauCeti.DivisionOctonionReal :=
  ∑ r : Fin 8, kMersenneLucas k (n + (r : ℕ)) • octBasis r

/-- Definitional basis expansion of `kMersenneLucasOctonion`. -/
theorem kMersenneLucasOctonion_def (k : ℝ) (n : ℕ) :
    kMersenneLucasOctonion k n =
      ∑ r : Fin 8, kMersenneLucas k (n + (r : ℕ)) • octBasis r :=
  rfl

/-- The `r`-th octonion coordinate of `kMersenneLucasOctonion k n` is
`kMersenneLucas k (n + (r : ℕ))`. -/
@[simp, grind =]
theorem octCoord_kMersenneLucasOctonion (k : ℝ) (n : ℕ) (r : Fin 8) :
    octCoord (kMersenneLucasOctonion k n) r = kMersenneLucas k (n + (r : ℕ)) := by
  rw [kMersenneLucasOctonion_def, octCoord_sum_smul_octBasis]

/-- Second-order linear recurrence for `kMersenneLucasOctonion`:
`m_{n+2} = (3 * k) • m_{n+1} - (2 : ℝ) • m_n`. -/
theorem kMersenneLucasOctonion_add_two (k : ℝ) (n : ℕ) :
    kMersenneLucasOctonion k (n + 2) =
      (3 * k) • kMersenneLucasOctonion k (n + 1) - (2 : ℝ) • kMersenneLucasOctonion k n := by
  rw [octonion_ext_iff]
  intro r
  simp only [octCoord_sub, octCoord_smul, octCoord_kMersenneLucasOctonion]
  have hadd2 : n + 2 + (r : ℕ) = (n + (r : ℕ)) + 2 := by omega
  have hadd1 : n + 1 + (r : ℕ) = (n + (r : ℕ)) + 1 := by omega
  rw [hadd2, hadd1, kMersenneLucas_add_two]

/-- At `k = 1`, `kMersenneLucasOctonion 1` satisfies the classical Mersenne-Lucas octonion
recurrence `m_{n+2} = 3 • m_{n+1} - 2 • m_n`. -/
theorem kMersenneLucasOctonion_one_add_two (n : ℕ) :
    kMersenneLucasOctonion 1 (n + 2) =
      (3 : ℝ) • kMersenneLucasOctonion 1 (n + 1) - (2 : ℝ) • kMersenneLucasOctonion 1 n := by
  simpa using kMersenneLucasOctonion_add_two 1 n

/-- Octonion conjugate of `kMersenneLucasOctonion k n`, with `r = 0` scalar term
`kMersenneLucas k n`. -/
theorem star_kMersenneLucasOctonion (k : ℝ) (n : ℕ) :
    star (kMersenneLucasOctonion k n) =
      kMersenneLucas k n • (1 : TauCeti.DivisionOctonionReal) -
        ∑ r : Fin 7, kMersenneLucas k (n + (r.succ : ℕ)) • octBasis r.succ := by
  rw [star_octonion_eq_sub_sum]
  simp [octCoord_kMersenneLucasOctonion]

/-- Discrepancy witness for using `kMersenneLucas k 0` instead of `kMersenneLucas k n` as the
scalar part of `star (kMersenneLucasOctonion k n)`: at `k = 1` and `n = 1`, the scalar
coordinate of `star (kMersenneLucasOctonion 1 1)` is `3 ≠ 2`. -/
theorem star_kMersenneLucasOctonion_one_one_ne :
    star (kMersenneLucasOctonion 1 1) ≠
      kMersenneLucas 1 0 • (1 : TauCeti.DivisionOctonionReal) -
        ∑ r : Fin 7, kMersenneLucas 1 (1 + (r.succ : ℕ)) • octBasis r.succ := by
  intro h
  have h0 := congrArg (fun x ↦ octCoord x 0) h
  have hsum : octCoord
      (∑ r : Fin 7, kMersenneLucas 1 (1 + (r.succ : ℕ)) • octBasis r.succ) 0 = 0 := by
    rw [octCoord_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [octCoord_smul, octCoord_octBasis,
      ite_eq_right (by intro h; exact Fin.succ_ne_zero r h.symm), mul_zero]
  rw [star_kMersenneLucasOctonion] at h0
  simp only [octCoord_sub, octCoord_smul, octCoord_one, mul_one, hsum, sub_zero,
    kMersenneLucas_one, kMersenneLucas_zero] at h0
  norm_num at h0

/-! ### Norm and Binet formula -/

/-- Squared norm of `kMersenneLucasOctonion k n` for `8 ≤ 9 * k ^ 2`. -/
theorem norm_sq_kMersenneLucasOctonion {k : ℝ} (hk : 8 ≤ 9 * k ^ 2) (n : ℕ) :
    ‖kMersenneLucasOctonion k n‖ ^ 2 =
      lambda1 k ^ (2 * n) * (∑ r : Fin 8, lambda1 k ^ (2 * (r : ℕ))) +
        lambda2 k ^ (2 * n) * (∑ r : Fin 8, lambda2 k ^ (2 * (r : ℕ))) +
        255 * 2 ^ (n + 1) := by
  rw [kMersenneLucasOctonion_def, norm_sq_sum_octBasis]
  have hmul : lambda1 k * lambda2 k = 2 := lambda1_mul_lambda2 hk
  have hterm (r : Fin 8) : kMersenneLucas k (n + (r : ℕ)) ^ 2 =
      lambda1 k ^ (2 * n) * lambda1 k ^ (2 * (r : ℕ)) +
        lambda2 k ^ (2 * n) * lambda2 k ^ (2 * (r : ℕ)) +
        2 ^ (n + 1) * (2 : ℝ) ^ (r : ℕ) := by
    rw [kMersenneLucas_eq_binet hk]
    have h1 : lambda1 k ^ (n + (r : ℕ)) = lambda1 k ^ n * lambda1 k ^ (r : ℕ) := pow_add _ _ _
    have h2 : lambda2 k ^ (n + (r : ℕ)) = lambda2 k ^ n * lambda2 k ^ (r : ℕ) := pow_add _ _ _
    have hcross : 2 * (lambda1 k ^ (n + (r : ℕ)) * lambda2 k ^ (n + (r : ℕ))) =
        2 ^ (n + 1) * (2 : ℝ) ^ (r : ℕ) := by
      calc
        2 * (lambda1 k ^ (n + (r : ℕ)) * lambda2 k ^ (n + (r : ℕ)))
          = 2 * (lambda1 k * lambda2 k) ^ (n + (r : ℕ)) := by rw [mul_pow]
        _ = 2 * (2 : ℝ) ^ (n + (r : ℕ)) := by rw [hmul]
        _ = 2 ^ (n + 1) * (2 : ℝ) ^ (r : ℕ) := by rw [pow_add, pow_succ]; ring
    calc
      (lambda1 k ^ (n + (r : ℕ)) + lambda2 k ^ (n + (r : ℕ))) ^ 2
        = (lambda1 k ^ (n + (r : ℕ))) ^ 2 + (lambda2 k ^ (n + (r : ℕ))) ^ 2 +
            2 * (lambda1 k ^ (n + (r : ℕ)) * lambda2 k ^ (n + (r : ℕ))) := by ring
      _ = lambda1 k ^ (2 * n) * lambda1 k ^ (2 * (r : ℕ)) +
            lambda2 k ^ (2 * n) * lambda2 k ^ (2 * (r : ℕ)) +
            2 ^ (n + 1) * (2 : ℝ) ^ (r : ℕ) := by
          rw [hcross, h1, h2, two_mul, two_mul, pow_add, pow_add]
          ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h255 : (∑ r : Fin 8, (2 : ℝ) ^ (r : ℕ)) = 255 := by
    rw [Fin.sum_univ_eight]
    norm_num
  rw [h255]
  ring

/-- Euclidean norm of `kMersenneLucasOctonion k n` for `8 ≤ 9 * k ^ 2`. -/
theorem norm_kMersenneLucasOctonion {k : ℝ} (hk : 8 ≤ 9 * k ^ 2) (n : ℕ) :
    ‖kMersenneLucasOctonion k n‖ =
      Real.sqrt
        (lambda1 k ^ (2 * n) * (∑ r : Fin 8, lambda1 k ^ (2 * (r : ℕ))) +
          lambda2 k ^ (2 * n) * (∑ r : Fin 8, lambda2 k ^ (2 * (r : ℕ))) +
          255 * 2 ^ (n + 1)) := by
  rw [← norm_sq_kMersenneLucasOctonion hk n, Real.sqrt_sq (norm_nonneg _)]

/-- **Binet formula for `kMersenneLucasOctonion`.** For `8 ≤ 9 * k ^ 2` and `n : ℕ`,
`kMersenneLucasOctonion k n = lambda1 k ^ n • alpha k + lambda2 k ^ n • beta k`. -/
theorem kMersenneLucasOctonion_eq_binet {k : ℝ} (hk : 8 ≤ 9 * k ^ 2) (n : ℕ) :
    kMersenneLucasOctonion k n = lambda1 k ^ n • alpha k + lambda2 k ^ n • beta k := by
  rw [octonion_ext_iff]
  intro r
  simp only [octCoord_kMersenneLucasOctonion, octCoord_add, octCoord_smul, octCoord_alpha,
    octCoord_beta]
  rw [kMersenneLucas_eq_binet hk, pow_add, pow_add]

/-! ### Catalan, Cassini, d'Ocagne, and Vajda identities -/

private lemma kMersenneLucasOctonion_mul_sub_mul {k : ℝ} (hk : 8 ≤ 9 * k ^ 2)
    {a b c d : ℕ} (habcd : a + b = c + d) :
    kMersenneLucasOctonion k a * kMersenneLucasOctonion k b -
        kMersenneLucasOctonion k c * kMersenneLucasOctonion k d =
      (lambda1 k ^ a * lambda2 k ^ b - lambda1 k ^ c * lambda2 k ^ d) •
          (alpha k * beta k) +
        (lambda2 k ^ a * lambda1 k ^ b - lambda2 k ^ c * lambda1 k ^ d) •
          (beta k * alpha k) := by
  rw [kMersenneLucasOctonion_eq_binet hk, kMersenneLucasOctonion_eq_binet hk,
    kMersenneLucasOctonion_eq_binet hk, kMersenneLucasOctonion_eq_binet hk,
    smul_add_smul_mul_sub_smul_add_smul_mul]
  have h1 : lambda1 k ^ a * lambda1 k ^ b - lambda1 k ^ c * lambda1 k ^ d = 0 := by
    rw [← pow_add, ← pow_add, habcd, sub_self]
  have h2 : lambda2 k ^ a * lambda2 k ^ b - lambda2 k ^ c * lambda2 k ^ d = 0 := by
    rw [← pow_add, ← pow_add, habcd, sub_self]
  rw [h1, h2, zero_smul, zero_smul, zero_add, add_zero]

private lemma catalan_scalar_coeff {a b : ℝ} (hab : a * b = 2) (m r : ℕ) :
    a ^ (m + r + r) * b ^ m - a ^ (m + r) * b ^ (m + r) =
      (2 : ℝ) ^ m * (a ^ (2 * r) - (2 : ℝ) ^ r) := by
  calc
    a ^ (m + r + r) * b ^ m - a ^ (m + r) * b ^ (m + r)
      = (a * b) ^ m * (a ^ (2 * r) - (a * b) ^ r) := by
        rw [mul_pow, mul_pow, two_mul, pow_add, pow_add, pow_add]
        ring
    _ = (2 : ℝ) ^ m * (a ^ (2 * r) - (2 : ℝ) ^ r) := by rw [hab]

/-- **Catalan's identity (left-shifted product)** for `kMersenneLucasOctonion` when
`8 ≤ 9 * k ^ 2` and `r ≤ n`. -/
theorem kMersenneLucasOctonion_catalan_left {k : ℝ} (hk : 8 ≤ 9 * k ^ 2) {n r : ℕ}
    (hrn : r ≤ n) :
    kMersenneLucasOctonion k (n + r) * kMersenneLucasOctonion k (n - r) -
        kMersenneLucasOctonion k n * kMersenneLucasOctonion k n =
      (2 : ℝ) ^ (n - r) •
        ((lambda1 k ^ (2 * r) - (2 : ℝ) ^ r) • (alpha k * beta k) +
          (lambda2 k ^ (2 * r) - (2 : ℝ) ^ r) • (beta k * alpha k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hrn
  have hsub : m + r - r = m := Nat.add_sub_cancel m r
  have hsum : (m + r + r) + m = (m + r) + (m + r) := by omega
  rw [hsub, kMersenneLucasOctonion_mul_sub_mul hk hsum]
  have hmul : lambda1 k * lambda2 k = 2 := lambda1_mul_lambda2 hk
  have hmul' : lambda2 k * lambda1 k = 2 := by rw [mul_comm, hmul]
  have hc1 := catalan_scalar_coeff hmul m r
  have hc2 := catalan_scalar_coeff hmul' m r
  rw [hc1, hc2, smul_add, smul_smul, smul_smul]

/-- **Catalan's identity (right-shifted product)** for `kMersenneLucasOctonion` when
`8 ≤ 9 * k ^ 2` and `r ≤ n`. -/
theorem kMersenneLucasOctonion_catalan_right {k : ℝ} (hk : 8 ≤ 9 * k ^ 2) {n r : ℕ}
    (hrn : r ≤ n) :
    kMersenneLucasOctonion k (n - r) * kMersenneLucasOctonion k (n + r) -
        kMersenneLucasOctonion k n * kMersenneLucasOctonion k n =
      (2 : ℝ) ^ (n - r) •
        ((lambda2 k ^ (2 * r) - (2 : ℝ) ^ r) • (alpha k * beta k) +
          (lambda1 k ^ (2 * r) - (2 : ℝ) ^ r) • (beta k * alpha k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hrn
  have hsub : m + r - r = m := Nat.add_sub_cancel m r
  have hsum : m + (m + r + r) = (m + r) + (m + r) := by omega
  rw [hsub, kMersenneLucasOctonion_mul_sub_mul hk hsum]
  have hmul : lambda1 k * lambda2 k = 2 := lambda1_mul_lambda2 hk
  have hmul' : lambda2 k * lambda1 k = 2 := by rw [mul_comm, hmul]
  have hc1 : lambda1 k ^ m * lambda2 k ^ (m + r + r) -
      lambda1 k ^ (m + r) * lambda2 k ^ (m + r) =
      (2 : ℝ) ^ m * (lambda2 k ^ (2 * r) - (2 : ℝ) ^ r) := by
    rw [mul_comm (lambda1 k ^ m), mul_comm (lambda1 k ^ (m + r))]
    exact catalan_scalar_coeff hmul' m r
  have hc2 : lambda2 k ^ m * lambda1 k ^ (m + r + r) -
      lambda2 k ^ (m + r) * lambda1 k ^ (m + r) =
      (2 : ℝ) ^ m * (lambda1 k ^ (2 * r) - (2 : ℝ) ^ r) := by
    rw [mul_comm (lambda2 k ^ m), mul_comm (lambda2 k ^ (m + r))]
    exact catalan_scalar_coeff hmul m r
  rw [hc1, hc2, smul_add, smul_smul, smul_smul]

/-- **Cassini's identity (left-shifted product)** for `kMersenneLucasOctonion` when
`8 ≤ 9 * k ^ 2` and `1 ≤ n`. -/
theorem kMersenneLucasOctonion_cassini_left {k : ℝ} (hk : 8 ≤ 9 * k ^ 2) {n : ℕ}
    (hn : 1 ≤ n) :
    kMersenneLucasOctonion k (n + 1) * kMersenneLucasOctonion k (n - 1) -
        kMersenneLucasOctonion k n * kMersenneLucasOctonion k n =
      (2 : ℝ) ^ (n - 1) •
        ((lambda1 k ^ 2 - 2) • (alpha k * beta k) +
          (lambda2 k ^ 2 - 2) • (beta k * alpha k)) := by
  simpa using kMersenneLucasOctonion_catalan_left hk hn

/-- **Cassini's identity (right-shifted product)** for `kMersenneLucasOctonion` when
`8 ≤ 9 * k ^ 2` and `1 ≤ n`. -/
theorem kMersenneLucasOctonion_cassini_right {k : ℝ} (hk : 8 ≤ 9 * k ^ 2) {n : ℕ}
    (hn : 1 ≤ n) :
    kMersenneLucasOctonion k (n - 1) * kMersenneLucasOctonion k (n + 1) -
        kMersenneLucasOctonion k n * kMersenneLucasOctonion k n =
      (2 : ℝ) ^ (n - 1) •
        ((lambda2 k ^ 2 - 2) • (alpha k * beta k) +
          (lambda1 k ^ 2 - 2) • (beta k * alpha k)) := by
  simpa using kMersenneLucasOctonion_catalan_right hk hn

/-- **d'Ocagne's identity** for `kMersenneLucasOctonion` when `8 ≤ 9 * k ^ 2`. -/
theorem kMersenneLucasOctonion_dOcagne {k : ℝ} (hk : 8 ≤ 9 * k ^ 2) (n r : ℕ) :
    kMersenneLucasOctonion k r * kMersenneLucasOctonion k (n + 1) -
        kMersenneLucasOctonion k (r + 1) * kMersenneLucasOctonion k n =
      Real.sqrt (9 * k ^ 2 - 8) •
        ((lambda1 k ^ n * lambda2 k ^ r) • (beta k * alpha k) -
          (lambda1 k ^ r * lambda2 k ^ n) • (alpha k * beta k)) := by
  have hsum : r + (n + 1) = (r + 1) + n := by omega
  rw [kMersenneLucasOctonion_mul_sub_mul hk hsum]
  have hdiff : lambda1 k - lambda2 k = Real.sqrt (9 * k ^ 2 - 8) := lambda1_sub_lambda2 k
  have hc1 : lambda1 k ^ r * lambda2 k ^ (n + 1) - lambda1 k ^ (r + 1) * lambda2 k ^ n =
      -(Real.sqrt (9 * k ^ 2 - 8) * (lambda1 k ^ r * lambda2 k ^ n)) := by
    rw [← hdiff, pow_succ, pow_succ]
    ring
  have hc2 : lambda2 k ^ r * lambda1 k ^ (n + 1) - lambda2 k ^ (r + 1) * lambda1 k ^ n =
      Real.sqrt (9 * k ^ 2 - 8) * (lambda1 k ^ n * lambda2 k ^ r) := by
    rw [← hdiff, pow_succ, pow_succ]
    ring
  rw [hc1, hc2, smul_sub, smul_smul, smul_smul, neg_smul, add_comm]
  abel

private lemma vajda_scalar_coeff {a b : ℝ} (hab : a * b = 2) (n i j : ℕ) :
    a ^ (n + i) * b ^ (n + j) - a ^ n * b ^ (n + i + j) =
      (2 : ℝ) ^ n * (a ^ i - b ^ i) * b ^ j := by
  calc
    a ^ (n + i) * b ^ (n + j) - a ^ n * b ^ (n + i + j)
      = (a * b) ^ n * (a ^ i - b ^ i) * b ^ j := by
        rw [mul_pow, pow_add, pow_add, add_assoc n i j, pow_add, pow_add]
        ring
    _ = (2 : ℝ) ^ n * (a ^ i - b ^ i) * b ^ j := by rw [hab]

/-- **Vajda's identity** for `kMersenneLucasOctonion` when `8 ≤ 9 * k ^ 2`. -/
theorem kMersenneLucasOctonion_vajda {k : ℝ} (hk : 8 ≤ 9 * k ^ 2) (n i j : ℕ) :
    kMersenneLucasOctonion k (n + i) * kMersenneLucasOctonion k (n + j) -
        kMersenneLucasOctonion k n * kMersenneLucasOctonion k (n + i + j) =
      ((2 : ℝ) ^ n * kMersenne k i * Real.sqrt (9 * k ^ 2 - 8)) •
        (lambda2 k ^ j • (alpha k * beta k) - lambda1 k ^ j • (beta k * alpha k)) := by
  have hsum : (n + i) + (n + j) = n + (n + i + j) := by omega
  rw [kMersenneLucasOctonion_mul_sub_mul hk hsum]
  have hmul : lambda1 k * lambda2 k = 2 := lambda1_mul_lambda2 hk
  have hmul' : lambda2 k * lambda1 k = 2 := by rw [mul_comm, hmul]
  have hbin : Real.sqrt (9 * k ^ 2 - 8) * kMersenne k i = lambda1 k ^ i - lambda2 k ^ i := by
    have h := LinearRecurrence.sub_mul_lucasU_eq_sub_pow (lambda1 k) (lambda2 k) i
    rwa [lambda1_add_lambda2, hmul, ← kMersenne_def, lambda1_sub_lambda2] at h
  have hc1 : lambda1 k ^ (n + i) * lambda2 k ^ (n + j) -
      lambda1 k ^ n * lambda2 k ^ (n + i + j) =
      ((2 : ℝ) ^ n * kMersenne k i * Real.sqrt (9 * k ^ 2 - 8)) * lambda2 k ^ j := by
    rw [vajda_scalar_coeff hmul n i j, ← hbin]
    ring
  have hc2 : lambda2 k ^ (n + i) * lambda1 k ^ (n + j) -
      lambda2 k ^ n * lambda1 k ^ (n + i + j) =
      -(((2 : ℝ) ^ n * kMersenne k i * Real.sqrt (9 * k ^ 2 - 8)) * lambda1 k ^ j) := by
    rw [vajda_scalar_coeff hmul' n i j, ← neg_sub (lambda1 k ^ i) (lambda2 k ^ i), ← hbin]
    ring
  rw [hc1, hc2, smul_sub, smul_smul, smul_smul, neg_smul, ← sub_eq_add_neg]

/-! ### Ordinary and exponential generating functions -/

private lemma denomPoly_orderTwo_kMersenne (k : ℝ) :
    ((LinearRecurrence.orderTwo (3 * k) 2).denomPoly : ℝ⟦X⟧) =
      1 - PowerSeries.C (3 * k) * PowerSeries.X + PowerSeries.C 2 * PowerSeries.X ^ 2 := by
  have hpoly : (LinearRecurrence.orderTwo (3 * k) 2).denomPoly =
      1 - Polynomial.C (3 * k) * Polynomial.X + Polynomial.C 2 * Polynomial.X ^ 2 := by
    rw [LinearRecurrence.denomPoly_eq_reflect, LinearRecurrence.charPoly_orderTwo,
      LinearRecurrence.orderTwo_order]
    ext m
    rcases m with _ | _ | _ | m
    · simp [Polynomial.coeff_reflect]
    · simp [Polynomial.coeff_reflect, Polynomial.coeff_one]
    · simp [Polynomial.coeff_reflect, Polynomial.coeff_one]
    · rw [Polynomial.coeff_reflect]
      have hrev : Polynomial.revAt 2 (m + 3) = m + 3 := by
        change (if m + 3 ≤ 2 then 2 - (m + 3) else m + 3) = m + 3
        rw [ite_eq_right (by omega)]
      rw [hrev]
      simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
  rw [hpoly]
  simp [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_C,
    Polynomial.coe_X]

private lemma powerSeries_shift_kMersenneLucas_ogf (k : ℝ) (s : ℕ) :
    PowerSeries.mk (fun n ↦ kMersenneLucas k (n + s)) =
      (PowerSeries.C (kMersenneLucas k s) +
          PowerSeries.C (kMersenneLucas k (s + 1) - 3 * k * kMersenneLucas k s) *
            PowerSeries.X) *
        (1 - PowerSeries.C (3 * k) * PowerSeries.X + PowerSeries.C 2 * PowerSeries.X ^ 2)⁻¹ := by
  let E := LinearRecurrence.orderTwo (3 * k) 2
  let u : ℕ → ℝ := fun n ↦ kMersenneLucas k (n + s)
  have hu : E.IsSolution u := by
    rw [LinearRecurrence.isSolution_orderTwo_iff]
    intro n
    have hadd2 : n + 2 + s = (n + s) + 2 := by omega
    have hadd1 : n + 1 + s = (n + s) + 1 := by omega
    simp only [u, hadd2, hadd1, kMersenneLucas_add_two]
  have hmul := (E.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly u).mp hu
  have hprod : (E.denomPoly : ℝ⟦X⟧) * PowerSeries.mk u =
      (1 - PowerSeries.C (3 * k) * PowerSeries.X + PowerSeries.C 2 * PowerSeries.X ^ 2) *
        PowerSeries.mk u := by
    rw [denomPoly_orderTwo_kMersenne]
  have hX0 : PowerSeries.coeff 0 (PowerSeries.X * PowerSeries.mk u) = 0 :=
    PowerSeries.coeff_zero_X_mul _
  have hX1 : PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.mk u) = u 0 :=
    (PowerSeries.coeff_succ_X_mul 0 (PowerSeries.mk u)).trans (PowerSeries.coeff_mk _ _)
  have hX2_0 : PowerSeries.coeff 0 (PowerSeries.X ^ 2 * PowerSeries.mk u) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    simp
  have hX2_1 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * PowerSeries.mk u) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    simp
  have hnum : (E.numeratorPoly u : ℝ⟦X⟧) =
      PowerSeries.C (kMersenneLucas k s) +
        PowerSeries.C (kMersenneLucas k (s + 1) - 3 * k * kMersenneLucas k s) *
          PowerSeries.X := by
    ext m
    rcases m with _ | _ | m
    · have h0 : PowerSeries.coeff 0 ((E.denomPoly : ℝ⟦X⟧) * PowerSeries.mk u) = u 0 := by
        rw [hprod, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc]
        simp only [map_add, map_sub, PowerSeries.coeff_C_mul, hX0, hX2_0, mul_zero,
          sub_zero, add_zero, PowerSeries.coeff_mk]
      rw [Polynomial.coeff_coe, E.coeff_numeratorPoly_of_lt u
        (by rw [LinearRecurrence.orderTwo_order]; omega), h0]
      simp [u]
    · have h1 : PowerSeries.coeff 1 ((E.denomPoly : ℝ⟦X⟧) * PowerSeries.mk u) =
          u 1 - 3 * k * u 0 := by
        rw [hprod, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc]
        simp only [map_add, map_sub, PowerSeries.coeff_C_mul, hX1, hX2_1, mul_zero,
          add_zero, PowerSeries.coeff_mk]
      rw [Polynomial.coeff_coe, E.coeff_numeratorPoly_of_lt u
        (by rw [LinearRecurrence.orderTwo_order]; omega), h1]
      simp [u, add_comm]
    · have hm2 : E.order ≤ m + 2 := by rw [LinearRecurrence.orderTwo_order]; omega
      rw [Polynomial.coeff_coe, E.coeff_numeratorPoly_of_le u hm2]
      simp
  have hc0 : PowerSeries.constantCoeff
      (1 - PowerSeries.C (3 * k) * PowerSeries.X + PowerSeries.C 2 * PowerSeries.X ^ 2) ≠ 0 := by
    simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hc0, mul_comm]
  rw [denomPoly_orderTwo_kMersenne, hnum] at hmul
  exact hmul

/-- **Formal ordinary generating function of `kMersenneLucas k`** in `ℝ⟦X⟧`. -/
theorem powerSeries_kMersenneLucas_ogf (k : ℝ) :
    PowerSeries.mk (kMersenneLucas k) =
      (PowerSeries.C 2 - PowerSeries.C (3 * k) * PowerSeries.X) *
        (1 - PowerSeries.C (3 * k) * PowerSeries.X + PowerSeries.C 2 * PowerSeries.X ^ 2)⁻¹ := by
  have h := powerSeries_shift_kMersenneLucas_ogf k 0
  have hc : kMersenneLucas k (0 + 1) - 3 * k * kMersenneLucas k 0 = -(3 * k) := by
    rw [zero_add, kMersenneLucas_one, kMersenneLucas_zero]
    ring
  rw [hc, kMersenneLucas_zero, map_neg, neg_mul, ← sub_eq_add_neg] at h
  simpa only [add_zero] using h

/-- **Formal coordinate ordinary generating function of `kMersenneLucasOctonion k`** in
`ℝ⟦X⟧`. -/
theorem powerSeries_octCoord_kMersenneLucasOctonion_ogf (k : ℝ) (r : Fin 8) :
    PowerSeries.mk (fun n ↦ octCoord (kMersenneLucasOctonion k n) r) =
      (PowerSeries.C (octCoord (kMersenneLucasOctonion k 0) r) +
          PowerSeries.C
              (octCoord (kMersenneLucasOctonion k 1) r -
                3 * k * octCoord (kMersenneLucasOctonion k 0) r) *
            PowerSeries.X) *
        (1 - PowerSeries.C (3 * k) * PowerSeries.X + PowerSeries.C 2 * PowerSeries.X ^ 2)⁻¹ := by
  simpa [octCoord_kMersenneLucasOctonion, zero_add, add_comm 1 (r : ℕ)] using
    powerSeries_shift_kMersenneLucas_ogf k (r : ℕ)

/-- **Ordinary generating function for `kMersenneLucasOctonion` (`HasSum` form)** when
`8 ≤ 9 * k ^ 2`, `|lambda1 k * x| < 1`, and `|lambda2 k * x| < 1`. -/
theorem hasSum_kMersenneLucasOctonion_ogf {k : ℝ} (hk : 8 ≤ 9 * k ^ 2) {x : ℝ}
    (hx₁ : |lambda1 k * x| < 1) (hx₂ : |lambda2 k * x| < 1) :
    HasSum (fun n : ℕ ↦ x ^ n • kMersenneLucasOctonion k n)
      ((1 - 3 * k * x + 2 * x ^ 2)⁻¹ •
        (kMersenneLucasOctonion k 0 +
          x • (kMersenneLucasOctonion k 1 - (3 * k) • kMersenneLucasOctonion k 0))) := by
  let d : ℕ → TauCeti.DivisionOctonionReal := fun n ↦ x ^ n • kMersenneLucasOctonion k n
  have h1 : HasSum (fun n : ℕ ↦ (lambda1 k * x) ^ n • alpha k)
      ((1 - lambda1 k * x)⁻¹ • alpha k) :=
    (hasSum_geometric_of_abs_lt_one hx₁).smul_const (alpha k)
  have h2 : HasSum (fun n : ℕ ↦ (lambda2 k * x) ^ n • beta k)
      ((1 - lambda2 k * x)⁻¹ • beta k) :=
    (hasSum_geometric_of_abs_lt_one hx₂).smul_const (beta k)
  have hsum_binet : HasSum d
      ((1 - lambda1 k * x)⁻¹ • alpha k + (1 - lambda2 k * x)⁻¹ • beta k) := by
    have hadd := h1.add h2
    refine hadd.congr_fun fun n ↦ ?_
    simp only [d, kMersenneLucasOctonion_eq_binet hk, smul_add, smul_smul, mul_pow, mul_comm]
  let S : TauCeti.DivisionOctonionReal :=
    (1 - lambda1 k * x)⁻¹ • alpha k + (1 - lambda2 k * x)⁻¹ • beta k
  have hp1 : 1 - lambda1 k * x ≠ 0 := (sub_pos.mpr (lt_of_abs_lt hx₁)).ne'
  have hp2 : 1 - lambda2 k * x ≠ 0 := (sub_pos.mpr (lt_of_abs_lt hx₂)).ne'
  have hfac : 1 - 3 * k * x + 2 * x ^ 2 = (1 - lambda1 k * x) * (1 - lambda2 k * x) := by
    have hadd := lambda1_add_lambda2 k
    have hmul := lambda1_mul_lambda2 hk
    linear_combination x * hadd - x ^ 2 * hmul
  have hden : 1 - 3 * k * x + 2 * x ^ 2 ≠ 0 := by
    rw [hfac]
    exact mul_ne_zero hp1 hp2
  have hS : (1 - 3 * k * x + 2 * x ^ 2) • S =
      kMersenneLucasOctonion k 0 +
        x • (kMersenneLucasOctonion k 1 - (3 * k) • kMersenneLucasOctonion k 0) := by
    have hS1 : (1 - 3 * k * x + 2 * x ^ 2) • S =
        (1 - lambda2 k * x) • alpha k + (1 - lambda1 k * x) • beta k := by
      dsimp only [S]
      rw [hfac, smul_add, mul_comm (1 - lambda1 k * x) (1 - lambda2 k * x), mul_smul,
        smul_inv_smul₀ hp1, mul_comm (1 - lambda2 k * x) (1 - lambda1 k * x), mul_smul,
        smul_inv_smul₀ hp2]
    have hS2 : kMersenneLucasOctonion k 0 +
        x • (kMersenneLucasOctonion k 1 - (3 * k) • kMersenneLucasOctonion k 0) =
        (1 - lambda2 k * x) • alpha k + (1 - lambda1 k * x) • beta k := by
      rw [kMersenneLucasOctonion_eq_binet hk 0, kMersenneLucasOctonion_eq_binet hk 1,
        ← lambda1_add_lambda2 k]
      simp only [pow_zero, pow_one, one_smul]
      have hα : 1 + x * (lambda1 k - (lambda1 k + lambda2 k)) = 1 - lambda2 k * x := by ring
      have hβ : 1 + x * (lambda2 k - (lambda1 k + lambda2 k)) = 1 - lambda1 k * x := by ring
      rw [← hα, ← hβ]
      module
    rw [hS1, hS2]
  have hS_eq : S = (1 - 3 * k * x + 2 * x ^ 2)⁻¹ •
      (kMersenneLucasOctonion k 0 +
        x • (kMersenneLucasOctonion k 1 - (3 * k) • kMersenneLucasOctonion k 0)) := by
    rw [← inv_smul_smul₀ hden S, hS]
  exact hS_eq ▸ hsum_binet

/-- **Ordinary generating function for `kMersenneLucasOctonion` (`tsum` form)** when
`8 ≤ 9 * k ^ 2`, `|lambda1 k * x| < 1`, and `|lambda2 k * x| < 1`. -/
theorem tsum_kMersenneLucasOctonion_ogf {k : ℝ} (hk : 8 ≤ 9 * k ^ 2) {x : ℝ}
    (hx₁ : |lambda1 k * x| < 1) (hx₂ : |lambda2 k * x| < 1) :
    (∑' n : ℕ, x ^ n • kMersenneLucasOctonion k n) =
      (1 - 3 * k * x + 2 * x ^ 2)⁻¹ •
        (kMersenneLucasOctonion k 0 +
          x • (kMersenneLucasOctonion k 1 - (3 * k) • kMersenneLucasOctonion k 0)) :=
  (hasSum_kMersenneLucasOctonion_ogf hk hx₁ hx₂).tsum_eq

/-- **Exponential generating function for `kMersenneLucasOctonion` (`HasSum` form)** when
`8 ≤ 9 * k ^ 2`. -/
theorem hasSum_kMersenneLucasOctonion_egf {k : ℝ} (hk : 8 ≤ 9 * k ^ 2) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (x ^ n / (n.factorial : ℝ)) • kMersenneLucasOctonion k n)
      (Real.exp (lambda1 k * x) • alpha k + Real.exp (lambda2 k * x) • beta k) := by
  have h1 : HasSum (fun n : ℕ ↦ ((lambda1 k * x) ^ n / (n.factorial : ℝ)) • alpha k)
      (Real.exp (lambda1 k * x) • alpha k) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (lambda1 k * x)).smul_const (alpha k)
  have h2 : HasSum (fun n : ℕ ↦ ((lambda2 k * x) ^ n / (n.factorial : ℝ)) • beta k)
      (Real.exp (lambda2 k * x) • beta k) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (lambda2 k * x)).smul_const (beta k)
  refine (h1.add h2).congr_fun fun n ↦ ?_
  rw [kMersenneLucasOctonion_eq_binet hk, smul_add, smul_smul, smul_smul]
  congr 2 <;> ring

/-- **Exponential generating function for `kMersenneLucasOctonion` (`tsum` form)** when
`8 ≤ 9 * k ^ 2`. -/
theorem tsum_kMersenneLucasOctonion_egf {k : ℝ} (hk : 8 ≤ 9 * k ^ 2) (x : ℝ) :
    (∑' n : ℕ, (x ^ n / (n.factorial : ℝ)) • kMersenneLucasOctonion k n) =
      Real.exp (lambda1 k * x) • alpha k + Real.exp (lambda2 k * x) • beta k :=
  (hasSum_kMersenneLucasOctonion_egf hk x).tsum_eq

/-! ### Finite sum formula -/

/-- **Finite sum of `kMersenneLucasOctonion` for `k ≠ 1`.** -/
theorem sum_kMersenneLucasOctonion {k : ℝ} (hk : k ≠ 1) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), kMersenneLucasOctonion k j =
      (3 * (1 - k))⁻¹ •
        ((2 : ℝ) • kMersenneLucasOctonion k n - kMersenneLucasOctonion k (n + 1) +
          kMersenneLucasOctonion k 1 + (1 - 3 * k) • kMersenneLucasOctonion k 0) := by
  have hden : 3 * (1 - k) ≠ 0 := mul_ne_zero three_ne_zero (sub_ne_zero.mpr hk.symm)
  induction n with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton]
    refine (eq_inv_smul_iff₀ hden).mpr ?_
    rw [zero_add]
    module
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    refine (eq_inv_smul_iff₀ hden).mpr ?_
    rw [smul_add, smul_inv_smul₀ hden, kMersenneLucasOctonion_add_two]
    module

end Papers.arxiv_2207_12243
