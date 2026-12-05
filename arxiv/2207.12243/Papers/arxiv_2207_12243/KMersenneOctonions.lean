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
public import Papers.arxiv_2207_12243.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# $k$-Mersenne Octonions

This module formalizes Section 2 of Kumari, Prasad, and Mahato,
*On $k$-Mersenne and $k$-Mersenne-Lucas Octonions* (`arXiv:2207.12243`, staged 2022-07-25),
introducing the $k$-Mersenne octonions `Papers.«arxiv-2207.12243».kMersenneOctonion` in
`TauCeti.DivisionOctonionReal` and proving their recurrence relation, conjugation formula, norm
formula, Binet closed form, Catalan, Cassini, d'Ocagne, and Vajda identities, ordinary and
exponential generating functions (together with the formal coordinate power series identity), and
finite sum formula.

## Main declarations

* `Papers.«arxiv-2207.12243».kMersenneOctonion`, `Papers.«arxiv-2207.12243».kMersenneOctonion_def`,
  `Papers.«arxiv-2207.12243».octCoord_kMersenneOctonion`: definition and coordinate extraction for
  the `n`-th `k`-Mersenne octonion.
* `Papers.«arxiv-2207.12243».kMersenneOctonion_add_two`,
  `Papers.«arxiv-2207.12243».kMersenneOctonion_one_add_two`: second-order recurrence for
  `k`-Mersenne octonions and its `k = 1` specialization.
* `Papers.«arxiv-2207.12243».star_kMersenneOctonion`: conjugation formula for `k`-Mersenne
  octonions.
* `Papers.«arxiv-2207.12243».sum_pow_two_mul_fin_eight`,
  `Papers.«arxiv-2207.12243».norm_sq_kMersenneOctonion`,
  `Papers.«arxiv-2207.12243».norm_kMersenneOctonion`: squared norm and norm formulas when
  `8 < 9 * k ^ 2`.
* `Papers.«arxiv-2207.12243».kMersenneOctonion_eq_binet`: octonion Binet closed-form formula.
* `Papers.«arxiv-2207.12243».kMersenneOctonion_catalan_left`,
  `Papers.«arxiv-2207.12243».kMersenneOctonion_catalan_right`: Catalan's identities.
* `Papers.«arxiv-2207.12243».kMersenneOctonion_cassini_left`,
  `Papers.«arxiv-2207.12243».kMersenneOctonion_cassini_right`: Cassini's identities.
* `Papers.«arxiv-2207.12243».kMersenneOctonion_dOcagne`: d'Ocagne's identity.
* `Papers.«arxiv-2207.12243».kMersenneOctonion_vajda`: Vajda's identity.
* `Papers.«arxiv-2207.12243».hasSum_kMersenneOctonion_ogf`,
  `Papers.«arxiv-2207.12243».tsum_kMersenneOctonion_ogf`,
  `Papers.«arxiv-2207.12243».powerSeries_kMersenne_ogf`: ordinary generating function and formal
  coordinate power series identity.
* `Papers.«arxiv-2207.12243».hasSum_kMersenneOctonion_egf`,
  `Papers.«arxiv-2207.12243».tsum_kMersenneOctonion_egf`: exponential generating function.
* `Papers.«arxiv-2207.12243».sum_kMersenneOctonion`: finite sum formula for `k ≠ 1`.

## Source correspondence

* `main.tex` (`arXiv:2207.12243 (staged 2022-07-25)`), Section 2:
  * Definition 2.1 (`\label{kmersenneoct}`, lines 141–147):
    `Papers.«arxiv-2207.12243».kMersenneOctonion`,
    `Papers.«arxiv-2207.12243».kMersenneOctonion_def`,
    `Papers.«arxiv-2207.12243».octCoord_kMersenneOctonion`.
  * Recurrence `\eqref{octrecursive}` (lines 148–151) and `\eqref{octMerrecursive}`
    (lines 156–159): `Papers.«arxiv-2207.12243».kMersenneOctonion_add_two`,
    `Papers.«arxiv-2207.12243».kMersenneOctonion_one_add_two`.
  * Conjugate display (lines 152–155, repaired):
    `Papers.«arxiv-2207.12243».star_kMersenneOctonion`.
  * Norm theorem (lines 160–173): `Papers.«arxiv-2207.12243».sum_pow_two_mul_fin_eight`,
    `Papers.«arxiv-2207.12243».norm_sq_kMersenneOctonion`,
    `Papers.«arxiv-2207.12243».norm_kMersenneOctonion`.
  * Binet formula (`\label{binetoct}`, lines 174–189):
    `Papers.«arxiv-2207.12243».kMersenneOctonion_eq_binet`.
  * Catalan's identity (`\label{catalan}`, lines 191–211):
    `Papers.«arxiv-2207.12243».kMersenneOctonion_catalan_left`,
    `Papers.«arxiv-2207.12243».kMersenneOctonion_catalan_right`.
  * Cassini's identity (lines 212–226):
    `Papers.«arxiv-2207.12243».kMersenneOctonion_cassini_left`,
    `Papers.«arxiv-2207.12243».kMersenneOctonion_cassini_right`.
  * d'Ocagne's identity (`\label{d'Ocagne}`, lines 227–242):
    `Papers.«arxiv-2207.12243».kMersenneOctonion_dOcagne`.
  * Vajda's identity (`\label{Vajda}`, lines 243–260):
    `Papers.«arxiv-2207.12243».kMersenneOctonion_vajda`.
  * Generating function theorem (lines 261–284, OGF repaired):
    `Papers.«arxiv-2207.12243».hasSum_kMersenneOctonion_ogf`,
    `Papers.«arxiv-2207.12243».tsum_kMersenneOctonion_ogf`,
    `Papers.«arxiv-2207.12243».powerSeries_kMersenne_ogf`,
    `Papers.«arxiv-2207.12243».hasSum_kMersenneOctonion_egf`,
    `Papers.«arxiv-2207.12243».tsum_kMersenneOctonion_egf`.
  * Finite sum theorem (lines 285–302): `Papers.«arxiv-2207.12243».sum_kMersenneOctonion`.
-/

@[expose] public section

namespace Papers.arxiv_2207_12243

/-! ### Definition, recurrence, and conjugation -/

/-- The `n`-th `k`-Mersenne octonion `M𝕆_{k,n} = ∑ r : Fin 8, M_{k,n+r} • e_r` in
`TauCeti.DivisionOctonionReal`. -/
def kMersenneOctonion (k : ℝ) (n : ℕ) : TauCeti.DivisionOctonionReal :=
  ∑ r : Fin 8, kMersenne k (n + (r : ℕ)) • octBasis r

/-- Definitional expansion of `kMersenneOctonion` in the standard basis `octBasis`. -/
theorem kMersenneOctonion_def (k : ℝ) (n : ℕ) :
    kMersenneOctonion k n = ∑ r : Fin 8, kMersenne k (n + (r : ℕ)) • octBasis r :=
  rfl

/-- The `r`-th octonion coordinate of `kMersenneOctonion k n` is `kMersenne k (n + r)`. -/
@[simp, grind =]
theorem octCoord_kMersenneOctonion (k : ℝ) (n : ℕ) (r : Fin 8) :
    octCoord (kMersenneOctonion k n) r = kMersenne k (n + (r : ℕ)) := by
  rw [kMersenneOctonion_def, octCoord_sum_smul_octBasis]

/-- Second-order recurrence for `k`-Mersenne octonions:
`M𝕆_{k, n + 2} = (3 * k) • M𝕆_{k, n + 1} - 2 • M𝕆_{k, n}`. -/
theorem kMersenneOctonion_add_two (k : ℝ) (n : ℕ) :
    kMersenneOctonion k (n + 2) =
      (3 * k) • kMersenneOctonion k (n + 1) - (2 : ℝ) • kMersenneOctonion k n := by
  rw [octonion_ext_iff]
  intro r
  simp only [octCoord_kMersenneOctonion, octCoord_sub, octCoord_smul]
  have h := kMersenne_add_two k (n + (r : ℕ))
  simpa only [Nat.add_right_comm] using h

/-- Specialization of `kMersenneOctonion_add_two` at `k = 1` (classical Mersenne octonions). -/
theorem kMersenneOctonion_one_add_two (n : ℕ) :
    kMersenneOctonion 1 (n + 2) =
      (3 : ℝ) • kMersenneOctonion 1 (n + 1) - (2 : ℝ) • kMersenneOctonion 1 n := by
  simpa using kMersenneOctonion_add_two 1 n

/-- Conjugation formula for `k`-Mersenne octonions:
`star (M𝕆_{k,n}) = M_{k,n} • 1 - ∑ r : Fin 7, M_{k, n + r + 1} • e_{r + 1}`. -/
theorem star_kMersenneOctonion (k : ℝ) (n : ℕ) :
    star (kMersenneOctonion k n) =
      kMersenne k n • (1 : TauCeti.DivisionOctonionReal) -
        ∑ r : Fin 7, kMersenne k (n + (r.succ : ℕ)) • octBasis r.succ := by
  rw [star_octonion_eq_sub_sum]
  simp [octCoord_kMersenneOctonion]

/-! ### Norm and Binet closed form -/

/-- Explicit eight-term polynomial expansion of `∑ r : Fin 8, x ^ (2 * r)`. -/
theorem sum_pow_two_mul_fin_eight (x : ℝ) :
    (∑ r : Fin 8, x ^ (2 * (r : ℕ))) =
      1 + x ^ 2 + x ^ 4 + x ^ 6 + x ^ 8 + x ^ 10 + x ^ 12 + x ^ 14 := by
  rw [Fin.sum_univ_eight]
  norm_num

/-- Squared norm of the `n`-th `k`-Mersenne octonion when `8 < 9 * k ^ 2`. -/
theorem norm_sq_kMersenneOctonion {k : ℝ} (hk : 8 < 9 * k ^ 2) (n : ℕ) :
    ‖kMersenneOctonion k n‖ ^ 2 =
      (lambda1 k ^ (2 * n) * (∑ r : Fin 8, lambda1 k ^ (2 * (r : ℕ))) +
        lambda2 k ^ (2 * n) * (∑ r : Fin 8, lambda2 k ^ (2 * (r : ℕ))) -
        255 * 2 ^ (n + 1)) / (9 * k ^ 2 - 8) := by
  have hmul : lambda1 k * lambda2 k = 2 := lambda1_mul_lambda2 hk.le
  have hsq : Real.sqrt (9 * k ^ 2 - 8) ^ 2 = 9 * k ^ 2 - 8 := Real.sq_sqrt (by linarith)
  have hterm (r : Fin 8) :
      kMersenne k (n + (r : ℕ)) ^ 2 =
        (lambda1 k ^ (2 * n) * lambda1 k ^ (2 * (r : ℕ)) +
          lambda2 k ^ (2 * n) * lambda2 k ^ (2 * (r : ℕ)) -
          2 ^ (n + 1) * (2 : ℝ) ^ (r : ℕ)) / (9 * k ^ 2 - 8) := by
    rw [kMersenne_eq_binet hk (n + (r : ℕ)), div_pow, hsq, sub_sq]
    have h1 : (lambda1 k ^ (n + (r : ℕ))) ^ 2 =
        lambda1 k ^ (2 * n) * lambda1 k ^ (2 * (r : ℕ)) := by
      rw [← pow_mul, mul_comm (n + (r : ℕ)) 2, mul_add, pow_add]
    have h2 : (lambda2 k ^ (n + (r : ℕ))) ^ 2 =
        lambda2 k ^ (2 * n) * lambda2 k ^ (2 * (r : ℕ)) := by
      rw [← pow_mul, mul_comm (n + (r : ℕ)) 2, mul_add, pow_add]
    have h12 : 2 * lambda1 k ^ (n + (r : ℕ)) * lambda2 k ^ (n + (r : ℕ)) =
        2 ^ (n + 1) * (2 : ℝ) ^ (r : ℕ) := by
      calc 2 * lambda1 k ^ (n + (r : ℕ)) * lambda2 k ^ (n + (r : ℕ))
          = 2 * (lambda1 k * lambda2 k) ^ (n + (r : ℕ)) := by rw [mul_pow]; ring
        _ = 2 * (2 : ℝ) ^ (n + (r : ℕ)) := by rw [hmul]
        _ = 2 ^ (n + 1) * (2 : ℝ) ^ (r : ℕ) := by rw [pow_add, pow_succ]; ring
    rw [h1, h2, h12]
    ring
  have h255 : (∑ r : Fin 8, (2 : ℝ) ^ (r : ℕ)) = 255 := by
    rw [Fin.sum_univ_eight]
    norm_num
  rw [norm_sq_octonion_eq_sum_sq]
  simp only [octCoord_kMersenneOctonion, hterm, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, h255]
  ring

/-- Norm of the `n`-th `k`-Mersenne octonion when `8 < 9 * k ^ 2`. -/
theorem norm_kMersenneOctonion {k : ℝ} (hk : 8 < 9 * k ^ 2) (n : ℕ) :
    ‖kMersenneOctonion k n‖ =
      Real.sqrt
        ((lambda1 k ^ (2 * n) * (∑ r : Fin 8, lambda1 k ^ (2 * (r : ℕ))) +
          lambda2 k ^ (2 * n) * (∑ r : Fin 8, lambda2 k ^ (2 * (r : ℕ))) -
          255 * 2 ^ (n + 1)) / (9 * k ^ 2 - 8)) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_kMersenneOctonion hk n]

/-- Closed-form (Binet) representation of the `k`-Mersenne octonions when `8 < 9 * k ^ 2`:
`M𝕆_{k,n} = (√(9 * k ^ 2 - 8))⁻¹ • (λ₁ ^ n • α - λ₂ ^ n • β)`. -/
theorem kMersenneOctonion_eq_binet {k : ℝ} (hk : 8 < 9 * k ^ 2) (n : ℕ) :
    kMersenneOctonion k n =
      (Real.sqrt (9 * k ^ 2 - 8))⁻¹ • (lambda1 k ^ n • alpha k - lambda2 k ^ n • beta k) := by
  rw [octonion_ext_iff]
  intro r
  simp only [octCoord_kMersenneOctonion, octCoord_smul, octCoord_sub, octCoord_alpha, octCoord_beta,
    kMersenne_eq_binet hk (n + (r : ℕ)), pow_add, div_eq_inv_mul]

/-! ### Catalan, Cassini, d'Ocagne, and Vajda identities -/

private lemma kMersenneOctonion_mul_sub_mul {k : ℝ} (hk : 8 < 9 * k ^ 2) {m₁ m₂ m₃ m₄ : ℕ}
    (hm : m₁ + m₂ = m₃ + m₄) :
    kMersenneOctonion k m₁ * kMersenneOctonion k m₂ -
        kMersenneOctonion k m₃ * kMersenneOctonion k m₄ =
      (9 * k ^ 2 - 8)⁻¹ •
        ((lambda1 k ^ m₃ * lambda2 k ^ m₄ - lambda1 k ^ m₁ * lambda2 k ^ m₂) •
          (alpha k * beta k) +
        (lambda2 k ^ m₃ * lambda1 k ^ m₄ - lambda2 k ^ m₁ * lambda1 k ^ m₂) •
          (beta k * alpha k)) := by
  rw [kMersenneOctonion_eq_binet hk m₁, kMersenneOctonion_eq_binet hk m₂,
    kMersenneOctonion_eq_binet hk m₃, kMersenneOctonion_eq_binet hk m₄,
    inv_smul_mul_inv_smul, inv_smul_mul_inv_smul, ← smul_sub,
    smul_sub_smul_mul_sub_smul_sub_smul_mul, Real.sq_sqrt (by linarith)]
  have h1 : lambda1 k ^ m₁ * lambda1 k ^ m₂ - lambda1 k ^ m₃ * lambda1 k ^ m₄ = 0 := by
    rw [← pow_add, ← pow_add, hm, sub_self]
  have h2 : lambda2 k ^ m₁ * lambda2 k ^ m₂ - lambda2 k ^ m₃ * lambda2 k ^ m₄ = 0 := by
    rw [← pow_add, ← pow_add, hm, sub_self]
  rw [h1, h2, zero_smul, zero_smul, zero_add, add_zero]

private lemma pow_sub_pow_of_mul_eq_two {x y : ℝ} (hxy : x * y = 2) {n r : ℕ} (hrn : r ≤ n) :
    x ^ n * y ^ n - x ^ (n + r) * y ^ (n - r) = 2 ^ (n - r) * (2 ^ r - x ^ (2 * r)) := by
  have h1 : x ^ n * y ^ n = (x * y) ^ (n - r) * (x * y) ^ r := by
    rw [mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add, ← pow_add, Nat.sub_add_cancel hrn]
  have h2 : x ^ (n + r) * y ^ (n - r) = (x * y) ^ (n - r) * x ^ (2 * r) := by
    rw [mul_pow, show n + r = (n - r) + 2 * r by omega, pow_add]
    ring
  rw [h1, h2, hxy]
  ring

/-- Left Catalan identity for `k`-Mersenne octonions when `8 < 9 * k ^ 2` and `r ≤ n`. -/
theorem kMersenneOctonion_catalan_left {k : ℝ} (hk : 8 < 9 * k ^ 2) {n r : ℕ} (hrn : r ≤ n) :
    kMersenneOctonion k (n + r) * kMersenneOctonion k (n - r) -
        kMersenneOctonion k n * kMersenneOctonion k n =
      ((2 : ℝ) ^ (n - r) / (9 * k ^ 2 - 8)) •
        ((2 ^ r - lambda1 k ^ (2 * r)) • (alpha k * beta k) +
          (2 ^ r - lambda2 k ^ (2 * r)) • (beta k * alpha k)) := by
  have hmul : lambda1 k * lambda2 k = 2 := lambda1_mul_lambda2 hk.le
  rw [kMersenneOctonion_mul_sub_mul hk (by omega : (n + r) + (n - r) = n + n),
    pow_sub_pow_of_mul_eq_two hmul hrn,
    pow_sub_pow_of_mul_eq_two (mul_comm (lambda1 k) (lambda2 k) ▸ hmul) hrn,
    ← smul_smul, ← smul_smul, ← smul_add, smul_smul, div_eq_inv_mul]

/-- Right Catalan identity for `k`-Mersenne octonions when `8 < 9 * k ^ 2` and `r ≤ n`. -/
theorem kMersenneOctonion_catalan_right {k : ℝ} (hk : 8 < 9 * k ^ 2) {n r : ℕ} (hrn : r ≤ n) :
    kMersenneOctonion k (n - r) * kMersenneOctonion k (n + r) -
        kMersenneOctonion k n * kMersenneOctonion k n =
      ((2 : ℝ) ^ (n - r) / (9 * k ^ 2 - 8)) •
        ((2 ^ r - lambda2 k ^ (2 * r)) • (alpha k * beta k) +
          (2 ^ r - lambda1 k ^ (2 * r)) • (beta k * alpha k)) := by
  have hmul : lambda1 k * lambda2 k = 2 := lambda1_mul_lambda2 hk.le
  rw [kMersenneOctonion_mul_sub_mul hk (by omega : (n - r) + (n + r) = n + n)]
  have ha : lambda1 k ^ n * lambda2 k ^ n - lambda1 k ^ (n - r) * lambda2 k ^ (n + r) =
      2 ^ (n - r) * (2 ^ r - lambda2 k ^ (2 * r)) := by
    rw [mul_comm (lambda1 k ^ n), mul_comm (lambda1 k ^ (n - r))]
    exact pow_sub_pow_of_mul_eq_two (mul_comm (lambda1 k) (lambda2 k) ▸ hmul) hrn
  have hb : lambda2 k ^ n * lambda1 k ^ n - lambda2 k ^ (n - r) * lambda1 k ^ (n + r) =
      2 ^ (n - r) * (2 ^ r - lambda1 k ^ (2 * r)) := by
    rw [mul_comm (lambda2 k ^ n), mul_comm (lambda2 k ^ (n - r))]
    exact pow_sub_pow_of_mul_eq_two hmul hrn
  rw [ha, hb, ← smul_smul, ← smul_smul, ← smul_add, smul_smul, div_eq_inv_mul]

/-- Left Cassini identity for `k`-Mersenne octonions when `8 < 9 * k ^ 2` and `1 ≤ n`. -/
theorem kMersenneOctonion_cassini_left {k : ℝ} (hk : 8 < 9 * k ^ 2) {n : ℕ} (hn : 1 ≤ n) :
    kMersenneOctonion k (n + 1) * kMersenneOctonion k (n - 1) -
        kMersenneOctonion k n * kMersenneOctonion k n =
      ((2 : ℝ) ^ (n - 1) / (9 * k ^ 2 - 8)) •
        ((2 - lambda1 k ^ 2) • (alpha k * beta k) +
          (2 - lambda2 k ^ 2) • (beta k * alpha k)) := by
  simpa using kMersenneOctonion_catalan_left hk hn

/-- Right Cassini identity for `k`-Mersenne octonions when `8 < 9 * k ^ 2` and `1 ≤ n`. -/
theorem kMersenneOctonion_cassini_right {k : ℝ} (hk : 8 < 9 * k ^ 2) {n : ℕ} (hn : 1 ≤ n) :
    kMersenneOctonion k (n - 1) * kMersenneOctonion k (n + 1) -
        kMersenneOctonion k n * kMersenneOctonion k n =
      ((2 : ℝ) ^ (n - 1) / (9 * k ^ 2 - 8)) •
        ((2 - lambda2 k ^ 2) • (alpha k * beta k) +
          (2 - lambda1 k ^ 2) • (beta k * alpha k)) := by
  simpa using kMersenneOctonion_catalan_right hk hn

private lemma inv_sub_mul_sqrt_smul {k : ℝ} (hk : 8 < 9 * k ^ 2)
    (x : TauCeti.DivisionOctonionReal) :
    (9 * k ^ 2 - 8)⁻¹ • (Real.sqrt (9 * k ^ 2 - 8) • x) =
      (Real.sqrt (9 * k ^ 2 - 8))⁻¹ • x := by
  have hpos : 0 < Real.sqrt (9 * k ^ 2 - 8) := Real.sqrt_pos.mpr (by linarith)
  rw [smul_smul]
  congr 1
  calc (9 * k ^ 2 - 8)⁻¹ * Real.sqrt (9 * k ^ 2 - 8)
      = (Real.sqrt (9 * k ^ 2 - 8) ^ 2)⁻¹ * Real.sqrt (9 * k ^ 2 - 8) := by
        rw [Real.sq_sqrt (by linarith)]
    _ = (Real.sqrt (9 * k ^ 2 - 8))⁻¹ := by field_simp [hpos.ne']

/-- d'Ocagne's identity for `k`-Mersenne octonions when `8 < 9 * k ^ 2`. -/
theorem kMersenneOctonion_dOcagne {k : ℝ} (hk : 8 < 9 * k ^ 2) (n r : ℕ) :
    kMersenneOctonion k r * kMersenneOctonion k (n + 1) -
        kMersenneOctonion k (r + 1) * kMersenneOctonion k n =
      (Real.sqrt (9 * k ^ 2 - 8))⁻¹ •
        ((lambda1 k ^ r * lambda2 k ^ n) • (alpha k * beta k) -
          (lambda1 k ^ n * lambda2 k ^ r) • (beta k * alpha k)) := by
  rw [kMersenneOctonion_mul_sub_mul hk (by omega : r + (n + 1) = (r + 1) + n)]
  have ha : lambda1 k ^ (r + 1) * lambda2 k ^ n - lambda1 k ^ r * lambda2 k ^ (n + 1) =
      Real.sqrt (9 * k ^ 2 - 8) * (lambda1 k ^ r * lambda2 k ^ n) := by
    rw [← lambda1_sub_lambda2 k, pow_succ, pow_succ]
    ring
  have hb : lambda2 k ^ (r + 1) * lambda1 k ^ n - lambda2 k ^ r * lambda1 k ^ (n + 1) =
      -(Real.sqrt (9 * k ^ 2 - 8) * (lambda1 k ^ n * lambda2 k ^ r)) := by
    rw [← lambda1_sub_lambda2 k, pow_succ, pow_succ]
    ring
  rw [ha, hb, neg_smul, ← sub_eq_add_neg, mul_smul (Real.sqrt _), mul_smul (Real.sqrt _),
    ← smul_sub, inv_sub_mul_sqrt_smul hk]

/-- Vajda's identity for `k`-Mersenne octonions when `8 < 9 * k ^ 2`. -/
theorem kMersenneOctonion_vajda {k : ℝ} (hk : 8 < 9 * k ^ 2) (n i j : ℕ) :
    kMersenneOctonion k (n + i) * kMersenneOctonion k (n + j) -
        kMersenneOctonion k n * kMersenneOctonion k (n + i + j) =
      ((2 : ℝ) ^ n * kMersenne k i / Real.sqrt (9 * k ^ 2 - 8)) •
        (lambda1 k ^ j • (beta k * alpha k) - lambda2 k ^ j • (alpha k * beta k)) := by
  have hmul : lambda1 k * lambda2 k = 2 := lambda1_mul_lambda2 hk.le
  have hsqrt_pos : 0 < Real.sqrt (9 * k ^ 2 - 8) := Real.sqrt_pos.mpr (by linarith)
  have hbin : lambda1 k ^ i - lambda2 k ^ i = Real.sqrt (9 * k ^ 2 - 8) * kMersenne k i := by
    rw [kMersenne_eq_binet hk i, mul_div_cancel₀ _ hsqrt_pos.ne']
  rw [kMersenneOctonion_mul_sub_mul hk (by omega : (n + i) + (n + j) = n + (n + i + j))]
  have ha : lambda1 k ^ n * lambda2 k ^ (n + i + j) - lambda1 k ^ (n + i) * lambda2 k ^ (n + j) =
      -(Real.sqrt (9 * k ^ 2 - 8) * (2 ^ n * kMersenne k i * lambda2 k ^ j)) := by
    calc lambda1 k ^ n * lambda2 k ^ (n + i + j) - lambda1 k ^ (n + i) * lambda2 k ^ (n + j)
        = (lambda1 k * lambda2 k) ^ n * (lambda2 k ^ i - lambda1 k ^ i) * lambda2 k ^ j := by
          rw [mul_pow, pow_add, pow_add, pow_add, pow_add]; ring
      _ = -(2 ^ n * (lambda1 k ^ i - lambda2 k ^ i) * lambda2 k ^ j) := by rw [hmul]; ring
      _ = -(Real.sqrt (9 * k ^ 2 - 8) * (2 ^ n * kMersenne k i * lambda2 k ^ j)) := by
          rw [hbin]; ring
  have hb : lambda2 k ^ n * lambda1 k ^ (n + i + j) - lambda2 k ^ (n + i) * lambda1 k ^ (n + j) =
      Real.sqrt (9 * k ^ 2 - 8) * (2 ^ n * kMersenne k i * lambda1 k ^ j) := by
    calc lambda2 k ^ n * lambda1 k ^ (n + i + j) - lambda2 k ^ (n + i) * lambda1 k ^ (n + j)
        = (lambda1 k * lambda2 k) ^ n * (lambda1 k ^ i - lambda2 k ^ i) * lambda1 k ^ j := by
          rw [mul_pow, pow_add, pow_add, pow_add, pow_add]; ring
      _ = Real.sqrt (9 * k ^ 2 - 8) * (2 ^ n * kMersenne k i * lambda1 k ^ j) := by
          rw [hmul, hbin]; ring
  rw [ha, hb, neg_smul, add_comm, ← sub_eq_add_neg, mul_smul (Real.sqrt _),
    mul_smul (Real.sqrt _), ← smul_sub, inv_sub_mul_sqrt_smul hk,
    mul_smul (2 ^ n * kMersenne k i), mul_smul (2 ^ n * kMersenne k i), ← smul_sub,
    smul_smul, div_eq_inv_mul]

/-! ### Generating functions and formal coordinate power series -/

/-- Ordinary generating function (`HasSum` form) for `k`-Mersenne octonions when `8 < 9 * k ^ 2`,
`|λ₁ x| < 1`, and `|λ₂ x| < 1`. -/
theorem hasSum_kMersenneOctonion_ogf {k : ℝ} (hk : 8 < 9 * k ^ 2) {x : ℝ}
    (hx₁ : |lambda1 k * x| < 1) (hx₂ : |lambda2 k * x| < 1) :
    HasSum (fun n : ℕ ↦ x ^ n • kMersenneOctonion k n)
      ((1 - 3 * k * x + 2 * x ^ 2)⁻¹ •
        (kMersenneOctonion k 0 +
          x • (kMersenneOctonion k 1 - (3 * k) • kMersenneOctonion k 0))) := by
  have h1 : HasSum (fun n : ℕ ↦ (lambda1 k * x) ^ n • alpha k)
      ((1 - lambda1 k * x)⁻¹ • alpha k) :=
    (hasSum_geometric_of_abs_lt_one hx₁).smul_const (alpha k)
  have h2 : HasSum (fun n : ℕ ↦ (lambda2 k * x) ^ n • beta k)
      ((1 - lambda2 k * x)⁻¹ • beta k) :=
    (hasSum_geometric_of_abs_lt_one hx₂).smul_const (beta k)
  have hsum := (h1.sub h2).const_smul (Real.sqrt (9 * k ^ 2 - 8))⁻¹
  have hfn :
      (fun n : ℕ ↦ (Real.sqrt (9 * k ^ 2 - 8))⁻¹ •
        ((lambda1 k * x) ^ n • alpha k - (lambda2 k * x) ^ n • beta k)) =
      (fun n : ℕ ↦ x ^ n • kMersenneOctonion k n) := by
    funext n
    rw [kMersenneOctonion_eq_binet hk n, smul_comm, mul_pow, mul_pow, mul_smul (lambda1 k ^ n),
      mul_smul (lambda2 k ^ n), smul_comm (lambda1 k ^ n), smul_comm (lambda2 k ^ n), ← smul_sub]
  rw [hfn] at hsum
  have hden₁ : 1 - lambda1 k * x ≠ 0 := by linarith [(abs_lt.mp hx₁).2]
  have hden₂ : 1 - lambda2 k * x ≠ 0 := by linarith [(abs_lt.mp hx₂).2]
  have hprod : (1 - lambda1 k * x) * (1 - lambda2 k * x) = 1 - 3 * k * x + 2 * x ^ 2 := by
    have hs := lambda1_add_lambda2 k
    have hm := lambda1_mul_lambda2 hk.le
    calc (1 - lambda1 k * x) * (1 - lambda2 k * x)
        = 1 - (lambda1 k + lambda2 k) * x + (lambda1 k * lambda2 k) * x ^ 2 := by ring
      _ = 1 - 3 * k * x + 2 * x ^ 2 := by rw [hs, hm]
  have hden : 1 - 3 * k * x + 2 * x ^ 2 ≠ 0 := by
    rw [← hprod]
    exact mul_ne_zero hden₁ hden₂
  have htarget :
      (Real.sqrt (9 * k ^ 2 - 8))⁻¹ •
          ((1 - lambda1 k * x)⁻¹ • alpha k - (1 - lambda2 k * x)⁻¹ • beta k) =
        (1 - 3 * k * x + 2 * x ^ 2)⁻¹ •
          (kMersenneOctonion k 0 +
            x • (kMersenneOctonion k 1 - (3 * k) • kMersenneOctonion k 0)) := by
    simp only [kMersenneOctonion_eq_binet hk 0, kMersenneOctonion_eq_binet hk 1, pow_zero, pow_one,
      one_smul]
    apply smul_right_injective TauCeti.DivisionOctonionReal hden
    dsimp only
    rw [smul_inv_smul₀ hden]
    have hlhs :
        (1 - 3 * k * x + 2 * x ^ 2) •
          ((Real.sqrt (9 * k ^ 2 - 8))⁻¹ •
            ((1 - lambda1 k * x)⁻¹ • alpha k - (1 - lambda2 k * x)⁻¹ • beta k)) =
          (Real.sqrt (9 * k ^ 2 - 8))⁻¹ •
            ((1 - lambda2 k * x) • alpha k - (1 - lambda1 k * x) • beta k) := by
      rw [smul_comm, ← hprod, smul_sub, smul_smul, smul_smul,
        mul_assoc (1 - lambda1 k * x) (1 - lambda2 k * x) (1 - lambda1 k * x)⁻¹,
        mul_comm (1 - lambda2 k * x) (1 - lambda1 k * x)⁻¹, ← mul_assoc,
        mul_inv_cancel₀ hden₁, one_mul, mul_inv_cancel_right₀ hden₂]
    have hrhs :
        (Real.sqrt (9 * k ^ 2 - 8))⁻¹ • (alpha k - beta k) +
            x • ((Real.sqrt (9 * k ^ 2 - 8))⁻¹ • (lambda1 k • alpha k - lambda2 k • beta k) -
              (3 * k) • ((Real.sqrt (9 * k ^ 2 - 8))⁻¹ • (alpha k - beta k))) =
          (Real.sqrt (9 * k ^ 2 - 8))⁻¹ •
            ((1 - lambda2 k * x) • alpha k - (1 - lambda1 k * x) • beta k) := by
      have hs : 3 * k = lambda1 k + lambda2 k := (lambda1_add_lambda2 k).symm
      rw [hs, smul_comm (lambda1 k + lambda2 k)]
      module
    rw [hlhs, hrhs]
  rwa [htarget] at hsum

/-- Ordinary generating function (`tsum` form) for `k`-Mersenne octonions when `8 < 9 * k ^ 2`,
`|λ₁ x| < 1`, and `|λ₂ x| < 1`. -/
theorem tsum_kMersenneOctonion_ogf {k : ℝ} (hk : 8 < 9 * k ^ 2) {x : ℝ}
    (hx₁ : |lambda1 k * x| < 1) (hx₂ : |lambda2 k * x| < 1) :
    (∑' n : ℕ, x ^ n • kMersenneOctonion k n) =
      (1 - 3 * k * x + 2 * x ^ 2)⁻¹ •
        (kMersenneOctonion k 0 +
          x • (kMersenneOctonion k 1 - (3 * k) • kMersenneOctonion k 0)) :=
  (hasSum_kMersenneOctonion_ogf hk hx₁ hx₂).tsum_eq

/-- Formal coordinate power series generating function for `k`-Mersenne octonions, valid for
arbitrary `k : ℝ` and every coordinate `r : Fin 8`. -/
theorem powerSeries_kMersenne_ogf (k : ℝ) (r : Fin 8) :
    (1 - PowerSeries.C (3 * k) * PowerSeries.X + PowerSeries.C (2 : ℝ) * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n : ℕ ↦ octCoord (kMersenneOctonion k n) r) =
      PowerSeries.C (octCoord (kMersenneOctonion k 0) r) +
        PowerSeries.C (octCoord (kMersenneOctonion k 1) r -
          3 * k * octCoord (kMersenneOctonion k 0) r) * PowerSeries.X := by
  let E : LinearRecurrence ℝ := LinearRecurrence.orderTwo (3 * k) 2
  let u : ℕ → ℝ := fun n ↦ octCoord (kMersenneOctonion k n) r
  have hu : E.IsSolution u := by
    rw [LinearRecurrence.isSolution_orderTwo_iff]
    intro n
    have hrec := congrArg (fun z ↦ octCoord z r) (kMersenneOctonion_add_two k n)
    simpa only [u, octCoord_sub, octCoord_smul] using hrec
  have hgf := (E.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly u).mp hu
  have hden_poly : E.denomPoly =
      1 - Polynomial.C (3 * k) * Polynomial.X + Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 := by
    ext m
    rcases m with _ | _ | _ | m
    · simp [E]
    · rw [E.denomPoly_coeff_of_pos (by omega) (by simp [E])]
      have hidx : (⟨E.order - 1, by simp [E]⟩ : Fin E.order) = 1 := Fin.ext (by simp [E])
      rw [hidx, LinearRecurrence.orderTwo_coeffs_one]
      simp [Polynomial.coeff_one]
    · rw [E.denomPoly_coeff_of_pos (by omega) (by simp [E])]
      have hidx : (⟨E.order - 2, by simp [E]⟩ : Fin E.order) = 0 := Fin.ext (by simp [E])
      rw [hidx, LinearRecurrence.orderTwo_coeffs_zero]
      simp [Polynomial.coeff_one]
    · rw [E.denomPoly_coeff_of_gt (by simp [E])]
      simp [Polynomial.coeff_one]
  have hden : (E.denomPoly : PowerSeries ℝ) =
      1 - PowerSeries.C (3 * k) * PowerSeries.X + PowerSeries.C (2 : ℝ) * PowerSeries.X ^ 2 := by
    simp [hden_poly]
  have hnum : (E.numeratorPoly u : PowerSeries ℝ) =
      PowerSeries.C (u 0) + PowerSeries.C (u 1 - 3 * k * u 0) * PowerSeries.X := by
    ext m
    rcases m with _ | _ | m
    · simp only [Polynomial.coeff_coe, map_add, map_mul,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_X, mul_zero, add_zero]
      rw [E.coeff_numeratorPoly_of_lt u (by simp [E]),
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, E.constantCoeff_coe_denomPoly,
        one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    · simp only [Polynomial.coeff_coe, map_add, PowerSeries.coeff_succ_C, zero_add,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one]
      rw [E.coeff_numeratorPoly_of_lt u (by simp [E]), hden, PowerSeries.coeff_one_mul]
      simp [u]
      ring
    · rw [Polynomial.coeff_coe, E.coeff_numeratorPoly_of_le u (by simp [E])]
      simp
  rw [← hden, ← hnum]
  exact hgf

/-- Exponential generating function (`HasSum` form) for `k`-Mersenne octonions when
`8 < 9 * k ^ 2`. -/
theorem hasSum_kMersenneOctonion_egf {k : ℝ} (hk : 8 < 9 * k ^ 2) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (x ^ n / (n.factorial : ℝ)) • kMersenneOctonion k n)
      ((Real.sqrt (9 * k ^ 2 - 8))⁻¹ •
        (Real.exp (lambda1 k * x) • alpha k - Real.exp (lambda2 k * x) • beta k)) := by
  have hexp (y : ℝ) : HasSum (fun n : ℕ ↦ y ^ n / (n.factorial : ℝ)) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have h1 := (hexp (lambda1 k * x)).smul_const (alpha k)
  have h2 := (hexp (lambda2 k * x)).smul_const (beta k)
  have hsum := (h1.sub h2).const_smul (Real.sqrt (9 * k ^ 2 - 8))⁻¹
  have hfn :
      (fun n : ℕ ↦ (Real.sqrt (9 * k ^ 2 - 8))⁻¹ •
        (((lambda1 k * x) ^ n / (n.factorial : ℝ)) • alpha k -
          ((lambda2 k * x) ^ n / (n.factorial : ℝ)) • beta k)) =
      (fun n : ℕ ↦ (x ^ n / (n.factorial : ℝ)) • kMersenneOctonion k n) := by
    funext n
    have hs1 : (lambda1 k * x) ^ n / (n.factorial : ℝ) =
        (x ^ n / (n.factorial : ℝ)) * lambda1 k ^ n := by ring
    have hs2 : (lambda2 k * x) ^ n / (n.factorial : ℝ) =
        (x ^ n / (n.factorial : ℝ)) * lambda2 k ^ n := by ring
    rw [kMersenneOctonion_eq_binet hk n, hs1, hs2, mul_smul (x ^ n / _),
      mul_smul (x ^ n / _), ← smul_sub, smul_comm]
  rwa [hfn] at hsum

/-- Exponential generating function (`tsum` form) for `k`-Mersenne octonions when
`8 < 9 * k ^ 2`. -/
theorem tsum_kMersenneOctonion_egf {k : ℝ} (hk : 8 < 9 * k ^ 2) (x : ℝ) :
    (∑' n : ℕ, (x ^ n / (n.factorial : ℝ)) • kMersenneOctonion k n) =
      (Real.sqrt (9 * k ^ 2 - 8))⁻¹ •
        (Real.exp (lambda1 k * x) • alpha k - Real.exp (lambda2 k * x) • beta k) :=
  (hasSum_kMersenneOctonion_egf hk x).tsum_eq

/-! ### Finite sum formula -/

/-- Finite sum formula for `k`-Mersenne octonions whenever `k ≠ 1`. -/
theorem sum_kMersenneOctonion {k : ℝ} (hk : k ≠ 1) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), kMersenneOctonion k j =
      (3 * (1 - k))⁻¹ •
        ((2 : ℝ) • kMersenneOctonion k n - kMersenneOctonion k (n + 1) +
          kMersenneOctonion k 1 + (1 - 3 * k) • kMersenneOctonion k 0) := by
  have h3 : 3 * (1 - k) ≠ 0 := mul_ne_zero three_ne_zero (sub_ne_zero.mpr hk.symm)
  have hmul :
      (3 * (1 - k)) • ∑ j ∈ Finset.range (n + 1), kMersenneOctonion k j =
        (2 : ℝ) • kMersenneOctonion k n - kMersenneOctonion k (n + 1) +
          kMersenneOctonion k 1 + (1 - 3 * k) • kMersenneOctonion k 0 := by
    induction n with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      module
    | succ n ih =>
      rw [Finset.sum_range_succ, smul_add, ih, kMersenneOctonion_add_two k n]
      module
  have hinv := congrArg ((3 * (1 - k))⁻¹ • ·) hmul
  rwa [inv_smul_smul₀ h3] at hinv

end Papers.arxiv_2207_12243
