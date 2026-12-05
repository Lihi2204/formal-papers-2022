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

public import PaperLib.Algebra.LinearRecurrence.Horadam
public import Papers.arxiv_2207_12243.OctonionBasis

/-!
# Foundations for $k$-Mersenne and $k$-Mersenne-Lucas Octonions

This module formalizes the scalar $k$-Mersenne and $k$-Mersenne-Lucas recurrence setup,
characteristic roots, scalar Binet formulas, and characteristic octonions $\alpha, \beta$ from
Section 1 (and the non-commutativity observation of Section 2) of Kumari, Prasad, and Mahato,
*On $k$-Mersenne and $k$-Mersenne-Lucas Octonions* (`arXiv:2207.12243`, staged 2022-07-25),
modeling the scalar sequences on `LinearRecurrence.lucasU` and `LinearRecurrence.lucasV`. Real
octonion basis, coordinate, conjugation, norm, Table 1 multiplication, and bilinear helpers on
`TauCeti.DivisionOctonionReal` are provided via `Papers.«arxiv-2207.12243».OctonionBasis`.

## Main declarations

* `Papers.«arxiv-2207.12243».kMersenne`, `Papers.«arxiv-2207.12243».kMersenneLucas`,
  `Papers.«arxiv-2207.12243».kMersenne_one_eq`, `Papers.«arxiv-2207.12243».kMersenneLucas_one_eq`:
  the `k`-Mersenne and `k`-Mersenne-Lucas sequences and their `k = 1` Mersenne specializations.
* `Papers.«arxiv-2207.12243».lambda1`, `Papers.«arxiv-2207.12243».lambda2`,
  `Papers.«arxiv-2207.12243».kMersenne_eq_binet`,
  `Papers.«arxiv-2207.12243».kMersenneLucas_eq_binet`: characteristic roots of
  `λ ^ 2 - 3 * k * λ + 2 = 0` and scalar Binet formulas.
* `Papers.«arxiv-2207.12243».alpha`, `Papers.«arxiv-2207.12243».beta`,
  `Papers.«arxiv-2207.12243».alpha_mul_beta_ne_beta_mul_alpha`: characteristic octonions and
  their non-commutativity for `8 < 9 * k ^ 2`.

## Source correspondence

* `main.tex` (`arXiv:2207.12243`, staged 2022-07-25):
  * Section 1, `\eqref{mersene}` and `\eqref{k-mersene}` (lines 109–115):
    `Papers.«arxiv-2207.12243».kMersenne`, `Papers.«arxiv-2207.12243».kMersenne_one_eq`.
  * Section 1, `\eqref{merlucas}` and `\eqref{k-merslucas}` (lines 117–123):
    `Papers.«arxiv-2207.12243».kMersenneLucas`, `Papers.«arxiv-2207.12243».kMersenneLucas_one_eq`.
  * Section 1, `\eqref{Binet}` and root identities (lines 125–137):
    `Papers.«arxiv-2207.12243».lambda1`, `Papers.«arxiv-2207.12243».lambda2`,
    `Papers.«arxiv-2207.12243».lambda1_add_lambda2`,
    `Papers.«arxiv-2207.12243».lambda1_sub_lambda2`,
    `Papers.«arxiv-2207.12243».lambda1_mul_lambda2`,
    `Papers.«arxiv-2207.12243».lambda1_sq_eq`,
    `Papers.«arxiv-2207.12243».lambda2_sq_eq`,
    `Papers.«arxiv-2207.12243».lambda1_div_lambda2`,
    `Papers.«arxiv-2207.12243».lambda2_div_lambda1`,
    `Papers.«arxiv-2207.12243».kMersenne_eq_binet`,
    `Papers.«arxiv-2207.12243».kMersenneLucas_eq_binet`.
  * Section 2, line 190: `Papers.«arxiv-2207.12243».alpha`, `Papers.«arxiv-2207.12243».beta`,
    `Papers.«arxiv-2207.12243».alpha_mul_beta_ne_beta_mul_alpha`.
-/

@[expose] public section

namespace Papers.arxiv_2207_12243

open scoped Quaternion

/-! ### Scalar $k$-Mersenne and $k$-Mersenne-Lucas sequences -/

/-- The `k`-Mersenne sequence `M_{k,n}` defined recursively by `M_{k,0} = 0`, `M_{k,1} = 1`, and
`M_{k,n+2} = 3 * k * M_{k,n+1} - 2 * M_{k,n}`, realized as `LinearRecurrence.lucasU (3 * k) 2 n`.
-/
def kMersenne (k : ℝ) (n : ℕ) : ℝ :=
  LinearRecurrence.lucasU (3 * k) 2 n

/-- The `k`-Mersenne-Lucas sequence `m_{k,n}` defined recursively by `m_{k,0} = 2`,
`m_{k,1} = 3 * k`, and `m_{k,n+2} = 3 * k * m_{k,n+1} - 2 * m_{k,n}`, realized as
`LinearRecurrence.lucasV (3 * k) 2 n`. -/
def kMersenneLucas (k : ℝ) (n : ℕ) : ℝ :=
  LinearRecurrence.lucasV (3 * k) 2 n

/-- Definitional identification of `kMersenne` with `LinearRecurrence.lucasU (3 * k) 2`. -/
theorem kMersenne_def (k : ℝ) (n : ℕ) :
    kMersenne k n = LinearRecurrence.lucasU (3 * k) 2 n :=
  rfl

/-- Definitional identification of `kMersenneLucas` with `LinearRecurrence.lucasV (3 * k) 2`. -/
theorem kMersenneLucas_def (k : ℝ) (n : ℕ) :
    kMersenneLucas k n = LinearRecurrence.lucasV (3 * k) 2 n :=
  rfl

/-- Initial value `M_{k,0} = 0`. -/
@[simp, grind =]
theorem kMersenne_zero (k : ℝ) : kMersenne k 0 = 0 :=
  LinearRecurrence.lucasU_zero (3 * k) 2

/-- Initial value `M_{k,1} = 1`. -/
@[simp, grind =]
theorem kMersenne_one (k : ℝ) : kMersenne k 1 = 1 :=
  LinearRecurrence.lucasU_one (3 * k) 2

/-- Second-order recurrence `M_{k,n+2} = 3 * k * M_{k,n+1} - 2 * M_{k,n}`. -/
@[simp, grind =]
theorem kMersenne_add_two (k : ℝ) (n : ℕ) :
    kMersenne k (n + 2) = 3 * k * kMersenne k (n + 1) - 2 * kMersenne k n :=
  LinearRecurrence.lucasU_add_two (3 * k) 2 n

/-- Initial value `m_{k,0} = 2`. -/
@[simp, grind =]
theorem kMersenneLucas_zero (k : ℝ) : kMersenneLucas k 0 = 2 :=
  LinearRecurrence.lucasV_zero (3 * k) 2

/-- Initial value `m_{k,1} = 3 * k`. -/
@[simp, grind =]
theorem kMersenneLucas_one (k : ℝ) : kMersenneLucas k 1 = 3 * k :=
  LinearRecurrence.lucasV_one (3 * k) 2

/-- Second-order recurrence `m_{k,n+2} = 3 * k * m_{k,n+1} - 2 * m_{k,n}`. -/
@[simp, grind =]
theorem kMersenneLucas_add_two (k : ℝ) (n : ℕ) :
    kMersenneLucas k (n + 2) = 3 * k * kMersenneLucas k (n + 1) - 2 * kMersenneLucas k n :=
  LinearRecurrence.lucasV_add_two (3 * k) 2 n

/-- `kMersenne k` solves `LinearRecurrence.orderTwo (3 * k) 2`. -/
theorem isSolution_orderTwo_kMersenne (k : ℝ) :
    (LinearRecurrence.orderTwo (3 * k) 2).IsSolution (kMersenne k) :=
  LinearRecurrence.isSolution_orderTwo_lucasU (3 * k) 2

/-- `kMersenneLucas k` solves `LinearRecurrence.orderTwo (3 * k) 2`. -/
theorem isSolution_orderTwo_kMersenneLucas (k : ℝ) :
    (LinearRecurrence.orderTwo (3 * k) 2).IsSolution (kMersenneLucas k) :=
  LinearRecurrence.isSolution_orderTwo_lucasV (3 * k) 2

/-- At `k = 1`, the `k`-Mersenne numbers specialize to the classical Mersenne numbers
`M_n = 2 ^ n - 1`. -/
theorem kMersenne_one_eq (n : ℕ) : kMersenne 1 n = (2 : ℝ) ^ n - 1 := by
  have h := LinearRecurrence.sub_mul_lucasU_eq_sub_pow (2 : ℝ) 1 n
  have h3 : (2 : ℝ) + 1 = 3 * 1 := by norm_num
  have h2 : (2 : ℝ) * 1 = 2 := by norm_num
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h3, h2, h1, one_mul, one_pow] at h
  exact h

/-- At `k = 1`, the `k`-Mersenne-Lucas numbers specialize to the classical Mersenne-Lucas numbers
`m_n = 2 ^ n + 1`. -/
theorem kMersenneLucas_one_eq (n : ℕ) : kMersenneLucas 1 n = (2 : ℝ) ^ n + 1 := by
  have h := LinearRecurrence.lucasV_eq_add_pow (2 : ℝ) 1 n
  have h3 : (2 : ℝ) + 1 = 3 * 1 := by norm_num
  have h2 : (2 : ℝ) * 1 = 2 := by norm_num
  rw [h3, h2, one_pow] at h
  exact h

/-! ### Characteristic roots and scalar Binet formulas -/

/-- The larger characteristic root `λ₁ = (3 * k + √(9 * k ^ 2 - 8)) / 2` of
`λ ^ 2 - 3 * k * λ + 2 = 0`. -/
noncomputable def lambda1 (k : ℝ) : ℝ :=
  (3 * k + Real.sqrt (9 * k ^ 2 - 8)) / 2

/-- The smaller characteristic root `λ₂ = (3 * k - √(9 * k ^ 2 - 8)) / 2` of
`λ ^ 2 - 3 * k * λ + 2 = 0`. -/
noncomputable def lambda2 (k : ℝ) : ℝ :=
  (3 * k - Real.sqrt (9 * k ^ 2 - 8)) / 2

/-- Definitional formula for `lambda1`. -/
theorem lambda1_def (k : ℝ) : lambda1 k = (3 * k + Real.sqrt (9 * k ^ 2 - 8)) / 2 :=
  rfl

/-- Definitional formula for `lambda2`. -/
theorem lambda2_def (k : ℝ) : lambda2 k = (3 * k - Real.sqrt (9 * k ^ 2 - 8)) / 2 :=
  rfl

/-- Identification of `lambda1 k` with `LinearRecurrence.horadamRootPlus (3 * k) (-2)`. -/
theorem lambda1_eq_horadamRootPlus (k : ℝ) :
    lambda1 k = LinearRecurrence.horadamRootPlus (3 * k) (-2) := by
  rw [lambda1_def, LinearRecurrence.horadamRootPlus_def]
  ring_nf

/-- Identification of `lambda2 k` with `LinearRecurrence.horadamRootMinus (3 * k) (-2)`. -/
theorem lambda2_eq_horadamRootMinus (k : ℝ) :
    lambda2 k = LinearRecurrence.horadamRootMinus (3 * k) (-2) := by
  rw [lambda2_def, LinearRecurrence.horadamRootMinus_def]
  ring_nf

/-- Sum of the characteristic roots: `λ₁ + λ₂ = 3 * k`. -/
theorem lambda1_add_lambda2 (k : ℝ) : lambda1 k + lambda2 k = 3 * k := by
  rw [lambda1_def, lambda2_def]
  ring

/-- Difference of the characteristic roots: `λ₁ - λ₂ = √(9 * k ^ 2 - 8)`. -/
theorem lambda1_sub_lambda2 (k : ℝ) : lambda1 k - lambda2 k = Real.sqrt (9 * k ^ 2 - 8) := by
  rw [lambda1_def, lambda2_def]
  ring

/-- Squared difference of the characteristic roots: `(λ₁ - λ₂) ^ 2 = 9 * k ^ 2 - 8` whenever
`8 ≤ 9 * k ^ 2`. -/
theorem sq_lambda1_sub_lambda2 {k : ℝ} (hk : 8 ≤ 9 * k ^ 2) :
    (lambda1 k - lambda2 k) ^ 2 = 9 * k ^ 2 - 8 := by
  rw [lambda1_sub_lambda2, Real.sq_sqrt (by linarith)]

/-- Product of the characteristic roots: `λ₁ * λ₂ = 2` whenever `8 ≤ 9 * k ^ 2`. -/
theorem lambda1_mul_lambda2 {k : ℝ} (hk : 8 ≤ 9 * k ^ 2) : lambda1 k * lambda2 k = 2 := by
  rw [lambda1_eq_horadamRootPlus, lambda2_eq_horadamRootMinus]
  have hΔ : 0 ≤ (3 * k) ^ 2 + 4 * (-2 : ℝ) := by linarith
  simpa using LinearRecurrence.horadamRootPlus_mul_horadamRootMinus hΔ

/-- `lambda1 k` satisfies `λ ^ 2 = 3 * k * λ - 2` whenever `8 ≤ 9 * k ^ 2`. -/
theorem lambda1_sq_eq {k : ℝ} (hk : 8 ≤ 9 * k ^ 2) :
    lambda1 k ^ 2 = 3 * k * lambda1 k - 2 := by
  have hsum := lambda1_add_lambda2 k
  have hmul := lambda1_mul_lambda2 hk
  linear_combination lambda1 k * hsum - hmul

/-- `lambda2 k` satisfies `λ ^ 2 = 3 * k * λ - 2` whenever `8 ≤ 9 * k ^ 2`. -/
theorem lambda2_sq_eq {k : ℝ} (hk : 8 ≤ 9 * k ^ 2) :
    lambda2 k ^ 2 = 3 * k * lambda2 k - 2 := by
  have hsum := lambda1_add_lambda2 k
  have hmul := lambda1_mul_lambda2 hk
  linear_combination lambda2 k * hsum - hmul

/-- The characteristic roots `lambda1 k` and `lambda2 k` are distinct when `8 < 9 * k ^ 2`. -/
theorem lambda1_ne_lambda2 {k : ℝ} (hk : 8 < 9 * k ^ 2) : lambda1 k ≠ lambda2 k := by
  rw [ne_eq, ← sub_eq_zero, lambda1_sub_lambda2]
  exact (Real.sqrt_pos.mpr (by linarith)).ne'

/-- `lambda1 k` is nonzero whenever `8 ≤ 9 * k ^ 2`. -/
theorem lambda1_ne_zero {k : ℝ} (hk : 8 ≤ 9 * k ^ 2) : lambda1 k ≠ 0 := by
  have hmul : lambda1 k * lambda2 k ≠ 0 := by
    rw [lambda1_mul_lambda2 hk]
    norm_num
  exact left_ne_zero_of_mul hmul

/-- `lambda2 k` is nonzero whenever `8 ≤ 9 * k ^ 2`. -/
theorem lambda2_ne_zero {k : ℝ} (hk : 8 ≤ 9 * k ^ 2) : lambda2 k ≠ 0 := by
  have hmul : lambda1 k * lambda2 k ≠ 0 := by
    rw [lambda1_mul_lambda2 hk]
    norm_num
  exact right_ne_zero_of_mul hmul

/-- Ratio identity `λ₁ / λ₂ = λ₁ ^ 2 / 2` whenever `8 ≤ 9 * k ^ 2`. -/
theorem lambda1_div_lambda2 {k : ℝ} (hk : 8 ≤ 9 * k ^ 2) :
    lambda1 k / lambda2 k = lambda1 k ^ 2 / 2 := by
  rw [← lambda1_mul_lambda2 hk]
  field_simp [lambda1_ne_zero hk, lambda2_ne_zero hk]

/-- Ratio identity `λ₂ / λ₁ = λ₂ ^ 2 / 2` whenever `8 ≤ 9 * k ^ 2`. -/
theorem lambda2_div_lambda1 {k : ℝ} (hk : 8 ≤ 9 * k ^ 2) :
    lambda2 k / lambda1 k = lambda2 k ^ 2 / 2 := by
  rw [← lambda1_mul_lambda2 hk]
  field_simp [lambda1_ne_zero hk, lambda2_ne_zero hk]

/-- Specialization `lambda1 1 = 2`. -/
theorem lambda1_one : lambda1 1 = 2 := by
  rw [lambda1_def]
  norm_num

/-- Specialization `lambda2 1 = 1`. -/
theorem lambda2_one : lambda2 1 = 1 := by
  rw [lambda2_def]
  norm_num

/-- **Scalar Binet formula for `kMersenne`.** When `8 < 9 * k ^ 2`,
`kMersenne k n = (lambda1 k ^ n - lambda2 k ^ n) / Real.sqrt (9 * k ^ 2 - 8)`. -/
theorem kMersenne_eq_binet {k : ℝ} (hk : 8 < 9 * k ^ 2) (n : ℕ) :
    kMersenne k n = (lambda1 k ^ n - lambda2 k ^ n) / Real.sqrt (9 * k ^ 2 - 8) := by
  have hΔ : 0 < (3 * k) ^ 2 + 4 * (-2 : ℝ) := by linarith
  have h := LinearRecurrence.horadam_real_hyperbolic_zero_one hΔ n
  rw [LinearRecurrence.horadam_zero_one_eq_lucasU, neg_neg, ← kMersenne_def] at h
  rw [← lambda1_eq_horadamRootPlus, ← lambda2_eq_horadamRootMinus, lambda1_sub_lambda2] at h
  exact h

/-- **Scalar Binet formula for `kMersenneLucas`.** When `8 ≤ 9 * k ^ 2`,
`kMersenneLucas k n = lambda1 k ^ n + lambda2 k ^ n`. -/
theorem kMersenneLucas_eq_binet {k : ℝ} (hk : 8 ≤ 9 * k ^ 2) (n : ℕ) :
    kMersenneLucas k n = lambda1 k ^ n + lambda2 k ^ n := by
  have h := LinearRecurrence.lucasV_eq_add_pow (lambda1 k) (lambda2 k) n
  rw [lambda1_add_lambda2, lambda1_mul_lambda2 hk, ← kMersenneLucas_def] at h
  simpa only [eq_comm] using h

/-! ### Characteristic octonions `alpha` and `beta` -/

/-- The characteristic octonion `α(k) = ∑ r : Fin 8, λ₁(k) ^ r • e_r`. -/
noncomputable def alpha (k : ℝ) : TauCeti.DivisionOctonionReal :=
  ∑ r : Fin 8, lambda1 k ^ (r : ℕ) • octBasis r

/-- The characteristic octonion `β(k) = ∑ r : Fin 8, λ₂(k) ^ r • e_r`. -/
noncomputable def beta (k : ℝ) : TauCeti.DivisionOctonionReal :=
  ∑ r : Fin 8, lambda2 k ^ (r : ℕ) • octBasis r

/-- Definitional formula for `alpha`. -/
theorem alpha_def (k : ℝ) : alpha k = ∑ r : Fin 8, lambda1 k ^ (r : ℕ) • octBasis r :=
  rfl

/-- Definitional formula for `beta`. -/
theorem beta_def (k : ℝ) : beta k = ∑ r : Fin 8, lambda2 k ^ (r : ℕ) • octBasis r :=
  rfl

/-- The `r`-th coordinate of `alpha k` is `lambda1 k ^ (r : ℕ)`. -/
@[simp, grind =]
theorem octCoord_alpha (k : ℝ) (r : Fin 8) :
    octCoord (alpha k) r = lambda1 k ^ (r : ℕ) := by
  rw [alpha_def, octCoord_sum_smul_octBasis]

/-- The `r`-th coordinate of `beta k` is `lambda2 k ^ (r : ℕ)`. -/
@[simp, grind =]
theorem octCoord_beta (k : ℝ) (r : Fin 8) :
    octCoord (beta k) r = lambda2 k ^ (r : ℕ) := by
  rw [beta_def, octCoord_sum_smul_octBasis]

/-- Specialization `alpha 1 = ∑ r : Fin 8, (2 : ℝ) ^ (r : ℕ) • octBasis r`. -/
theorem alpha_one : alpha 1 = ∑ r : Fin 8, (2 : ℝ) ^ (r : ℕ) • octBasis r := by
  rw [alpha_def, lambda1_one]

/-- Specialization `beta 1 = ∑ r : Fin 8, octBasis r`. -/
theorem beta_one : beta 1 = ∑ r : Fin 8, octBasis r := by
  rw [beta_def, lambda2_one]
  simp

private lemma octCoord_alpha_mul_beta_sub_three {k : ℝ} (hk : 8 ≤ 9 * k ^ 2) :
    octCoord (alpha k * beta k - beta k * alpha k) 3 =
      (lambda1 k - lambda2 k) * (124 - 288 * k ^ 2) := by
  have hsum := lambda1_add_lambda2 k
  have hmul := lambda1_mul_lambda2 hk
  have hcoord : octCoord (alpha k * beta k - beta k * alpha k) 3 =
      2 * (lambda1 k * lambda2 k ^ 2 - lambda1 k ^ 2 * lambda2 k +
        (lambda1 k ^ 4 * lambda2 k ^ 7 - lambda1 k ^ 7 * lambda2 k ^ 4) +
        (lambda1 k ^ 6 * lambda2 k ^ 5 - lambda1 k ^ 5 * lambda2 k ^ 6)) := by
    simp only [octCoord_def, TauCeti.DivisionOctonionReal.linearIsometryEquivTuple_apply,
      alpha_def, beta_def, Fin.sum_univ_eight, Fin.isValue, octBasis_def]
    simp
    ring
  have h12 : lambda1 k * lambda2 k ^ 2 - lambda1 k ^ 2 * lambda2 k =
      -2 * (lambda1 k - lambda2 k) := by
    linear_combination -(lambda1 k - lambda2 k) * hmul
  have h47 : lambda1 k ^ 4 * lambda2 k ^ 7 - lambda1 k ^ 7 * lambda2 k ^ 4 =
      -16 * (lambda1 k - lambda2 k) * (9 * k ^ 2 - 2) := by
    have hpow4 : (lambda1 k * lambda2 k) ^ 4 = 16 := by rw [hmul]; norm_num
    have hsq : lambda1 k ^ 2 + lambda1 k * lambda2 k + lambda2 k ^ 2 = 9 * k ^ 2 - 2 := by
      linear_combination (lambda1 k + lambda2 k + 3 * k) * hsum - hmul
    calc
      lambda1 k ^ 4 * lambda2 k ^ 7 - lambda1 k ^ 7 * lambda2 k ^ 4
        = -(lambda1 k * lambda2 k) ^ 4 * (lambda1 k - lambda2 k) *
            (lambda1 k ^ 2 + lambda1 k * lambda2 k + lambda2 k ^ 2) := by ring
      _ = -16 * (lambda1 k - lambda2 k) * (9 * k ^ 2 - 2) := by rw [hpow4, hsq]
  have h56 : lambda1 k ^ 6 * lambda2 k ^ 5 - lambda1 k ^ 5 * lambda2 k ^ 6 =
      32 * (lambda1 k - lambda2 k) := by
    have hpow5 : (lambda1 k * lambda2 k) ^ 5 = 32 := by rw [hmul]; norm_num
    calc
      lambda1 k ^ 6 * lambda2 k ^ 5 - lambda1 k ^ 5 * lambda2 k ^ 6
        = (lambda1 k * lambda2 k) ^ 5 * (lambda1 k - lambda2 k) := by ring
      _ = 32 * (lambda1 k - lambda2 k) := by rw [hpow5]
  rw [hcoord, h12, h47, h56]
  ring

/-- **Non-commutativity of `alpha k` and `beta k`.** For all `k` with `8 < 9 * k ^ 2`,
`alpha k * beta k ≠ beta k * alpha k`. -/
theorem alpha_mul_beta_ne_beta_mul_alpha {k : ℝ} (hk : 8 < 9 * k ^ 2) :
    alpha k * beta k ≠ beta k * alpha k := by
  intro hcomm
  have h0 : octCoord (alpha k * beta k - beta k * alpha k) 3 = 0 := by
    rw [hcomm, sub_self, octCoord_zero]
  rw [octCoord_alpha_mul_beta_sub_three hk.le] at h0
  have hdiff : 0 < lambda1 k - lambda2 k := by
    rw [lambda1_sub_lambda2]
    exact Real.sqrt_pos.mpr (by linarith)
  have hfac : 124 - 288 * k ^ 2 < 0 := by linarith
  have hneg : (lambda1 k - lambda2 k) * (124 - 288 * k ^ 2) < 0 :=
    mul_neg_of_pos_of_neg hdiff hfac
  linarith

end Papers.arxiv_2207_12243
