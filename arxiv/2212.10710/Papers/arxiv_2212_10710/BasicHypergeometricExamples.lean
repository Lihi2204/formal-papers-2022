module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Quantum vs classical birth and
   death processes; exactly solvable examples", arXiv:2212.10710,
   https://arxiv.org/abs/2212.10710v1, DOI: https://doi.org/10.1063/5.0161779. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10710.QHahnProcess
public import Papers.arxiv_2212_10710.QuantumQKrawtchouk
public import Papers.arxiv_2212_10710.ExplicitFormulas

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Basic Hypergeometric Birth and Death Examples: `q`-Hahn and Quantum `q`-Krawtchouk

Formalization of Sections 5.3 (`980–984`, `1000–1007`), 5.4.3 (`q`-Hahn, `1124–1174`), and 5.4.4
(quantum `q`-Krawtchouk, `1176–1218`) of `arXiv:2212.10710v1`, including explicit propagators,
transition kernels, `0 → N` boundary formulas, quantum periodicity, and disproof + rational repair
of the `q`-Hahn periodicity claim (`main.tex:980–984`), verified under standard Lean axioms.

## Formalization Notes

* Section 5.3 (`main.tex:980–984`) asserts `q`-Hahn has `ℰ(n) = q⁻ⁿ - 1` and becomes
  `2π`-periodic when `q = 1 / k` (`k ≥ 2`). By Section 5.4.3 (`1134`), `ℰ(n) = (q⁻ⁿ - 1)(1 -
  a b q^{n - 1})`; for `q = 1 / 2` and `0 < a, b < 1`, `ℰ(1) = 1 - a b ∈ (0, 1)` disproves
  `2π`-periodicity (`qHahn_one_half_not_two_pi_periodic`, `qHahn_erratum_concrete_counterexample`),
  repaired for rational `a b = u / v` with period `v k^{N - 1} (2π)` (`qHahn_rational_periodicity`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10710

open Finset
open TauCeti (qPochhammer qPochhammer_pos qPochhammer_zero)
open scoped BigOperators

private lemma sqrt_div_mul_self {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) : √(u / v) * v = √(u * v) := by
  refine (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hv.le) (Real.sqrt_nonneg _)).mp ?_
  rw [mul_pow, Real.sq_sqrt (div_nonneg hu hv.le), Real.sq_sqrt (mul_nonneg hu hv.le)]
  field_simp [hv.ne']

/-! ### Section 1: `q`-Hahn Propagators, Boundary Formulas, and Periodicity Erratum -/

private lemma qHahn_norm_cond {N : ℕ} {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (n : Fin (N + 1)) :
    (∑ x : Fin (N + 1), finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 *
      qHahnPoly N q a b n x * qHahnPoly N q a b n x) = (qHahnNormSq N q a b n)⁻¹ := by
  simpa using qHahnPoly_orthogonality N hq0 hq1 ha0 ha1 hb0 hb1 n n

/-- Identification of the canonical `q`-Hahn eigenvalues with `qHahnEigenvalue q a b`. -/
theorem qHahn_finEigenvalue_eq (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    finEigenvalue (qHahnB N q a) (qHahnD N q a b)
      (qHahn_isFinBirthDeathRates N hq0 hq1 ha0 ha1 hb0 hb1) = qHahnEigenvalue q a b :=
  fin_poly_eigensystem_eigenvalue_eq _ (qHahnPoly_zero_right N hq0.ne' a b)
    (qHahnEigenvalue_strictMono hq0 hq1 ha0 ha1 hb0 hb1) (qHahnPoly_finDiffOp N hq0 hq1 ha1 b)

/-- Explicit formula for the canonical orthonormal eigenmodes `φ̂_n(x)` of `q`-Hahn. -/
theorem qHahn_finPhiHat_eq (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (n x : Fin (N + 1)) :
    finPhiHat (qHahnB N q a) (qHahnD N q a b)
        (qHahn_isFinBirthDeathRates N hq0 hq1 ha0 ha1 hb0 hb1) n x =
      √(qHahnNormSq N q a b n) * finPhi0 (qHahnB N q a) (qHahnD N q a b) x *
        qHahnPoly N q a b n x :=
  fin_poly_eigensystem_phiHat_eq _ (qHahnPoly_zero_right N hq0.ne' a b)
    (qHahnEigenvalue_strictMono hq0 hq1 ha0 ha1 hb0 hb1) (qHahnPoly_finDiffOp N hq0 hq1 ha1 b)
    (qHahnNormSq_pos N hq0 hq1 ha0 ha1 hb0 hb1) (qHahn_norm_cond hq0 hq1 ha0 ha1 hb0 hb1) n x

/-- Product identity `φ̂_n(x) φ̂_n(y)` for the canonical `q`-Hahn eigenmodes. -/
theorem qHahn_finPhiHat_mul_eq (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (n x y : Fin (N + 1)) :
    finPhiHat (qHahnB N q a) (qHahnD N q a b)
        (qHahn_isFinBirthDeathRates N hq0 hq1 ha0 ha1 hb0 hb1) n x *
      finPhiHat (qHahnB N q a) (qHahnD N q a b)
        (qHahn_isFinBirthDeathRates N hq0 hq1 ha0 ha1 hb0 hb1) n y =
      finPhi0 (qHahnB N q a) (qHahnD N q a b) x * finPhi0 (qHahnB N q a) (qHahnD N q a b) y *
        (qHahnNormSq N q a b n * qHahnPoly N q a b n x * qHahnPoly N q a b n y) :=
  fin_poly_eigensystem_phiHat_mul_eq _ (qHahnPoly_zero_right N hq0.ne' a b)
    (qHahnEigenvalue_strictMono hq0 hq1 ha0 ha1 hb0 hb1) (qHahnPoly_finDiffOp N hq0 hq1 ha1 b)
    (qHahnNormSq_pos N hq0 hq1 ha0 ha1 hb0 hb1) (qHahn_norm_cond hq0 hq1 ha0 ha1 hb0 hb1) n x y

/-- Explicit orthogonal-polynomial quantum amplitude `Ψ(x, y; t)` for `q`-Hahn. -/
theorem qHahn_finQuantumAmplitude_eq (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (t : ℝ) (x y : Fin (N + 1)) :
    finQuantumAmplitude (qHahnB N q a) (qHahnD N q a b) t x y =
      (finPhi0 (qHahnB N q a) (qHahnD N q a b) x : ℂ) *
        (finPhi0 (qHahnB N q a) (qHahnD N q a b) y : ℂ) *
        ∑ n : Fin (N + 1), (qHahnNormSq N q a b n : ℂ) *
          Complex.exp (-Complex.I * (qHahnEigenvalue q a b n : ℂ) * (t : ℂ)) *
          (qHahnPoly N q a b n x : ℂ) * (qHahnPoly N q a b n y : ℂ) :=
  finQuantumAmplitude_eq_poly (qHahn_isFinBirthDeathRates N hq0 hq1 ha0 ha1 hb0 hb1)
    (qHahnPoly_zero_right N hq0.ne' a b) (qHahnEigenvalue_strictMono hq0 hq1 ha0 ha1 hb0 hb1)
    (qHahnPoly_finDiffOp N hq0 hq1 ha1 b) (qHahnNormSq_pos N hq0 hq1 ha0 ha1 hb0 hb1)
    (qHahn_norm_cond hq0 hq1 ha0 ha1 hb0 hb1) t x y

/-- Explicit `t_S`-rescaled discrete-time quantum amplitude `Ψᵈ(x, y; ℓ)` for `q`-Hahn. -/
theorem qHahn_finDiscreteQuantumAmplitude_rescale_eq (N : ℕ) {q a b : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) {tS : ℝ}
    (htS : 0 < tS) (ℓ : ℕ) (x y : Fin (N + 1)) :
    finDiscreteQuantumAmplitude (fun z ↦ tS * qHahnB N q a z)
        (fun z ↦ tS * qHahnD N q a b z) ℓ x y =
      (finPhi0 (qHahnB N q a) (qHahnD N q a b) x : ℂ) *
        (finPhi0 (qHahnB N q a) (qHahnD N q a b) y : ℂ) *
        ∑ n : Fin (N + 1), (qHahnNormSq N q a b n : ℂ) *
          Complex.exp (-Complex.I * (qHahnEigenvalue q a b n : ℂ) * (tS : ℂ) * (ℓ : ℂ)) *
          (qHahnPoly N q a b n x : ℂ) * (qHahnPoly N q a b n y : ℂ) := by
  rw [finDiscreteQuantumAmplitude_rescale_eq (qHahn_isFinBirthDeathRates N hq0 hq1 ha0 ha1 hb0 hb1)
      htS ℓ x y, qHahn_finQuantumAmplitude_eq N hq0 hq1 ha0 ha1 hb0 hb1 (tS * (ℓ : ℝ)) x y]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

/-- Explicit orthogonal-polynomial classical transition probability `𝒫(x, y; t)` for `q`-Hahn. -/
theorem qHahn_finClassicalTransition_eq (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (t : ℝ) (x y : Fin (N + 1)) :
    finClassicalTransition (qHahnB N q a) (qHahnD N q a b) t x y =
      finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 *
        ∑ n : Fin (N + 1), qHahnNormSq N q a b n * Real.exp (-qHahnEigenvalue q a b n * t) *
          qHahnPoly N q a b n x * qHahnPoly N q a b n y :=
  finClassicalTransition_eq_poly (qHahn_isFinBirthDeathRates N hq0 hq1 ha0 ha1 hb0 hb1)
    (qHahnPoly_zero_right N hq0.ne' a b) (qHahnEigenvalue_strictMono hq0 hq1 ha0 ha1 hb0 hb1)
    (qHahnPoly_finDiffOp N hq0 hq1 ha1 b) (qHahnNormSq_pos N hq0 hq1 ha0 ha1 hb0 hb1)
    (qHahn_norm_cond hq0 hq1 ha0 ha1 hb0 hb1) t x y

/-- Explicit `t_S`-rescaled discrete-time classical transition `𝒫ᵈ(x, y; ℓ)` for `q`-Hahn. -/
theorem qHahn_finDiscreteTransition_rescale_eq (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) {tS : ℝ} (htS : 0 < tS) (ℓ : ℕ)
    (x y : Fin (N + 1)) :
    finDiscreteTransition (fun z ↦ tS * qHahnB N q a z) (fun z ↦ tS * qHahnD N q a b z) ℓ x y =
      finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 *
        ∑ n : Fin (N + 1), qHahnNormSq N q a b n * (1 - tS * qHahnEigenvalue q a b n) ^ ℓ *
          qHahnPoly N q a b n x * qHahnPoly N q a b n y :=
  finDiscreteTransition_rescale_eq_poly (qHahn_isFinBirthDeathRates N hq0 hq1 ha0 ha1 hb0 hb1)
    (qHahnPoly_zero_right N hq0.ne' a b) (qHahnEigenvalue_strictMono hq0 hq1 ha0 ha1 hb0 hb1)
    (qHahnPoly_finDiffOp N hq0 hq1 ha1 b) (qHahnNormSq_pos N hq0 hq1 ha0 ha1 hb0 hb1)
    (qHahn_norm_cond hq0 hq1 ha0 ha1 hb0 hb1) htS ℓ x y

/-- Closed-form right-boundary weight `φ₀(N)² = (a; q)_N / ((b; q)_N a^N)` for `q`-Hahn. -/
theorem qHahn_finPhi0_last_sq (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    finPhi0 (qHahnB N q a) (qHahnD N q a b) (Fin.last N) ^ 2 =
      qPochhammer a q N / (qPochhammer b q N * a ^ N) := by
  rw [qHahn_finPhi0_sq N hq0 hq1 ha0 ha1 hb0 hb1 (Fin.last N)]
  simp [Fin.val_last, div_self (qPochhammer_pos hq1 hq0.le hq1.le N).ne']

private lemma qHahnNormSq_mul_poly_last (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (n : Fin (N + 1)) :
    qHahnNormSq N q a b n * qHahnPoly N q a b n (Fin.last N) =
      (qPochhammer b q N * a ^ N / qPochhammer (a * b) q N) *
        ((qPochhammer q q N / (qPochhammer q q n.1 * qPochhammer q q (N - n.1))) * (-1 : ℝ) ^ n.1 *
        (qHahnCoreFactor q a b n.1 / qPochhammer (a * b * q ^ N) q n.1) * q ^ (n.1.choose 2)) := by
  have hab : a * b < 1 := by nlinarith
  have habqN : a * b * q ^ N < 1 :=
    (mul_le_of_le_one_right (mul_pos ha0 hb0).le (pow_le_one₀ hq0.le hq1.le)).trans_lt hab
  rw [qHahnNormSq_apply, qHahnPoly_last N hq0 hq1 ha1 b n, neg_eq_neg_one_mul, mul_pow]
  field_simp [(qPochhammer_pos hq1 hq0.le hq1.le n.1).ne',
    (qPochhammer_pos hq1 hq0.le hq1.le (N - n.1)).ne',
    (qPochhammer_pos ha1 hq0.le hq1.le n.1).ne', (qPochhammer_pos hb1 hq0.le hq1.le n.1).ne',
    (qPochhammer_pos habqN hq0.le hq1.le n.1).ne', (qPochhammer_pos hab hq0.le hq1.le N).ne',
    pow_ne_zero n.1 ha0.ne']

private lemma qHahn_last_prefactor (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    finPhi0 (qHahnB N q a) (qHahnD N q a b) (Fin.last N) *
        (qPochhammer b q N * a ^ N / qPochhammer (a * b) q N) =
      √(qPochhammer a q N * qPochhammer b q N * a ^ N) / qPochhammer (a * b) q N := by
  have hBD := qHahn_isFinBirthDeathRates N hq0 hq1 ha0 ha1 hb0 hb1
  have hu := qPochhammer_pos ha1 hq0.le hq1.le N
  have hv := mul_pos (qPochhammer_pos hb1 hq0.le hq1.le N) (pow_pos ha0 N)
  rw [← Real.sqrt_sq (finPhi0_pos hBD (Fin.last N)).le,
    qHahn_finPhi0_last_sq N hq0 hq1 ha0 ha1 hb0 hb1, mul_div_assoc',
    sqrt_div_mul_self hu.le hv, ← mul_assoc]

private lemma qHahn_last_real_sum (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (f : Fin (N + 1) → ℝ) :
    finPhi0 (qHahnB N q a) (qHahnD N q a b) (Fin.last N) ^ 2 *
        ∑ n : Fin (N + 1), qHahnNormSq N q a b n * f n * qHahnPoly N q a b n (Fin.last N) =
      (qPochhammer a q N / qPochhammer (a * b) q N) * ∑ n : Fin (N + 1),
        (qPochhammer q q N / (qPochhammer q q n.1 * qPochhammer q q (N - n.1))) * (-1 : ℝ) ^ n.1 *
        (qHahnCoreFactor q a b n.1 / qPochhammer (a * b * q ^ N) q n.1) *
        q ^ (n.1.choose 2) * f n := by
  have hpref : qPochhammer a q N / (qPochhammer b q N * a ^ N) *
        (qPochhammer b q N * a ^ N / qPochhammer (a * b) q N) =
      qPochhammer a q N / qPochhammer (a * b) q N := by
    field_simp [(qPochhammer_pos hb1 hq0.le hq1.le N).ne', pow_ne_zero N ha0.ne']
  rw [qHahn_finPhi0_last_sq N hq0 hq1 ha0 ha1 hb0 hb1]
  conv_rhs => rw [← hpref, mul_assoc]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_right_comm (qHahnNormSq N q a b n), qHahnNormSq_mul_poly_last N hq0 hq1 ha0 ha1 hb0 hb1 n]
  ring

/-- Pole-free `0 → N` quantum amplitude `Ψ(N, 0; t)` for `q`-Hahn (all `0 < q, a, b < 1`). -/
theorem qHahn_finQuantumAmplitude_last_zero_poleFree (N : ℕ) {q a b : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (t : ℝ) :
    finQuantumAmplitude (qHahnB N q a) (qHahnD N q a b) t (Fin.last N) 0 =
      ((√(qPochhammer a q N * qPochhammer b q N * a ^ N) / qPochhammer (a * b) q N : ℝ) : ℂ) *
        ∑ n : Fin (N + 1), ((qPochhammer q q N /
            (qPochhammer q q n.1 * qPochhammer q q (N - n.1)) : ℝ) : ℂ) * (-1 : ℂ) ^ n.1 *
          ((qHahnCoreFactor q a b n.1 / qPochhammer (a * b * q ^ N) q n.1 : ℝ) : ℂ) *
          ((q ^ (n.1.choose 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (qHahnEigenvalue q a b n : ℂ) * (t : ℂ)) := by
  rw [qHahn_finQuantumAmplitude_eq N hq0 hq1 ha0 ha1 hb0 hb1 t (Fin.last N) 0, finPhi0_zero,
    Complex.ofReal_one, mul_one]
  conv_rhs => rw [← qHahn_last_prefactor N hq0 hq1 ha0 ha1 hb0 hb1, Complex.ofReal_mul, mul_assoc]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [qHahnPoly_zero_right N hq0.ne' a b, Complex.ofReal_one, mul_one,
    mul_right_comm (qHahnNormSq N q a b n : ℂ), ← Complex.ofReal_mul,
    qHahnNormSq_mul_poly_last N hq0 hq1 ha0 ha1 hb0 hb1 n]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one]; ring

/-- Literal `0 → N` quantum amplitude `Ψ(N, 0; t)` for `q`-Hahn (`main.tex:1157–1163`,
`a * b ≠ q`). -/
theorem qHahn_finQuantumAmplitude_last_zero (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (habq : a * b ≠ q) (t : ℝ) :
    finQuantumAmplitude (qHahnB N q a) (qHahnD N q a b) t (Fin.last N) 0 =
      ((√(qPochhammer a q N * qPochhammer b q N * a ^ N) / qPochhammer (a * b) q N : ℝ) : ℂ) *
        ∑ n : Fin (N + 1), ((qPochhammer q q N /
            (qPochhammer q q n.1 * qPochhammer q q (N - n.1)) : ℝ) : ℂ) * (-1 : ℂ) ^ n.1 *
          ((qPochhammer (a * b * q⁻¹) q n.1 / qPochhammer (a * b * q ^ N) q n.1 : ℝ) : ℂ) *
          (((1 - a * b * q ^ ((2 * n.1 : ℤ) - 1)) / (1 - a * b * q⁻¹) : ℝ) : ℂ) *
          ((q ^ (n.1.choose 2) : ℝ) : ℂ) * Complex.exp (-Complex.I *
            (((q ^ n.1)⁻¹ - 1) * (1 - a * b * q ^ ((n.1 : ℤ) - 1)) : ℝ) * (t : ℂ)) := by
  rw [qHahn_finQuantumAmplitude_last_zero_poleFree N hq0 hq1 ha0 ha1 hb0 hb1 t]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [qHahnCoreFactor_eq_div hq0.ne' habq n.1, qHahnEigenvalue_apply]
  simp only [Complex.ofReal_mul, Complex.ofReal_div]; ring

/-- Pole-free `0 → N` classical transition `𝒫(N, 0; t)` for `q`-Hahn (all `0 < q, a, b < 1`). -/
theorem qHahn_finClassicalTransition_last_zero_poleFree (N : ℕ) {q a b : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (t : ℝ) :
    finClassicalTransition (qHahnB N q a) (qHahnD N q a b) t (Fin.last N) 0 =
      (qPochhammer a q N / qPochhammer (a * b) q N) * ∑ n : Fin (N + 1),
        (qPochhammer q q N / (qPochhammer q q n.1 * qPochhammer q q (N - n.1))) * (-1 : ℝ) ^ n.1 *
        (qHahnCoreFactor q a b n.1 / qPochhammer (a * b * q ^ N) q n.1) *
        q ^ (n.1.choose 2) * Real.exp (-qHahnEigenvalue q a b n * t) := by
  rw [qHahn_finClassicalTransition_eq N hq0 hq1 ha0 ha1 hb0 hb1 t (Fin.last N) 0]
  simp_rw [qHahnPoly_zero_right N hq0.ne' a b, mul_one]
  exact qHahn_last_real_sum N hq0 hq1 ha0 ha1 hb0 hb1 _

/-- Literal `0 → N` classical transition `𝒫(N, 0; t)` for `q`-Hahn (`main.tex:1167–1173`,
`a * b ≠ q`). -/
theorem qHahn_finClassicalTransition_last_zero (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (habq : a * b ≠ q) (t : ℝ) :
    finClassicalTransition (qHahnB N q a) (qHahnD N q a b) t (Fin.last N) 0 =
      (qPochhammer a q N / qPochhammer (a * b) q N) * ∑ n : Fin (N + 1),
        (qPochhammer q q N / (qPochhammer q q n.1 * qPochhammer q q (N - n.1))) * (-1 : ℝ) ^ n.1 *
        (qPochhammer (a * b * q⁻¹) q n.1 / qPochhammer (a * b * q ^ N) q n.1) *
        ((1 - a * b * q ^ ((2 * n.1 : ℤ) - 1)) / (1 - a * b * q⁻¹)) * q ^ (n.1.choose 2) *
        Real.exp (-(((q ^ n.1)⁻¹ - 1) * (1 - a * b * q ^ ((n.1 : ℤ) - 1))) * t) := by
  rw [qHahn_finClassicalTransition_last_zero_poleFree N hq0 hq1 ha0 ha1 hb0 hb1 t]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [qHahnCoreFactor_eq_div hq0.ne' habq n.1, qHahnEigenvalue_apply]; ring

/-- Literal `0 → N` `t_S`-rescaled discrete quantum amplitude `Ψᵈ(N, 0; ℓ)` for `q`-Hahn. -/
theorem qHahn_finDiscreteQuantumAmplitude_rescale_last_zero (N : ℕ) {q a b : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (habq : a * b ≠ q)
    {tS : ℝ} (htS : 0 < tS) (ℓ : ℕ) :
    finDiscreteQuantumAmplitude (fun z ↦ tS * qHahnB N q a z)
        (fun z ↦ tS * qHahnD N q a b z) ℓ (Fin.last N) 0 =
      ((√(qPochhammer a q N * qPochhammer b q N * a ^ N) / qPochhammer (a * b) q N : ℝ) : ℂ) *
        ∑ n : Fin (N + 1), ((qPochhammer q q N /
            (qPochhammer q q n.1 * qPochhammer q q (N - n.1)) : ℝ) : ℂ) * (-1 : ℂ) ^ n.1 *
          ((qPochhammer (a * b * q⁻¹) q n.1 / qPochhammer (a * b * q ^ N) q n.1 : ℝ) : ℂ) *
          (((1 - a * b * q ^ ((2 * n.1 : ℤ) - 1)) / (1 - a * b * q⁻¹) : ℝ) : ℂ) *
          ((q ^ (n.1.choose 2) : ℝ) : ℂ) * Complex.exp (-Complex.I *
            (((q ^ n.1)⁻¹ - 1) * (1 - a * b * q ^ ((n.1 : ℤ) - 1)) : ℝ) * (tS : ℂ) * (ℓ : ℂ)) := by
  rw [finDiscreteQuantumAmplitude_rescale_eq (qHahn_isFinBirthDeathRates N hq0 hq1 ha0 ha1 hb0 hb1)
      htS ℓ (Fin.last N) 0,
    qHahn_finQuantumAmplitude_last_zero N hq0 hq1 ha0 ha1 hb0 hb1 habq (tS * (ℓ : ℝ))]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

/-- Literal `0 → N` `t_S`-rescaled discrete classical transition `𝒫ᵈ(N, 0; ℓ)` for `q`-Hahn. -/
theorem qHahn_finDiscreteTransition_rescale_last_zero (N : ℕ) {q a b : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (habq : a * b ≠ q)
    {tS : ℝ} (htS : 0 < tS) (ℓ : ℕ) :
    finDiscreteTransition (fun z ↦ tS * qHahnB N q a z)
        (fun z ↦ tS * qHahnD N q a b z) ℓ (Fin.last N) 0 =
      (qPochhammer a q N / qPochhammer (a * b) q N) * ∑ n : Fin (N + 1),
        (qPochhammer q q N / (qPochhammer q q n.1 * qPochhammer q q (N - n.1))) * (-1 : ℝ) ^ n.1 *
        (qPochhammer (a * b * q⁻¹) q n.1 / qPochhammer (a * b * q ^ N) q n.1) *
        ((1 - a * b * q ^ ((2 * n.1 : ℤ) - 1)) / (1 - a * b * q⁻¹)) * q ^ (n.1.choose 2) *
        (1 - tS * (((q ^ n.1)⁻¹ - 1) * (1 - a * b * q ^ ((n.1 : ℤ) - 1)))) ^ ℓ := by
  rw [qHahn_finDiscreteTransition_rescale_eq N hq0 hq1 ha0 ha1 hb0 hb1 htS ℓ (Fin.last N) 0]
  simp_rw [qHahnPoly_zero_right N hq0.ne' a b, mul_one]
  rw [qHahn_last_real_sum N hq0 hq1 ha0 ha1 hb0 hb1]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [qHahnCoreFactor_eq_div hq0.ne' habq n.1, qHahnEigenvalue_apply]; ring

/-- Erratum (`main.tex:980–984`): at `q = 1 / 2`, `1 ≤ N`, `0 < a, b < 1`, `ℰ(1) = 1 - a b` lies
in `(0, 1)`, hence neither equals `q⁻¹ - 1` nor is an integer. -/
theorem qHahn_half_eigenvalue_one_ne_q_inv_sub_one {N : ℕ} (hN : 1 ≤ N) {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    let hBD := qHahn_isFinBirthDeathRates N (by norm_num) (by norm_num) ha0 ha1 hb0 hb1
    finEigenvalue (qHahnB N (1 / 2) a) (qHahnD N (1 / 2) a b) hBD ⟨1, by omega⟩ = 1 - a * b ∧
      0 < 1 - a * b ∧ 1 - a * b < 1 ∧
      finEigenvalue (qHahnB N (1 / 2) a) (qHahnD N (1 / 2) a b) hBD ⟨1, by omega⟩ ≠
        ((1 / 2 : ℝ) ^ 1)⁻¹ - 1 ∧
      ∀ m : ℤ,
        finEigenvalue (qHahnB N (1 / 2) a) (qHahnD N (1 / 2) a b) hBD ⟨1, by omega⟩ ≠ (m : ℝ) := by
  intro hBD
  have heig :
      finEigenvalue (qHahnB N (1 / 2) a) (qHahnD N (1 / 2) a b) hBD ⟨1, by omega⟩ = 1 - a * b := by
    rw [qHahn_finEigenvalue_eq N (by norm_num) (by norm_num) ha0 ha1 hb0 hb1,
      qHahnEigenvalue_apply]; norm_num
  have hlt : 1 - a * b < 1 := by nlinarith
  refine ⟨heig, by nlinarith, hlt, ?_, fun m hm ↦ ?_⟩
  · rw [heig, show ((1 / 2 : ℝ) ^ 1)⁻¹ - 1 = 1 by norm_num]; exact hlt.ne
  · rw [heig] at hm
    have h0 : (0 : ℤ) < m := by exact_mod_cast (by nlinarith : (0 : ℝ) < (m : ℝ))
    have h1 : m < (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < (1 : ℝ))
    omega

/-- Erratum (`main.tex:980–984`): at `N = 1, q = 1 / 2`, `Ψ(0, 0; t)` fails `2π`-periodicity for
all `0 < a, b < 1`. -/
theorem qHahn_one_half_not_two_pi_periodic {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    finQuantumAmplitude (qHahnB 1 (1 / 2) a) (qHahnD 1 (1 / 2) a b) (2 * Real.pi) 0 0 ≠
      finQuantumAmplitude (qHahnB 1 (1 / 2) a) (qHahnD 1 (1 / 2) a b) 0 0 0 := by
  have hBD := qHahn_isFinBirthDeathRates 1 (q := 1 / 2) (by norm_num) (by norm_num) ha0 ha1 hb0 hb1
  rcases qHahn_half_eigenvalue_one_ne_q_inv_sub_one (le_refl 1) ha0 ha1 hb0 hb1 with
    ⟨heig1, _, _, _, hne_int⟩
  intro heq
  rw [finQuantumAmplitude_eq_spectral hBD (2 * Real.pi) 0 0,
    finQuantumAmplitude_eq_spectral hBD 0 0 0, Fin.sum_univ_two, Fin.sum_univ_two,
    show (1 : Fin 2) = ⟨1, by omega⟩ from rfl] at heq
  simp only [finEigenvalue_zero hBD, heig1, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, one_mul] at heq
  have hphi_ne :
      (finPhiHat (qHahnB 1 (1 / 2) a) (qHahnD 1 (1 / 2) a b) hBD ⟨1, by omega⟩ 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (finPhiHat_zero_coord_pos hBD ⟨1, by omega⟩).ne'
  have hexp1 : Complex.exp (-Complex.I * ((1 - a * b : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination heq :
      (Complex.exp (-Complex.I * ((1 - a * b : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) - 1) *
        ((finPhiHat (qHahnB 1 (1 / 2) a) (qHahnD 1 (1 / 2) a b) hBD ⟨1, by omega⟩ 0 : ℂ) *
          (finPhiHat (qHahnB 1 (1 / 2) a) (qHahnD 1 (1 / 2) a b) hBD ⟨1, by omega⟩ 0 : ℂ)) =
        0)).resolve_right (mul_ne_zero hphi_ne hphi_ne))
  rcases Complex.exp_eq_one_iff.mp hexp1 with ⟨m, hm⟩
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_pos.ne']
  have hC : ((1 - a * b : ℝ) : ℂ) = (((-m : ℤ) : ℝ) : ℂ) := by
    have h := mul_right_cancel₀ hpi (show ((-(1 - a * b) : ℝ) : ℂ) * (2 * (Real.pi : ℂ) *
      Complex.I) = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by rw [← hm]; push_cast; ring)
    push_cast at h ⊢; linear_combination -h
  exact hne_int (-m) (heig1.trans (Complex.ofReal_injective hC))

/-- Concrete `N = 1, q = 1 / 2, a = b = 1 / 2` counterexample to `main.tex:980–984`. -/
theorem qHahn_erratum_concrete_counterexample :
    ∃ hBD : IsFinBirthDeathRates (qHahnB 1 (1 / 2) (1 / 2)) (qHahnD 1 (1 / 2) (1 / 2) (1 / 2)),
      finEigenvalue (qHahnB 1 (1 / 2) (1 / 2)) (qHahnD 1 (1 / 2) (1 / 2) (1 / 2)) hBD 1 = 3 / 4 ∧
      (∀ m : ℤ,
        finEigenvalue (qHahnB 1 (1 / 2) (1 / 2)) (qHahnD 1 (1 / 2) (1 / 2) (1 / 2)) hBD 1 ≠
          (m : ℝ)) ∧
      finQuantumAmplitude (qHahnB 1 (1 / 2) (1 / 2)) (qHahnD 1 (1 / 2) (1 / 2) (1 / 2))
        (2 * Real.pi) 0 0 ≠
      finQuantumAmplitude (qHahnB 1 (1 / 2) (1 / 2)) (qHahnD 1 (1 / 2) (1 / 2) (1 / 2)) 0 0 0 := by
  have h := qHahn_half_eigenvalue_one_ne_q_inv_sub_one (N := 1) (le_refl 1) (a := 1 / 2)
    (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h
  refine ⟨qHahn_isFinBirthDeathRates 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), ?_, h.2.2.2.2,
    qHahn_one_half_not_two_pi_periodic (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  change finEigenvalue _ _ _ ⟨1, by omega⟩ = 3 / 4; linarith [h.1]

private lemma qHahn_rational_scaled_int {N k v : ℕ} (hk : 2 ≤ k) (hv : 0 < v) {q a b : ℝ}
    (hq : q = 1 / (k : ℝ)) {u : ℤ} (hab : a * b = (u : ℝ) / (v : ℝ)) (n : Fin (N + 1)) :
    ∃ j : ℤ, (v : ℝ) * (k : ℝ) ^ (N - 1) * qHahnEigenvalue q a b n = (j : ℝ) := by
  rcases Nat.eq_zero_or_pos n.1 with hn0 | hn_pos
  · exact ⟨0, by rw [show n = 0 from Fin.ext hn0, qHahnEigenvalue_zero]; ring⟩
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    have hmN : m ≤ N - 1 := by have := n.2; omega
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hv_pos : 0 < (v : ℝ) := Nat.cast_pos.mpr hv
    have hq_inv : (q ^ (m + 1))⁻¹ = (k : ℝ) ^ (m + 1) := inv_eq_of_mul_eq_one_right <| by
      rw [← mul_pow, hq, one_div_mul_cancel hk_pos.ne', one_pow]
    have hqm : q ^ ((n.1 : ℤ) - 1) = ((k : ℝ) ^ m)⁻¹ := by
      rw [hm, Nat.succ_eq_add_one, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega,
        zpow_natCast, hq, one_div, inv_pow]
    have hkN : (k : ℝ) ^ (N - 1) = (k : ℝ) ^ (N - 1 - m) * (k : ℝ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hmN]
    refine ⟨((k : ℤ) ^ (m + 1) - 1) * ((v : ℤ) * (k : ℤ) ^ (N - 1) - u * (k : ℤ) ^ (N - 1 - m)), ?_⟩
    rw [qHahnEigenvalue_apply, hqm, hm, Nat.succ_eq_add_one, hq_inv, hab]
    have halg : (v : ℝ) * (k : ℝ) ^ (N - 1) *
          (((k : ℝ) ^ (m + 1) - 1) * (1 - (u : ℝ) / (v : ℝ) * ((k : ℝ) ^ m)⁻¹)) =
        ((k : ℝ) ^ (m + 1) - 1) *
          ((v : ℝ) * (k : ℝ) ^ (N - 1) - (u : ℝ) * (k : ℝ) ^ (N - 1 - m)) := by
      conv_lhs => rw [hkN]
      field_simp [hv_pos.ne', pow_ne_zero m hk_pos.ne']; rw [hkN]; ring
    rw [halg]; push_cast; rfl

/-- Sharp periodicity repair for `q`-Hahn: for `q = 1 / k` (`2 ≤ k`) and `a * b = u / v`
(`0 < v`), multiplying by `c = v * k ^ (N - 1)` yields unscaled `c * 2π`-periodicity with
perfect return, and `c`-rescaled rates with integer eigenvalues and `2π`-periodicity. -/
theorem qHahn_rational_periodicity (N : ℕ) {k v : ℕ} (hk : 2 ≤ k) (hv : 0 < v) {q a b : ℝ}
    (hq : q = 1 / (k : ℝ)) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    {u : ℤ} (hab : a * b = (u : ℝ) / (v : ℝ)) :
    let c : ℝ := (v : ℝ) * (k : ℝ) ^ (N - 1)
    (∀ (t : ℝ) (m : ℤ) (x y : Fin (N + 1)), finQuantumAmplitude (qHahnB N q a) (qHahnD N q a b)
        (t + (m : ℝ) * (c * (2 * Real.pi))) x y =
      finQuantumAmplitude (qHahnB N q a) (qHahnD N q a b) t x y) ∧
    (∀ (m : ℤ) (x y : Fin (N + 1)), finQuantumAmplitude (qHahnB N q a) (qHahnD N q a b)
        ((m : ℝ) * (c * (2 * Real.pi))) x y = if x = y then 1 else 0) ∧
    ∃ hBD' : IsFinBirthDeathRates (fun z ↦ c * qHahnB N q a z) (fun z ↦ c * qHahnD N q a b z),
      (∀ n : Fin (N + 1), ∃ j : ℤ, finEigenvalue (fun z ↦ c * qHahnB N q a z)
          (fun z ↦ c * qHahnD N q a b z) hBD' n = (j : ℝ)) ∧
      (∀ (t : ℝ) (m : ℤ) (x y : Fin (N + 1)), finQuantumAmplitude (fun z ↦ c * qHahnB N q a z)
          (fun z ↦ c * qHahnD N q a b z) (t + (m : ℝ) * (2 * Real.pi)) x y =
        finQuantumAmplitude (fun z ↦ c * qHahnB N q a z) (fun z ↦ c * qHahnD N q a b z) t x y) ∧
      (∀ (m : ℤ) (x y : Fin (N + 1)), finQuantumAmplitude (fun z ↦ c * qHahnB N q a z)
          (fun z ↦ c * qHahnD N q a b z) ((m : ℝ) * (2 * Real.pi)) x y =
        if x = y then 1 else 0) := by
  intro c
  rcases q_inv_nat_in_unit_interval_iff.mpr hk with ⟨hq0, hq1⟩; rw [← hq] at hq0 hq1
  have hBD := qHahn_isFinBirthDeathRates N hq0 hq1 ha0 ha1 hb0 hb1
  have hInt : ∀ n : Fin (N + 1),
      ∃ j : ℤ, c * finEigenvalue (qHahnB N q a) (qHahnD N q a b) hBD n = (j : ℝ) := fun n ↦ by
    rw [qHahn_finEigenvalue_eq N hq0 hq1 ha0 ha1 hb0 hb1]
    exact qHahn_rational_scaled_int hk hv hq hab n
  have hc_pos : 0 < c :=
    mul_pos (Nat.cast_pos.mpr hv) (pow_pos (Nat.cast_pos.mpr (by omega)) (N - 1))
  let hBD' := hBD.const_mul hc_pos
  have hInt' : ∀ n : Fin (N + 1), ∃ j : ℤ, finEigenvalue (fun z ↦ c * qHahnB N q a z)
      (fun z ↦ c * qHahnD N q a b z) hBD' n = (j : ℝ) := fun n ↦ by
    rw [finEigenvalue_rescale hBD hc_pos n]; exact hInt n
  exact ⟨finQuantumAmplitude_periodic_of_mul_int hBD hInt,
    finQuantumAmplitude_mul_two_pi_mul_int hBD hInt, hBD', hInt',
    finQuantumAmplitude_periodic_of_int hBD' hInt',
    finQuantumAmplitude_two_pi_mul_int hBD' hInt'⟩

/-- Concrete `q`-Hahn instantiation (`N = 1, q = 1 / 2, a = 1 / 3, b = 1 / 2, t_S = π / 4`):
continuous/discrete rate validity, `12π` continuous periodicity, and `48`-step periodicity. -/
theorem qHahn_one_concrete_instance :
    let B := qHahnB 1 (1 / 2) (1 / 3)
    let D := qHahnD 1 (1 / 2) (1 / 3) (1 / 2)
    let tS := Real.pi / 4
    IsFinBirthDeathRates B D ∧ 0 < tS ∧
      IsFinDiscreteBirthDeathRates (fun z ↦ tS * B z) (fun z ↦ tS * D z) ∧
      (∀ (t : ℝ) (m : ℤ) (x y : Fin 2),
        finQuantumAmplitude B D (t + (m : ℝ) * (12 * Real.pi)) x y =
          finQuantumAmplitude B D t x y) ∧
      (∀ (m : ℤ) (x y : Fin 2),
        finQuantumAmplitude B D ((m : ℝ) * (12 * Real.pi)) x y = if x = y then 1 else 0) ∧
      (∀ (ℓ : ℕ) (x y : Fin 2),
        finDiscreteQuantumAmplitude (fun z ↦ tS * B z) (fun z ↦ tS * D z) (ℓ + 48) x y =
          finDiscreteQuantumAmplitude (fun z ↦ tS * B z) (fun z ↦ tS * D z) ℓ x y) := by
  intro B D tS
  have hBD : IsFinBirthDeathRates B D := qHahn_isFinBirthDeathRates 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htS : 0 < tS := by dsimp only [tS]; linarith [Real.pi_pos]
  have hDisc : IsFinDiscreteBirthDeathRates (fun z ↦ tS * B z) (fun z ↦ tS * D z) := by
    refine isFinDiscreteBirthDeathRates_rescale hBD Nat.one_pos htS fun z ↦ ?_
    have hpi4 := Real.pi_le_four
    fin_cases z <;> dsimp only [tS, B, D] <;> simp only [qHahnB_apply, qHahnD_apply] <;>
      norm_num <;> linarith
  rcases qHahn_rational_periodicity 1 (k := 2) (v := 6) (by omega) (by omega) (q := 1 / 2)
    (a := 1 / 3) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (u := 1) (by norm_num) with ⟨hper12, hret12, -⟩
  rw [show ((6 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) ^ (1 - 1) * (2 * Real.pi) = 12 * Real.pi by
    norm_num; ring] at hper12 hret12
  have hL : ((48 : ℕ) : ℝ) = (12 * Real.pi) / tS := by
    dsimp only [tS]; field_simp [Real.pi_pos.ne']; norm_num
  exact ⟨hBD, htS, hDisc, hper12, hret12, fun ℓ x y ↦
    finDiscreteQuantumAmplitude_rescale_periodic hBD htS hL
      (fun t ↦ by have h := hper12 t 1 x y; rwa [Int.cast_one, one_mul] at h) ℓ⟩

/-! ### Section 2: Quantum `q`-Krawtchouk Propagators, Boundary Formulas, and Periodicity -/

private lemma quantumQKrawtchouk_norm_cond {N : ℕ} {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : (q ^ N)⁻¹ < p) (n : Fin (N + 1)) :
    (∑ x : Fin (N + 1), finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 *
      quantumQKrawtchoukPoly N q p n x * quantumQKrawtchoukPoly N q p n x) =
      (quantumQKrawtchoukNormSq N q p n)⁻¹ := by
  simpa using quantumQKrawtchoukPoly_orthogonality N hq0 hq1 hp n n

private lemma quantumQKrawtchouk_p_pos {N : ℕ} {q p : ℝ} (hq0 : 0 < q) (hp : (q ^ N)⁻¹ < p) :
    0 < p := (inv_pos.mpr (pow_pos hq0 N)).trans hp

/-- Identification of canonical quantum `q`-Krawtchouk eigenvalues with `1 - q^n`. -/
theorem quantumQKrawtchouk_finEigenvalue_eq (N : ℕ) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : (q ^ N)⁻¹ < p) :
    finEigenvalue (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p)
      (quantumQKrawtchouk_isFinBirthDeathRates N hq0 hq1 hp) = quantumQKrawtchoukEigenvalue q :=
  fin_poly_eigensystem_eigenvalue_eq _ (quantumQKrawtchoukPoly_zero_right N hq0.ne' p)
    (quantumQKrawtchoukEigenvalue_strictMono hq0 hq1)
    (quantumQKrawtchoukPoly_finDiffOp N hq0 hq1 (quantumQKrawtchouk_p_pos hq0 hp).ne')

/-- Explicit formula for canonical orthonormal eigenmodes `φ̂_n(x)` of quantum `q`-Krawtchouk. -/
theorem quantumQKrawtchouk_finPhiHat_eq (N : ℕ) {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : (q ^ N)⁻¹ < p) (n x : Fin (N + 1)) :
    finPhiHat (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p)
        (quantumQKrawtchouk_isFinBirthDeathRates N hq0 hq1 hp) n x =
      √(quantumQKrawtchoukNormSq N q p n) *
        finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x *
        quantumQKrawtchoukPoly N q p n x :=
  fin_poly_eigensystem_phiHat_eq _ (quantumQKrawtchoukPoly_zero_right N hq0.ne' p)
    (quantumQKrawtchoukEigenvalue_strictMono hq0 hq1)
    (quantumQKrawtchoukPoly_finDiffOp N hq0 hq1 (quantumQKrawtchouk_p_pos hq0 hp).ne')
    (quantumQKrawtchoukNormSq_pos N hq0 hq1 hp) (quantumQKrawtchouk_norm_cond hq0 hq1 hp) n x

/-- Product identity `φ̂_n(x) φ̂_n(y)` for the canonical quantum `q`-Krawtchouk eigenmodes. -/
theorem quantumQKrawtchouk_finPhiHat_mul_eq (N : ℕ) {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : (q ^ N)⁻¹ < p) (n x y : Fin (N + 1)) :
    finPhiHat (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p)
        (quantumQKrawtchouk_isFinBirthDeathRates N hq0 hq1 hp) n x *
      finPhiHat (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p)
        (quantumQKrawtchouk_isFinBirthDeathRates N hq0 hq1 hp) n y =
      finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x *
        finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) y *
        (quantumQKrawtchoukNormSq N q p n *
          quantumQKrawtchoukPoly N q p n x * quantumQKrawtchoukPoly N q p n y) :=
  fin_poly_eigensystem_phiHat_mul_eq _ (quantumQKrawtchoukPoly_zero_right N hq0.ne' p)
    (quantumQKrawtchoukEigenvalue_strictMono hq0 hq1)
    (quantumQKrawtchoukPoly_finDiffOp N hq0 hq1 (quantumQKrawtchouk_p_pos hq0 hp).ne')
    (quantumQKrawtchoukNormSq_pos N hq0 hq1 hp) (quantumQKrawtchouk_norm_cond hq0 hq1 hp) n x y

/-- Explicit orthogonal-polynomial quantum amplitude `Ψ(x, y; t)` for quantum `q`-Krawtchouk. -/
theorem quantumQKrawtchouk_finQuantumAmplitude_eq (N : ℕ) {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : (q ^ N)⁻¹ < p) (t : ℝ) (x y : Fin (N + 1)) :
    finQuantumAmplitude (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) t x y =
      (finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x : ℂ) *
        (finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) y : ℂ) *
        ∑ n : Fin (N + 1), (quantumQKrawtchoukNormSq N q p n : ℂ) *
          Complex.exp (-Complex.I * (quantumQKrawtchoukEigenvalue q n : ℂ) * (t : ℂ)) *
          (quantumQKrawtchoukPoly N q p n x : ℂ) * (quantumQKrawtchoukPoly N q p n y : ℂ) :=
  finQuantumAmplitude_eq_poly (quantumQKrawtchouk_isFinBirthDeathRates N hq0 hq1 hp)
    (quantumQKrawtchoukPoly_zero_right N hq0.ne' p)
    (quantumQKrawtchoukEigenvalue_strictMono hq0 hq1)
    (quantumQKrawtchoukPoly_finDiffOp N hq0 hq1 (quantumQKrawtchouk_p_pos hq0 hp).ne')
    (quantumQKrawtchoukNormSq_pos N hq0 hq1 hp) (quantumQKrawtchouk_norm_cond hq0 hq1 hp) t x y

/-- Explicit `t_S`-rescaled discrete quantum amplitude `Ψᵈ(x, y; ℓ)` for quantum `q`-Krawtchouk. -/
theorem quantumQKrawtchouk_finDiscreteQuantumAmplitude_rescale_eq (N : ℕ) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : (q ^ N)⁻¹ < p) {tS : ℝ} (htS : 0 < tS)
    (ℓ : ℕ) (x y : Fin (N + 1)) :
    finDiscreteQuantumAmplitude (fun z ↦ tS * quantumQKrawtchoukB N q p z)
        (fun z ↦ tS * quantumQKrawtchoukD N q p z) ℓ x y =
      (finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x : ℂ) *
        (finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) y : ℂ) *
        ∑ n : Fin (N + 1), (quantumQKrawtchoukNormSq N q p n : ℂ) *
          Complex.exp (-Complex.I * (quantumQKrawtchoukEigenvalue q n : ℂ) * (tS : ℂ) * (ℓ : ℂ)) *
          (quantumQKrawtchoukPoly N q p n x : ℂ) * (quantumQKrawtchoukPoly N q p n y : ℂ) := by
  rw [finDiscreteQuantumAmplitude_rescale_eq (quantumQKrawtchouk_isFinBirthDeathRates N hq0 hq1 hp)
      htS ℓ x y, quantumQKrawtchouk_finQuantumAmplitude_eq N hq0 hq1 hp (tS * (ℓ : ℝ)) x y]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

/-- Explicit classical transition probability `𝒫(x, y; t)` for quantum `q`-Krawtchouk. -/
theorem quantumQKrawtchouk_finClassicalTransition_eq (N : ℕ) {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : (q ^ N)⁻¹ < p) (t : ℝ) (x y : Fin (N + 1)) :
    finClassicalTransition (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) t x y =
      finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 *
        ∑ n : Fin (N + 1), quantumQKrawtchoukNormSq N q p n *
          Real.exp (-quantumQKrawtchoukEigenvalue q n * t) *
          quantumQKrawtchoukPoly N q p n x * quantumQKrawtchoukPoly N q p n y :=
  finClassicalTransition_eq_poly (quantumQKrawtchouk_isFinBirthDeathRates N hq0 hq1 hp)
    (quantumQKrawtchoukPoly_zero_right N hq0.ne' p)
    (quantumQKrawtchoukEigenvalue_strictMono hq0 hq1)
    (quantumQKrawtchoukPoly_finDiffOp N hq0 hq1 (quantumQKrawtchouk_p_pos hq0 hp).ne')
    (quantumQKrawtchoukNormSq_pos N hq0 hq1 hp) (quantumQKrawtchouk_norm_cond hq0 hq1 hp) t x y

/-- Explicit `t_S`-rescaled discrete transition `𝒫ᵈ(x, y; ℓ)` for quantum `q`-Krawtchouk. -/
theorem quantumQKrawtchouk_finDiscreteTransition_rescale_eq (N : ℕ) {q p : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (hp : (q ^ N)⁻¹ < p) {tS : ℝ} (htS : 0 < tS) (ℓ : ℕ) (x y : Fin (N + 1)) :
    finDiscreteTransition (fun z ↦ tS * quantumQKrawtchoukB N q p z)
        (fun z ↦ tS * quantumQKrawtchoukD N q p z) ℓ x y =
      finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 *
        ∑ n : Fin (N + 1), quantumQKrawtchoukNormSq N q p n *
          (1 - tS * quantumQKrawtchoukEigenvalue q n) ^ ℓ *
          quantumQKrawtchoukPoly N q p n x * quantumQKrawtchoukPoly N q p n y :=
  finDiscreteTransition_rescale_eq_poly (quantumQKrawtchouk_isFinBirthDeathRates N hq0 hq1 hp)
    (quantumQKrawtchoukPoly_zero_right N hq0.ne' p)
    (quantumQKrawtchoukEigenvalue_strictMono hq0 hq1)
    (quantumQKrawtchoukPoly_finDiffOp N hq0 hq1 (quantumQKrawtchouk_p_pos hq0 hp).ne')
    (quantumQKrawtchoukNormSq_pos N hq0 hq1 hp) (quantumQKrawtchouk_norm_cond hq0 hq1 hp) htS ℓ x y

/-- Right-boundary weight `φ₀(N)² = (p q)^{-N} / (p⁻¹ q^{-N}; q)_N` for quantum `q`-Krawtchouk. -/
theorem quantumQKrawtchouk_finPhi0_last_sq (N : ℕ) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : (q ^ N)⁻¹ < p) :
    finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) (Fin.last N) ^ 2 =
      (p * q) ^ (-(N : ℤ)) / qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N := by
  rw [quantumQKrawtchouk_finPhi0_sq N hq0 hq1 hp (Fin.last N)]
  have hqqN := (qPochhammer_pos hq1 hq0.le hq1.le N).ne'
  simp only [Fin.val_last, Nat.sub_self, qPochhammer_zero, mul_one, div_self hqqN, one_mul]
  rw [show (N : ℤ) * ((N : ℤ) - 1 - (N : ℤ)) = -(N : ℤ) by ring, mul_zpow]

private lemma quantumQKrawtchouk_finPhi0_last (N : ℕ) {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : (q ^ N)⁻¹ < p) :
    finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) (Fin.last N) =
      √((p * q) ^ (-(N : ℤ)) / qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N) := by
  rw [← quantumQKrawtchouk_finPhi0_last_sq N hq0 hq1 hp,
    Real.sqrt_sq (finPhi0_pos (quantumQKrawtchouk_isFinBirthDeathRates N hq0 hq1 hp) _).le]

private lemma quantumQKrawtchoukNormSq_mul_poly_last (N : ℕ) {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : (q ^ N)⁻¹ < p) (n : Fin (N + 1)) :
    quantumQKrawtchoukNormSq N q p n * quantumQKrawtchoukPoly N q p n (Fin.last N) =
      qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N *
        ((qPochhammer q q N / (qPochhammer q q n.1 * qPochhammer q q (N - n.1))) * (-1 : ℝ) ^ n.1 *
        (q ^ (-((N * n.1 : ℕ) : ℤ)) * q ^ ((n.1 * (n.1 + 1) / 2 : ℕ) : ℤ))) := by
  have hp0 := quantumQKrawtchouk_p_pos hq0 hp
  have hrev := quantumQKrawtchouk_qPochhammer_rev hq0.ne' hp0.ne' n
  have hpq_ne : qPochhammer (p * q) q n.1 ≠ 0 := fun hz ↦
    quantumQKrawtchoukNormSq_denom_ne_zero N hq0 hq1 hp n (by rw [hz, mul_zero] at hrev; exact hrev)
  rw [quantumQKrawtchoukNormSq_apply, quantumQKrawtchoukPoly_last N hq0 hq1 p n, hrev,
    zpow_neg q ((n.1 * (n.1 + 1) / 2 : ℕ) : ℤ)]
  field_simp [(qPochhammer_pos hq1 hq0.le hq1.le n.1).ne',
    (qPochhammer_pos hq1 hq0.le hq1.le (N - n.1)).ne', hpq_ne,
    zpow_ne_zero (-(n.1 : ℤ)) hp0.ne', zpow_ne_zero ((n.1 * (n.1 + 1) / 2 : ℕ) : ℤ) hq0.ne',
    pow_ne_zero n.1 (by norm_num : (-1 : ℝ) ≠ 0)]
  ring
  rw [mul_comm n.1 2, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma quantumQKrawtchouk_last_real_sum (N : ℕ) {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : (q ^ N)⁻¹ < p) (f : Fin (N + 1) → ℝ) :
    finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) (Fin.last N) ^ 2 *
        ∑ n : Fin (N + 1), quantumQKrawtchoukNormSq N q p n * f n *
          quantumQKrawtchoukPoly N q p n (Fin.last N) =
      (p * q) ^ (-(N : ℤ)) * ∑ n : Fin (N + 1),
        (qPochhammer q q N / (qPochhammer q q n.1 * qPochhammer q q (N - n.1))) * (-1 : ℝ) ^ n.1 *
        (q ^ (-((N * n.1 : ℕ) : ℤ)) * q ^ ((n.1 * (n.1 + 1) / 2 : ℕ) : ℤ)) * f n := by
  have hp0 := quantumQKrawtchouk_p_pos hq0 hp
  have hlt : p⁻¹ * (q ^ N)⁻¹ < 1 := by
    simpa [inv_mul_cancel₀ hp0.ne'] using mul_lt_mul_of_pos_left hp (inv_pos.mpr hp0)
  have hv_ne := (qPochhammer_pos hlt hq0.le hq1.le N).ne'
  rw [quantumQKrawtchouk_finPhi0_last_sq N hq0 hq1 hp]
  conv_rhs => rw [← div_mul_cancel₀ ((p * q) ^ (-(N : ℤ))) hv_ne, mul_assoc]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_right_comm (quantumQKrawtchoukNormSq N q p n),
    quantumQKrawtchoukNormSq_mul_poly_last N hq0 hq1 hp n]; ring

/-- Pre-cancellation `0 → N` quantum amplitude `Ψ(N, 0; t)` (`main.tex:1206–1209`). -/
theorem quantumQKrawtchouk_finQuantumAmplitude_last_zero_raw (N : ℕ) {q p : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (hp : (q ^ N)⁻¹ < p) (t : ℝ) :
    finQuantumAmplitude (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) t (Fin.last N) 0 =
      ((√((p * q) ^ (-(N : ℤ)) / qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N) : ℝ) : ℂ) *
        ∑ n : Fin (N + 1),
          ((qPochhammer q q N / (qPochhammer q q n.1 * qPochhammer q q (N - n.1)) : ℝ) : ℂ) *
          ((p ^ (-(n.1 : ℤ)) * q ^ (-((N * n.1 : ℕ) : ℤ)) /
            qPochhammer (p⁻¹ * (q ^ n.1)⁻¹) q n.1 : ℝ) : ℂ) *
          ((qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (1 - q ^ n.1 : ℝ) * (t : ℂ)) *
          ((qPochhammer (p * q) q n.1 : ℝ) : ℂ) := by
  rw [quantumQKrawtchouk_finQuantumAmplitude_eq N hq0 hq1 hp t (Fin.last N) 0, finPhi0_zero,
    Complex.ofReal_one, mul_one, quantumQKrawtchouk_finPhi0_last N hq0 hq1 hp]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [quantumQKrawtchoukPoly_zero_right N hq0.ne' p, Complex.ofReal_one, mul_one,
    quantumQKrawtchoukNormSq_apply, quantumQKrawtchoukEigenvalue_apply,
    quantumQKrawtchoukPoly_last N hq0 hq1 p n]
  simp only [Complex.ofReal_mul, Complex.ofReal_div]

/-- Simplified `0 → N` quantum amplitude `Ψ(N, 0; t)` (`main.tex:1211–1212`) after reversal. -/
theorem quantumQKrawtchouk_finQuantumAmplitude_last_zero (N : ℕ) {q p : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (hp : (q ^ N)⁻¹ < p) (t : ℝ) :
    finQuantumAmplitude (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) t (Fin.last N) 0 =
      ((√((p * q) ^ (-(N : ℤ)) * qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N) : ℝ) : ℂ) *
        ∑ n : Fin (N + 1),
          ((qPochhammer q q N / (qPochhammer q q n.1 * qPochhammer q q (N - n.1)) : ℝ) : ℂ) *
          (-1 : ℂ) ^ n.1 *
          ((q ^ (-((N * n.1 : ℕ) : ℤ)) * q ^ ((n.1 * (n.1 + 1) / 2 : ℕ) : ℤ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (1 - q ^ n.1 : ℝ) * (t : ℂ)) := by
  have hp0 := quantumQKrawtchouk_p_pos hq0 hp
  have hv_pos : 0 < qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N := qPochhammer_pos (by
    simpa [inv_mul_cancel₀ hp0.ne'] using mul_lt_mul_of_pos_left hp (inv_pos.mpr hp0))
    hq0.le hq1.le N
  have hpref := sqrt_div_mul_self (zpow_pos (mul_pos hp0 hq0) (-(N : ℤ))).le hv_pos
  rw [quantumQKrawtchouk_finQuantumAmplitude_eq N hq0 hq1 hp t (Fin.last N) 0, finPhi0_zero,
    Complex.ofReal_one, mul_one, quantumQKrawtchouk_finPhi0_last N hq0 hq1 hp]
  conv_rhs => rw [← hpref, Complex.ofReal_mul, mul_assoc]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [quantumQKrawtchoukPoly_zero_right N hq0.ne' p, Complex.ofReal_one, mul_one,
    mul_right_comm (quantumQKrawtchoukNormSq N q p n : ℂ), ← Complex.ofReal_mul,
    quantumQKrawtchoukNormSq_mul_poly_last N hq0 hq1 hp n, quantumQKrawtchoukEigenvalue_apply]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one]; ring

/-- Closed-form `0 → N` classical transition `𝒫(N, 0; t)` (`main.tex:1216–1217`). -/
theorem quantumQKrawtchouk_finClassicalTransition_last_zero (N : ℕ) {q p : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (hp : (q ^ N)⁻¹ < p) (t : ℝ) :
    finClassicalTransition (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p)
        t (Fin.last N) 0 =
      (p * q) ^ (-(N : ℤ)) * ∑ n : Fin (N + 1),
        (qPochhammer q q N / (qPochhammer q q n.1 * qPochhammer q q (N - n.1))) * (-1 : ℝ) ^ n.1 *
        (q ^ (-((N * n.1 : ℕ) : ℤ)) * q ^ ((n.1 * (n.1 + 1) / 2 : ℕ) : ℤ)) *
        Real.exp (-(1 - q ^ n.1) * t) := by
  rw [quantumQKrawtchouk_finClassicalTransition_eq N hq0 hq1 hp t (Fin.last N) 0]
  simp_rw [quantumQKrawtchoukPoly_zero_right N hq0.ne' p, mul_one]
  rw [quantumQKrawtchouk_last_real_sum N hq0 hq1 hp]
  simp_rw [quantumQKrawtchoukEigenvalue_apply]

/-- Simplified `0 → N` `t_S`-rescaled discrete quantum amplitude `Ψᵈ(N, 0; ℓ)`. -/
theorem quantumQKrawtchouk_finDiscreteQuantumAmplitude_rescale_last_zero (N : ℕ) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : (q ^ N)⁻¹ < p) {tS : ℝ} (htS : 0 < tS) (ℓ : ℕ) :
    finDiscreteQuantumAmplitude (fun z ↦ tS * quantumQKrawtchoukB N q p z)
        (fun z ↦ tS * quantumQKrawtchoukD N q p z) ℓ (Fin.last N) 0 =
      ((√((p * q) ^ (-(N : ℤ)) * qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N) : ℝ) : ℂ) *
        ∑ n : Fin (N + 1),
          ((qPochhammer q q N / (qPochhammer q q n.1 * qPochhammer q q (N - n.1)) : ℝ) : ℂ) *
          (-1 : ℂ) ^ n.1 *
          ((q ^ (-((N * n.1 : ℕ) : ℤ)) * q ^ ((n.1 * (n.1 + 1) / 2 : ℕ) : ℤ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (1 - q ^ n.1 : ℝ) * (tS : ℂ) * (ℓ : ℂ)) := by
  rw [finDiscreteQuantumAmplitude_rescale_eq (quantumQKrawtchouk_isFinBirthDeathRates N hq0 hq1 hp)
      htS ℓ (Fin.last N) 0,
    quantumQKrawtchouk_finQuantumAmplitude_last_zero N hq0 hq1 hp (tS * (ℓ : ℝ))]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

/-- Closed-form `0 → N` `t_S`-rescaled discrete classical transition `𝒫ᵈ(N, 0; ℓ)`. -/
theorem quantumQKrawtchouk_finDiscreteTransition_rescale_last_zero (N : ℕ) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : (q ^ N)⁻¹ < p) {tS : ℝ} (htS : 0 < tS) (ℓ : ℕ) :
    finDiscreteTransition (fun z ↦ tS * quantumQKrawtchoukB N q p z)
        (fun z ↦ tS * quantumQKrawtchoukD N q p z) ℓ (Fin.last N) 0 =
      (p * q) ^ (-(N : ℤ)) * ∑ n : Fin (N + 1),
        (qPochhammer q q N / (qPochhammer q q n.1 * qPochhammer q q (N - n.1))) * (-1 : ℝ) ^ n.1 *
        (q ^ (-((N * n.1 : ℕ) : ℤ)) * q ^ ((n.1 * (n.1 + 1) / 2 : ℕ) : ℤ)) *
        (1 - tS * (1 - q ^ n.1)) ^ ℓ := by
  rw [quantumQKrawtchouk_finDiscreteTransition_rescale_eq N hq0 hq1 hp htS ℓ (Fin.last N) 0]
  simp_rw [quantumQKrawtchoukPoly_zero_right N hq0.ne' p, mul_one]
  rw [quantumQKrawtchouk_last_real_sum N hq0 hq1 hp]
  simp_rw [quantumQKrawtchoukEigenvalue_apply]

/-- Exact `k^N * 2π` periodicity and `q⁻ᴺ`-rescaled `2π`-periodicity (`main.tex:1000–1007`)
for the quantum `q`-Krawtchouk process (`q = 1 / k`, `2 ≤ k`, `q⁻ᴺ < p`). -/
theorem quantumQKrawtchouk_q_inv_periodic (N : ℕ) {k : ℕ} (hk : 2 ≤ k) {q p : ℝ}
    (hq : q = 1 / (k : ℝ)) (hp : (q ^ N)⁻¹ < p) :
    let B := quantumQKrawtchoukB N q p
    let D := quantumQKrawtchoukD N q p
    (q ^ N)⁻¹ * (2 * Real.pi) = (k : ℝ) ^ N * (2 * Real.pi) ∧
      (∀ (t : ℝ) (m : ℤ) (x y : Fin (N + 1)), finQuantumAmplitude B D
        (t + (m : ℝ) * ((q ^ N)⁻¹ * (2 * Real.pi))) x y = finQuantumAmplitude B D t x y) ∧
      (∀ (m : ℤ) (x y : Fin (N + 1)), finQuantumAmplitude B D
        ((m : ℝ) * ((q ^ N)⁻¹ * (2 * Real.pi))) x y = if x = y then 1 else 0) ∧
      ∃ hBD' : IsFinBirthDeathRates (fun z ↦ (q ^ N)⁻¹ * B z) (fun z ↦ (q ^ N)⁻¹ * D z),
        (∀ n : Fin (N + 1), ∃ j : ℤ, finEigenvalue (fun z ↦ (q ^ N)⁻¹ * B z)
          (fun z ↦ (q ^ N)⁻¹ * D z) hBD' n = (j : ℝ)) ∧
        (∀ (t : ℝ) (m : ℤ) (x y : Fin (N + 1)),
          finQuantumAmplitude (fun z ↦ (q ^ N)⁻¹ * B z) (fun z ↦ (q ^ N)⁻¹ * D z)
            (t + (m : ℝ) * (2 * Real.pi)) x y =
          finQuantumAmplitude (fun z ↦ (q ^ N)⁻¹ * B z) (fun z ↦ (q ^ N)⁻¹ * D z) t x y) ∧
        (∀ (m : ℤ) (x y : Fin (N + 1)), finQuantumAmplitude (fun z ↦ (q ^ N)⁻¹ * B z)
          (fun z ↦ (q ^ N)⁻¹ * D z) ((m : ℝ) * (2 * Real.pi)) x y = if x = y then 1 else 0) := by
  rcases q_inv_nat_in_unit_interval_iff.mpr hk with ⟨hq0, hq1⟩; rw [← hq] at hq0 hq1
  refine finQuantumAmplitude_one_sub_q_pow_periodic
    (quantumQKrawtchouk_isFinBirthDeathRates N hq0 hq1 hp) hk hq fun n ↦ ?_
  rw [quantumQKrawtchouk_finEigenvalue_eq N hq0 hq1 hp, quantumQKrawtchoukEigenvalue_apply]

/-- Concrete quantum `q`-Krawtchouk instantiation (`N = 1, q = 1 / 2, p = 3, t_S = 1 / 4`):
rate positivity, unscaled `4π`-periodicity, and `2`-rescaled `2π`-periodicity. -/
theorem quantumQKrawtchouk_one_three_instance :
    let B := quantumQKrawtchoukB 1 (1 / 2) 3
    let D := quantumQKrawtchoukD 1 (1 / 2) 3
    let tS : ℝ := 1 / 4
    IsFinBirthDeathRates B D ∧ 0 < tS ∧
      IsFinDiscreteBirthDeathRates (fun z ↦ tS * B z) (fun z ↦ tS * D z) ∧
      (∀ (t : ℝ) (m : ℤ) (x y : Fin 2),
        finQuantumAmplitude B D (t + (m : ℝ) * (4 * Real.pi)) x y =
          finQuantumAmplitude B D t x y) ∧
      (∀ (m : ℤ) (x y : Fin 2),
        finQuantumAmplitude B D ((m : ℝ) * (4 * Real.pi)) x y = if x = y then 1 else 0) ∧
      ∃ hBD' : IsFinBirthDeathRates (fun z ↦ 2 * B z) (fun z ↦ 2 * D z),
        (∀ n : Fin 2, ∃ j : ℤ,
          finEigenvalue (fun z ↦ 2 * B z) (fun z ↦ 2 * D z) hBD' n = (j : ℝ)) ∧
        (∀ (t : ℝ) (m : ℤ) (x y : Fin 2), finQuantumAmplitude (fun z ↦ 2 * B z)
            (fun z ↦ 2 * D z) (t + (m : ℝ) * (2 * Real.pi)) x y =
          finQuantumAmplitude (fun z ↦ 2 * B z) (fun z ↦ 2 * D z) t x y) ∧
        (∀ (m : ℤ) (x y : Fin 2), finQuantumAmplitude (fun z ↦ 2 * B z)
            (fun z ↦ 2 * D z) ((m : ℝ) * (2 * Real.pi)) x y = if x = y then 1 else 0) := by
  intro B D tS
  have hBD : IsFinBirthDeathRates B D :=
    quantumQKrawtchouk_isFinBirthDeathRates 1 (by norm_num) (by norm_num) (by norm_num)
  have htS : 0 < tS := by dsimp only [tS]; norm_num
  have hDisc : IsFinDiscreteBirthDeathRates (fun z ↦ tS * B z) (fun z ↦ tS * D z) := by
    refine isFinDiscreteBirthDeathRates_rescale hBD Nat.one_pos htS fun z ↦ ?_
    fin_cases z <;> dsimp only [tS, B, D] <;>
      simp only [quantumQKrawtchoukB_apply, quantumQKrawtchoukD_apply] <;> norm_num
  rcases quantumQKrawtchouk_q_inv_periodic 1 (k := 2) (by omega) (q := 1 / 2) (p := 3)
    (by norm_num) (by norm_num) with ⟨_, hper4, hret4, hBD', hint2, hper2, hret2⟩
  have hq1 : ((1 / 2 : ℝ) ^ 1)⁻¹ = 2 := by norm_num
  have h4 : ((1 / 2 : ℝ) ^ 1)⁻¹ * (2 * Real.pi) = 4 * Real.pi := by norm_num; ring
  rw [h4] at hper4 hret4; simp_rw [hq1] at hBD' hint2 hper2 hret2
  exact ⟨hBD, htS, hDisc, hper4, hret4, hBD', hint2, hper2, hret2⟩

end Papers.arxiv_2212_10710
