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

public import Papers.arxiv_2212_10710.QuantumProcess

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Explicit Polynomial Propagator Formulas and Exact Quantum Periodicity

Formalization of Sections 5.1, 5.2, and 5.3 together with exact quantum periodicity
(`\eqref{perio1}`) of
`arXiv:2212.10710` (`arXiv:2212.10710v1`) on finite (`Fin (N + 1)`) and semi-infinite (`ℕ`) state
spaces: master orthogonal-polynomial eigensystem bridges, explicit polynomial formulas for
continuous-time and timescale-rescaled discrete-time quantum transition amplitudes, branching
probabilities, and classical transition kernels, a disproof and sharp repair of the printed
boundary formula `\eqref{cpr4d}`, and exact periodicity and perfect return for integer, even,
unit-fraction `q = 1 / k`, and `t_S`-rescaled discrete spectra, verified under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2212_10710.fin_poly_eigensystem_eigenvalue_eq`,
  `Papers.arxiv_2212_10710.fin_poly_eigensystem_phiHat_eq`,
  `Papers.arxiv_2212_10710.fin_poly_eigensystem_phiHat_mul_eq`: identification of
  `finEigenvalue`, `finPhiHat`, and `finPhiHat` products from polynomial difference-operator data.
* `Papers.arxiv_2212_10710.finDiscreteQuantumAmplitude_rescale_eq`,
  `Papers.arxiv_2212_10710.finQuantumAmplitude_eq_poly`,
  `Papers.arxiv_2212_10710.finDiscreteQuantumAmplitude_rescale_eq_poly`,
  `Papers.arxiv_2212_10710.finQuantumAmplitude_norm_sq_eq_poly`,
  `Papers.arxiv_2212_10710.finDiscreteQuantumAmplitude_rescale_norm_sq_eq_poly`,
  `Papers.arxiv_2212_10710.finQuantumAmplitude_zero_right_eq_poly`,
  `Papers.arxiv_2212_10710.finDiscreteQuantumAmplitude_rescale_zero_right_eq_poly`,
  `Papers.arxiv_2212_10710.finQuantumAmplitude_last_zero_eq_poly`,
  `Papers.arxiv_2212_10710.finDiscreteQuantumAmplitude_rescale_last_zero_eq_poly`: explicit
  polynomial formulas for finite continuous and `t_S`-rescaled discrete quantum amplitudes and
  branching probabilities.
* `Papers.arxiv_2212_10710.finClassicalTransition_eq_poly`,
  `Papers.arxiv_2212_10710.finDiscreteTransition_rescale_eq_poly`,
  `Papers.arxiv_2212_10710.finClassicalTransition_zero_right_eq_poly`,
  `Papers.arxiv_2212_10710.finDiscreteTransition_rescale_zero_right_eq_poly`,
  `Papers.arxiv_2212_10710.finClassicalTransition_last_zero_eq_poly`,
  `Papers.arxiv_2212_10710.finDiscreteTransition_rescale_last_zero_eq_poly`,
  `Papers.arxiv_2212_10710.finDiscreteTransition_cpr4d_erratum_counterexample`,
  `Papers.arxiv_2212_10710.finDiscreteTransition_cpr4d_concrete_counterexample`: explicit
  polynomial formulas for finite classical transition kernels, sharp `x = N` repair of
  `\eqref{cpr4d}`, and general plus concrete counterexamples to the printed `\eqref{cpr4d}`.
* `Papers.arxiv_2212_10710.natQuantumAmplitude_poly_hasSum`,
  `Papers.arxiv_2212_10710.natQuantumAmplitude_eq_poly`,
  `Papers.arxiv_2212_10710.natQuantumAmplitude_norm_sq_eq_poly`,
  `Papers.arxiv_2212_10710.natQuantumAmplitude_zero_right_poly_hasSum`,
  `Papers.arxiv_2212_10710.natQuantumAmplitude_zero_right_eq_poly`,
  `Papers.arxiv_2212_10710.natClassicalTransition_poly_summable`,
  `Papers.arxiv_2212_10710.natClassicalTransition_eq_poly`,
  `Papers.arxiv_2212_10710.natClassicalTransition_zero_right_poly_summable`,
  `Papers.arxiv_2212_10710.natClassicalTransition_zero_right_eq_poly`: semi-infinite polynomial
  propagator and transition formulas on `ℕ` with explicit series convergence.
* `Papers.arxiv_2212_10710.finQuantumAmplitude_periodic_of_mul_int`,
  `Papers.arxiv_2212_10710.finQuantumAmplitude_mul_two_pi_mul_int`,
  `Papers.arxiv_2212_10710.finQuantumAmplitude_periodic_of_int`,
  `Papers.arxiv_2212_10710.finQuantumAmplitude_two_pi_mul_int`,
  `Papers.arxiv_2212_10710.natQuantumAmplitude_periodic_of_int`,
  `Papers.arxiv_2212_10710.natQuantumAmplitude_two_pi_mul_int`,
  `Papers.arxiv_2212_10710.finQuantumAmplitude_pi_periodic_of_even`,
  `Papers.arxiv_2212_10710.finQuantumAmplitude_pi_mul_int_of_even`,
  `Papers.arxiv_2212_10710.q_inv_nat_in_unit_interval_iff`,
  `Papers.arxiv_2212_10710.finQuantumAmplitude_q_inv_sub_one_periodic`,
  `Papers.arxiv_2212_10710.finQuantumAmplitude_q_inv_sub_one_two_pi_mul_int`,
  `Papers.arxiv_2212_10710.finQuantumAmplitude_one_sub_q_pow_unscaled_periodic`,
  `Papers.arxiv_2212_10710.finQuantumAmplitude_one_sub_q_pow_unscaled_return`,
  `Papers.arxiv_2212_10710.finQuantumAmplitude_one_sub_q_pow_periodic`,
  `Papers.arxiv_2212_10710.finDiscreteQuantumAmplitude_rescale_periodic`: exact periodicity and
  perfect return across scaled-integer, integer, even, `q = 1 / k`, and `t_S`-rescaled discrete
  spectra.

## Source correspondence

* `main.tex` (`arXiv:2212.10710v1`):
  - Section 5.1 (`\label{sec:cBDex}`, `\eqref{difeq}`, lines 818–850):
    `fin_poly_eigensystem_eigenvalue_eq`, `fin_poly_eigensystem_phiHat_eq`,
    `fin_poly_eigensystem_phiHat_mul_eq`.
  - Section 5.2 (`\label{sec:dBDex}`, `\eqref{bdts}`–`\eqref{cdErel}`, lines 857–876):
    `finDiscreteQuantumAmplitude_rescale_eq`.
  - Section 5.3 (`\label{sec:exform}`, `\eqref{phindef3}`–`\eqref{cpr4d}`, lines 882–968):
    `finQuantumAmplitude_eq_poly` through `finDiscreteTransition_rescale_last_zero_eq_poly` and
    `natQuantumAmplitude_poly_hasSum` through `natClassicalTransition_zero_right_eq_poly`.
  - Section 5.3 & 5.4.1 (lines 969–1008 and `\eqref{perio1}`, lines 1076–1083; `main.tex:1112`):
    `finQuantumAmplitude_periodic_of_mul_int` through
    `finDiscreteQuantumAmplitude_rescale_periodic`.

## Formalization Notes

* In `arXiv:2212.10710v1`, Section 5.3, `\eqref{cpr4d}` (`main.tex:956–958`), the specialization
  of `\eqref{cpr3d}` to the upper boundary `x = N` is printed as
  `𝒫ᵈ(x, 0; ℓ) = φ₀(x)² ∑_n d_n² (1 - t_S ℰ(n))^ℓ P̌_n(N)`, retaining `x` in `𝒫ᵈ(x, 0; ℓ)` and
  `φ₀(x)²` on both sides instead of substituting `x = N` as in `\eqref{psiform4d}` and
  `\eqref{cpr4}`. For every finite solvable birth and death process with `1 ≤ N`, evaluating at
  `x = 0` and `ℓ = 0` gives `𝒫ᵈ(0, 0; 0) = 1` whereas
  `φ₀(0)² ∑_n d_n² (1 - t_S ℰ(n))⁰ P̌_n(N) = 0` by eigenmode completeness (`Fin.last N ≠ 0`); see
  `finDiscreteTransition_cpr4d_erratum_counterexample` and the explicit `Fin 2` instantiation
  `finDiscreteTransition_cpr4d_concrete_counterexample`. The intended `x = N` boundary formula
  `𝒫ᵈ(N, 0; ℓ) = φ₀(N)² ∑_n d_n² (1 - t_S ℰ(n))^ℓ P̌_n(N)` is proved in
  `finDiscreteTransition_rescale_last_zero_eq_poly`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10710

open Finset Filter Complex
open scoped ENNReal BigOperators Matrix Topology InnerProductSpace

/-! ### Section 1: Master Polynomial Eigensystem Formulas on `Fin (N + 1)` -/

/-- Identification of the canonical spectrum `finEigenvalue B D hBD` with the eigenvalues `E` of a
strictly ordered family of difference-operator eigenfunctions normalized by `P n 0 = 1`. -/
theorem fin_poly_eigensystem_eigenvalue_eq {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D)
    {P : Fin (N + 1) → Fin (N + 1) → ℝ} {E : Fin (N + 1) → ℝ}
    (hP0 : ∀ n : Fin (N + 1), P n 0 = 1)
    (hE_mono : StrictMono E)
    (hDiff : ∀ n x : Fin (N + 1), finDiffOp B D (P n) x = E n * P n x) :
    finEigenvalue B D hBD = E :=
  (fin_polynomial_eigensystem_eq hBD hP0 hE_mono hDiff).2.2.2.1.symm

/-- Identification of the canonical orthonormal eigenmodes `finPhiHat B D hBD n x` with
`√(dSq n) * finPhi0 B D x * P n x` from normalized polynomial difference-operator data. -/
theorem fin_poly_eigensystem_phiHat_eq {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D)
    {P : Fin (N + 1) → Fin (N + 1) → ℝ} {E dSq : Fin (N + 1) → ℝ}
    (hP0 : ∀ n : Fin (N + 1), P n 0 = 1)
    (hE_mono : StrictMono E)
    (hDiff : ∀ n x : Fin (N + 1), finDiffOp B D (P n) x = E n * P n x)
    (hdSq_pos : ∀ n : Fin (N + 1), 0 < dSq n)
    (hdSq_norm : ∀ n : Fin (N + 1),
      (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * P n x * P n x) = (dSq n)⁻¹)
    (n x : Fin (N + 1)) :
    finPhiHat B D hBD n x = √(dSq n) * finPhi0 B D x * P n x := by
  have heq := (fin_polynomial_eigensystem_eq hBD hP0 hE_mono hDiff).2.2.2.2 n x
  dsimp only at heq
  have hsum : (∑ y : Fin (N + 1), (finPhi0 B D y * P n y) ^ 2) = (dSq n)⁻¹ := by
    rw [← hdSq_norm n]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hd : 1 / √((dSq n)⁻¹) = √(dSq n) := by
    have hsqrt_ne : √((dSq n)⁻¹) ≠ 0 := (Real.sqrt_pos.mpr (inv_pos.mpr (hdSq_pos n))).ne'
    rw [div_eq_iff hsqrt_ne, ← Real.sqrt_mul (hdSq_pos n).le,
      mul_inv_cancel₀ (hdSq_pos n).ne', Real.sqrt_one]
  rw [← heq, hsum, hd, mul_assoc]

/-- Product identity `φ̂_n(x) φ̂_n(y) = φ₀(x) φ₀(y) d_n² P̌_n(x) P̌_n(y)` for finite solvable
polynomial eigensystems. -/
theorem fin_poly_eigensystem_phiHat_mul_eq {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D)
    {P : Fin (N + 1) → Fin (N + 1) → ℝ} {E dSq : Fin (N + 1) → ℝ}
    (hP0 : ∀ n : Fin (N + 1), P n 0 = 1)
    (hE_mono : StrictMono E)
    (hDiff : ∀ n x : Fin (N + 1), finDiffOp B D (P n) x = E n * P n x)
    (hdSq_pos : ∀ n : Fin (N + 1), 0 < dSq n)
    (hdSq_norm : ∀ n : Fin (N + 1),
      (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * P n x * P n x) = (dSq n)⁻¹)
    (n x y : Fin (N + 1)) :
    finPhiHat B D hBD n x * finPhiHat B D hBD n y =
      finPhi0 B D x * finPhi0 B D y * (dSq n * P n x * P n y) := by
  rw [fin_poly_eigensystem_phiHat_eq hBD hP0 hE_mono hDiff hdSq_pos hdSq_norm n x,
    fin_poly_eigensystem_phiHat_eq hBD hP0 hE_mono hDiff hdSq_pos hdSq_norm n y]
  calc (√(dSq n) * finPhi0 B D x * P n x) * (√(dSq n) * finPhi0 B D y * P n y)
      = finPhi0 B D x * finPhi0 B D y * ((√(dSq n) * √(dSq n)) * P n x * P n y) := by ring
    _ = finPhi0 B D x * finPhi0 B D y * (dSq n * P n x * P n y) := by
      rw [Real.mul_self_sqrt (hdSq_pos n).le]

/-- Exact identification of the `t_S`-rescaled discrete-time quantum amplitude at step `ℓ` with
the continuous-time quantum amplitude evaluated at time `t_S * ℓ`. -/
theorem finDiscreteQuantumAmplitude_rescale_eq {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {tS : ℝ} (htS : 0 < tS)
    (ℓ : ℕ) (x y : Fin (N + 1)) :
    finDiscreteQuantumAmplitude (fun z ↦ tS * B z) (fun z ↦ tS * D z) ℓ x y =
      finQuantumAmplitude B D (tS * (ℓ : ℝ)) x y := by
  rw [finDiscreteQuantumAmplitude_eq_spectral (hBD.const_mul htS),
    finQuantumAmplitude_eq_spectral hBD]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [finEigenvalue_rescale hBD htS n, finPhiHat_rescale hBD htS]
  have hexp :
      -Complex.I * ((tS * finEigenvalue B D hBD n : ℝ) : ℂ) * (ℓ : ℂ) =
        -Complex.I * (finEigenvalue B D hBD n : ℂ) * ((tS * (ℓ : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hexp]

/-- Explicit orthogonal-polynomial expansion of the finite continuous-time quantum transition
amplitude `Ψ(x, y; t)`. -/
theorem finQuantumAmplitude_eq_poly {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D)
    {P : Fin (N + 1) → Fin (N + 1) → ℝ} {E dSq : Fin (N + 1) → ℝ}
    (hP0 : ∀ n : Fin (N + 1), P n 0 = 1)
    (hE_mono : StrictMono E)
    (hDiff : ∀ n x : Fin (N + 1), finDiffOp B D (P n) x = E n * P n x)
    (hdSq_pos : ∀ n : Fin (N + 1), 0 < dSq n)
    (hdSq_norm : ∀ n : Fin (N + 1),
      (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * P n x * P n x) = (dSq n)⁻¹)
    (t : ℝ) (x y : Fin (N + 1)) :
    finQuantumAmplitude B D t x y =
      (finPhi0 B D x : ℂ) * (finPhi0 B D y : ℂ) *
        ∑ n : Fin (N + 1),
          (dSq n : ℂ) * Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) *
            (P n x : ℂ) * (P n y : ℂ) := by
  rw [finQuantumAmplitude_eq_spectral hBD t x y,
    fin_poly_eigensystem_eigenvalue_eq hBD hP0 hE_mono hDiff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_assoc, ← Complex.ofReal_mul,
    fin_poly_eigensystem_phiHat_mul_eq hBD hP0 hE_mono hDiff hdSq_pos hdSq_norm n x y]
  push_cast
  ring

/-- Explicit orthogonal-polynomial expansion of the `t_S`-rescaled discrete-time quantum
transition amplitude `Ψᵈ(x, y; ℓ)` on `Fin (N + 1)`. -/
theorem finDiscreteQuantumAmplitude_rescale_eq_poly {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D)
    {P : Fin (N + 1) → Fin (N + 1) → ℝ} {E dSq : Fin (N + 1) → ℝ}
    (hP0 : ∀ n : Fin (N + 1), P n 0 = 1)
    (hE_mono : StrictMono E)
    (hDiff : ∀ n x : Fin (N + 1), finDiffOp B D (P n) x = E n * P n x)
    (hdSq_pos : ∀ n : Fin (N + 1), 0 < dSq n)
    (hdSq_norm : ∀ n : Fin (N + 1),
      (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * P n x * P n x) = (dSq n)⁻¹)
    {tS : ℝ} (htS : 0 < tS) (ℓ : ℕ) (x y : Fin (N + 1)) :
    finDiscreteQuantumAmplitude (fun z ↦ tS * B z) (fun z ↦ tS * D z) ℓ x y =
      (finPhi0 B D x : ℂ) * (finPhi0 B D y : ℂ) *
        ∑ n : Fin (N + 1),
          (dSq n : ℂ) * Complex.exp (-Complex.I * (E n : ℂ) * (tS : ℂ) * (ℓ : ℂ)) *
            (P n x : ℂ) * (P n y : ℂ) := by
  rw [finDiscreteQuantumAmplitude_rescale_eq hBD htS ℓ x y,
    finQuantumAmplitude_eq_poly hBD hP0 hE_mono hDiff hdSq_pos hdSq_norm]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hexp :
      -Complex.I * (E n : ℂ) * ((tS * (ℓ : ℝ) : ℝ) : ℂ) =
        -Complex.I * (E n : ℂ) * (tS : ℂ) * (ℓ : ℂ) := by
    push_cast; ring
  rw [hexp]

/-- Explicit orthogonal-polynomial formula for the finite continuous-time quantum branching
probability `‖Ψ(x, y; t)‖²`. -/
theorem finQuantumAmplitude_norm_sq_eq_poly {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D)
    {P : Fin (N + 1) → Fin (N + 1) → ℝ} {E dSq : Fin (N + 1) → ℝ}
    (hP0 : ∀ n : Fin (N + 1), P n 0 = 1)
    (hE_mono : StrictMono E)
    (hDiff : ∀ n x : Fin (N + 1), finDiffOp B D (P n) x = E n * P n x)
    (hdSq_pos : ∀ n : Fin (N + 1), 0 < dSq n)
    (hdSq_norm : ∀ n : Fin (N + 1),
      (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * P n x * P n x) = (dSq n)⁻¹)
    (t : ℝ) (x y : Fin (N + 1)) :
    ‖finQuantumAmplitude B D t x y‖ ^ 2 =
      finPhi0 B D x ^ 2 * finPhi0 B D y ^ 2 *
        ‖∑ n : Fin (N + 1),
          (dSq n : ℂ) * Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) *
            (P n x : ℂ) * (P n y : ℂ)‖ ^ 2 := by
  rw [finQuantumAmplitude_eq_poly hBD hP0 hE_mono hDiff hdSq_pos hdSq_norm,
    norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]

/-- Explicit orthogonal-polynomial formula for the `t_S`-rescaled discrete-time quantum branching
probability `‖Ψᵈ(x, y; ℓ)‖²` on `Fin (N + 1)`. -/
theorem finDiscreteQuantumAmplitude_rescale_norm_sq_eq_poly {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D)
    {P : Fin (N + 1) → Fin (N + 1) → ℝ} {E dSq : Fin (N + 1) → ℝ}
    (hP0 : ∀ n : Fin (N + 1), P n 0 = 1)
    (hE_mono : StrictMono E)
    (hDiff : ∀ n x : Fin (N + 1), finDiffOp B D (P n) x = E n * P n x)
    (hdSq_pos : ∀ n : Fin (N + 1), 0 < dSq n)
    (hdSq_norm : ∀ n : Fin (N + 1),
      (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * P n x * P n x) = (dSq n)⁻¹)
    {tS : ℝ} (htS : 0 < tS) (ℓ : ℕ) (x y : Fin (N + 1)) :
    ‖finDiscreteQuantumAmplitude (fun z ↦ tS * B z) (fun z ↦ tS * D z) ℓ x y‖ ^ 2 =
      finPhi0 B D x ^ 2 * finPhi0 B D y ^ 2 *
        ‖∑ n : Fin (N + 1),
          (dSq n : ℂ) * Complex.exp (-Complex.I * (E n : ℂ) * (tS : ℂ) * (ℓ : ℂ)) *
            (P n x : ℂ) * (P n y : ℂ)‖ ^ 2 := by
  rw [finDiscreteQuantumAmplitude_rescale_eq_poly hBD hP0 hE_mono hDiff hdSq_pos hdSq_norm htS,
    norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]

/-- Boundary specialization `Ψ(x, 0; t) = φ₀(x) ∑_n d_n² e^{-i E(n) t} P̌_n(x)` at `y = 0` on
`Fin (N + 1)`. -/
theorem finQuantumAmplitude_zero_right_eq_poly {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D)
    {P : Fin (N + 1) → Fin (N + 1) → ℝ} {E dSq : Fin (N + 1) → ℝ}
    (hP0 : ∀ n : Fin (N + 1), P n 0 = 1)
    (hE_mono : StrictMono E)
    (hDiff : ∀ n x : Fin (N + 1), finDiffOp B D (P n) x = E n * P n x)
    (hdSq_pos : ∀ n : Fin (N + 1), 0 < dSq n)
    (hdSq_norm : ∀ n : Fin (N + 1),
      (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * P n x * P n x) = (dSq n)⁻¹)
    (t : ℝ) (x : Fin (N + 1)) :
    finQuantumAmplitude B D t x 0 =
      (finPhi0 B D x : ℂ) *
        ∑ n : Fin (N + 1),
          (dSq n : ℂ) * Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) * (P n x : ℂ) := by
  rw [finQuantumAmplitude_eq_poly hBD hP0 hE_mono hDiff hdSq_pos hdSq_norm t x 0]
  simp [hP0]

/-- Boundary specialization `Ψᵈ(x, 0; ℓ) = φ₀(x) ∑_n d_n² e^{-i E(n) t_S ℓ} P̌_n(x)` at `y = 0`
on `Fin (N + 1)`. -/
theorem finDiscreteQuantumAmplitude_rescale_zero_right_eq_poly {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D)
    {P : Fin (N + 1) → Fin (N + 1) → ℝ} {E dSq : Fin (N + 1) → ℝ}
    (hP0 : ∀ n : Fin (N + 1), P n 0 = 1)
    (hE_mono : StrictMono E)
    (hDiff : ∀ n x : Fin (N + 1), finDiffOp B D (P n) x = E n * P n x)
    (hdSq_pos : ∀ n : Fin (N + 1), 0 < dSq n)
    (hdSq_norm : ∀ n : Fin (N + 1),
      (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * P n x * P n x) = (dSq n)⁻¹)
    {tS : ℝ} (htS : 0 < tS) (ℓ : ℕ) (x : Fin (N + 1)) :
    finDiscreteQuantumAmplitude (fun z ↦ tS * B z) (fun z ↦ tS * D z) ℓ x 0 =
      (finPhi0 B D x : ℂ) *
        ∑ n : Fin (N + 1),
          (dSq n : ℂ) * Complex.exp (-Complex.I * (E n : ℂ) * (tS : ℂ) * (ℓ : ℂ)) *
            (P n x : ℂ) := by
  rw [finDiscreteQuantumAmplitude_rescale_eq_poly
    hBD hP0 hE_mono hDiff hdSq_pos hdSq_norm htS ℓ x 0]
  simp [hP0]

/-- End-to-end quantum transition amplitude `Ψ(N, 0; t)` from `0` to `Fin.last N`. -/
theorem finQuantumAmplitude_last_zero_eq_poly {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D)
    {P : Fin (N + 1) → Fin (N + 1) → ℝ} {E dSq : Fin (N + 1) → ℝ}
    (hP0 : ∀ n : Fin (N + 1), P n 0 = 1)
    (hE_mono : StrictMono E)
    (hDiff : ∀ n x : Fin (N + 1), finDiffOp B D (P n) x = E n * P n x)
    (hdSq_pos : ∀ n : Fin (N + 1), 0 < dSq n)
    (hdSq_norm : ∀ n : Fin (N + 1),
      (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * P n x * P n x) = (dSq n)⁻¹)
    (t : ℝ) :
    finQuantumAmplitude B D t (Fin.last N) 0 =
      (finPhi0 B D (Fin.last N) : ℂ) *
        ∑ n : Fin (N + 1),
          (dSq n : ℂ) * Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) *
            (P n (Fin.last N) : ℂ) :=
  finQuantumAmplitude_zero_right_eq_poly hBD hP0 hE_mono hDiff hdSq_pos hdSq_norm t (Fin.last N)

/-- End-to-end discrete-time quantum transition amplitude `Ψᵈ(N, 0; ℓ)` from `0` to
`Fin.last N`. -/
theorem finDiscreteQuantumAmplitude_rescale_last_zero_eq_poly {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D)
    {P : Fin (N + 1) → Fin (N + 1) → ℝ} {E dSq : Fin (N + 1) → ℝ}
    (hP0 : ∀ n : Fin (N + 1), P n 0 = 1)
    (hE_mono : StrictMono E)
    (hDiff : ∀ n x : Fin (N + 1), finDiffOp B D (P n) x = E n * P n x)
    (hdSq_pos : ∀ n : Fin (N + 1), 0 < dSq n)
    (hdSq_norm : ∀ n : Fin (N + 1),
      (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * P n x * P n x) = (dSq n)⁻¹)
    {tS : ℝ} (htS : 0 < tS) (ℓ : ℕ) :
    finDiscreteQuantumAmplitude (fun z ↦ tS * B z) (fun z ↦ tS * D z) ℓ (Fin.last N) 0 =
      (finPhi0 B D (Fin.last N) : ℂ) *
        ∑ n : Fin (N + 1),
          (dSq n : ℂ) * Complex.exp (-Complex.I * (E n : ℂ) * (tS : ℂ) * (ℓ : ℂ)) *
            (P n (Fin.last N) : ℂ) :=
  finDiscreteQuantumAmplitude_rescale_zero_right_eq_poly
    hBD hP0 hE_mono hDiff hdSq_pos hdSq_norm htS ℓ (Fin.last N)

/-- Explicit orthogonal-polynomial formula for the finite continuous-time classical transition
probability `𝒫(x, y; t)`. -/
theorem finClassicalTransition_eq_poly {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D)
    {P : Fin (N + 1) → Fin (N + 1) → ℝ} {E dSq : Fin (N + 1) → ℝ}
    (hP0 : ∀ n : Fin (N + 1), P n 0 = 1)
    (hE_mono : StrictMono E)
    (hDiff : ∀ n x : Fin (N + 1), finDiffOp B D (P n) x = E n * P n x)
    (hdSq_pos : ∀ n : Fin (N + 1), 0 < dSq n)
    (hdSq_norm : ∀ n : Fin (N + 1),
      (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * P n x * P n x) = (dSq n)⁻¹)
    (t : ℝ) (x y : Fin (N + 1)) :
    finClassicalTransition B D t x y =
      finPhi0 B D x ^ 2 *
        ∑ n : Fin (N + 1), dSq n * Real.exp (-E n * t) * P n x * P n y := by
  rw [finClassicalTransition_eq_spectral hBD t x y, finPhiHat_zero_apply hBD x,
    finPhiHat_zero_apply hBD y, fin_poly_eigensystem_eigenvalue_eq hBD hP0 hE_mono hDiff]
  have hsum :
      (∑ n : Fin (N + 1),
        Real.exp (-E n * t) * finPhiHat B D hBD n x * finPhiHat B D hBD n y) =
      finPhi0 B D x * finPhi0 B D y *
        ∑ n : Fin (N + 1), dSq n * Real.exp (-E n * t) * P n x * P n y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc,
      fin_poly_eigensystem_phiHat_mul_eq hBD hP0 hE_mono hDiff hdSq_pos hdSq_norm n x y]
    ring
  rw [hsum]
  have hd0 : finNormConst0 B D ≠ 0 := (finNormConst0_pos B D).ne'
  have hy0 : finPhi0 B D y ≠ 0 := (finPhi0_pos hBD y).ne'
  calc finNormConst0 B D * finPhi0 B D x * (finNormConst0 B D * finPhi0 B D y)⁻¹ *
        (finPhi0 B D x * finPhi0 B D y *
          ∑ n : Fin (N + 1), dSq n * Real.exp (-E n * t) * P n x * P n y)
      = finPhi0 B D x ^ 2 *
          ((finNormConst0 B D * (finNormConst0 B D)⁻¹) *
            (finPhi0 B D y * (finPhi0 B D y)⁻¹)) *
          ∑ n : Fin (N + 1), dSq n * Real.exp (-E n * t) * P n x * P n y := by
        rw [mul_inv_rev]; ring
    _ = finPhi0 B D x ^ 2 *
          ∑ n : Fin (N + 1), dSq n * Real.exp (-E n * t) * P n x * P n y := by
        rw [mul_inv_cancel₀ hd0, mul_inv_cancel₀ hy0, mul_one, mul_one]

/-- Explicit orthogonal-polynomial formula for the `t_S`-rescaled discrete-time classical
transition probability `𝒫ᵈ(x, y; ℓ)` on `Fin (N + 1)`. -/
theorem finDiscreteTransition_rescale_eq_poly {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D)
    {P : Fin (N + 1) → Fin (N + 1) → ℝ} {E dSq : Fin (N + 1) → ℝ}
    (hP0 : ∀ n : Fin (N + 1), P n 0 = 1)
    (hE_mono : StrictMono E)
    (hDiff : ∀ n x : Fin (N + 1), finDiffOp B D (P n) x = E n * P n x)
    (hdSq_pos : ∀ n : Fin (N + 1), 0 < dSq n)
    (hdSq_norm : ∀ n : Fin (N + 1),
      (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * P n x * P n x) = (dSq n)⁻¹)
    {tS : ℝ} (htS : 0 < tS) (ℓ : ℕ) (x y : Fin (N + 1)) :
    finDiscreteTransition (fun z ↦ tS * B z) (fun z ↦ tS * D z) ℓ x y =
      finPhi0 B D x ^ 2 *
        ∑ n : Fin (N + 1), dSq n * (1 - tS * E n) ^ ℓ * P n x * P n y := by
  let hBD' := hBD.const_mul htS
  rw [finDiscreteTransition_eq_spectral hBD' ℓ x y]
  have hhat : finPhiHat (fun z ↦ tS * B z) (fun z ↦ tS * D z) hBD' = finPhiHat B D hBD :=
    finPhiHat_rescale hBD htS
  simp_rw [finDiscreteKappa_apply, finEigenvalue_rescale hBD htS, hhat,
    fin_poly_eigensystem_eigenvalue_eq hBD hP0 hE_mono hDiff]
  rw [finPhiHat_zero_apply hBD x, finPhiHat_zero_apply hBD y]
  have hsum :
      (∑ n : Fin (N + 1),
        (1 - tS * E n) ^ ℓ * finPhiHat B D hBD n x * finPhiHat B D hBD n y) =
      finPhi0 B D x * finPhi0 B D y *
        ∑ n : Fin (N + 1), dSq n * (1 - tS * E n) ^ ℓ * P n x * P n y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc,
      fin_poly_eigensystem_phiHat_mul_eq hBD hP0 hE_mono hDiff hdSq_pos hdSq_norm n x y]
    ring
  rw [hsum]
  have hd0 : finNormConst0 B D ≠ 0 := (finNormConst0_pos B D).ne'
  have hy0 : finPhi0 B D y ≠ 0 := (finPhi0_pos hBD y).ne'
  field_simp [hd0, hy0]

/-- Boundary specialization `𝒫(x, 0; t) = φ₀(x)² ∑_n d_n² e^{-E(n) t} P̌_n(x)` at `y = 0` on
`Fin (N + 1)`. -/
theorem finClassicalTransition_zero_right_eq_poly {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D)
    {P : Fin (N + 1) → Fin (N + 1) → ℝ} {E dSq : Fin (N + 1) → ℝ}
    (hP0 : ∀ n : Fin (N + 1), P n 0 = 1)
    (hE_mono : StrictMono E)
    (hDiff : ∀ n x : Fin (N + 1), finDiffOp B D (P n) x = E n * P n x)
    (hdSq_pos : ∀ n : Fin (N + 1), 0 < dSq n)
    (hdSq_norm : ∀ n : Fin (N + 1),
      (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * P n x * P n x) = (dSq n)⁻¹)
    (t : ℝ) (x : Fin (N + 1)) :
    finClassicalTransition B D t x 0 =
      finPhi0 B D x ^ 2 * ∑ n : Fin (N + 1), dSq n * Real.exp (-E n * t) * P n x := by
  rw [finClassicalTransition_eq_poly hBD hP0 hE_mono hDiff hdSq_pos hdSq_norm t x 0]
  simp [hP0]

/-- Boundary specialization `𝒫ᵈ(x, 0; ℓ) = φ₀(x)² ∑_n d_n² (1 - t_S E(n))^ℓ P̌_n(x)` at `y = 0`
on `Fin (N + 1)`. -/
theorem finDiscreteTransition_rescale_zero_right_eq_poly {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D)
    {P : Fin (N + 1) → Fin (N + 1) → ℝ} {E dSq : Fin (N + 1) → ℝ}
    (hP0 : ∀ n : Fin (N + 1), P n 0 = 1)
    (hE_mono : StrictMono E)
    (hDiff : ∀ n x : Fin (N + 1), finDiffOp B D (P n) x = E n * P n x)
    (hdSq_pos : ∀ n : Fin (N + 1), 0 < dSq n)
    (hdSq_norm : ∀ n : Fin (N + 1),
      (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * P n x * P n x) = (dSq n)⁻¹)
    {tS : ℝ} (htS : 0 < tS) (ℓ : ℕ) (x : Fin (N + 1)) :
    finDiscreteTransition (fun z ↦ tS * B z) (fun z ↦ tS * D z) ℓ x 0 =
      finPhi0 B D x ^ 2 * ∑ n : Fin (N + 1), dSq n * (1 - tS * E n) ^ ℓ * P n x := by
  rw [finDiscreteTransition_rescale_eq_poly hBD hP0 hE_mono hDiff hdSq_pos hdSq_norm htS ℓ x 0]
  simp [hP0]

/-- End-to-end continuous-time classical transition probability `𝒫(N, 0; t)` from `0` to
`Fin.last N`. -/
theorem finClassicalTransition_last_zero_eq_poly {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D)
    {P : Fin (N + 1) → Fin (N + 1) → ℝ} {E dSq : Fin (N + 1) → ℝ}
    (hP0 : ∀ n : Fin (N + 1), P n 0 = 1)
    (hE_mono : StrictMono E)
    (hDiff : ∀ n x : Fin (N + 1), finDiffOp B D (P n) x = E n * P n x)
    (hdSq_pos : ∀ n : Fin (N + 1), 0 < dSq n)
    (hdSq_norm : ∀ n : Fin (N + 1),
      (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * P n x * P n x) = (dSq n)⁻¹)
    (t : ℝ) :
    finClassicalTransition B D t (Fin.last N) 0 =
      finPhi0 B D (Fin.last N) ^ 2 *
        ∑ n : Fin (N + 1), dSq n * Real.exp (-E n * t) * P n (Fin.last N) :=
  finClassicalTransition_zero_right_eq_poly
    hBD hP0 hE_mono hDiff hdSq_pos hdSq_norm t (Fin.last N)

/-- End-to-end discrete-time classical transition probability `𝒫ᵈ(N, 0; ℓ)` from `0` to
`Fin.last N`. -/
theorem finDiscreteTransition_rescale_last_zero_eq_poly {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D)
    {P : Fin (N + 1) → Fin (N + 1) → ℝ} {E dSq : Fin (N + 1) → ℝ}
    (hP0 : ∀ n : Fin (N + 1), P n 0 = 1)
    (hE_mono : StrictMono E)
    (hDiff : ∀ n x : Fin (N + 1), finDiffOp B D (P n) x = E n * P n x)
    (hdSq_pos : ∀ n : Fin (N + 1), 0 < dSq n)
    (hdSq_norm : ∀ n : Fin (N + 1),
      (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * P n x * P n x) = (dSq n)⁻¹)
    {tS : ℝ} (htS : 0 < tS) (ℓ : ℕ) :
    finDiscreteTransition (fun z ↦ tS * B z) (fun z ↦ tS * D z) ℓ (Fin.last N) 0 =
      finPhi0 B D (Fin.last N) ^ 2 *
        ∑ n : Fin (N + 1), dSq n * (1 - tS * E n) ^ ℓ * P n (Fin.last N) :=
  finDiscreteTransition_rescale_zero_right_eq_poly
    hBD hP0 hE_mono hDiff hdSq_pos hdSq_norm htS ℓ (Fin.last N)

/-- For every non-trivial finite solvable polynomial birth and death process (`1 ≤ N`), evaluating
at `x = 0` and `ℓ = 0` gives `𝒫ᵈ(0, 0; 0) = 1` whereas
`φ₀(0)² ∑_n d_n² (1 - t_S E(n))⁰ P̌_n(N) = 0`, disproving the unspecialized `x` variable in the
printed boundary equation. -/
theorem finDiscreteTransition_cpr4d_erratum_counterexample {N : ℕ} (hN : 1 ≤ N)
    {B D : Fin (N + 1) → ℝ} (hBD : IsFinBirthDeathRates B D)
    {P : Fin (N + 1) → Fin (N + 1) → ℝ} {E dSq : Fin (N + 1) → ℝ}
    (hP0 : ∀ n : Fin (N + 1), P n 0 = 1)
    (hE_mono : StrictMono E)
    (hDiff : ∀ n x : Fin (N + 1), finDiffOp B D (P n) x = E n * P n x)
    (hdSq_pos : ∀ n : Fin (N + 1), 0 < dSq n)
    (hdSq_norm : ∀ n : Fin (N + 1),
      (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * P n x * P n x) = (dSq n)⁻¹)
    (tS : ℝ) :
    finDiscreteTransition (fun z ↦ tS * B z) (fun z ↦ tS * D z) 0 0 0 = 1 ∧
      (finPhi0 B D 0 ^ 2 *
        ∑ n : Fin (N + 1), dSq n * (1 - tS * E n) ^ 0 * P n (Fin.last N)) = 0 ∧
      finDiscreteTransition (fun z ↦ tS * B z) (fun z ↦ tS * D z) 0 0 0 ≠
        finPhi0 B D 0 ^ 2 *
          ∑ n : Fin (N + 1), dSq n * (1 - tS * E n) ^ 0 * P n (Fin.last N) := by
  have hlhs : finDiscreteTransition (fun z ↦ tS * B z) (fun z ↦ tS * D z) 0 0 0 = 1 := by
    rw [finDiscreteTransition_zero]; simp
  have hlast_ne : (Fin.last N : Fin (N + 1)) ≠ 0 := by
    intro h
    have hval : N = 0 := congr_arg Fin.val h
    omega
  have horth : (∑ n : Fin (N + 1), dSq n * P n (Fin.last N)) = 0 := by
    have hcomp := finPhiHat_complete hBD (Fin.last N) 0
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlast_ne] at hcomp
    have hmul :
        finPhi0 B D (Fin.last N) * (∑ n : Fin (N + 1), dSq n * P n (Fin.last N)) = 0 := by
      rw [Finset.mul_sum, ← hcomp]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [fin_poly_eigensystem_phiHat_mul_eq hBD hP0 hE_mono hDiff hdSq_pos hdSq_norm]
      simp [hP0 n]
    exact (mul_eq_zero.mp hmul).resolve_left (finPhi0_pos hBD (Fin.last N)).ne'
  have hrhs :
      (finPhi0 B D 0 ^ 2 *
        ∑ n : Fin (N + 1), dSq n * (1 - tS * E n) ^ 0 * P n (Fin.last N)) = 0 := by
    simp [horth]
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; exact one_ne_zero⟩

private def twoStateB : Fin 2 → ℝ := ![1 / 2, 0]
private def twoStateD : Fin 2 → ℝ := ![0, 1 / 2]
private def twoStateP (n x : Fin 2) : ℝ := if n = 0 then 1 else if x = 0 then 1 else -1
private def twoStateE : Fin 2 → ℝ := ![0, 1]
private def twoStateDSq : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Explicit genuine-carrier instantiation on `Fin 2` (`N = 1`, symmetric Krawtchouk rates at
`p = 1 / 2` and timescale `t_S = 1 / 2`) satisfying all polynomial eigensystem and discrete-rate
hypotheses while witnessing the failure of the unspecialized `x = 0, ℓ = 0` boundary identity. -/
theorem finDiscreteTransition_cpr4d_concrete_counterexample :
    ∃ (B D : Fin 2 → ℝ) (P : Fin 2 → Fin 2 → ℝ) (E dSq : Fin 2 → ℝ) (tS : ℝ),
      IsFinBirthDeathRates B D ∧
      0 < tS ∧
      IsFinDiscreteBirthDeathRates (fun z ↦ tS * B z) (fun z ↦ tS * D z) ∧
      (∀ n : Fin 2, P n 0 = 1) ∧
      StrictMono E ∧
      (∀ n x : Fin 2, finDiffOp B D (P n) x = E n * P n x) ∧
      (∀ n : Fin 2, 0 < dSq n) ∧
      (∀ n : Fin 2, (∑ x : Fin 2, finPhi0 B D x ^ 2 * P n x * P n x) = (dSq n)⁻¹) ∧
      finDiscreteTransition (fun z ↦ tS * B z) (fun z ↦ tS * D z) 0 0 0 ≠
        finPhi0 B D 0 ^ 2 * ∑ n : Fin 2, dSq n * (1 - tS * E n) ^ 0 * P n (Fin.last 1) := by
  have hBD : IsFinBirthDeathRates twoStateB twoStateD := by
    rw [isFinBirthDeathRates_iff]
    refine ⟨?_, by simp [twoStateB, Fin.last], by simp [twoStateD], ?_⟩
    · intro x hx; fin_cases x <;> simp_all [twoStateB]
    · intro x hx; fin_cases x <;> simp_all [twoStateD]
  have htS : (0 : ℝ) < 1 / 2 := by norm_num
  have hDisc : IsFinDiscreteBirthDeathRates
      (fun z ↦ (1 / 2 : ℝ) * twoStateB z) (fun z ↦ (1 / 2 : ℝ) * twoStateD z) := by
    refine isFinDiscreteBirthDeathRates_rescale hBD Nat.one_pos htS ?_
    intro x
    fin_cases x <;> norm_num [twoStateB, twoStateD]
  have hP0 : ∀ n : Fin 2, twoStateP n 0 = 1 := by
    intro n; fin_cases n <;> rfl
  have hE_mono : StrictMono twoStateE := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [twoStateE]
  have hDiff : ∀ n x : Fin 2,
      finDiffOp twoStateB twoStateD (twoStateP n) x = twoStateE n * twoStateP n x := by
    intro n x
    fin_cases n <;> fin_cases x <;>
      norm_num [finDiffOp_apply, twoStateB, twoStateD, twoStateP, twoStateE]
  have hdSq_pos : ∀ n : Fin 2, 0 < twoStateDSq n := by
    intro n; fin_cases n <;> norm_num [twoStateDSq]
  have hphi0_one : finPhi0 twoStateB twoStateD 1 ^ 2 = 1 := by
    rw [finPhi0_sq hBD 1]
    simp [finRateRatio_of_lt, twoStateB, twoStateD]
  have hdSq_norm : ∀ n : Fin 2,
      (∑ x : Fin 2, finPhi0 twoStateB twoStateD x ^ 2 * twoStateP n x * twoStateP n x) =
        (twoStateDSq n)⁻¹ := by
    intro n
    rw [Fin.sum_univ_two, finPhi0_zero, hphi0_one]
    fin_cases n <;> norm_num [twoStateP, twoStateDSq]
  have herr := finDiscreteTransition_cpr4d_erratum_counterexample
    (le_refl 1) hBD hP0 hE_mono hDiff hdSq_pos hdSq_norm (1 / 2)
  exact ⟨twoStateB, twoStateD, twoStateP, twoStateE, twoStateDSq, 1 / 2,
    hBD, htS, hDisc, hP0, hE_mono, hDiff, hdSq_pos, hdSq_norm, herr.2.2⟩

/-! ### Section 2: Semi-Infinite Polynomial Propagator and Transition Formulas on `ℕ` -/

/-- Convergent series expansion for the unweighted orthogonal-polynomial sum inside the
semi-infinite quantum transition amplitude `Ψ(x, y; t)` on `ℕ`. -/
theorem natQuantumAmplitude_poly_hasSum {B D : ℕ → ℝ} (hBD : IsNatBirthDeathRates B D)
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {P : ℕ → ℕ → ℝ} {E dSq : ℕ → ℝ}
    (hdSq_nonneg : ∀ n : ℕ, 0 ≤ dSq n)
    (hphiHat : ∀ n x : ℕ, phiHat n x = √(dSq n) * natPhi0 B D x * P n x)
    (t : ℝ) (x y : ℕ) :
    HasSum (fun n : ℕ ↦
      (dSq n : ℂ) * Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) *
        (P n x : ℂ) * (P n y : ℂ))
      (natQuantumAmplitude phiHat E t x y /
        ((natPhi0 B D x : ℂ) * (natPhi0 B D y : ℂ))) := by
  let c : ℂ := (natPhi0 B D x : ℂ) * (natPhi0 B D y : ℂ)
  have hc : c ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (natPhi0_pos hBD x).ne')
    (Complex.ofReal_ne_zero.mpr (natPhi0_pos hBD y).ne')
  have hmul := (natQuantumAmplitude_hasSum phiHat E t x y).mul_left c⁻¹
  rw [inv_mul_eq_div] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  have hprod : (phiHat n x : ℂ) * (phiHat n y : ℂ) =
      c * ((dSq n : ℂ) * (P n x : ℂ) * (P n y : ℂ)) := by
    rw [← Complex.ofReal_mul, hphiHat n x, hphiHat n y]
    have hreal :
        (√(dSq n) * natPhi0 B D x * P n x) * (√(dSq n) * natPhi0 B D y * P n y) =
          natPhi0 B D x * natPhi0 B D y * (dSq n * P n x * P n y) := by
      calc (√(dSq n) * natPhi0 B D x * P n x) * (√(dSq n) * natPhi0 B D y * P n y)
          = natPhi0 B D x * natPhi0 B D y * ((√(dSq n) * √(dSq n)) * P n x * P n y) := by ring
        _ = natPhi0 B D x * natPhi0 B D y * (dSq n * P n x * P n y) := by
          rw [Real.mul_self_sqrt (hdSq_nonneg n)]
    rw [hreal]
    dsimp only [c]
    push_cast
    ring
  exact (calc c⁻¹ * (Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) *
        (phiHat n x : ℂ) * (phiHat n y : ℂ))
      = c⁻¹ * (Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) *
          ((phiHat n x : ℂ) * (phiHat n y : ℂ))) := by ring
    _ = (c⁻¹ * c) * ((dSq n : ℂ) * Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) *
          (P n x : ℂ) * (P n y : ℂ)) := by rw [hprod]; ring
    _ = _ := by rw [inv_mul_cancel₀ hc, one_mul]).symm

/-- Explicit orthogonal-polynomial `tsum` formula for the semi-infinite continuous-time quantum
transition amplitude `Ψ(x, y; t)` on `ℕ`. -/
theorem natQuantumAmplitude_eq_poly {B D : ℕ → ℝ} (hBD : IsNatBirthDeathRates B D)
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {P : ℕ → ℕ → ℝ} {E dSq : ℕ → ℝ}
    (hdSq_nonneg : ∀ n : ℕ, 0 ≤ dSq n)
    (hphiHat : ∀ n x : ℕ, phiHat n x = √(dSq n) * natPhi0 B D x * P n x)
    (t : ℝ) (x y : ℕ) :
    natQuantumAmplitude phiHat E t x y =
      (natPhi0 B D x : ℂ) * (natPhi0 B D y : ℂ) *
        ∑' n : ℕ,
          (dSq n : ℂ) * Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) *
            (P n x : ℂ) * (P n y : ℂ) := by
  rw [(natQuantumAmplitude_poly_hasSum hBD phiHat hdSq_nonneg hphiHat t x y).tsum_eq]
  have hc : (natPhi0 B D x : ℂ) * (natPhi0 B D y : ℂ) ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (natPhi0_pos hBD x).ne')
    (Complex.ofReal_ne_zero.mpr (natPhi0_pos hBD y).ne')
  exact (mul_div_cancel₀ _ hc).symm

/-- Explicit orthogonal-polynomial formula for the semi-infinite quantum branching probability
`‖Ψ(x, y; t)‖²` on `ℕ`. -/
theorem natQuantumAmplitude_norm_sq_eq_poly {B D : ℕ → ℝ} (hBD : IsNatBirthDeathRates B D)
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {P : ℕ → ℕ → ℝ} {E dSq : ℕ → ℝ}
    (hdSq_nonneg : ∀ n : ℕ, 0 ≤ dSq n)
    (hphiHat : ∀ n x : ℕ, phiHat n x = √(dSq n) * natPhi0 B D x * P n x)
    (t : ℝ) (x y : ℕ) :
    ‖natQuantumAmplitude phiHat E t x y‖ ^ 2 =
      natPhi0 B D x ^ 2 * natPhi0 B D y ^ 2 *
        ‖∑' n : ℕ,
          (dSq n : ℂ) * Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) *
            (P n x : ℂ) * (P n y : ℂ)‖ ^ 2 := by
  rw [natQuantumAmplitude_eq_poly hBD phiHat hdSq_nonneg hphiHat t x y,
    norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]

/-- Convergent series expansion for the boundary quantum transition amplitude `Ψ(x, 0; t)` on
`ℕ`. -/
theorem natQuantumAmplitude_zero_right_poly_hasSum {B D : ℕ → ℝ} (hBD : IsNatBirthDeathRates B D)
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {P : ℕ → ℕ → ℝ} {E dSq : ℕ → ℝ}
    (hP0 : ∀ n : ℕ, P n 0 = 1)
    (hdSq_nonneg : ∀ n : ℕ, 0 ≤ dSq n)
    (hphiHat : ∀ n x : ℕ, phiHat n x = √(dSq n) * natPhi0 B D x * P n x)
    (t : ℝ) (x : ℕ) :
    HasSum (fun n : ℕ ↦
      (dSq n : ℂ) * Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) * (P n x : ℂ))
      (natQuantumAmplitude phiHat E t x 0 / (natPhi0 B D x : ℂ)) := by
  have hs := natQuantumAmplitude_poly_hasSum (E := E) hBD phiHat hdSq_nonneg hphiHat t x 0
  rw [natPhi0_zero, Complex.ofReal_one, mul_one] at hs
  exact hs.congr_fun fun n ↦ by simp [hP0 n]

/-- Boundary specialization `Ψ(x, 0; t) = φ₀(x) ∑'_{n : ℕ} d_n² e^{-i E(n) t} P̌_n(x)` at `y = 0`
on `ℕ`. -/
theorem natQuantumAmplitude_zero_right_eq_poly {B D : ℕ → ℝ} (hBD : IsNatBirthDeathRates B D)
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {P : ℕ → ℕ → ℝ} {E dSq : ℕ → ℝ}
    (hP0 : ∀ n : ℕ, P n 0 = 1)
    (hdSq_nonneg : ∀ n : ℕ, 0 ≤ dSq n)
    (hphiHat : ∀ n x : ℕ, phiHat n x = √(dSq n) * natPhi0 B D x * P n x)
    (t : ℝ) (x : ℕ) :
    natQuantumAmplitude phiHat E t x 0 =
      (natPhi0 B D x : ℂ) *
        ∑' n : ℕ,
          (dSq n : ℂ) * Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) * (P n x : ℂ) := by
  rw [(natQuantumAmplitude_zero_right_poly_hasSum hBD phiHat hP0 hdSq_nonneg hphiHat t x).tsum_eq]
  have hx : (natPhi0 B D x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (natPhi0_pos hBD x).ne'
  exact (mul_div_cancel₀ _ hx).symm

/-- Summability of the orthogonal-polynomial series for the semi-infinite classical transition
kernel `𝒫(x, y; t)` when `E n ≥ 0` and `t ≥ 0`. -/
theorem natClassicalTransition_poly_summable {B D : ℕ → ℝ} (hBD : IsNatBirthDeathRates B D)
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {P : ℕ → ℕ → ℝ} {E dSq : ℕ → ℝ}
    (hE : ∀ n : ℕ, 0 ≤ E n)
    (hdSq_nonneg : ∀ n : ℕ, 0 ≤ dSq n)
    (hphiHat : ∀ n x : ℕ, phiHat n x = √(dSq n) * natPhi0 B D x * P n x)
    {t : ℝ} (ht : 0 ≤ t) (x y : ℕ) :
    Summable fun n : ℕ ↦ dSq n * Real.exp (-E n * t) * P n x * P n y := by
  let c : ℝ := natPhi0 B D x * natPhi0 B D y
  have hc : c ≠ 0 := mul_ne_zero (natPhi0_pos hBD x).ne' (natPhi0_pos hBD y).ne'
  refine ((natClassicalTransition_summable phiHat hE ht x y).mul_left c⁻¹).congr fun n ↦ ?_
  rw [hphiHat n x, hphiHat n y]
  calc c⁻¹ * (Real.exp (-E n * t) * (√(dSq n) * natPhi0 B D x * P n x) *
        (√(dSq n) * natPhi0 B D y * P n y))
      = (c⁻¹ * c) * ((√(dSq n) * √(dSq n)) * Real.exp (-E n * t) * P n x * P n y) := by
        dsimp only [c]; ring
    _ = dSq n * Real.exp (-E n * t) * P n x * P n y := by
        rw [inv_mul_cancel₀ hc, one_mul, Real.mul_self_sqrt (hdSq_nonneg n)]

/-- Explicit orthogonal-polynomial `tsum` formula for the semi-infinite classical transition
probability `𝒫(x, y; t)` on `ℕ` for `E n ≥ 0` and `t ≥ 0`. -/
theorem natClassicalTransition_eq_poly {B D : ℕ → ℝ} (hBD : IsSummableNatBirthDeathRates B D)
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {P : ℕ → ℕ → ℝ} {E dSq : ℕ → ℝ}
    (hphi0 : ∀ x : ℕ, phiHat 0 x = natNormConst0 B D * natPhi0 B D x)
    (hE : ∀ n : ℕ, 0 ≤ E n)
    (hdSq_nonneg : ∀ n : ℕ, 0 ≤ dSq n)
    (hphiHat : ∀ n x : ℕ, phiHat n x = √(dSq n) * natPhi0 B D x * P n x)
    {t : ℝ} (ht : 0 ≤ t) (x y : ℕ) :
    natClassicalTransition phiHat E t x y =
      natPhi0 B D x ^ 2 * ∑' n : ℕ, dSq n * Real.exp (-E n * t) * P n x * P n y := by
  have hRates : IsNatBirthDeathRates B D := ((isSummableNatBirthDeathRates_iff B D).mp hBD).1
  have hs := natClassicalTransition_poly_summable hRates phiHat hE hdSq_nonneg hphiHat ht x y
  have htsum :
      (∑' n : ℕ, Real.exp (-E n * t) * phiHat n x * phiHat n y) =
        (natPhi0 B D x * natPhi0 B D y) *
          ∑' n : ℕ, dSq n * Real.exp (-E n * t) * P n x * P n y := by
    have hmul : HasSum (fun n : ℕ ↦ Real.exp (-E n * t) * phiHat n x * phiHat n y)
        ((natPhi0 B D x * natPhi0 B D y) *
          ∑' n : ℕ, dSq n * Real.exp (-E n * t) * P n x * P n y) :=
      (hs.hasSum.mul_left (natPhi0 B D x * natPhi0 B D y)).congr_fun fun n ↦ by
        rw [hphiHat n x, hphiHat n y]
        calc Real.exp (-E n * t) * (√(dSq n) * natPhi0 B D x * P n x) *
              (√(dSq n) * natPhi0 B D y * P n y)
            = (natPhi0 B D x * natPhi0 B D y) *
                ((√(dSq n) * √(dSq n)) * Real.exp (-E n * t) * P n x * P n y) := by ring
          _ = (natPhi0 B D x * natPhi0 B D y) *
                (dSq n * Real.exp (-E n * t) * P n x * P n y) := by
              rw [Real.mul_self_sqrt (hdSq_nonneg n)]
    exact hmul.tsum_eq
  rw [natClassicalTransition_apply, hphi0 x, hphi0 y, htsum]
  have hd0 : natNormConst0 B D ≠ 0 := (natNormConst0_pos hBD).ne'
  have hy0 : natPhi0 B D y ≠ 0 := (natPhi0_pos hRates y).ne'
  calc natNormConst0 B D * natPhi0 B D x * (natNormConst0 B D * natPhi0 B D y)⁻¹ *
        ((natPhi0 B D x * natPhi0 B D y) *
          ∑' n : ℕ, dSq n * Real.exp (-E n * t) * P n x * P n y)
      = natPhi0 B D x ^ 2 *
          ((natNormConst0 B D * (natNormConst0 B D)⁻¹) *
            (natPhi0 B D y * (natPhi0 B D y)⁻¹)) *
          ∑' n : ℕ, dSq n * Real.exp (-E n * t) * P n x * P n y := by
        rw [mul_inv_rev]; ring
    _ = natPhi0 B D x ^ 2 * ∑' n : ℕ, dSq n * Real.exp (-E n * t) * P n x * P n y := by
        rw [mul_inv_cancel₀ hd0, mul_inv_cancel₀ hy0, mul_one, mul_one]

/-- Summability of the boundary polynomial series for `𝒫(x, 0; t)` on `ℕ` when `E n ≥ 0` and
`t ≥ 0`. -/
theorem natClassicalTransition_zero_right_poly_summable {B D : ℕ → ℝ}
    (hBD : IsNatBirthDeathRates B D)
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {P : ℕ → ℕ → ℝ} {E dSq : ℕ → ℝ}
    (hP0 : ∀ n : ℕ, P n 0 = 1)
    (hE : ∀ n : ℕ, 0 ≤ E n)
    (hdSq_nonneg : ∀ n : ℕ, 0 ≤ dSq n)
    (hphiHat : ∀ n x : ℕ, phiHat n x = √(dSq n) * natPhi0 B D x * P n x)
    {t : ℝ} (ht : 0 ≤ t) (x : ℕ) :
    Summable fun n : ℕ ↦ dSq n * Real.exp (-E n * t) * P n x := by
  refine (natClassicalTransition_poly_summable hBD phiHat hE hdSq_nonneg hphiHat ht x 0).congr
    fun n ↦ ?_
  simp [hP0 n]

/-- Boundary specialization `𝒫(x, 0; t) = φ₀(x)² ∑'_{n : ℕ} d_n² e^{-E(n) t} P̌_n(x)` at `y = 0`
on `ℕ` for `E n ≥ 0` and `t ≥ 0`. -/
theorem natClassicalTransition_zero_right_eq_poly {B D : ℕ → ℝ}
    (hBD : IsSummableNatBirthDeathRates B D)
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {P : ℕ → ℕ → ℝ} {E dSq : ℕ → ℝ}
    (hP0 : ∀ n : ℕ, P n 0 = 1)
    (hphi0 : ∀ x : ℕ, phiHat 0 x = natNormConst0 B D * natPhi0 B D x)
    (hE : ∀ n : ℕ, 0 ≤ E n)
    (hdSq_nonneg : ∀ n : ℕ, 0 ≤ dSq n)
    (hphiHat : ∀ n x : ℕ, phiHat n x = √(dSq n) * natPhi0 B D x * P n x)
    {t : ℝ} (ht : 0 ≤ t) (x : ℕ) :
    natClassicalTransition phiHat E t x 0 =
      natPhi0 B D x ^ 2 * ∑' n : ℕ, dSq n * Real.exp (-E n * t) * P n x := by
  rw [natClassicalTransition_eq_poly hBD phiHat hphi0 hE hdSq_nonneg hphiHat ht x 0]
  congr 1
  exact tsum_congr fun n ↦ by simp [hP0 n]

/-! ### Section 3: Exact Quantum Periodicity and Perfect Return -/

private lemma exp_neg_I_mul_scaled_two_pi {a c : ℝ} {k : ℤ} (hca : c * a = (k : ℝ)) (m : ℤ) :
    Complex.exp (-Complex.I * (a : ℂ) * (((m : ℝ) * (c * (2 * Real.pi)) : ℝ) : ℂ)) = 1 := by
  have heq :
      -Complex.I * (a : ℂ) * (((m : ℝ) * (c * (2 * Real.pi)) : ℝ) : ℂ) =
        ((-(k * m) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have hcaC : (c : ℂ) * (a : ℂ) = (k : ℂ) := by exact_mod_cast hca
    push_cast
    linear_combination -((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * hcaC
  rw [heq, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private lemma exp_neg_I_add_scaled_two_pi {a c : ℝ} {k : ℤ} (hca : c * a = (k : ℝ))
    (t : ℝ) (m : ℤ) :
    Complex.exp (-Complex.I * (a : ℂ) * (((t + (m : ℝ) * (c * (2 * Real.pi))) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (a : ℂ) * (t : ℂ)) := by
  have hsplit :
      -Complex.I * (a : ℂ) * (((t + (m : ℝ) * (c * (2 * Real.pi))) : ℝ) : ℂ) =
        -Complex.I * (a : ℂ) * (t : ℂ) +
          (-Complex.I * (a : ℂ) * (((m : ℝ) * (c * (2 * Real.pi)) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, exp_neg_I_mul_scaled_two_pi hca m, mul_one]

/-- General scaled-integer periodicity on `Fin (N + 1)`: whenever `c * ℰ(n)` is an integer for
every mode `n`, `finQuantumAmplitude B D` is periodic with period `c * (2 * π)`. -/
theorem finQuantumAmplitude_periodic_of_mul_int {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {c : ℝ}
    (hInt : ∀ n : Fin (N + 1), ∃ k : ℤ, c * finEigenvalue B D hBD n = (k : ℝ))
    (t : ℝ) (m : ℤ) (x y : Fin (N + 1)) :
    finQuantumAmplitude B D (t + (m : ℝ) * (c * (2 * Real.pi))) x y =
      finQuantumAmplitude B D t x y := by
  rw [finQuantumAmplitude_eq_spectral hBD, finQuantumAmplitude_eq_spectral hBD]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rcases hInt n with ⟨k, hk⟩
  rw [exp_neg_I_add_scaled_two_pi hk t m]

/-- General scaled-integer perfect return on `Fin (N + 1)`: whenever `c * ℰ(n)` is an integer for
every mode `n`, `Ψ(x, y; m * (c * 2π)) = δ_{x,y}` for every `m : ℤ`. -/
theorem finQuantumAmplitude_mul_two_pi_mul_int {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {c : ℝ}
    (hInt : ∀ n : Fin (N + 1), ∃ k : ℤ, c * finEigenvalue B D hBD n = (k : ℝ))
    (m : ℤ) (x y : Fin (N + 1)) :
    finQuantumAmplitude B D ((m : ℝ) * (c * (2 * Real.pi))) x y =
      if x = y then 1 else 0 := by
  rw [finQuantumAmplitude_eq_spectral hBD]
  have h1 :
      (∑ n : Fin (N + 1),
        Complex.exp (-Complex.I * (finEigenvalue B D hBD n : ℂ) *
          (((m : ℝ) * (c * (2 * Real.pi)) : ℝ) : ℂ)) *
          (finPhiHat B D hBD n x : ℂ) * (finPhiHat B D hBD n y : ℂ)) =
      ∑ n : Fin (N + 1),
        ((finPhiHat B D hBD n x * finPhiHat B D hBD n y : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rcases hInt n with ⟨k, hk⟩
    rw [exp_neg_I_mul_scaled_two_pi hk m, one_mul, Complex.ofReal_mul]
  rw [h1, ← Complex.ofReal_sum, finPhiHat_complete hBD x y]
  split_ifs <;> simp

/-- Exact `2π`-periodicity of `finQuantumAmplitude B D` whenever all finite eigenvalues `ℰ(n)` are
integers. -/
theorem finQuantumAmplitude_periodic_of_int {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D)
    (hInt : ∀ n : Fin (N + 1), ∃ k : ℤ, finEigenvalue B D hBD n = (k : ℝ))
    (t : ℝ) (m : ℤ) (x y : Fin (N + 1)) :
    finQuantumAmplitude B D (t + (m : ℝ) * (2 * Real.pi)) x y =
      finQuantumAmplitude B D t x y := by
  have hInt1 : ∀ n : Fin (N + 1), ∃ k : ℤ, (1 : ℝ) * finEigenvalue B D hBD n = (k : ℝ) := by
    intro n; rcases hInt n with ⟨k, hk⟩; exact ⟨k, by rw [one_mul, hk]⟩
  simpa using finQuantumAmplitude_periodic_of_mul_int hBD hInt1 t m x y

/-- Exact perfect return `Ψ(x, y; 2 m π) = δ_{x,y}` on `Fin (N + 1)` whenever all eigenvalues
`ℰ(n)` are integers. -/
theorem finQuantumAmplitude_two_pi_mul_int {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D)
    (hInt : ∀ n : Fin (N + 1), ∃ k : ℤ, finEigenvalue B D hBD n = (k : ℝ))
    (m : ℤ) (x y : Fin (N + 1)) :
    finQuantumAmplitude B D ((m : ℝ) * (2 * Real.pi)) x y =
      if x = y then 1 else 0 := by
  have hInt1 : ∀ n : Fin (N + 1), ∃ k : ℤ, (1 : ℝ) * finEigenvalue B D hBD n = (k : ℝ) := by
    intro n; rcases hInt n with ⟨k, hk⟩; exact ⟨k, by rw [one_mul, hk]⟩
  simpa using finQuantumAmplitude_mul_two_pi_mul_int hBD hInt1 m x y

/-- Exact `2π`-periodicity of the semi-infinite quantum amplitude `natQuantumAmplitude phiHat E`
on `ℕ` whenever all eigenvalues `E n` are integers. -/
theorem natQuantumAmplitude_periodic_of_int
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) {E : ℕ → ℝ}
    (hInt : ∀ n : ℕ, ∃ k : ℤ, E n = (k : ℝ))
    (t : ℝ) (m : ℤ) (x y : ℕ) :
    natQuantumAmplitude phiHat E (t + (m : ℝ) * (2 * Real.pi)) x y =
      natQuantumAmplitude phiHat E t x y := by
  rw [natQuantumAmplitude_eq_spectral, natQuantumAmplitude_eq_spectral]
  refine tsum_congr fun n ↦ ?_
  rcases hInt n with ⟨k, hk⟩
  have hk1 : (1 : ℝ) * E n = (k : ℝ) := by rw [one_mul, hk]
  have hexp := exp_neg_I_add_scaled_two_pi hk1 t m
  rw [one_mul] at hexp
  rw [hexp]

/-- Exact perfect return `Ψ(x, y; 2 m π) = δ_{x,y}` on `ℕ` whenever all eigenvalues `E n` are
integers. -/
theorem natQuantumAmplitude_two_pi_mul_int
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) {E : ℕ → ℝ}
    (hInt : ∀ n : ℕ, ∃ k : ℤ, E n = (k : ℝ))
    (m : ℤ) (x y : ℕ) :
    natQuantumAmplitude phiHat E ((m : ℝ) * (2 * Real.pi)) x y =
      if x = y then 1 else 0 := by
  have hs := natQuantumAmplitude_hasSum phiHat E ((m : ℝ) * (2 * Real.pi)) x y
  have hcomp : HasSum (fun n : ℕ ↦
      Complex.exp (-Complex.I * (E n : ℂ) * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) *
        (phiHat n x : ℂ) * (phiHat n y : ℂ))
      (if x = y then 1 else 0) :=
    (nat_eigenKet_completeness_entry phiHat x y).congr_fun fun n ↦ by
      rcases hInt n with ⟨k, hk⟩
      have hk1 : (1 : ℝ) * E n = (k : ℝ) := by rw [one_mul, hk]
      have hexp := exp_neg_I_mul_scaled_two_pi hk1 m
      rw [one_mul] at hexp
      rw [inner_vertexKet_eigenKet, inner_eigenKet_vertexKet, hexp, one_mul]
  exact hs.unique hcomp

/-- Exact `π`-periodicity of `finQuantumAmplitude B D` whenever all finite eigenvalues `ℰ(n)` are
even integers. -/
theorem finQuantumAmplitude_pi_periodic_of_even {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D)
    (hEven : ∀ n : Fin (N + 1), ∃ k : ℤ, finEigenvalue B D hBD n = 2 * (k : ℝ))
    (t : ℝ) (m : ℤ) (x y : Fin (N + 1)) :
    finQuantumAmplitude B D (t + (m : ℝ) * Real.pi) x y =
      finQuantumAmplitude B D t x y := by
  have hHalf : ∀ n : Fin (N + 1), ∃ k : ℤ, (1 / 2 : ℝ) * finEigenvalue B D hBD n = (k : ℝ) := by
    intro n; rcases hEven n with ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩
  have h := finQuantumAmplitude_periodic_of_mul_int hBD hHalf t m x y
  rwa [show (1 / 2 : ℝ) * (2 * Real.pi) = Real.pi by ring] at h

/-- Exact perfect return `Ψ(x, y; m π) = δ_{x,y}` at integer multiples of `π` whenever all finite
eigenvalues `ℰ(n)` are even integers. -/
theorem finQuantumAmplitude_pi_mul_int_of_even {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D)
    (hEven : ∀ n : Fin (N + 1), ∃ k : ℤ, finEigenvalue B D hBD n = 2 * (k : ℝ))
    (m : ℤ) (x y : Fin (N + 1)) :
    finQuantumAmplitude B D ((m : ℝ) * Real.pi) x y =
      if x = y then 1 else 0 := by
  have hHalf : ∀ n : Fin (N + 1), ∃ k : ℤ, (1 / 2 : ℝ) * finEigenvalue B D hBD n = (k : ℝ) := by
    intro n; rcases hEven n with ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩
  have h := finQuantumAmplitude_mul_two_pi_mul_int hBD hHalf m x y
  rwa [show (1 / 2 : ℝ) * (2 * Real.pi) = Real.pi by ring] at h

/-- Unit-fraction characterization of the admissible `q`-parameter range `0 < q < 1`: for `k : ℕ`,
`0 < 1 / k < 1` holds if and only if `2 ≤ k`. -/
theorem q_inv_nat_in_unit_interval_iff {k : ℕ} :
    (0 < (1 / (k : ℝ)) ∧ (1 / (k : ℝ)) < 1) ↔ 2 ≤ k := by
  refine ⟨fun ⟨hpos, hlt⟩ ↦ ?_, fun hk ↦ ?_⟩
  · rcases k with _ | _ | m
    · norm_num at hpos
    · norm_num at hlt
    · omega
  · have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
    exact ⟨by positivity, div_lt_one (by positivity) |>.mpr hk1⟩

private lemma q_inv_pow_eq_natCast_pow {q : ℝ} {k : ℕ} (hk : 2 ≤ k) (hq : q = 1 / (k : ℝ))
    (m : ℕ) :
    (q ^ m)⁻¹ = (k : ℝ) ^ m := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_two hk)
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← mul_pow, hq, one_div_mul_cancel hk_pos.ne', one_pow]

/-- Exact `2π`-periodicity for finite `q`-polynomial spectra `ℰ(n) = q⁻ⁿ - 1` when `q = 1 / k`
with `2 ≤ k`. -/
theorem finQuantumAmplitude_q_inv_sub_one_periodic {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {q : ℝ} {k : ℕ} (hk : 2 ≤ k) (hq : q = 1 / (k : ℝ))
    (hEig : ∀ n : Fin (N + 1), finEigenvalue B D hBD n = (q ^ n.1)⁻¹ - 1)
    (t : ℝ) (m : ℤ) (x y : Fin (N + 1)) :
    finQuantumAmplitude B D (t + (m : ℝ) * (2 * Real.pi)) x y =
      finQuantumAmplitude B D t x y := by
  refine finQuantumAmplitude_periodic_of_int hBD (fun n ↦ ?_) t m x y
  refine ⟨(k : ℤ) ^ n.1 - 1, ?_⟩
  rw [hEig n, q_inv_pow_eq_natCast_pow hk hq n.1]
  push_cast
  rfl

/-- Exact perfect return `Ψ(x, y; 2 m π) = δ_{x,y}` for finite `q`-polynomial spectra
`ℰ(n) = q⁻ⁿ - 1` when `q = 1 / k` with `2 ≤ k`. -/
theorem finQuantumAmplitude_q_inv_sub_one_two_pi_mul_int {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {q : ℝ} {k : ℕ} (hk : 2 ≤ k) (hq : q = 1 / (k : ℝ))
    (hEig : ∀ n : Fin (N + 1), finEigenvalue B D hBD n = (q ^ n.1)⁻¹ - 1)
    (m : ℤ) (x y : Fin (N + 1)) :
    finQuantumAmplitude B D ((m : ℝ) * (2 * Real.pi)) x y =
      if x = y then 1 else 0 := by
  refine finQuantumAmplitude_two_pi_mul_int hBD (fun n ↦ ?_) m x y
  refine ⟨(k : ℤ) ^ n.1 - 1, ?_⟩
  rw [hEig n, q_inv_pow_eq_natCast_pow hk hq n.1]
  push_cast
  rfl

private lemma q_inv_pow_mul_one_sub_q_pow {N : ℕ} {q : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hq : q = 1 / (k : ℝ)) (n : Fin (N + 1)) :
    (q ^ N)⁻¹ * (1 - q ^ n.1) = (((k : ℤ) ^ N - (k : ℤ) ^ (N - n.1) : ℤ) : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn : n.1 ≤ N := Nat.le_of_lt_succ n.2
  have hsplit : (k : ℝ) ^ N = (k : ℝ) ^ (N - n.1) * (k : ℝ) ^ n.1 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  rw [q_inv_pow_eq_natCast_pow hk hq N, hq, one_div, inv_pow]
  calc (k : ℝ) ^ N * (1 - ((k : ℝ) ^ n.1)⁻¹)
      = (k : ℝ) ^ N - (k : ℝ) ^ (N - n.1) * ((k : ℝ) ^ n.1 * ((k : ℝ) ^ n.1)⁻¹) := by
        rw [hsplit]; ring
    _ = (k : ℝ) ^ N - (k : ℝ) ^ (N - n.1) := by
        rw [mul_inv_cancel₀ (pow_ne_zero n.1 hk_ne), mul_one]
    _ = (((k : ℤ) ^ N - (k : ℤ) ^ (N - n.1) : ℤ) : ℝ) := by push_cast; rfl

/-- Exact `(q ^ N)⁻¹ * (2 * π)` periodicity of the unscaled finite quantum amplitude for spectra
`ℰ(n) = 1 - q^n` when `q = 1 / k` (`2 ≤ k`). -/
theorem finQuantumAmplitude_one_sub_q_pow_unscaled_periodic {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {q : ℝ} {k : ℕ} (hk : 2 ≤ k) (hq : q = 1 / (k : ℝ))
    (hEig : ∀ n : Fin (N + 1), finEigenvalue B D hBD n = 1 - q ^ n.1)
    (t : ℝ) (m : ℤ) (x y : Fin (N + 1)) :
    finQuantumAmplitude B D (t + (m : ℝ) * ((q ^ N)⁻¹ * (2 * Real.pi))) x y =
      finQuantumAmplitude B D t x y :=
  finQuantumAmplitude_periodic_of_mul_int hBD
    (fun n ↦ ⟨(k : ℤ) ^ N - (k : ℤ) ^ (N - n.1), by
      rw [hEig n]; exact q_inv_pow_mul_one_sub_q_pow hk hq n⟩)
    t m x y

/-- Exact perfect return `Ψ(x, y; m * (q⁻ᴺ 2π)) = δ_{x,y}` of the unscaled finite quantum
amplitude for spectra `ℰ(n) = 1 - q^n` when `q = 1 / k` (`2 ≤ k`). -/
theorem finQuantumAmplitude_one_sub_q_pow_unscaled_return {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {q : ℝ} {k : ℕ} (hk : 2 ≤ k) (hq : q = 1 / (k : ℝ))
    (hEig : ∀ n : Fin (N + 1), finEigenvalue B D hBD n = 1 - q ^ n.1)
    (m : ℤ) (x y : Fin (N + 1)) :
    finQuantumAmplitude B D ((m : ℝ) * ((q ^ N)⁻¹ * (2 * Real.pi))) x y =
      if x = y then 1 else 0 :=
  finQuantumAmplitude_mul_two_pi_mul_int hBD
    (fun n ↦ ⟨(k : ℤ) ^ N - (k : ℤ) ^ (N - n.1), by
      rw [hEig n]; exact q_inv_pow_mul_one_sub_q_pow hk hq n⟩)
    m x y

/-- Periodicity and rescaling theorem for finite spectra `ℰ(n) = 1 - q^n` at `q = 1 / k`
(`2 ≤ k`): (a) the unscaled process has period `(q ^ N)⁻¹ * (2 * π) = k^N * (2 * π)` with perfect
return at integer multiples; and (b) rescaling `(B, D)` by `(q ^ N)⁻¹` yields integer eigenvalues
`k^N - k^{N - n}` and exact `2π`-periodicity with perfect return. -/
theorem finQuantumAmplitude_one_sub_q_pow_periodic {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {q : ℝ} {k : ℕ} (hk : 2 ≤ k) (hq : q = 1 / (k : ℝ))
    (hEig : ∀ n : Fin (N + 1), finEigenvalue B D hBD n = 1 - q ^ n.1) :
    (q ^ N)⁻¹ * (2 * Real.pi) = (k : ℝ) ^ N * (2 * Real.pi) ∧
      (∀ (t : ℝ) (m : ℤ) (x y : Fin (N + 1)),
        finQuantumAmplitude B D (t + (m : ℝ) * ((q ^ N)⁻¹ * (2 * Real.pi))) x y =
          finQuantumAmplitude B D t x y) ∧
      (∀ (m : ℤ) (x y : Fin (N + 1)),
        finQuantumAmplitude B D ((m : ℝ) * ((q ^ N)⁻¹ * (2 * Real.pi))) x y =
          if x = y then 1 else 0) ∧
      ∃ hBD' : IsFinBirthDeathRates
          (fun z ↦ (q ^ N)⁻¹ * B z) (fun z ↦ (q ^ N)⁻¹ * D z),
        (∀ n : Fin (N + 1), ∃ j : ℤ,
          finEigenvalue (fun z ↦ (q ^ N)⁻¹ * B z) (fun z ↦ (q ^ N)⁻¹ * D z) hBD' n = (j : ℝ)) ∧
        (∀ (t : ℝ) (m : ℤ) (x y : Fin (N + 1)),
          finQuantumAmplitude (fun z ↦ (q ^ N)⁻¹ * B z) (fun z ↦ (q ^ N)⁻¹ * D z)
            (t + (m : ℝ) * (2 * Real.pi)) x y =
          finQuantumAmplitude (fun z ↦ (q ^ N)⁻¹ * B z) (fun z ↦ (q ^ N)⁻¹ * D z) t x y) ∧
        (∀ (m : ℤ) (x y : Fin (N + 1)),
          finQuantumAmplitude (fun z ↦ (q ^ N)⁻¹ * B z) (fun z ↦ (q ^ N)⁻¹ * D z)
            ((m : ℝ) * (2 * Real.pi)) x y =
          if x = y then 1 else 0) := by
  have hq_pos : 0 < q := (q_inv_nat_in_unit_interval_iff.mpr hk).1 |> fun h ↦ hq ▸ h
  have hqN_pos : 0 < (q ^ N)⁻¹ := inv_pos.mpr (pow_pos hq_pos N)
  let hBD' := hBD.const_mul hqN_pos
  have hInt' : ∀ n : Fin (N + 1), ∃ j : ℤ,
      finEigenvalue (fun z ↦ (q ^ N)⁻¹ * B z) (fun z ↦ (q ^ N)⁻¹ * D z) hBD' n = (j : ℝ) :=
    fun n ↦ ⟨(k : ℤ) ^ N - (k : ℤ) ^ (N - n.1), by
      rw [finEigenvalue_rescale hBD hqN_pos n, hEig n]
      exact q_inv_pow_mul_one_sub_q_pow hk hq n⟩
  exact ⟨by rw [q_inv_pow_eq_natCast_pow hk hq N],
    finQuantumAmplitude_one_sub_q_pow_unscaled_periodic hBD hk hq hEig,
    finQuantumAmplitude_one_sub_q_pow_unscaled_return hBD hk hq hEig,
    hBD', hInt',
    finQuantumAmplitude_periodic_of_int hBD' hInt',
    finQuantumAmplitude_two_pi_mul_int hBD' hInt'⟩

/-- Discrete-time periodicity under timescale rescaling `b = t_S B`, `d = t_S D`: if the
continuous-time quantum amplitude has period `T_c` and `L = T_c / t_S` is a natural number, then
the rescaled discrete-time quantum amplitude is `L`-periodic in the step count `ℓ`. -/
theorem finDiscreteQuantumAmplitude_rescale_periodic {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {tS Tc : ℝ} (htS : 0 < tS) {L : ℕ}
    (hL : (L : ℝ) = Tc / tS) {x y : Fin (N + 1)}
    (hper : ∀ t : ℝ, finQuantumAmplitude B D (t + Tc) x y = finQuantumAmplitude B D t x y)
    (ℓ : ℕ) :
    finDiscreteQuantumAmplitude (fun z ↦ tS * B z) (fun z ↦ tS * D z) (ℓ + L) x y =
      finDiscreteQuantumAmplitude (fun z ↦ tS * B z) (fun z ↦ tS * D z) ℓ x y := by
  rw [finDiscreteQuantumAmplitude_rescale_eq hBD htS (ℓ + L) x y,
    finDiscreteQuantumAmplitude_rescale_eq hBD htS ℓ x y]
  have hstep : tS * ((ℓ + L : ℕ) : ℝ) = tS * (ℓ : ℝ) + Tc := by
    rw [Nat.cast_add, mul_add, hL, mul_div_cancel₀ Tc htS.ne']
  rw [hstep, hper]

end Papers.arxiv_2212_10710
