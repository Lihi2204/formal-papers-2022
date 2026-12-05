module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Choon-Lin Ho, Pinaki Roy, "Zero energy
   states of Dirac equation in $(2+1)$-dimensional curved spacetime", arXiv:2206.14005 (v1),
   https://arxiv.org/abs/2206.14005, DOI: https://doi.org/10.1142/S0217732322502340. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2206_14005.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Zero-Energy States, Degeneracy, and Cauchy-Hypersurface Normalization

This module formalizes the zero-energy eigensystem, admissibility and non-normalizability of the
real branch, periodic-boundary mode quantization and exact spinor degeneracy, general probability
density and Cauchy-hypersurface normalization, and the two source counterexamples (spinor branch
degeneracy and literal spatial metric determinant) for the $(2+1)$-dimensional curved-spacetime
Dirac model.

## Main declarations

* `Papers.arxiv_2206_14005.reduced1DOp_zeroEnergy_eq_iff`: matrix ODE equivalence for `E = 0`
  with scalar coupling `V(x) = k_v Ω(x)`.
* `Papers.arxiv_2206_14005.zeroEnergyEigval_sq`,
  `Papers.arxiv_2206_14005.zeroEnergyEigval_eq_mul_I`,
  `Papers.arxiv_2206_14005.zeroEnergyMatrix_mulVec_zeroEnergySpinor`,
  `Papers.arxiv_2206_14005.zeroEnergyMatrix_mulVec_zeroEnergySpinorAlt`,
  `Papers.arxiv_2206_14005.zeroEnergySpinorAlt_eq_smul_zeroEnergySpinor`,
  `Papers.arxiv_2206_14005.zeroEnergySpinorAlt_ne_zero`: eigenvalue identity,
  pure-imaginary/zero form, and eigenvector equations for `χ_σ` and `zeroEnergySpinorAlt`.
* `Papers.arxiv_2206_14005.hasDerivAt_zeroEnergySpatialFactor`,
  `Papers.arxiv_2206_14005.reduced1DOp_zeroEnergyState_eq_zero`,
  `Papers.arxiv_2206_14005.reduced1DOp_zeroEnergyStateAlt_eq_zero`: spatial factor derivative
  and zero-energy reduced 1D equation solutions for `χ_σ` and `zeroEnergySpinorAlt`.
* `Papers.arxiv_2206_14005.zeroEnergySpatialFactor_norm_pureImag`,
  `Papers.arxiv_2206_14005.zeroEnergySpatialFactor_normSq_pureImag`,
  `Papers.arxiv_2206_14005.not_integrable_realBranch_spatialNorm`: unit modulus on the
  pure-imaginary/zero branch and non-integrability on the real branch.
* `Papers.arxiv_2206_14005.admissible_momentum_iff`,
  `Papers.arxiv_2206_14005.admissible_momentum_massless_iff`,
  `Papers.arxiv_2206_14005.periodic_mode_bound_iff`,
  `Papers.arxiv_2206_14005.periodic_mode_card_eq`,
  `Papers.arxiv_2206_14005.isEmpty_zeroEnergyModeIndex_of_sq_lt`: momentum admissibility bounds,
  empty index regime (`k_v² < M²`), and periodic mode counts.
* `Papers.arxiv_2206_14005.zeroEnergySpinor_linearIndependent_of_strict`,
  `Papers.arxiv_2206_14005.zeroEnergyState_family_linearIndependent`,
  `Papers.arxiv_2206_14005.total_spinor_degeneracy_eq`,
  `Papers.arxiv_2206_14005.degeneracy_formula_counterexample`: linear independence of
  zero-energy wavefunctions, exact spinor-branch degeneracy, and counterexample to the paper's
  omitted factor of `2`.
* `Papers.arxiv_2206_14005.zeroEnergySpinor_normSq`,
  `Papers.arxiv_2206_14005.zeroEnergySpinorAlt_normSq`,
  `Papers.arxiv_2206_14005.probDensityComplex_eq_inv_mul_normSq`,
  `Papers.arxiv_2206_14005.probDensity_eq_inv_mul_normSq`,
  `Papers.arxiv_2206_14005.probDensity_zeroEnergyState`,
  `Papers.arxiv_2206_14005.spatialMetricMatrix_det_eq`,
  `Papers.arxiv_2206_14005.normalizationConst_pos`,
  `Papers.arxiv_2206_14005.cauchyNormSq_zeroEnergyState`,
  `Papers.arxiv_2206_14005.probDensity_normalized_eq`,
  `Papers.arxiv_2206_14005.scaledProbDensity_normalized_eq`,
  `Papers.arxiv_2206_14005.integral_scaledProbDensity_eq_one`: general density and Cauchy
  normalization formulas.
* `Papers.arxiv_2206_14005.literal_spatialMetric_eq_pullback_false`,
  `Papers.arxiv_2206_14005.literal_g2_cauchyNorm_ne_one`: counterexample showing that the
  literal `g_ij = diag(-Ω(x), -1)` / `g₂ = Ω(x)` yields Cauchy norm strictly below `1`.

## Source correspondence

* `HR_DCST_6.28__arXiv.tex` (`arXiv:2206.14005v1`), Section 3:
  - Eqs. (16)–(21): zero-energy differential system, eigenvalues `λ_σ`, spinors `χ_σ`, and
    spatial factors `φ_σ(x)`.
  - Admissibility interval `|k_y| ≤ √(k_v² - M²)`, periodic quantization `k_y L = 2 π m`, and
    corrected total degeneracy.
  - Eqs. (22)–(25): general probability density `ρ(x)`, Cauchy-hypersurface normalization
    `⟨Ψ_σ | Ψ_σ⟩ = 1`, scaled density `P(x)`, and spatial-metric discrepancy repair for
    `g₂ = Ω(x)`.
-/

public section

noncomputable section

open Matrix MeasureTheory Set

namespace Papers.arxiv_2206_14005

/-! ### 1. Pauli Helpers and Zero-Energy Matrix Differential System -/

private lemma sigma1_mul_sigma1 : sigma1 * sigma1 = 1 := by
  rw [sigma1_def, TauCeti.pauli_mul_self]
  have hdot : (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [hdot]
  simp

private lemma sigma3_mul_sigma3 : sigma3 * sigma3 = 1 := by
  rw [sigma3_def, TauCeti.pauli_mul_self]
  have hdot : (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ Pi.single 2 1 = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [hdot]
  simp

private lemma sigma1_mul_sigma2 : sigma1 * sigma2 = Complex.I • sigma3 := by
  rw [sigma1_def, sigma2_def, sigma3_def, TauCeti.pauli_mul_pauli]
  have hdot : (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ Pi.single 1 1 = 0 := by
    simp [dotProduct, Fin.sum_univ_three]
  have hcross : (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) ⨯₃ Pi.single 1 1 = Pi.single 2 1 := by
    ext i
    fin_cases i <;> simp [crossProduct]
  rw [hdot, hcross]
  simp

private lemma sigma1_mul_sigma3 : sigma1 * sigma3 = (-Complex.I) • sigma2 := by
  rw [sigma1_def, sigma3_def, sigma2_def, TauCeti.pauli_mul_pauli]
  have hdot : (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ Pi.single 2 1 = 0 := by
    simp [dotProduct, Fin.sum_univ_three]
  have hcross : (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) ⨯₃ Pi.single 2 1 = -(Pi.single 1 1) := by
    ext i
    fin_cases i <;> simp [crossProduct]
  rw [hdot, hcross, map_neg]
  simp

private lemma sigma1_eq_matrix : sigma1 = !![(0 : ℂ), 1; 1, 0] := by
  rw [sigma1_def, TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma sigma2_eq_matrix : sigma2 = !![(0 : ℂ), -Complex.I; Complex.I, 0] := by
  rw [sigma2_def, TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma sigma3_eq_matrix : sigma3 = !![(1 : ℂ), 0; 0, -1] := by
  rw [sigma3_def, TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Equivalence between the zero-energy reduced one-dimensional Dirac equation with potential
`V(x) = k_v Ω(x)` and the first-order matrix differential equation
`ψ'(x) = -Ω(x) (σ₃ k_y + σ₂ M + i σ₁ k_v) ψ(x)`. -/
theorem reduced1DOp_zeroEnergy_eq_iff (Ω : ℝ → ℝ) (M ky kv : ℝ)
    (ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    reduced1DOp Ω (fun y ↦ kv * Ω y) M 0 ky ψ x = 0 ↔
      deriv ψ x = -((Ω x : ℂ) • (zeroEnergyMatrix ky M kv).mulVec (ψ x)) := by
  rw [reduced1DOp_def, zeroEnergyMatrix_def]
  constructor
  · intro h
    have hmul := congrArg (fun v ↦ (Complex.I • sigma1).mulVec v) h
    simp only [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_sub,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, smul_mul_assoc,
      sigma1_mul_sigma1, sigma1_mul_sigma2, sigma1_mul_sigma3,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, neg_mul, mul_neg,
      Complex.I_mul_I, neg_neg, one_smul] at hmul
    have hsum : deriv ψ x +
        (Ω x : ℂ) • ((ky : ℂ) • sigma3 + (M : ℂ) • sigma2 +
          (Complex.I * (kv : ℂ)) • sigma1).mulVec (ψ x) = 0 := by
      rw [← hmul]
      ext i
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, sub_zero]
      ring
    exact eq_neg_of_add_eq_zero_left hsum
  · intro h
    rw [h]
    simp_rw [Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, sigma1_mul_sigma1, sigma1_mul_sigma2,
      sigma1_mul_sigma3, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, Complex.ofReal_mul, sub_zero]
    ring_nf
    simp [Complex.I_sq]
    ring

/-- The square of `zeroEnergyEigval ky M kv σ` equals `k_y² + M² - k_v²` in `ℂ` whenever
`σ² = 1`. -/
theorem zeroEnergyEigval_sq {ky M kv σ : ℝ} (hσ : σ ^ 2 = 1) :
    zeroEnergyEigval ky M kv σ ^ 2 = ((ky ^ 2 + M ^ 2 - kv ^ 2 : ℝ) : ℂ) := by
  rw [zeroEnergyEigval_def]
  split_ifs with h
  · rw [← Complex.ofReal_pow, mul_pow, hσ, one_mul, Real.sq_sqrt h]
  · have h' : 0 ≤ kv ^ 2 - ky ^ 2 - M ^ 2 := by linarith
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, mul_pow, hσ, one_mul,
      Real.sq_sqrt h']
    push_cast
    ring

/-- The spinor `χ_σ` is an eigenvector of `σ₃ k_y + σ₂ M + i σ₁ k_v` with eigenvalue `λ_σ`
whenever `M ≠ k_v` and `σ² = 1`. -/
theorem zeroEnergyMatrix_mulVec_zeroEnergySpinor {ky M kv σ : ℝ}
    (hM : M ≠ kv) (hσ : σ ^ 2 = 1) :
    (zeroEnergyMatrix ky M kv).mulVec (zeroEnergySpinor ky M kv σ) =
      zeroEnergyEigval ky M kv σ • zeroEnergySpinor ky M kv σ := by
  have hMk : (M : ℂ) - kv ≠ 0 := by
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hM)
  have hsq : zeroEnergyEigval ky M kv σ ^ 2 = ((ky ^ 2 + M ^ 2 - kv ^ 2 : ℝ) : ℂ) :=
    zeroEnergyEigval_sq hσ
  rw [zeroEnergyMatrix_def]
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sigma1_eq_matrix, sigma2_eq_matrix, sigma3_eq_matrix]
    field_simp [hMk]
    simp [Complex.I_sq]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sigma1_eq_matrix, sigma2_eq_matrix, sigma3_eq_matrix]
    field_simp [hMk]
    push_cast at hsq
    linear_combination -hsq

/-- The polynomial-entry spinor `zeroEnergySpinorAlt` is an eigenvector of
`σ₃ k_y + σ₂ M + i σ₁ k_v` with eigenvalue `λ_σ` whenever `σ² = 1`, without `M ≠ k_v`. -/
theorem zeroEnergyMatrix_mulVec_zeroEnergySpinorAlt {ky M kv σ : ℝ} (hσ : σ ^ 2 = 1) :
    (zeroEnergyMatrix ky M kv).mulVec (zeroEnergySpinorAlt ky M kv σ) =
      zeroEnergyEigval ky M kv σ • zeroEnergySpinorAlt ky M kv σ := by
  have hsq := zeroEnergyEigval_sq (ky := ky) (M := M) (kv := kv) hσ
  rw [zeroEnergyMatrix_def]
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sigma1_eq_matrix, sigma2_eq_matrix, sigma3_eq_matrix]
    ring_nf
    rw [Complex.I_sq]
    push_cast at hsq
    linear_combination -hsq
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sigma1_eq_matrix, sigma2_eq_matrix, sigma3_eq_matrix]
    ring

/-- For `M ≠ k_v` and `σ² = 1`, `zeroEnergySpinorAlt` is `(λ_σ + k_y)` times `zeroEnergySpinor`. -/
theorem zeroEnergySpinorAlt_eq_smul_zeroEnergySpinor {ky M kv σ : ℝ}
    (hM : M ≠ kv) (hσ : σ ^ 2 = 1) :
    zeroEnergySpinorAlt ky M kv σ =
      (zeroEnergyEigval ky M kv σ + (ky : ℂ)) • zeroEnergySpinor ky M kv σ := by
  have hMk : (M : ℂ) - kv ≠ 0 := by
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hM)
  have hsq := zeroEnergyEigval_sq (ky := ky) (M := M) (kv := kv) hσ
  ext i
  fin_cases i
  · simp
  · simp
    field_simp [hMk]
    push_cast at hsq
    linear_combination -hsq

/-- The polynomial-entry spinor `zeroEnergySpinorAlt` is nonzero whenever `k_y² + M² ≤ k_v²` and
`M + k_v ≠ 0`. -/
theorem zeroEnergySpinorAlt_ne_zero {ky M kv σ : ℝ}
    (hκ : ky ^ 2 + M ^ 2 ≤ kv ^ 2) (hMk : M + kv ≠ 0) :
    zeroEnergySpinorAlt ky M kv σ ≠ 0 := by
  intro h0
  have hnorm : 0 < ∑ i : Fin 2, ‖zeroEnergySpinorAlt ky M kv σ i‖ ^ 2 := by
    rw [Fin.sum_univ_two, zeroEnergySpinorAlt_zero, zeroEnergySpinorAlt_one,
      zeroEnergyEigval_def, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      map_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal, ← sq]
    split_ifs with h
    · have hzero : ky ^ 2 + M ^ 2 - kv ^ 2 = 0 := le_antisymm (sub_nonpos.mpr hκ) h
      simp only [hzero, Real.sqrt_zero, mul_zero, Complex.ofReal_zero, zero_add,
        Complex.normSq_ofReal, ← sq]
      linarith [sq_nonneg ky, sq_pos_of_ne_zero hMk]
    · have hval : Complex.I * ((σ * Real.sqrt (kv ^ 2 - ky ^ 2 - M ^ 2) : ℝ) : ℂ) + (ky : ℂ) =
          (ky : ℝ) + (σ * Real.sqrt (kv ^ 2 - ky ^ 2 - M ^ 2) : ℝ) * Complex.I := by
        push_cast; ring
      rw [hval, Complex.normSq_add_mul_I]
      linarith [sq_nonneg ky, sq_nonneg (σ * Real.sqrt (kv ^ 2 - ky ^ 2 - M ^ 2)),
        sq_pos_of_ne_zero hMk]
  simp [h0] at hnorm

/-- Derivative of the spatial exponential factor `φ_σ(x) = exp(-λ_σ ∫₀ˣ Ω(s) ds)` for a
continuous conformal factor `Ω`. -/
theorem hasDerivAt_zeroEnergySpatialFactor {Ω : ℝ → ℝ} (hΩ : Continuous Ω)
    (ky M kv σ x : ℝ) :
    HasDerivAt (zeroEnergySpatialFactor Ω ky M kv σ)
      (-zeroEnergyEigval ky M kv σ * (Ω x : ℂ) *
        zeroEnergySpatialFactor Ω ky M kv σ x) x := by
  have hI : HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..y, Ω s) (Ω x) x :=
    intervalIntegral.integral_hasDerivAt_right (hΩ.intervalIntegrable 0 x)
      hΩ.stronglyMeasurable.stronglyMeasurableAtFilter hΩ.continuousAt
  have hexp := (hI.ofReal_comp.const_mul (-zeroEnergyEigval ky M kv σ)).cexp
  have hfun : zeroEnergySpatialFactor Ω ky M kv σ =
      fun y ↦ Complex.exp (-zeroEnergyEigval ky M kv σ * ((∫ s in (0 : ℝ)..y, Ω s : ℝ) : ℂ)) :=
    funext (zeroEnergySpatialFactor_apply Ω ky M kv σ)
  rw [zeroEnergySpatialFactor_apply, hfun]
  convert hexp using 1
  ring

/-- The product `ψ(x) = φ_σ(x) χ_σ` solves the zero-energy reduced one-dimensional Dirac
equation for `V(x) = k_v Ω(x)` whenever `Ω` is continuous, `M ≠ k_v`, and `σ² = 1`. -/
theorem reduced1DOp_zeroEnergyState_eq_zero {Ω : ℝ → ℝ} (hΩ : Continuous Ω)
    {ky M kv σ : ℝ} (hM : M ≠ kv) (hσ : σ ^ 2 = 1) (x : ℝ) :
    reduced1DOp Ω (fun y ↦ kv * Ω y) M 0 ky
      (fun y ↦ zeroEnergySpatialFactor Ω ky M kv σ y •
        zeroEnergySpinor ky M kv σ) x = 0 := by
  rw [reduced1DOp_zeroEnergy_eq_iff]
  have hd : HasDerivAt
      (fun y ↦ zeroEnergySpatialFactor Ω ky M kv σ y • zeroEnergySpinor ky M kv σ)
      ((-zeroEnergyEigval ky M kv σ * (Ω x : ℂ) *
        zeroEnergySpatialFactor Ω ky M kv σ x) • zeroEnergySpinor ky M kv σ) x :=
    (hasDerivAt_zeroEnergySpatialFactor hΩ ky M kv σ x).smul_const _
  rw [hd.deriv, Matrix.mulVec_smul, zeroEnergyMatrix_mulVec_zeroEnergySpinor hM hσ,
    smul_smul, smul_smul, ← neg_smul]
  congr 1
  ring

/-- The product `ψ(x) = φ_σ(x) zeroEnergySpinorAlt` solves the zero-energy reduced 1D Dirac
equation for `V(x) = k_v Ω(x)` whenever `Ω` is continuous and `σ² = 1`, without `M ≠ k_v`. -/
theorem reduced1DOp_zeroEnergyStateAlt_eq_zero {Ω : ℝ → ℝ} (hΩ : Continuous Ω)
    {ky M kv σ : ℝ} (hσ : σ ^ 2 = 1) (x : ℝ) :
    reduced1DOp Ω (fun y ↦ kv * Ω y) M 0 ky
      (fun y ↦ zeroEnergySpatialFactor Ω ky M kv σ y •
        zeroEnergySpinorAlt ky M kv σ) x = 0 := by
  rw [reduced1DOp_zeroEnergy_eq_iff]
  have hd : HasDerivAt
      (fun y ↦ zeroEnergySpatialFactor Ω ky M kv σ y • zeroEnergySpinorAlt ky M kv σ)
      ((-zeroEnergyEigval ky M kv σ * (Ω x : ℂ) *
        zeroEnergySpatialFactor Ω ky M kv σ x) • zeroEnergySpinorAlt ky M kv σ) x :=
    (hasDerivAt_zeroEnergySpatialFactor hΩ ky M kv σ x).smul_const _
  rw [hd.deriv, Matrix.mulVec_smul, zeroEnergyMatrix_mulVec_zeroEnergySpinorAlt hσ,
    smul_smul, smul_smul, ← neg_smul]
  congr 1
  ring

/-! ### 2. Admissibility and Non-Normalizability of the Real Branch -/

/-- On the admissible region `k_y² + M² ≤ k_v²`, the spatial factor `φ_σ(x)` has unit complex
norm for all `x ∈ ℝ`. -/
theorem zeroEnergySpatialFactor_norm_pureImag {Ω : ℝ → ℝ} {ky M kv : ℝ}
    (hκ : ky ^ 2 + M ^ 2 ≤ kv ^ 2) (σ x : ℝ) :
    ‖zeroEnergySpatialFactor Ω ky M kv σ x‖ = 1 := by
  rw [zeroEnergySpatialFactor_apply, Complex.norm_exp, zeroEnergyEigval_def]
  split_ifs with h
  · have hzero : ky ^ 2 + M ^ 2 - kv ^ 2 = 0 := le_antisymm (sub_nonpos.mpr hκ) h
    simp [hzero]
  · have hre :
        (-(Complex.I * ((σ * Real.sqrt (kv ^ 2 - ky ^ 2 - M ^ 2) : ℝ) : ℂ)) *
          ((∫ s in (0 : ℝ)..x, Ω s : ℝ) : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [hre, Real.exp_zero]

/-- On the admissible region `k_y² + M² ≤ k_v²`, the squared norm of `φ_σ(x)` equals `1`. -/
theorem zeroEnergySpatialFactor_normSq_pureImag {Ω : ℝ → ℝ} {ky M kv : ℝ}
    (hκ : ky ^ 2 + M ^ 2 ≤ kv ^ 2) (σ x : ℝ) :
    ‖zeroEnergySpatialFactor Ω ky M kv σ x‖ ^ 2 = 1 := by
  rw [zeroEnergySpatialFactor_norm_pureImag hκ σ x, one_pow]

private lemma gammaBar0_mul_curvedGamma0 (Ω : ℝ → ℝ) (x : ℝ) :
    gammaBar 0 * curvedGamma Ω x 0 =
      (((Ω x)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [curvedGamma_def, gammaBar_zero, Fin.sum_univ_three]
  rw [invVielbein_apply, invVielbein_apply, invVielbein_apply]
  have h00 : Matrix.diagonal ![(Ω x)⁻¹, (Ω x)⁻¹, 1] (0 : Fin 3) (0 : Fin 3) = (Ω x)⁻¹ :=
    Matrix.diagonal_apply_eq _ 0
  have h10 : Matrix.diagonal ![(Ω x)⁻¹, (Ω x)⁻¹, 1] (1 : Fin 3) (0 : Fin 3) = 0 :=
    Matrix.diagonal_apply_ne _ (by decide)
  have h20 : Matrix.diagonal ![(Ω x)⁻¹, (Ω x)⁻¹, 1] (2 : Fin 3) (0 : Fin 3) = 0 :=
    Matrix.diagonal_apply_ne _ (by decide)
  rw [h00, h10, h20]
  simp only [Complex.ofReal_zero, zero_smul, add_zero, gammaBar_zero]
  rw [mul_smul_comm, sigma3_mul_sigma3]

/-- On the admissible region `k_y² + M² ≤ k_v²`, `zeroEnergyEigval` takes the pure-imaginary
or zero form `i σ √(k_v² - k_y² - M²)`. -/
theorem zeroEnergyEigval_eq_mul_I {ky M kv : ℝ} (hκ : ky ^ 2 + M ^ 2 ≤ kv ^ 2) (σ : ℝ) :
    zeroEnergyEigval ky M kv σ =
      Complex.I * ((σ * Real.sqrt (kv ^ 2 - ky ^ 2 - M ^ 2) : ℝ) : ℂ) := by
  rw [zeroEnergyEigval_def]
  split_ifs with h
  · have hzero : ky ^ 2 + M ^ 2 - kv ^ 2 = 0 := le_antisymm (sub_nonpos.mpr hκ) h
    have hsub : kv ^ 2 - ky ^ 2 - M ^ 2 = 0 := by linarith
    simp [hzero, hsub]
  · rfl

/-- Complex probability density identity `Ψ† γ̄⁰ γ⁰ Ψ = Ω(x)⁻¹ Ψ† Ψ`. -/
theorem probDensityComplex_eq_inv_mul_normSq (Ω : ℝ → ℝ) (Ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ))
    (p : Fin 3 → ℝ) :
    probDensityComplex Ω Ψ p = (((Ω (p 1))⁻¹ * ∑ i : Fin 2, ‖Ψ p i‖ ^ 2 : ℝ) : ℂ) := by
  rw [probDensityComplex_def, gammaBar0_mul_curvedGamma0, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.ofReal_mul]
  congr 1
  rw [dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- Real probability density identity `ρ = Ψ† γ̄⁰ γ⁰ Ψ = Ω(x)⁻¹ Ψ† Ψ`. -/
theorem probDensity_eq_inv_mul_normSq (Ω : ℝ → ℝ) (Ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ))
    (p : Fin 3 → ℝ) :
    probDensity Ω Ψ p = (Ω (p 1))⁻¹ * ∑ i : Fin 2, ‖Ψ p i‖ ^ 2 := by
  rw [probDensity_def, probDensityComplex_eq_inv_mul_normSq, Complex.ofReal_re]

private lemma zeroEnergySpatialFactor_realBranch {Ω : ℝ → ℝ} {ky M kv : ℝ}
    (hκ : 0 < ky ^ 2 + M ^ 2 - kv ^ 2) (σ x : ℝ) :
    ‖zeroEnergySpatialFactor Ω ky M kv σ x‖ ^ 2 =
      Real.exp (-2 * σ * Real.sqrt (ky ^ 2 + M ^ 2 - kv ^ 2) * ∫ s in (0 : ℝ)..x, Ω s) := by
  rw [zeroEnergySpatialFactor_apply, zeroEnergyEigval_def]
  rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hκ.le)), Complex.norm_exp]
  have hre : (-(((σ * Real.sqrt (ky ^ 2 + M ^ 2 - kv ^ 2) : ℝ) : ℂ)) *
      ((∫ s in (0 : ℝ)..x, Ω s : ℝ) : ℂ)).re =
      -(σ * Real.sqrt (ky ^ 2 + M ^ 2 - kv ^ 2) * ∫ s in (0 : ℝ)..x, Ω s) := by
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [hre, sq, ← Real.exp_add]
  congr 1
  ring

/-- The induced spatial metric determinant square root equals `Ω(x)` when `0 ≤ Ω(x)`. -/
theorem spatialMetricMatrix_det_eq {Ω : ℝ → ℝ} {x : ℝ} (hΩ : 0 ≤ Ω x) :
    Real.sqrt (Matrix.det (spatialMetricMatrix Ω x)) = Ω x := by
  have hdiag : spatialMetricMatrix Ω x = Matrix.diagonal ![-(Ω x ^ 2), -1] := by
    ext i j; exact spatialMetricMatrix_apply Ω x i j
  rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, neg_neg, mul_one]
  exact Real.sqrt_sq hΩ

private lemma spatialDensity_realBranch_eq {Ω : ℝ → ℝ} (hΩ : ∀ x, 0 < Ω x)
    {ky M kv : ℝ} (hκ : 0 < ky ^ 2 + M ^ 2 - kv ^ 2) (σ N t x y : ℝ) :
    Real.sqrt (Matrix.det (spatialMetricMatrix Ω x)) *
        probDensity Ω (zeroEnergyState Ω ky M kv σ N) ![t, x, y] =
      (N ^ 2 * ∑ i : Fin 2, ‖zeroEnergySpinor ky M kv σ i‖ ^ 2) * (Ω x)⁻¹ *
        Real.exp (-2 * σ * Real.sqrt (ky ^ 2 + M ^ 2 - kv ^ 2) * ∫ s in (0 : ℝ)..x, Ω s) := by
  rw [spatialMetricMatrix_det_eq (hΩ x).le, probDensity_eq_inv_mul_normSq]
  have hp0 : (![t, x, y] : Fin 3 → ℝ) 0 = t := rfl
  have hp1 : (![t, x, y] : Fin 3 → ℝ) 1 = x := rfl
  have hp2 : (![t, x, y] : Fin 3 → ℝ) 2 = y := rfl
  rw [hp1]
  have hstate : ∀ i : Fin 2,
      ‖zeroEnergyState Ω ky M kv σ N ![t, x, y] i‖ ^ 2 =
        N ^ 2 * (Ω x)⁻¹ *
          Real.exp (-2 * σ * Real.sqrt (ky ^ 2 + M ^ 2 - kv ^ 2) * ∫ s in (0 : ℝ)..x, Ω s) *
          ‖zeroEnergySpinor ky M kv σ i‖ ^ 2 := by
    intro i
    rw [zeroEnergyState_def, separationAnsatz_apply, hp0, hp1, hp2]
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    have hexp : ‖Complex.exp (Complex.I * ((-0 * t + ky * y : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have hsqinv : (Real.sqrt (Ω x))⁻¹ ^ 2 = (Ω x)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (hΩ x).le]
    rw [hexp, one_pow, one_mul, hsqinv, zeroEnergySpatialFactor_realBranch hκ σ x]
    ring
  simp_rw [hstate]
  rw [← Finset.mul_sum]
  have hΩne : Ω x ≠ 0 := (hΩ x).ne'
  calc
    Ω x * ((Ω x)⁻¹ * (N ^ 2 * (Ω x)⁻¹ *
        Real.exp (-2 * σ * Real.sqrt (ky ^ 2 + M ^ 2 - kv ^ 2) * ∫ s in (0 : ℝ)..x, Ω s) *
        ∑ i : Fin 2, ‖zeroEnergySpinor ky M kv σ i‖ ^ 2))
        = (Ω x * (Ω x)⁻¹) * (N ^ 2 * ∑ i : Fin 2, ‖zeroEnergySpinor ky M kv σ i‖ ^ 2) *
          (Ω x)⁻¹ *
          Real.exp (-2 * σ * Real.sqrt (ky ^ 2 + M ^ 2 - kv ^ 2) * ∫ s in (0 : ℝ)..x, Ω s) := by
      ring
    _ = (N ^ 2 * ∑ i : Fin 2, ‖zeroEnergySpinor ky M kv σ i‖ ^ 2) * (Ω x)⁻¹ *
          Real.exp (-2 * σ * Real.sqrt (ky ^ 2 + M ^ 2 - kv ^ 2) * ∫ s in (0 : ℝ)..x, Ω s) := by
      rw [mul_inv_cancel₀ hΩne, one_mul]

private lemma integrable_realBranch_contradiction {g w : ℝ → ℝ} {a b c bound : ℝ}
    (hab : a < b) (hc : 0 < c) (hg_cont : Continuous g) (hw_cont : Continuous w)
    (hg_nn : ∀ x, 0 ≤ g x) (hw_nn : ∀ x, 0 ≤ w x)
    (hprod : ∀ x, Real.sqrt (g x) * Real.sqrt (w x) = Real.sqrt c)
    (hg_le : ∫ x in Set.Icc a b, g x ≤ bound)
    (hw_le : ∫ x in Set.Icc a b, w x ≤ bound) :
    (b - a) ^ 2 * c ≤ bound ^ 2 := by
  have hmem1 : MeasureTheory.MemLp (fun x ↦ Real.sqrt (g x)) 2
      (volume.restrict (Set.Icc a b)) :=
    (hg_cont.sqrt.continuousOn).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Icc Set.Subset.rfl 2
  have hmem2 : MeasureTheory.MemLp (fun x ↦ Real.sqrt (w x)) 2
      (volume.restrict (Set.Icc a b)) :=
    (hw_cont.sqrt.continuousOn).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Icc Set.Subset.rfl 2
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem1 hmem2
  have hlhs : ∫ x in Set.Icc a b, Real.sqrt (g x) * Real.sqrt (w x) =
      (b - a) * Real.sqrt c := by
    simp_rw [hprod]
    rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul]
  have hsq1 : ∫ x in Set.Icc a b, Real.sqrt (g x) ^ 2 = ∫ x in Set.Icc a b, g x :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ ↦ Real.sq_sqrt (hg_nn x)
  have hsq2 : ∫ x in Set.Icc a b, Real.sqrt (w x) ^ 2 = ∫ x in Set.Icc a b, w x :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ ↦ Real.sq_sqrt (hw_nn x)
  rw [hlhs, hsq1, hsq2, mul_pow, Real.sq_sqrt hc.le] at hcs
  have hbound : (∫ x in Set.Icc a b, g x) * ∫ x in Set.Icc a b, w x ≤ bound * bound :=
    mul_le_mul hg_le hw_le
      (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun x _ ↦ hw_nn x)
      (le_trans (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun x _ ↦ hg_nn x) hg_le)
  exact hcs.trans (hbound.trans (by rw [sq]))

/-- On the real-eigenvalue branch `k_y² + M² - k_v² > 0`, the spatial Cauchy-hypersurface
integrand `√g₂ ρ` is never integrable on `ℝ` for any continuous strictly positive conformal
factor `Ω` and nonzero `N`. -/
theorem not_integrable_realBranch_spatialNorm {Ω : ℝ → ℝ} (hΩ_cont : Continuous Ω)
    (hΩ_pos : ∀ x, 0 < Ω x) {ky M kv σ N t y : ℝ} (hκ : 0 < ky ^ 2 + M ^ 2 - kv ^ 2)
    (hσ : σ ^ 2 = 1) (hN : N ≠ 0) :
    ¬ Integrable (fun x : ℝ ↦
      Real.sqrt (Matrix.det (spatialMetricMatrix Ω x)) *
        probDensity Ω (zeroEnergyState Ω ky M kv σ N) ![t, x, y]) := by
  intro hint
  let lam := Real.sqrt (ky ^ 2 + M ^ 2 - kv ^ 2)
  let a := 2 * lam
  let c := N ^ 2 * ∑ i : Fin 2, ‖zeroEnergySpinor ky M kv σ i‖ ^ 2
  let I : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, Ω s
  let g : ℝ → ℝ := fun x ↦ c * (Ω x)⁻¹ * Real.exp (-2 * σ * lam * I x)
  let w : ℝ → ℝ := fun x ↦ Ω x * Real.exp (2 * σ * lam * I x)
  have hlam : 0 < lam := Real.sqrt_pos.mpr hκ
  have ha : 0 < a := mul_pos two_pos hlam
  have hσ_ne : σ ≠ 0 := fun h ↦ by simp [h] at hσ
  have hc : 0 < c := by
    have hsum_ge : (1 : ℝ) ≤ ∑ i : Fin 2, ‖zeroEnergySpinor ky M kv σ i‖ ^ 2 := by
      rw [Fin.sum_univ_two, zeroEnergySpinor_zero, norm_one, one_pow]
      linarith [sq_nonneg ‖zeroEnergySpinor ky M kv σ 1‖]
    exact mul_pos (sq_pos_of_ne_zero hN) (lt_of_lt_of_le one_pos hsum_ge)
  have hI_deriv : ∀ x : ℝ, HasDerivAt I (Ω x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hΩ_cont.intervalIntegrable 0 x)
      hΩ_cont.stronglyMeasurable.stronglyMeasurableAtFilter hΩ_cont.continuousAt
  have hI_cont : Continuous I := continuous_iff_continuousAt.mpr fun x ↦ (hI_deriv x).continuousAt
  have hg_eq : (fun x : ℝ ↦ Real.sqrt (Matrix.det (spatialMetricMatrix Ω x)) *
      probDensity Ω (zeroEnergyState Ω ky M kv σ N) ![t, x, y]) = g := by
    ext x; exact spatialDensity_realBranch_eq hΩ_pos hκ σ N t x y
  rw [hg_eq] at hint
  have hg_cont : Continuous g := (Continuous.mul continuous_const
    (hΩ_cont.inv₀ fun x ↦ (hΩ_pos x).ne')).mul
      (Real.continuous_exp.comp (continuous_const.mul hI_cont))
  have hw_cont : Continuous w :=
    hΩ_cont.mul (Real.continuous_exp.comp (continuous_const.mul hI_cont))
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦
    mul_nonneg (mul_nonneg hc.le (inv_nonneg.mpr (hΩ_pos x).le)) (Real.exp_pos _).le
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ mul_nonneg (hΩ_pos x).le (Real.exp_pos _).le
  have hprod : ∀ x, Real.sqrt (g x) * Real.sqrt (w x) = Real.sqrt c := by
    intro x
    rw [← Real.sqrt_mul (hg_nn x)]
    congr 1
    have hΩne : Ω x ≠ 0 := (hΩ_pos x).ne'
    have hexp : Real.exp (-2 * σ * lam * I x) * Real.exp (2 * σ * lam * I x) = 1 := by
      rw [← Real.exp_add, show -2 * σ * lam * I x + 2 * σ * lam * I x = 0 by ring, Real.exp_zero]
    dsimp only [g, w]
    calc
      c * (Ω x)⁻¹ * Real.exp (-2 * σ * lam * I x) * (Ω x * Real.exp (2 * σ * lam * I x))
          = c * ((Ω x)⁻¹ * Ω x) *
              (Real.exp (-2 * σ * lam * I x) * Real.exp (2 * σ * lam * I x)) := by ring
      _ = c := by rw [inv_mul_cancel₀ hΩne, hexp, mul_one, mul_one]
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun s ↦ (2 * σ * lam)⁻¹ * Real.exp (2 * σ * lam * I s)) (w x) x := by
    intro x
    have hk : 2 * σ * lam ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hσ_ne) hlam.ne'
    convert (((hI_deriv x).const_mul (2 * σ * lam)).exp).const_mul (2 * σ * lam)⁻¹ using 1
    dsimp only [w]
    field_simp [hk]
  let bound := max (∫ x : ℝ, g x) a⁻¹
  have hI_zero : I 0 = 0 := intervalIntegral.integral_same
  have hkey : ∀ T : ℝ, 0 < T → T ^ 2 * c ≤ bound ^ 2 := by
    intro T hT
    rcases sq_eq_one_iff.mp hσ with hσ1 | hσ1
    · have hw_int : ∫ x in Set.Icc (-T) 0, w x ≤ bound := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : -T ≤ 0),
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
            (hw_cont.intervalIntegrable _ _)]
        rw [hI_zero, mul_zero, Real.exp_zero, mul_one, hσ1, mul_one]
        have hle : a⁻¹ - a⁻¹ * Real.exp (2 * lam * I (-T)) ≤ a⁻¹ :=
          sub_le_self a⁻¹ (mul_nonneg (inv_nonneg.mpr ha.le) (Real.exp_pos _).le)
        exact hle.trans (le_max_right _ _)
      have hg_le : ∫ x in Set.Icc (-T) 0, g x ≤ bound :=
        (MeasureTheory.setIntegral_le_integral hint (Filter.Eventually.of_forall hg_nn)).trans
          (le_max_left _ _)
      simpa using integrable_realBranch_contradiction (by linarith : -T < 0) hc hg_cont hw_cont
        hg_nn hw_nn hprod hg_le hw_int
    · have hw_int : ∫ x in Set.Icc 0 T, w x ≤ bound := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hT.le,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
            (hw_cont.intervalIntegrable _ _)]
        rw [hI_zero, mul_zero, Real.exp_zero, mul_one, hσ1]
        have hle : (2 * (-1 : ℝ) * lam)⁻¹ * Real.exp (2 * (-1 : ℝ) * lam * I T) -
            (2 * (-1 : ℝ) * lam)⁻¹ ≤ a⁻¹ := by
          have heq : (2 * (-1 : ℝ) * lam)⁻¹ = -a⁻¹ := by dsimp only [a]; ring
          rw [heq]
          linarith [mul_nonneg (inv_nonneg.mpr ha.le)
            (Real.exp_pos (2 * (-1 : ℝ) * lam * I T)).le]
        exact hle.trans (le_max_right _ _)
      have hg_le : ∫ x in Set.Icc 0 T, g x ≤ bound :=
        (MeasureTheory.setIntegral_le_integral hint (Filter.Eventually.of_forall hg_nn)).trans
          (le_max_left _ _)
      simpa using integrable_realBranch_contradiction hT hc hg_cont hw_cont hg_nn hw_nn hprod
        hg_le hw_int
  let T := Real.sqrt ((bound ^ 2 + 1) / c) + 1
  have hTpos : 0 < T := by positivity
  have hTsq : (bound ^ 2 + 1) / c < T ^ 2 := by
    have hnn : 0 ≤ (bound ^ 2 + 1) / c := by positivity
    rw [← Real.sq_sqrt hnn]
    nlinarith [Real.sqrt_nonneg ((bound ^ 2 + 1) / c)]
  rw [div_lt_iff₀ hc] at hTsq
  linarith [hkey T hTpos]

/-- Momentum admissibility band: when `M² ≤ k_v²`, `k_y² + M² ≤ k_v²` holds if and only if
`k_y ∈ [-√(k_v² - M²), √(k_v² - M²)]`. -/
theorem admissible_momentum_iff {ky M kv : ℝ} (hkv : M ^ 2 ≤ kv ^ 2) :
    ky ^ 2 + M ^ 2 ≤ kv ^ 2 ↔
      ky ∈ Set.Icc (-Real.sqrt (kv ^ 2 - M ^ 2)) (Real.sqrt (kv ^ 2 - M ^ 2)) := by
  have hsub : 0 ≤ kv ^ 2 - M ^ 2 := sub_nonneg.mpr hkv
  rw [Set.mem_Icc, ← abs_le]
  constructor <;> intro h
  · refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    linarith
  · have hsq := pow_le_pow_left₀ (abs_nonneg ky) h 2
    rw [sq_abs, Real.sq_sqrt hsub] at hsq
    linarith

/-- In the massless case `M = 0`, momentum admissibility simplifies to `|k_y| ≤ |k_v|`. -/
theorem admissible_momentum_massless_iff (ky kv : ℝ) :
    ky ^ 2 + (0 : ℝ) ^ 2 ≤ kv ^ 2 ↔ |ky| ≤ |kv| := by
  rw [zero_pow two_ne_zero, add_zero, sq_le_sq]

/-! ### 3. Periodic Boundary Conditions, Mode Counts, Linear Independence, and Degeneracy -/

/-- Periodic boundary quantization `k_y = 2 π m / L` (`L > 0`, `M² ≤ k_v²`) restricts `m : ℤ` to
the symmetric interval `|m| ≤ L √(k_v² - M²) / (2 π)`. -/
theorem periodic_mode_bound_iff {L M kv : ℝ} (hL : 0 < L) (hkv : M ^ 2 ≤ kv ^ 2) (m : ℤ) :
    (2 * Real.pi * (m : ℝ) / L) ^ 2 + M ^ 2 ≤ kv ^ 2 ↔
      -(L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi)) ≤ (m : ℝ) ∧
        (m : ℝ) ≤ L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi) := by
  rw [admissible_momentum_iff hkv, Set.mem_Icc]
  have hpi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  constructor <;> rintro ⟨h1, h2⟩
  · rw [le_div_iff₀ hL] at h1
    rw [div_le_iff₀ hL] at h2
    constructor
    · rw [neg_le, le_div_iff₀ hpi]
      linarith
    · rw [le_div_iff₀ hpi]
      linarith
  · rw [neg_le, le_div_iff₀ hpi] at h1
    rw [le_div_iff₀ hpi] at h2
    constructor
    · rw [le_div_iff₀ hL]
      linarith
    · rw [div_le_iff₀ hL]
      linarith

/-- Identification of the admissible integer mode set with `Finset.Icc (-⌊R⌋) ⌊R⌋`. -/
theorem periodic_mode_set_eq (L M kv : ℝ) :
    {m : ℤ | -(L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi)) ≤ (m : ℝ) ∧
        (m : ℝ) ≤ L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi)} =
      (Finset.Icc (-⌊L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi)⌋)
        ⌊L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi)⌋ : Set ℤ) := by
  ext m
  simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨h1, h2⟩
  · refine ⟨?_, Int.le_floor.mpr h2⟩
    rw [neg_le]
    refine Int.le_floor.mpr ?_
    rw [Int.cast_neg]
    linarith
  · refine ⟨?_, Int.le_floor.mp h2⟩
    have h1r := Int.le_floor.mp (neg_le.mp h1)
    rw [Int.cast_neg] at h1r
    linarith

/-- Cardinality of the admissible integer mode set in `ℕ`. -/
theorem periodic_mode_card_eq {L M kv : ℝ} (hL : 0 ≤ L) :
    (Finset.Icc (-⌊L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi)⌋)
      ⌊L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi)⌋).card =
      2 * ⌊L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi)⌋.natAbs + 1 := by
  have hR : 0 ≤ L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi) := by positivity
  have hfloor : 0 ≤ ⌊L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi)⌋ := Int.floor_nonneg.mpr hR
  have hcard := Int.card_Icc (-⌊L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi)⌋)
    ⌊L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi)⌋
  rw [hcard]
  omega

/-- Cardinality of the admissible integer mode set cast to `ℤ`. -/
theorem periodic_mode_card_int_eq {L M kv : ℝ} (hL : 0 ≤ L) :
    ((Finset.Icc (-⌊L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi)⌋)
      ⌊L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi)⌋).card : ℤ) =
      2 * ⌊L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi)⌋ + 1 := by
  have hR : 0 ≤ L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi) := by positivity
  have hfloor : 0 ≤ ⌊L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi)⌋ := Int.floor_nonneg.mpr hR
  rw [periodic_mode_card_eq hL]
  omega

/-- In the strict interior `k_y² + M² < k_v²` with `M ≠ k_v`, the two spinor eigenvectors
`χ_{+1}` and `χ_{-1}` are linearly independent over `ℂ`. -/
theorem zeroEnergySpinor_linearIndependent_of_strict {ky M kv : ℝ}
    (hκ : ky ^ 2 + M ^ 2 < kv ^ 2) (hM : M ≠ kv) :
    LinearIndependent ℂ (fun b : Bool ↦ zeroEnergySpinor ky M kv (if b then 1 else -1)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : c true + c false = 0 := by
    simpa [Finset.sum_apply, Fintype.sum_bool] using congrFun hc 0
  have h1 : c true * (Complex.I * (zeroEnergyEigval ky M kv 1 - (ky : ℂ)) /
        ((M - kv : ℝ) : ℂ)) +
      c false * (Complex.I * (zeroEnergyEigval ky M kv (-1) - (ky : ℂ)) /
        ((M - kv : ℝ) : ℂ)) = 0 := by
    simpa [Finset.sum_apply, Fintype.sum_bool] using congrFun hc 1
  have hcf : c false = -c true := by linear_combination h0
  rw [hcf] at h1
  have hlt : ¬ 0 ≤ ky ^ 2 + M ^ 2 - kv ^ 2 := by linarith
  have hr : Real.sqrt (kv ^ 2 - ky ^ 2 - M ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith)).ne'
  have hMk : ((M - kv : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hM)
  have hdiff : zeroEnergyEigval ky M kv 1 - zeroEnergyEigval ky M kv (-1) ≠ 0 := by
    rw [zeroEnergyEigval_def, zeroEnergyEigval_def,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hlt h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hlt h))]
    have hval : Complex.I * ((1 * Real.sqrt (kv ^ 2 - ky ^ 2 - M ^ 2) : ℝ) : ℂ) -
        Complex.I * ((-1 * Real.sqrt (kv ^ 2 - ky ^ 2 - M ^ 2) : ℝ) : ℂ) =
        2 * Complex.I * (Real.sqrt (kv ^ 2 - ky ^ 2 - M ^ 2) : ℂ) := by
      push_cast; ring
    rw [hval]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hr)
  have hsub : c true * (Complex.I * (zeroEnergyEigval ky M kv 1 -
      zeroEnergyEigval ky M kv (-1)) / ((M - kv : ℝ) : ℂ)) = 0 := by
    linear_combination h1
  have hfac : Complex.I * (zeroEnergyEigval ky M kv 1 -
      zeroEnergyEigval ky M kv (-1)) / ((M - kv : ℝ) : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero Complex.I_ne_zero hdiff) hMk
  have hct : c true = 0 := (mul_eq_zero.mp hsub).resolve_right hfac
  intro b
  cases b
  · rw [hcf, hct, neg_zero]
  · exact hct

private lemma intervalIntegral_fourier_mode {L : ℝ} (hL : 0 < L) (k : ℤ) :
    ∫ y in (0 : ℝ)..L,
      Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) / L * y : ℝ) : ℂ)) =
        if k = 0 then (L : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · let c : ℂ := Complex.I * ((2 * Real.pi * (k : ℝ) / L : ℝ) : ℂ)
    have hkne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
      (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_pos.ne') hkne) hL.ne'))
    have hderiv : ∀ y ∈ Set.uIcc 0 L,
        HasDerivAt (fun u : ℝ ↦ c⁻¹ * Complex.exp (c * (u : ℂ)))
          (Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) / L * y : ℝ) : ℂ))) y := by
      intro y _
      have hu : HasDerivAt (fun u : ℝ ↦ c * (u : ℂ)) c y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul c
      convert hu.cexp.const_mul c⁻¹ using 1
      rw [mul_left_comm c⁻¹, inv_mul_cancel₀ hc, mul_one]
      congr 1; dsimp only [c]; push_cast; ring
    have hcont : Continuous (fun y : ℝ ↦
        Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) / L * y : ℝ) : ℂ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 L)]
    have htop : c * (L : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [c]
      have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      push_cast; field_simp [hLc]
    rw [htop, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, sub_self]

private lemma continuous_sum_of_mem {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun y ↦ ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert x s hx ih =>
    have hsum : (fun y ↦ ∑ i ∈ insert x s, f i y) =
        fun y ↦ f x y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert hx
    rw [hsum]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ y in a..b, ∑ i ∈ s, f i y = ∑ i ∈ s, ∫ y in a..b, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h1 : IntervalIntegrable (f x) volume a b :=
      (hf x (Finset.mem_insert_self x s)).intervalIntegrable a b
    have h2 : IntervalIntegrable (fun y ↦ ∑ i ∈ s, f i y) volume a b :=
      (continuous_sum_of_mem s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).intervalIntegrable
        a b
    have hsum : (fun y ↦ ∑ i ∈ insert x s, f i y) =
        fun y ↦ f x y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert hx
    rw [hsum, intervalIntegral.integral_add h1 h2, Finset.sum_insert hx,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- On the admissible periodic index type `S` excluding duplicate `σ = -1` modes on the boundary
`k_y² + M² = k_v²`, the family of zero-energy spinor wavefunctions is linearly independent over
`ℂ`. -/
theorem zeroEnergyState_family_linearIndependent {Ω : ℝ → ℝ}
    (hΩ_pos : ∀ x, 0 < Ω x) {L M kv N : ℝ} (hL : 0 < L) (hM : M ≠ kv) (hN : N ≠ 0) :
    LinearIndependent ℂ
      (fun p : {p : ℤ × Bool // (2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 ≤ kv ^ 2 ∧
          ((2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 = kv ^ 2 → p.2 = true)} ↦
        zeroEnergyState Ω (2 * Real.pi * (p.1.1 : ℝ) / L) M kv
          (if p.1.2 then 1 else -1) N) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum p₀ hp₀
  have hzero : ∀ y : ℝ, ∑ p ∈ s, c p •
      (Complex.exp (Complex.I * ((2 * Real.pi * (p.1.1 : ℝ) / L * y : ℝ) : ℂ)) •
        zeroEnergySpinor (2 * Real.pi * (p.1.1 : ℝ) / L) M kv
          (if p.1.2 then 1 else -1)) = 0 := by
    intro y
    have hx0 : (![0, 0, y] : Fin 3 → ℝ) 0 = 0 := rfl
    have hx1 : (![0, 0, y] : Fin 3 → ℝ) 1 = 0 := rfl
    have hy2 : (![0, 0, y] : Fin 3 → ℝ) 2 = y := rfl
    have heval := congrFun hsum ![0, 0, y]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, zeroEnergyState_def,
      separationAnsatz_apply, hx0, hx1, hy2, zeroEnergySpatialFactor_apply,
      intervalIntegral.integral_same, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_smul, neg_zero, zero_add] at heval
    let α : ℂ := (N : ℂ) * (((Real.sqrt (Ω 0))⁻¹ : ℝ) : ℂ)
    have hα : α ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hN)
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (hΩ_pos 0)).ne'))
    have hsmul : α • ∑ p ∈ s, c p •
        (Complex.exp (Complex.I * ((2 * Real.pi * (p.1.1 : ℝ) / L * y : ℝ) : ℂ)) •
          zeroEnergySpinor (2 * Real.pi * (p.1.1 : ℝ) / L) M kv
            (if p.1.2 then 1 else -1)) = 0 := by
      rw [Finset.smul_sum, ← heval]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [α]
      simp only [smul_smul]
      congr 1; ring
    exact (smul_eq_zero.mp hsmul).resolve_left hα
  let m₀ : ℤ := p₀.1.1
  have hint_zero : ∀ i : Fin 2,
      ∑ p ∈ s, (c p * zeroEnergySpinor (2 * Real.pi * (p.1.1 : ℝ) / L) M kv
          (if p.1.2 then 1 else -1) i) *
        ∫ y in (0 : ℝ)..L,
          Complex.exp (Complex.I * ((2 * Real.pi * ((p.1.1 - m₀ : ℤ) : ℝ) / L * y : ℝ) : ℂ)) =
        0 := by
    intro i
    have hfun : (fun y : ℝ ↦ ∑ p ∈ s,
        (c p * zeroEnergySpinor (2 * Real.pi * (p.1.1 : ℝ) / L) M kv
            (if p.1.2 then 1 else -1) i) *
          Complex.exp (Complex.I * ((2 * Real.pi * ((p.1.1 - m₀ : ℤ) : ℝ) / L * y : ℝ) : ℂ))) =
        0 := by
      ext y
      have hy := congrFun (hzero y) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hy ⊢
      have hmul := congrArg (fun z : ℂ ↦
        Complex.exp (-Complex.I * ((2 * Real.pi * (m₀ : ℝ) / L * y : ℝ) : ℂ)) * z) hy
      rw [mul_zero, Finset.mul_sum] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hexp :
          Complex.exp (-Complex.I * ((2 * Real.pi * (m₀ : ℝ) / L * y : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((2 * Real.pi * (p.1.1 : ℝ) / L * y : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((2 * Real.pi * ((p.1.1 - m₀ : ℤ) : ℝ) / L * y : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← hexp]; ring
    have hsum_int := intervalIntegral_sum s (fun p y ↦
        (c p * zeroEnergySpinor (2 * Real.pi * (p.1.1 : ℝ) / L) M kv
            (if p.1.2 then 1 else -1) i) *
          Complex.exp (Complex.I * ((2 * Real.pi * ((p.1.1 - m₀ : ℤ) : ℝ) / L * y : ℝ) : ℂ)))
      0 L (fun p _ ↦ by fun_prop)
    have hfun' : ∀ y : ℝ, ∑ p ∈ s,
        (c p * zeroEnergySpinor (2 * Real.pi * (p.1.1 : ℝ) / L) M kv
            (if p.1.2 then 1 else -1) i) *
          Complex.exp (Complex.I *
            ((2 * Real.pi * ((p.1.1 - m₀ : ℤ) : ℝ) / L * y : ℝ) : ℂ)) = 0 :=
      congrFun hfun
    have h0' : ∫ y in (0 : ℝ)..L, ∑ p ∈ s,
        (c p * zeroEnergySpinor (2 * Real.pi * (p.1.1 : ℝ) / L) M kv
            (if p.1.2 then 1 else -1) i) *
          Complex.exp (Complex.I *
            ((2 * Real.pi * ((p.1.1 - m₀ : ℤ) : ℝ) / L * y : ℝ) : ℂ)) = 0 := by
      simp_rw [hfun']; simp
    rw [hsum_int] at h0'
    rw [← h0']
    exact Finset.sum_congr rfl fun p _ ↦ (intervalIntegral.integral_const_mul _ _).symm
  let pm := s.filter (fun p ↦ p.1.1 = m₀)
  have hmode : ∑ p ∈ pm,
      c p • zeroEnergySpinor (2 * Real.pi * (m₀ : ℝ) / L) M kv (if p.1.2 then 1 else -1) = 0 := by
    ext i
    have hi := hint_zero i
    simp_rw [intervalIntegral_fourier_mode hL, sub_eq_zero] at hi
    have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have hsum_eq : (∑ p ∈ pm, c p * zeroEnergySpinor (2 * Real.pi * (m₀ : ℝ) / L) M kv
        (if p.1.2 then 1 else -1) i) * (L : ℂ) = 0 := by
      dsimp only [pm]
      rw [Finset.sum_mul, Finset.sum_filter]
      refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans hi
      by_cases hpm : p.1.1 = m₀
      · simp [hpm]
      · simp [hpm]
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (mul_eq_zero.mp hsum_eq).resolve_right hLne
  rcases lt_or_eq_of_le p₀.2.1 with hlt | heq
  · let ky := 2 * Real.pi * (m₀ : ℝ) / L
    let d : Bool → ℂ := fun b ↦ ∑ p ∈ pm.filter (fun p ↦ p.1.2 = b), c p
    have hd_sum : ∑ b : Bool, d b • zeroEnergySpinor ky M kv (if b then 1 else -1) = 0 := by
      rw [← hmode, ← Finset.sum_fiberwise_of_maps_to (s := pm) (t := Finset.univ)
        (g := fun p ↦ p.1.2) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hcongr : ∑ p ∈ pm.filter (fun p ↦ p.1.2 = b),
          c p • zeroEnergySpinor ky M kv (if p.1.2 then 1 else -1) =
          ∑ p ∈ pm.filter (fun p ↦ p.1.2 = b),
            c p • zeroEnergySpinor ky M kv (if b then 1 else -1) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpb : p.1.2 = b := (Finset.mem_filter.mp hp).2
        rw [hpb]
      dsimp only [d]
      rw [hcongr, Finset.sum_smul]
    have hli := (Fintype.linearIndependent_iff.mp
      (zeroEnergySpinor_linearIndependent_of_strict hlt hM)) d hd_sum p₀.1.2
    have hsing : pm.filter (fun p ↦ p.1.2 = p₀.1.2) = {p₀} := by
      ext q
      simp only [pm, Finset.mem_filter, Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]
      refine ⟨fun ⟨⟨_, hq1⟩, hq2⟩ ↦ ⟨hq1, hq2⟩, fun ⟨hq1, hq2⟩ ↦ ?_⟩
      have hq : q = p₀ := Subtype.ext (Prod.ext hq1 hq2)
      subst hq
      exact ⟨⟨hp₀, rfl⟩, rfl⟩
    dsimp only [d] at hli
    rwa [hsing, Finset.sum_singleton] at hli
  · have hsing : pm = {p₀} := by
      ext p
      simp only [pm, Finset.mem_filter, Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]
      constructor
      · rintro ⟨_, hpm⟩
        exact ⟨hpm, (p.2.2 (by simpa [hpm] using heq)).trans (p₀.2.2 heq).symm⟩
      · rintro ⟨h1, h2⟩
        have hp : p = p₀ := Subtype.ext (Prod.ext h1 h2)
        subst hp
        exact ⟨hp₀, rfl⟩
    rw [hsing, Finset.sum_singleton] at hmode
    have h0 := congrFun hmode 0
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zeroEnergySpinor_zero, mul_one] at h0
    exact h0

/-- Finiteness of the admissible periodic spinor-mode index set when `L > 0`. -/
theorem finite_zeroEnergyModeSet {L M kv : ℝ} (hL : 0 < L) :
    Finite {p : ℤ × Bool // (2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 ≤ kv ^ 2 ∧
      ((2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 = kv ^ 2 → p.2 = true)} := by
  by_cases hkv : M ^ 2 ≤ kv ^ 2
  · let R := L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi)
    let box : Finset (ℤ × Bool) := (Finset.Icc (-⌊R⌋) ⌊R⌋) ×ˢ Finset.univ
    refine Finite.of_injective (fun p ↦ (⟨p.1, ?_⟩ : box)) (fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : box → ℤ × Bool) h))
    have hbnd := (periodic_mode_bound_iff hL hkv p.1.1).mp p.2.1
    have hm : p.1.1 ∈ Finset.Icc (-⌊R⌋) ⌊R⌋ :=
      (Set.ext_iff.mp (periodic_mode_set_eq L M kv) p.1.1).mp hbnd
    exact Finset.mem_product.mpr ⟨hm, Finset.mem_univ _⟩
  · have : IsEmpty {p : ℤ × Bool // (2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 ≤ kv ^ 2 ∧
        ((2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 = kv ^ 2 → p.2 = true)} :=
      ⟨fun p ↦ hkv (by linarith [sq_nonneg (2 * Real.pi * (p.1.1 : ℝ) / L), p.2.1])⟩
    exact Finite.of_subsingleton

/-- Outside the admissibility band (`k_v² < M²`), the periodic mode index set is empty. -/
theorem isEmpty_zeroEnergyModeIndex_of_sq_lt {L M kv : ℝ} (hkv : kv ^ 2 < M ^ 2) :
    IsEmpty (ZeroEnergyModeIndex L M kv) :=
  ⟨fun p ↦ by linarith [sq_nonneg (2 * Real.pi * (p.1.1 : ℝ) / L), p.2.1, hkv]⟩

/-- Exact cardinality of the admissible periodic spinor-mode index subtype (equal to the total
zero-energy spinor degeneracy when `M ≠ k_v`, including `k_v = -M ≠ 0`): `1` when `k_v² = M²`,
`2 (2 ⌊R⌋ + 1)` when `M² < k_v²` and `R ∉ ℤ`, and `2 (2 ⌊R⌋ + 1) - 2` when `M² < k_v²` and
`R ∈ ℤ`, where `R = L √(k_v² - M²) / (2 π)`. -/
theorem total_spinor_degeneracy_eq {L M kv : ℝ} (hL : 0 < L) (hkv : M ^ 2 ≤ kv ^ 2)
    [Fintype {p : ℤ × Bool // (2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 ≤ kv ^ 2 ∧
      ((2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 = kv ^ 2 → p.2 = true)}] :
    (kv ^ 2 = M ^ 2 →
      Fintype.card {p : ℤ × Bool // (2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 ≤ kv ^ 2 ∧
        ((2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 = kv ^ 2 → p.2 = true)} = 1) ∧
    (M ^ 2 < kv ^ 2 → (¬ ∃ k : ℤ, (k : ℝ) = L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi)) →
      Fintype.card {p : ℤ × Bool // (2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 ≤ kv ^ 2 ∧
        ((2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 = kv ^ 2 → p.2 = true)} =
        2 * (2 * ⌊L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi)⌋.natAbs + 1)) ∧
    (M ^ 2 < kv ^ 2 → (∃ k : ℤ, (k : ℝ) = L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi)) →
      Fintype.card {p : ℤ × Bool // (2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 ≤ kv ^ 2 ∧
        ((2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 = kv ^ 2 → p.2 = true)} =
        2 * (2 * ⌊L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi)⌋.natAbs + 1) - 2) := by
  classical
  let R := L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi)
  let I := Finset.Icc (-⌊R⌋) ⌊R⌋
  let P : ℤ × Bool → Prop := fun q ↦
    (2 * Real.pi * (q.1 : ℝ) / L) ^ 2 + M ^ 2 ≤ kv ^ 2 ∧
      ((2 * Real.pi * (q.1 : ℝ) / L) ^ 2 + M ^ 2 = kv ^ 2 → q.2 = true)
  have hsub_eq : ∀ q : ℤ × Bool, P q ↔ q ∈ (I ×ˢ Finset.univ).filter P := by
    intro q
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, iff_and_self]
    intro hq
    exact (Set.ext_iff.mp (periodic_mode_set_eq L M kv) q.1).mp
      ((periodic_mode_bound_iff hL hkv q.1).mp hq.1)
  have hcard_filter : Fintype.card {q : ℤ × Bool // P q} = ((I ×ˢ Finset.univ).filter P).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun q ↦ ⟨q.1, (hsub_eq q.1).mp q.2⟩
        invFun := fun q ↦ ⟨q.1, (hsub_eq q.1).mpr q.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hprod_card : (I ×ˢ (Finset.univ : Finset Bool)).card = 2 * (2 * ⌊R⌋.natAbs + 1) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm,
      periodic_mode_card_eq hL.le]
  have heq_iff : ∀ m : ℤ, (2 * Real.pi * (m : ℝ) / L) ^ 2 + M ^ 2 = kv ^ 2 ↔
      (m : ℝ) = R ∨ (m : ℝ) = -R := by
    intro m
    have hpi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have hRsq : (2 * Real.pi * R / L) ^ 2 = kv ^ 2 - M ^ 2 := by
      dsimp only [R]
      have hmul : 2 * Real.pi * (L * Real.sqrt (kv ^ 2 - M ^ 2) / (2 * Real.pi)) / L =
          Real.sqrt (kv ^ 2 - M ^ 2) := by field_simp [hL.ne', hpi.ne']
      rw [hmul, Real.sq_sqrt (sub_nonneg.mpr hkv)]
    constructor
    · intro heq
      have hm2 : (2 * Real.pi * (m : ℝ) / L) ^ 2 = (2 * Real.pi * R / L) ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hm2 with h1 | h1
      · left
        field_simp [hL.ne', hpi.ne'] at h1
        exact h1
      · right
        field_simp [hL.ne', hpi.ne'] at h1
        exact h1
    · rintro (hm | hm)
      · rw [hm, hRsq]; ring
      · rw [hm, mul_neg, neg_div, neg_sq, hRsq]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have hsing : {q : ℤ × Bool // P q} ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨(0, true), by simp [P, heq]⟩
        left_inv := fun q ↦ by
          ext1
          have hsq0 : (2 * Real.pi * (q.1.1 : ℝ) / L) ^ 2 = 0 := by
            nlinarith [sq_nonneg (2 * Real.pi * (q.1.1 : ℝ) / L), q.2.1]
          have hq1 : q.1.1 = 0 := by
            have hdiv0 := sq_eq_zero_iff.mp hsq0
            have hpi0 : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
            have hmul0 := (div_eq_zero_iff.mp hdiv0).resolve_right hL.ne'
            exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hpi0)
          have hq2 : q.1.2 = true := q.2.2 (by linarith)
          exact Prod.ext hq1.symm hq2.symm
        right_inv := fun () ↦ rfl }
    exact (Fintype.card_congr hsing).trans Fintype.card_unit
  · intro _ hnot
    have hfilt : (I ×ˢ (Finset.univ : Finset Bool)).filter P = I ×ˢ Finset.univ := by
      rw [Finset.filter_eq_self]
      intro q hq
      have hset := (Set.ext_iff.mp (periodic_mode_set_eq L M kv) q.1).mpr
        (Finset.mem_product.mp hq).1
      refine ⟨(periodic_mode_bound_iff hL hkv q.1).mpr hset, fun heq ↦ False.elim ?_⟩
      rcases (heq_iff q.1).mp heq with hpos | hneg
      · exact hnot ⟨q.1, hpos⟩
      · exact hnot ⟨-q.1, by push_cast; linarith⟩
    rw [hcard_filter, hfilt, hprod_card]
  · rintro hlt ⟨k, hk⟩
    have hk' : (k : ℝ) = R := hk
    have hRpos : 0 < R := div_pos (mul_pos hL (Real.sqrt_pos.mpr (sub_pos.mpr hlt)))
      (mul_pos two_pos Real.pi_pos)
    have hkpos : 0 < k := by rw [← hk'] at hRpos; exact Int.cast_pos.mp hRpos
    have hfl : ⌊R⌋ = k := by rw [← hk', Int.floor_intCast]
    have hmem_k : (k, false) ∈ I ×ˢ (Finset.univ : Finset Bool) := by
      simp only [I, hfl, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]; omega
    have hmem_nk : (-k, false) ∈ I ×ˢ (Finset.univ : Finset Bool) := by
      simp only [I, hfl, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]; omega
    have hne : (k, false) ≠ (-k, false) := fun h ↦ by
      have := congrArg Prod.fst h; omega
    have hfilt : (I ×ˢ (Finset.univ : Finset Bool)).filter P =
        (I ×ˢ Finset.univ) \ {(k, false), (-k, false)} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, not_or, not_and]
      constructor
      · rintro ⟨hqI, hP⟩
        refine ⟨hqI, ?_, ?_⟩
        · intro hqk hqf
          have htrue := hP.2 ((heq_iff q.1).mpr (Or.inl (by rw [hqk, hk'])))
          rw [hqf] at htrue; cases htrue
        · intro hqnk hqf
          have htrue := hP.2 ((heq_iff q.1).mpr (Or.inr (by rw [hqnk, Int.cast_neg, hk'])))
          rw [hqf] at htrue; cases htrue
      · rintro ⟨hqI, hn1, hn2⟩
        have hset := (Set.ext_iff.mp (periodic_mode_set_eq L M kv) q.1).mpr hqI
        refine ⟨hqI, (periodic_mode_bound_iff hL hkv q.1).mpr hset, fun heq ↦ ?_⟩
        rcases (heq_iff q.1).mp heq with hpos | hneg
        · cases hb : q.2
          · exact False.elim (hn1 (Int.cast_injective (hpos.trans hk'.symm)) hb)
          · rfl
        · cases hb : q.2
          · exact False.elim (hn2 (Int.cast_injective (hneg.trans (by rw [Int.cast_neg, hk']))) hb)
          · rfl
    have hsub : {(k, false), (-k, false)} ⊆ I ×ˢ (Finset.univ : Finset Bool) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    rw [hcard_filter, hfilt, Finset.card_sdiff_of_subset hsub, hprod_card, Finset.card_pair hne]

/-- Concrete counterexample showing that the paper's unmultiplied formula
`2 ⌊L √(k_v² - M²) / (2 π)⌋ + 1` undercounts the true spinor degeneracy: for `L = 2 π`, `M = 0`,
`k_v = 1 / 2`, the paper's formula evaluates to `1`, whereas `S` is finite of cardinality `2` and
the `m = 0, σ = ±1` states are linearly independent over `ℂ`. -/
theorem degeneracy_formula_counterexample :
    2 * ⌊(2 * Real.pi) * Real.sqrt ((1 / 2 : ℝ) ^ 2 - 0 ^ 2) / (2 * Real.pi)⌋.natAbs + 1 = 1 ∧
      Finite {p : ℤ × Bool //
        (2 * Real.pi * (p.1 : ℝ) / (2 * Real.pi)) ^ 2 + (0 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 ∧
        ((2 * Real.pi * (p.1 : ℝ) / (2 * Real.pi)) ^ 2 + (0 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2 →
          p.2 = true)} ∧
      (∀ [Fintype {p : ℤ × Bool //
        (2 * Real.pi * (p.1 : ℝ) / (2 * Real.pi)) ^ 2 + (0 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 ∧
        ((2 * Real.pi * (p.1 : ℝ) / (2 * Real.pi)) ^ 2 + (0 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2 →
          p.2 = true)}],
        Fintype.card {p : ℤ × Bool //
          (2 * Real.pi * (p.1 : ℝ) / (2 * Real.pi)) ^ 2 + (0 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 ∧
          ((2 * Real.pi * (p.1 : ℝ) / (2 * Real.pi)) ^ 2 + (0 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2 →
            p.2 = true)} = 2) ∧
      LinearIndependent ℂ (fun b : Bool ↦
        zeroEnergyState (fun x ↦ x ^ 2 + 1) 0 0 (1 / 2) (if b then 1 else -1) 1) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  have hR : (2 * Real.pi) * Real.sqrt ((1 / 2 : ℝ) ^ 2 - 0 ^ 2) / (2 * Real.pi) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) ^ 2 - 0 ^ 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    field_simp [hpi]
  have hfl : ⌊(2 * Real.pi) * Real.sqrt ((1 / 2 : ℝ) ^ 2 - 0 ^ 2) / (2 * Real.pi)⌋ = 0 := by
    rw [hR]; exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hnot_int : ¬ ∃ k : ℤ, (k : ℝ) =
      (2 * Real.pi) * Real.sqrt ((1 / 2 : ℝ) ^ 2 - 0 ^ 2) / (2 * Real.pi) := by
    rintro ⟨k, hk⟩
    rw [hR] at hk
    have h2r : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have h2 : (2 * k : ℤ) = 1 := Int.cast_injective h2r
    omega
  refine ⟨by rw [hfl]; rfl, finite_zeroEnergyModeSet (mul_pos two_pos Real.pi_pos), ?_, ?_⟩
  · intro _
    have hdeg := (total_spinor_degeneracy_eq (mul_pos two_pos Real.pi_pos)
      (by norm_num : (0 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ 2)).2.1 (by norm_num) hnot_int
    rw [hfl] at hdeg
    norm_num at hdeg
    exact hdeg
  · have hfam := zeroEnergyState_family_linearIndependent (Ω := fun x : ℝ ↦ x ^ 2 + 1)
      (fun x ↦ by positivity) (L := 2 * Real.pi) (M := 0) (kv := 1 / 2) (N := 1)
      (mul_pos two_pos Real.pi_pos) (by norm_num) one_ne_zero
    let embed : Bool → {p : ℤ × Bool //
        (2 * Real.pi * (p.1 : ℝ) / (2 * Real.pi)) ^ 2 + (0 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 ∧
        ((2 * Real.pi * (p.1 : ℝ) / (2 * Real.pi)) ^ 2 + (0 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2 →
          p.2 = true)} := fun b ↦ ⟨(0, b), by norm_num, fun h ↦ by norm_num at h⟩
    have hinj : Function.Injective embed := fun _ _ h ↦ congrArg (fun p ↦ p.1.2) h
    have hcomp := hfam.comp embed hinj
    have h0 : (fun b : Bool ↦ zeroEnergyState (fun x ↦ x ^ 2 + 1) 0 0 (1 / 2)
        (if b then 1 else -1) 1) =
        (fun p ↦ zeroEnergyState (fun x ↦ x ^ 2 + 1)
          (2 * Real.pi * (p.1.1 : ℝ) / (2 * Real.pi)) 0 (1 / 2)
          (if p.1.2 then 1 else -1) 1) ∘ embed := by
      funext b
      simp [embed]
    rw [h0]
    exact hcomp

/-! ### 4. Probability Density, Cauchy-Hypersurface Normalization, and Spatial Metric Repair -/

/-- Squared Euclidean norm of the spinor eigenvector `χ_σ` on the admissible region
`k_y² + M² ≤ k_v²`: `∑ i, ‖χ_σ i‖² = 2 k_v / (k_v - M)`. -/
theorem zeroEnergySpinor_normSq {ky M kv σ : ℝ} (hκ : ky ^ 2 + M ^ 2 ≤ kv ^ 2)
    (hM : M ≠ kv) (hσ : σ ^ 2 = 1) :
    ∑ i : Fin 2, ‖zeroEnergySpinor ky M kv σ i‖ ^ 2 = 2 * kv / (kv - M) := by
  have hMk : M - kv ≠ 0 := sub_ne_zero.mpr hM
  have hkm : kv - M ≠ 0 := sub_ne_zero.mpr hM.symm
  rw [Fin.sum_univ_two, zeroEnergySpinor_zero, zeroEnergySpinor_one, norm_one, one_pow]
  have hnorm1 : ‖Complex.I * (zeroEnergyEigval ky M kv σ - (ky : ℂ)) / ((M - kv : ℝ) : ℂ)‖ ^ 2 =
      (kv + M) / (kv - M) := by
    rw [← Complex.normSq_eq_norm_sq, map_div₀, map_mul, Complex.normSq_I, one_mul,
      Complex.normSq_ofReal, zeroEnergyEigval_def]
    split_ifs with h
    · have hzero : ky ^ 2 + M ^ 2 - kv ^ 2 = 0 := le_antisymm (sub_nonpos.mpr hκ) h
      have hky2 : ky ^ 2 = (kv - M) * (kv + M) := by linarith
      simp only [hzero, Real.sqrt_zero, mul_zero, Complex.ofReal_zero, zero_sub,
        Complex.normSq_neg, Complex.normSq_ofReal]
      rw [← sq, hky2]
      field_simp [hMk, hkm]
      ring
    · have hsub : 0 ≤ kv ^ 2 - ky ^ 2 - M ^ 2 := by linarith
      have hval : Complex.I * ((σ * Real.sqrt (kv ^ 2 - ky ^ 2 - M ^ 2) : ℝ) : ℂ) -
          (ky : ℂ) = (-ky : ℝ) + (σ * Real.sqrt (kv ^ 2 - ky ^ 2 - M ^ 2) : ℝ) * Complex.I := by
        push_cast; ring
      rw [hval, Complex.normSq_add_mul_I, neg_sq, mul_pow, hσ, one_mul, Real.sq_sqrt hsub]
      have hnum : ky ^ 2 + (kv ^ 2 - ky ^ 2 - M ^ 2) = (kv - M) * (kv + M) := by ring
      rw [hnum]
      field_simp [hMk, hkm]
      ring
  rw [hnorm1]
  field_simp [hkm]
  ring

/-- Squared Euclidean norm of `zeroEnergySpinorAlt` on `k_y² + M² ≤ k_v²`:
`∑ i, ‖zeroEnergySpinorAlt ky M kv σ i‖² = 2 k_v (k_v + M)`. -/
theorem zeroEnergySpinorAlt_normSq {ky M kv σ : ℝ} (hκ : ky ^ 2 + M ^ 2 ≤ kv ^ 2)
    (hσ : σ ^ 2 = 1) :
    ∑ i : Fin 2, ‖zeroEnergySpinorAlt ky M kv σ i‖ ^ 2 = 2 * kv * (kv + M) := by
  rw [Fin.sum_univ_two, zeroEnergySpinorAlt_zero, zeroEnergySpinorAlt_one,
    zeroEnergyEigval_eq_mul_I hκ σ, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    map_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal]
  have hval : Complex.I * ((σ * Real.sqrt (kv ^ 2 - ky ^ 2 - M ^ 2) : ℝ) : ℂ) + (ky : ℂ) =
      (ky : ℝ) + (σ * Real.sqrt (kv ^ 2 - ky ^ 2 - M ^ 2) : ℝ) * Complex.I := by
    push_cast; ring
  have hsub : 0 ≤ kv ^ 2 - ky ^ 2 - M ^ 2 := by linarith
  rw [hval, Complex.normSq_add_mul_I, mul_pow, hσ, one_mul, Real.sq_sqrt hsub]
  ring

/-- General probability density `ρ(p)` of an admissible zero-energy state `Ψ_σ(t, x, y)` at any
point `p` with `Ω(p 1) > 0`. -/
theorem probDensity_zeroEnergyState {Ω : ℝ → ℝ} {ky M kv σ N : ℝ} {p : Fin 3 → ℝ}
    (hΩ : 0 < Ω (p 1)) (hκ : ky ^ 2 + M ^ 2 ≤ kv ^ 2) (hM : M ≠ kv) (hσ : σ ^ 2 = 1) :
    probDensity Ω (zeroEnergyState Ω ky M kv σ N) p =
      N ^ 2 * (2 * kv / (kv - M)) * ((Ω (p 1))⁻¹) ^ 2 := by
  rw [probDensity_eq_inv_mul_normSq]
  have hnorm : ∀ i : Fin 2, ‖zeroEnergyState Ω ky M kv σ N p i‖ ^ 2 =
      N ^ 2 * (Ω (p 1))⁻¹ * ‖zeroEnergySpinor ky M kv σ i‖ ^ 2 := by
    intro i
    rw [zeroEnergyState_def, separationAnsatz_apply]
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    have hexp : ‖Complex.exp (Complex.I * ((-0 * p 0 + ky * p 2 : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have hsqrt : (Real.sqrt (Ω (p 1)))⁻¹ ^ 2 = (Ω (p 1))⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hΩ.le]
    rw [hexp, zeroEnergySpatialFactor_norm_pureImag (Ω := Ω) hκ σ (p 1), one_pow,
      one_mul, one_mul, hsqrt]
    ring
  simp_rw [hnorm]
  rw [← Finset.mul_sum, zeroEnergySpinor_normSq hκ hM hσ]
  ring

private lemma coeff_pos_of_sq_lt {M kv : ℝ} (hM : M ^ 2 < kv ^ 2) :
    0 < (kv - M) / (2 * kv) ∧ M ≠ kv ∧ kv ≠ 0 := by
  have hkv_ne : kv ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hM; linarith [sq_nonneg M]
  have hM_ne : M ≠ kv := fun h ↦ by rw [h] at hM; exact lt_irrefl _ hM
  have hprod : 0 < kv * (kv - M) := by
    have hkm : |M| < |kv| := sq_lt_sq.mp hM
    have h1 : kv * M ≤ |kv * M| := le_abs_self _
    have h3 : |kv * M| < |kv| * |kv| := by
      rw [abs_mul]; exact mul_lt_mul_of_pos_left hkm (abs_pos.mpr hkv_ne)
    have h4 : |kv| * |kv| = kv ^ 2 := by rw [← sq, sq_abs]
    linarith
  have hdiv : 0 < (kv - M) / (2 * kv) := by
    rw [div_pos_iff]
    rcases mul_pos_iff.mp hprod with ⟨hk, hkm⟩ | ⟨hk, hkm⟩
    · left; exact ⟨hkm, by linarith⟩
    · right; exact ⟨hkm, by linarith⟩
  exact ⟨hdiv, hM_ne, hkv_ne⟩

private lemma normalizationConst_sq_mul {Ω : ℝ → ℝ} {M kv L : ℝ}
    (hL : 0 < L) (hI : 0 < ∫ x : ℝ, (Ω x)⁻¹) (hM : M ^ 2 < kv ^ 2) :
    normalizationConst Ω M kv L ^ 2 * (2 * kv / (kv - M)) =
      (L * ∫ x : ℝ, (Ω x)⁻¹)⁻¹ := by
  obtain ⟨hdiv, hMne, hkvne⟩ := coeff_pos_of_sq_lt hM
  have hkm : kv - M ≠ 0 := sub_ne_zero.mpr hMne.symm
  have hnn : 0 ≤ (kv - M) / (2 * kv * L * ∫ x : ℝ, (Ω x)⁻¹) := by
    rw [show (kv - M) / (2 * kv * L * ∫ x : ℝ, (Ω x)⁻¹) =
      ((kv - M) / (2 * kv)) / (L * ∫ x : ℝ, (Ω x)⁻¹) by ring]
    exact div_nonneg hdiv.le (mul_pos hL hI).le
  rw [normalizationConst_def, Real.sq_sqrt hnn]
  field_simp [hkvne, hkm, hL.ne', hI.ne']

/-- Positivity of `normalizationConst Ω M kv L` when `L > 0`, `∫ Ω⁻¹ > 0`, and `M² < k_v²`. -/
theorem normalizationConst_pos {Ω : ℝ → ℝ} {M kv L : ℝ}
    (hL : 0 < L) (hI : 0 < ∫ x : ℝ, (Ω x)⁻¹) (hM : M ^ 2 < kv ^ 2) :
    0 < normalizationConst Ω M kv L := by
  obtain ⟨hdiv, -, -⟩ := coeff_pos_of_sq_lt hM
  rw [normalizationConst_def, show (kv - M) / (2 * kv * L * ∫ x : ℝ, (Ω x)⁻¹) =
    ((kv - M) / (2 * kv)) / (L * ∫ x : ℝ, (Ω x)⁻¹) by ring]
  exact Real.sqrt_pos.mpr (div_pos hdiv (mul_pos hL hI))

/-- Exact Cauchy-hypersurface normalization of the zero-energy state using
`N = normalizationConst Ω M kv L`. -/
theorem cauchyNormSq_zeroEnergyState {Ω : ℝ → ℝ} (hΩ : ∀ x, 0 < Ω x)
    (hI : 0 < ∫ x : ℝ, (Ω x)⁻¹) {L M kv ky σ t : ℝ} (hL : 0 < L) (hM : M ^ 2 < kv ^ 2)
    (hκ : ky ^ 2 + M ^ 2 ≤ kv ^ 2) (hσ : σ ^ 2 = 1) :
    cauchyNormSq Ω L (zeroEnergyState Ω ky M kv σ (normalizationConst Ω M kv L)) t = 1 := by
  have hMne : M ≠ kv := (coeff_pos_of_sq_lt hM).2.1
  have hnorm_mul := normalizationConst_sq_mul hL hI hM
  rw [cauchyNormSq_def]
  have hinner : ∀ y : ℝ, ∫ x : ℝ, Real.sqrt (Matrix.det (spatialMetricMatrix Ω x)) *
      probDensity Ω (zeroEnergyState Ω ky M kv σ (normalizationConst Ω M kv L)) ![t, x, y] =
      L⁻¹ := by
    intro y
    have heq : (fun x : ℝ ↦ Real.sqrt (Matrix.det (spatialMetricMatrix Ω x)) *
        probDensity Ω (zeroEnergyState Ω ky M kv σ (normalizationConst Ω M kv L)) ![t, x, y]) =
        fun x : ℝ ↦ (L * ∫ u : ℝ, (Ω u)⁻¹)⁻¹ * (Ω x)⁻¹ := by
      ext x
      rw [spatialMetricMatrix_det_eq (hΩ x).le,
        probDensity_zeroEnergyState (Ω := Ω) (p := ![t, x, y]) (hΩ x) hκ hMne hσ]
      calc
        Ω x * (normalizationConst Ω M kv L ^ 2 * (2 * kv / (kv - M)) * ((Ω x)⁻¹) ^ 2)
            = (normalizationConst Ω M kv L ^ 2 * (2 * kv / (kv - M))) *
                (Ω x * (Ω x)⁻¹) * (Ω x)⁻¹ := by ring
        _ = (L * ∫ u : ℝ, (Ω u)⁻¹)⁻¹ * (Ω x)⁻¹ := by
          rw [hnorm_mul, mul_inv_cancel₀ (hΩ x).ne', mul_one]
    rw [heq, MeasureTheory.integral_const_mul]
    field_simp [hL.ne', hI.ne']
  simp_rw [hinner]
  rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ L - 0), sub_zero, smul_eq_mul,
    mul_inv_cancel₀ hL.ne']

/-- General normalized probability density formula
`ρ(t, x, y) = (L Ω(x)² ∫ u, Ω(u)⁻¹)⁻¹`. -/
theorem probDensity_normalized_eq {Ω : ℝ → ℝ} {L M kv ky σ t x y : ℝ} (hΩ : 0 < Ω x)
    (hL : 0 < L) (hI : 0 < ∫ u : ℝ, (Ω u)⁻¹) (hM : M ^ 2 < kv ^ 2)
    (hκ : ky ^ 2 + M ^ 2 ≤ kv ^ 2) (hσ : σ ^ 2 = 1) :
    probDensity Ω (zeroEnergyState Ω ky M kv σ (normalizationConst Ω M kv L)) ![t, x, y] =
      (L * Ω x ^ 2 * ∫ u : ℝ, (Ω u)⁻¹)⁻¹ := by
  have hMne : M ≠ kv := (coeff_pos_of_sq_lt hM).2.1
  have hp1 : (![t, x, y] : Fin 3 → ℝ) 1 = x := rfl
  rw [probDensity_zeroEnergyState (Ω := Ω) (p := ![t, x, y]) hΩ hκ hMne hσ, hp1,
    normalizationConst_sq_mul hL hI hM, inv_pow, ← mul_inv]
  congr 1; ring

/-- Normalized scaled probability density formula `P(x) = √g₂ L ρ = (Ω(x) ∫ u, Ω(u)⁻¹)⁻¹`. -/
theorem scaledProbDensity_normalized_eq {Ω : ℝ → ℝ} {L M kv ky σ t x y : ℝ} (hΩ : 0 < Ω x)
    (hL : 0 < L) (hI : 0 < ∫ u : ℝ, (Ω u)⁻¹) (hM : M ^ 2 < kv ^ 2)
    (hκ : ky ^ 2 + M ^ 2 ≤ kv ^ 2) (hσ : σ ^ 2 = 1) :
    scaledProbDensity Ω L (zeroEnergyState Ω ky M kv σ (normalizationConst Ω M kv L)) t x y =
      (Ω x * ∫ u : ℝ, (Ω u)⁻¹)⁻¹ := by
  rw [scaledProbDensity_def, spatialMetricMatrix_det_eq hΩ.le,
    probDensity_normalized_eq hΩ hL hI hM hκ hσ]
  field_simp [hΩ.ne', hL.ne', hI.ne']

/-- The normalized scaled probability density integrates to `1` over `ℝ`. -/
theorem integral_scaledProbDensity_eq_one {Ω : ℝ → ℝ} (hΩ : ∀ x, 0 < Ω x)
    {L M kv ky σ t y : ℝ} (hL : 0 < L) (hI : 0 < ∫ u : ℝ, (Ω u)⁻¹) (hM : M ^ 2 < kv ^ 2)
    (hκ : ky ^ 2 + M ^ 2 ≤ kv ^ 2) (hσ : σ ^ 2 = 1) :
    ∫ x : ℝ,
      scaledProbDensity Ω L (zeroEnergyState Ω ky M kv σ (normalizationConst Ω M kv L)) t x y =
      1 := by
  have heq : (fun x : ℝ ↦
      scaledProbDensity Ω L (zeroEnergyState Ω ky M kv σ (normalizationConst Ω M kv L)) t x y) =
      fun x : ℝ ↦ (∫ u : ℝ, (Ω u)⁻¹)⁻¹ * (Ω x)⁻¹ := by
    ext x; rw [scaledProbDensity_normalized_eq (hΩ x) hL hI hM hκ hσ, mul_inv, mul_comm]
  rw [heq, MeasureTheory.integral_const_mul, inv_mul_cancel₀ hI.ne']

/-- Counterexample showing that the literal spatial metric `diag(-Ω(x), -1)` stated in the paper
disagrees with the pullback of `spacetimeMetricMatrix` whenever `Ω(x) ∉ {0, 1}`, and its
determinant `Ω(x)` differs from `det (spatialMetricMatrix Ω x) = Ω(x)²`. -/
theorem literal_spatialMetric_eq_pullback_false {Ω : ℝ → ℝ} {x : ℝ}
    (h0 : Ω x ≠ 0) (h1 : Ω x ≠ 1) :
    Matrix.diagonal ![-(Ω x), -1] ≠
        Matrix.of (fun i j : Fin 2 ↦ spacetimeMetricMatrix Ω x i.succ j.succ) ∧
      Matrix.det (Matrix.diagonal ![-(Ω x), -1]) = Ω x ∧
      Matrix.det (spatialMetricMatrix Ω x) = Ω x ^ 2 ∧
      Matrix.det (Matrix.diagonal ![-(Ω x), -1]) ≠ Matrix.det (spatialMetricMatrix Ω x) := by
  have hne : Ω x ≠ Ω x ^ 2 := fun h ↦ by
    rcases mul_eq_zero.mp (by linarith : Ω x * (Ω x - 1) = 0) with hz | ho
    · exact h0 hz
    · exact h1 (sub_eq_zero.mp ho)
  have hdet1 : Matrix.det (Matrix.diagonal ![-(Ω x), -1]) = Ω x := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp
  have hdet2 : Matrix.det (spatialMetricMatrix Ω x) = Ω x ^ 2 := by
    have hdiag : spatialMetricMatrix Ω x = Matrix.diagonal ![-(Ω x ^ 2), -1] := by
      ext i j; exact spatialMetricMatrix_apply Ω x i j
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_two]; simp
  refine ⟨?_, hdet1, hdet2, ?_⟩
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.of_apply,
      Fin.succ_zero_eq_one, spacetimeMetricMatrix_apply, Matrix.cons_val_one] at h00
    exact hne (by linarith)
  · rw [hdet1, hdet2]; exact hne

/-- Concrete counterexample at `Ω(x) = x² + 1`: evaluating the Cauchy-hypersurface integral with
the literal `√(Ω(x))` factor from `g₂ = Ω(x)` instead of `√(det g_ij) = Ω(x)` produces a norm
strictly less than `1`. -/
theorem literal_g2_cauchyNorm_ne_one {L M kv ky σ t : ℝ} (hL : 0 < L)
    (hM : M ^ 2 < kv ^ 2) (hκ : ky ^ 2 + M ^ 2 ≤ kv ^ 2) (hσ : σ ^ 2 = 1) :
    ∫ y in Set.Icc (0 : ℝ) L, ∫ x : ℝ,
      Real.sqrt (x ^ 2 + 1) *
        probDensity (fun u ↦ u ^ 2 + 1)
          (zeroEnergyState (fun u ↦ u ^ 2 + 1) ky M kv σ
            (normalizationConst (fun u ↦ u ^ 2 + 1) M kv L)) ![t, x, y] < 1 := by
  let Ω : ℝ → ℝ := fun u ↦ u ^ 2 + 1
  have hΩ_pos : ∀ u : ℝ, 0 < Ω u := fun u ↦ by dsimp only [Ω]; positivity
  have hint_g : Integrable (fun u : ℝ ↦ (Ω u)⁻¹) := by
    simpa [Ω, add_comm] using integrable_inv_one_add_sq
  have hI_val : ∫ u : ℝ, (Ω u)⁻¹ = Real.pi := by
    simpa [Ω, add_comm] using integral_univ_inv_one_add_sq
  have hI_pos : 0 < ∫ u : ℝ, (Ω u)⁻¹ := by rw [hI_val]; exact Real.pi_pos
  let f : ℝ → ℝ := fun x ↦ Real.sqrt (Ω x) / Ω x ^ 2
  let g : ℝ → ℝ := fun x ↦ (Ω x)⁻¹
  have hf_cont : Continuous f :=
    (Continuous.sqrt (by dsimp only [Ω]; fun_prop)).div
      (by dsimp only [Ω]; fun_prop) (fun x ↦ pow_ne_zero 2 (hΩ_pos x).ne')
  have hf_le_g : ∀ x : ℝ, f x ≤ g x := fun x ↦ by
    have h1 : 1 ≤ Ω x := by dsimp only [Ω]; linarith [sq_nonneg x]
    have hsq : Real.sqrt (Ω x) ≤ Ω x :=
      (Real.sqrt_le_sqrt (by nlinarith [h1])).trans_eq (Real.sqrt_sq (hΩ_pos x).le)
    dsimp only [f, g]
    rw [div_le_iff₀ (pow_pos (hΩ_pos x) 2), inv_mul_eq_div, le_div_iff₀ (hΩ_pos x)]
    calc
      Real.sqrt (Ω x) * Ω x ≤ Ω x * Ω x := mul_le_mul_of_nonneg_right hsq (hΩ_pos x).le
      _ = Ω x ^ 2 := (sq _).symm
  have hint_f : Integrable f := hint_g.mono' hf_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))]
      exact hf_le_g x)
  let δ : ℝ := 5⁻¹ * (1 - (Real.sqrt 2)⁻¹)
  have hδ : 0 < δ := mul_pos (by norm_num) (sub_pos.mpr (inv_lt_one_of_one_lt₀
    (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two)))
  have hgap : ∀ x ∈ Set.Icc (1 : ℝ) 2, δ ≤ g x - f x := fun x hx ↦ by
    have hlo : 2 ≤ Ω x := by dsimp only [Ω]; nlinarith [hx.1]
    have hhi : Ω x ≤ 5 := by dsimp only [Ω]; nlinarith [hx.1, hx.2]
    have hinv_le : (Real.sqrt (Ω x))⁻¹ ≤ (Real.sqrt 2)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr two_pos) (Real.sqrt_le_sqrt hlo)
    have hgf : g x - f x = (Ω x)⁻¹ * (1 - (Real.sqrt (Ω x))⁻¹) := by
      dsimp only [f, g]
      have hsq : Real.sqrt (Ω x) ^ 2 = Ω x := Real.sq_sqrt (hΩ_pos x).le
      field_simp [(hΩ_pos x).ne', (Real.sqrt_pos.mpr (hΩ_pos x)).ne']
      nlinarith [hsq]
    rw [hgf]
    refine mul_le_mul ((inv_le_inv₀ (by norm_num) (hΩ_pos x)).mpr hhi)
      (sub_le_sub_left hinv_le 1) (sub_nonneg.mpr (inv_le_one_of_one_le₀
        (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))))
      (inv_nonneg.mpr (hΩ_pos x).le)
  have hint_sub : Integrable (fun x ↦ g x - f x) := hint_g.sub hint_f
  have hpos_diff : 0 < ∫ x : ℝ, (g x - f x) := by
    have h1 : δ ≤ ∫ x in Set.Icc (1 : ℝ) 2, (g x - f x) := by
      have hmono := MeasureTheory.setIntegral_mono_on
        (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        hint_sub.integrableOn measurableSet_Icc hgap
      rwa [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num), show (2 : ℝ) - 1 = 1 by norm_num, one_smul] at hmono
    exact lt_of_lt_of_le hδ (h1.trans (MeasureTheory.setIntegral_le_integral hint_sub
      (Filter.Eventually.of_forall fun x ↦ sub_nonneg.mpr (hf_le_g x))))
  have hf_lt_g : ∫ x : ℝ, f x < ∫ x : ℝ, g x := by
    rw [MeasureTheory.integral_sub hint_g hint_f] at hpos_diff; linarith
  have hinner_val : ∀ y : ℝ, (∫ x : ℝ, Real.sqrt (x ^ 2 + 1) *
      probDensity (fun u ↦ u ^ 2 + 1) (zeroEnergyState (fun u ↦ u ^ 2 + 1) ky M kv σ
        (normalizationConst (fun u ↦ u ^ 2 + 1) M kv L)) ![t, x, y]) =
      (L * Real.pi)⁻¹ * ∫ x : ℝ, f x := fun y ↦ by
    have heq : (fun x : ℝ ↦ Real.sqrt (x ^ 2 + 1) *
        probDensity (fun u ↦ u ^ 2 + 1) (zeroEnergyState (fun u ↦ u ^ 2 + 1) ky M kv σ
          (normalizationConst (fun u ↦ u ^ 2 + 1) M kv L)) ![t, x, y]) =
        fun x : ℝ ↦ (L * Real.pi)⁻¹ * f x := by
      ext x
      change Real.sqrt (Ω x) * probDensity Ω (zeroEnergyState Ω ky M kv σ
        (normalizationConst Ω M kv L)) ![t, x, y] = (L * Real.pi)⁻¹ * f x
      rw [probDensity_normalized_eq (hΩ_pos x) hL hI_pos hM hκ hσ, hI_val]
      dsimp only [f]
      field_simp [hL.ne', Real.pi_pos.ne', (hΩ_pos x).ne']
    rw [heq, MeasureTheory.integral_const_mul]
  simp_rw [hinner_val]
  rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal hL.le, smul_eq_mul]
  have hmul_lt : L * ((L * Real.pi)⁻¹ * ∫ x : ℝ, f x) <
      L * ((L * Real.pi)⁻¹ * ∫ x : ℝ, g x) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hf_lt_g
      (inv_pos.mpr (mul_pos hL Real.pi_pos))) hL
  refine hmul_lt.trans_eq ?_
  have hg_int : ∫ x : ℝ, g x = Real.pi := hI_val
  rw [hg_int]
  field_simp [hL.ne', Real.pi_pos.ne']

end Papers.arxiv_2206_14005

end
