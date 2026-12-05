module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Carson, Ieva Daužickaitė, "Single-Pass
   Nyström Approximation in Mixed Precision", arXiv:2205.13355 (v3),
   https://arxiv.org/abs/2205.13355, DOI: https://doi.org/10.1137/22m154079x. Original paper
   copyright (c) 2022–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13355.NystromOrthonormalFactor

import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Probabilistic Finite-Precision Nyström Error Bounds

Supplementary probabilistic Gaussian finite-precision Nyström spectral-norm error bounds (both for
the first-order expansion and for the exact nonlinear unshifted approximation under the Banach
small-perturbation guard) and their concrete `FloatingPoint.flMatMul` mixed-precision
specializations, accompanying Erin Carson and Ieva Daužickaitė, *Single-Pass Nyström Approximation
in Mixed Precision* (`arXiv:2205.13355v3`, `main_arxiv.tex`). The
deterministic shifted Frobenius-norm Theorem 2.1 of `arXiv:2205.13355v3` is formalized in
`FrobeniusNystrom.lean` and `ShiftedFinitePrecision.lean`.

## Main declarations

- **Gaussian sketch good-event union bound & non-independence**: `nystromSketchScale`,
  `nystromSketchScale_def`, `nystromSketchScale_nonneg`, `nystromSketchScale_sq`,
  `one_le_nystromSketchScale_of_le_two`,
  `measureReal_norm_ge_or_topEigenvectors_singularValues_lt_le`,
  `not_indepFun_id_topEigenvectors_transpose_mul_stdGaussianMatrix`.
- **Probabilistic first-order finite-precision bounds**:
  `measureReal_firstOrder_error_gt_le`, `measureReal_firstOrder_error_sketch_gt_le`,
  `measureReal_firstOrder_error_asymptotic_gt_le`.
- **Probabilistic exact nonlinear & `FloatingPoint.flMatMul` mixed-precision bounds**:
  `measureReal_perturbedPsdNystromApprox_error_poly_gt_le`,
  `measureReal_perturbedPsdNystromApprox_error_gt_le`,
  `measureReal_perturbedPsdNystromApprox_error_sketch_gt_le`,
  `measureReal_perturbedPsdNystromApprox_error_asymptotic_gt_le`, `measurable_flMatMul`,
  `measureReal_perturbedPsdNystromApprox_flMatMul_error_gt_le`,
  `measureReal_perturbedPsdNystromApprox_flMatMul_sketch_error_gt_le`.
-/

public section

namespace Papers.arxiv_2205_13355

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace NNReal

/-! ### 1. Gaussian Sketch Scale, Good-Event Union Bound & Non-Independence -/

section SketchScaleAndUnionBound

/-- The **Gaussian Nyström sketch conditioning scale**
`α⁻¹ * √k * (√n + √k + t) * √(l2PinvCondNumber (A.truncatedSVD k))`. -/
noncomputable def nystromSketchScale (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (t α : ℝ) : ℝ :=
  α⁻¹ * Real.sqrt k * (Real.sqrt n + Real.sqrt k + t) *
    Real.sqrt (l2PinvCondNumber (A.truncatedSVD k))

/-- Definitional expansion of `nystromSketchScale`. -/
theorem nystromSketchScale_def (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (t α : ℝ) :
    nystromSketchScale n k A t α = α⁻¹ * Real.sqrt k * (Real.sqrt n + Real.sqrt k + t) *
      Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) := by rfl

/-- Nonnegativity of `nystromSketchScale n k A t α` for `0 ≤ t` and `0 ≤ α`. -/
theorem nystromSketchScale_nonneg (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) {t α : ℝ}
    (ht : 0 ≤ t) (hα : 0 ≤ α) : 0 ≤ nystromSketchScale n k A t α := by
  rw [nystromSketchScale_def]; positivity

/-- Squared algebraic expansion of `nystromSketchScale`. -/
theorem nystromSketchScale_sq (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (t α : ℝ) :
    nystromSketchScale n k A t α ^ 2 = α⁻¹ ^ 2 * (k : ℝ) *
      (Real.sqrt n + Real.sqrt k + t) ^ 2 * l2PinvCondNumber (A.truncatedSVD k) := by
  rw [nystromSketchScale_def, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k),
    Real.sq_sqrt (l2PinvCondNumber_nonneg _)]

/-- Lower bound `1 ≤ nystromSketchScale n k A t α` whenever `1 ≤ n`, `1 ≤ k`, `A ≠ 0`, `0 ≤ t`,
and `0 < α ≤ 2`. -/
theorem one_le_nystromSketchScale_of_le_two {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ≠ 0) {t α : ℝ} (ht : 0 ≤ t)
    (hα_pos : 0 < α) (hα_le : α ≤ 2) : 1 ≤ nystromSketchScale n k A t α := by
  have hsn : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hsk : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  have htr_ne : A.truncatedSVD k ≠ 0 := fun h0 ↦ by
    have hnorm := l2_opNorm_truncatedSVD_eq_opNorm A hk
    rw [h0, norm_zero] at hnorm; exact hA (norm_eq_zero.mp hnorm.symm)
  have hcond : 1 ≤ Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) :=
    Real.one_le_sqrt.mpr (one_le_l2PinvCondNumber_of_ne_zero htr_ne)
  have hα_inv : (1 / 2 : ℝ) ≤ α⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hα_pos hα_le
  have hαk : (1 / 2 : ℝ) ≤ α⁻¹ * Real.sqrt k := by nlinarith
  have h1 : 1 ≤ α⁻¹ * Real.sqrt k * (Real.sqrt n + Real.sqrt k + t) := by nlinarith
  rw [nystromSketchScale_def]; nlinarith

/-- **Gaussian sketch bad-event union bound**: for `1 ≤ k ≤ n`, positive semidefinite `A`, `0 ≤ t`,
and `0 ≤ α`, the standard Gaussian probability that `‖G‖ ≥ √n + √k + t` or
`σ_{k-1}((topEigenvectors hA hkn)ᵀ * G) < α / √k` is at most `exp (-t² / 2) + exp 1 * α`. -/
theorem measureReal_norm_ge_or_topEigenvectors_singularValues_lt_le {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {t α : ℝ} (ht : 0 ≤ t) (hα : 0 ≤ α) :
    (TauCeti.Probability.stdGaussianMatrix n k).real
        {G | Real.sqrt n + Real.sqrt k + t ≤ ‖G‖ ∨
          (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1) <
            α / Real.sqrt k} ≤
      Real.exp (-t ^ 2 / 2) + Real.exp 1 * α := by
  let μ := TauCeti.Probability.stdGaussianMatrix n k
  let E₁ : Set (Matrix (Fin n) (Fin k) ℝ) := {G | Real.sqrt n + Real.sqrt k + t ≤ ‖G‖}
  let f : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ :=
    fun G ↦ (topEigenvectors hA hkn)ᵀ * G
  let S : Set (Matrix (Fin k) (Fin k) ℝ) :=
    {M | (toEuclideanLin M).singularValues (k - 1) < α / Real.sqrt k}
  have hS_ms : MeasurableSet S := measurableSet_Iio.preimage (measurable_singularValues k k (k - 1))
  have hmp : MeasurePreserving f μ (TauCeti.Probability.stdGaussianMatrix k k) :=
    TauCeti.Probability.measurePreserving_transpose_mul_stdGaussianMatrix (n := k)
      (transpose_topEigenvectors_mul_self hA hkn)
  have hE₂_eq : μ.real (f ⁻¹' S) = (TauCeti.Probability.stdGaussianMatrix k k).real S := by
    rw [measureReal_def, hmp.measure_preimage hS_ms.nullMeasurableSet, ← measureReal_def]
  change μ.real (E₁ ∪ f ⁻¹' S) ≤ _
  refine (measureReal_union_le E₁ (f ⁻¹' S)).trans (add_le_add
    (measureReal_l2_opNorm_ge_stdGaussianMatrix_le n k ht) ?_)
  rw [hE₂_eq]; exact measureReal_singularValues_pred_lt_stdGaussianMatrix_le hk hα

/-- **Non-independence of `G` and `(topEigenvectors hA hkn)ᵀ * G`** under `stdGaussianMatrix n k`
for `1 ≤ k ≤ n` and positive semidefinite `A`. -/
theorem not_indepFun_id_topEigenvectors_transpose_mul_stdGaussianMatrix {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    ¬ ProbabilityTheory.IndepFun id
        (fun G : Matrix (Fin n) (Fin k) ℝ ↦ (topEigenvectors hA hkn)ᵀ * G)
        (TauCeti.Probability.stdGaussianMatrix n k) := by
  intro hind
  let μ := TauCeti.Probability.stdGaussianMatrix n k
  let f : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ :=
    fun G ↦ (topEigenvectors hA hkn)ᵀ * G
  have hf_meas : Measurable f := (continuous_const.matrix_mul continuous_id).measurable
  let i₀ : Fin k := ⟨0, hk⟩
  let ev : Matrix (Fin k) (Fin k) ℝ → ℝ := fun M ↦ M i₀ i₀
  let X : Matrix (Fin n) (Fin k) ℝ → ℝ := ev ∘ f
  have hind_XX : IndepFun X X μ :=
    (hind.comp hf_meas measurable_id).comp Matrix.measurable_apply Matrix.measurable_apply
  have hcomap : MeasurableSet[MeasurableSpace.comap X inferInstance] (X ⁻¹' Set.Iic 0) :=
    ⟨Set.Iic 0, measurableSet_Iic, rfl⟩
  have hmul : μ.real (X ⁻¹' Set.Iic 0) = μ.real (X ⁻¹' Set.Iic 0) * μ.real (X ⁻¹' Set.Iic 0) := by
    have hmeas : μ (X ⁻¹' Set.Iic 0) = μ (X ⁻¹' Set.Iic 0) * μ (X ⁻¹' Set.Iic 0) := by
      simpa only [Set.inter_self] using hind_XX.meas_inter hcomap hcomap
    simpa only [measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal hmeas
  have hmp_X : MeasurePreserving X μ (gaussianReal 0 1) :=
    ((measurePreserving_eval (fun _ : Fin k × Fin k ↦ gaussianReal 0 1) (i₀, i₀)).comp
      (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix k k)).comp
      (TauCeti.Probability.measurePreserving_transpose_mul_stdGaussianMatrix (n := k)
        (transpose_topEigenvectors_mul_self hA hkn))
  have hp_half : μ.real (X ⁻¹' Set.Iic 0) = 1 / 2 := by
    rw [measureReal_def, hmp_X.measure_preimage measurableSet_Iic.nullMeasurableSet,
      ← measureReal_def, ← ProbabilityTheory.cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_zero_one]
    simp
  rw [hp_half] at hmul; norm_num at hmul

end SketchScaleAndUnionBound

/-! ### 2. Probabilistic First-Order and Nonlinear Finite-Precision Nyström Bounds -/

section ProbabilisticErrorBounds

private lemma goodEvent_ratio_and_gram_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1)) {t α : ℝ} (hα : 0 < α)
    {G : Matrix (Fin n) (Fin k) ℝ} (hG_norm : ‖G‖ < Real.sqrt n + Real.sqrt k + t)
    (hσ_ge : α / Real.sqrt k ≤
      (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1)) :
    0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1) ∧
    Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) * ‖G‖ /
        (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1) ≤
      nystromSketchScale n k A t α ∧
    ‖((orthonormalFactor hkn G)ᵀ * A * orthonormalFactor hkn G)⁻¹‖ ≤
      α⁻¹ ^ 2 * (k : ℝ) * (Real.sqrt n + Real.sqrt k + t) ^ 2 /
        (toEuclideanLin A).singularValues (k - 1) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hq_pos : 0 < α / Real.sqrt k := div_pos hα (Real.sqrt_pos.mpr hk_pos)
  have hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1) :=
    hq_pos.trans_le hσ_ge
  have hsum_nn : 0 ≤ Real.sqrt n + Real.sqrt k + t := (norm_nonneg G).trans hG_norm.le
  have hratio : Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) * ‖G‖ /
      (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1) ≤
      nystromSketchScale n k A t α := by
    refine (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hG_norm.le (Real.sqrt_nonneg _)) hq_pos hσ_ge).trans_eq ?_
    rw [nystromSketchScale_def, div_div_eq_mul_div, div_eq_mul_inv]; ring
  obtain ⟨hG_fac, _⟩ := orthonormalFactor_mul_sqrt_of_topEigenvectors hk hkn hA hσW
  have hgram := l2_opNorm_inv_transpose_mul_self_qr_le hk hkn hA hσA hG_fac.symm
    (transpose_orthonormalFactor_mul_self hkn G) hσW
  refine ⟨hσW, hratio, hgram.trans ((div_le_div₀ (by positivity)
    (pow_le_pow_left₀ (norm_nonneg G) hG_norm.le 2) (mul_pos hσA (sq_pos_of_pos hq_pos))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_pos.le hσ_ge 2) hσA.le)).trans_eq ?_)⟩
  rw [div_pow, Real.sq_sqrt hk_pos.le]; field_simp [hσA.ne', hα.ne', hk_pos.ne']

private lemma firstOrder_error_le_on_goodEvent {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1)) {t α c u_p : ℝ}
    (hα : 0 < α) {Δ : Matrix (Fin n) (Fin k) ℝ}
    (hΔ : ‖Δ‖ ≤ nystromFinPrecEstimate c n u_p A)
    {G : Matrix (Fin n) (Fin k) ℝ} (hG_norm : ‖G‖ < Real.sqrt n + Real.sqrt k + t)
    (hσ_ge : α / Real.sqrt k ≤
      (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1)) :
    psdNystromError A (orthonormalFactor hkn G) = psdNystromError A G ∧
    ‖A - (psdNystromApprox A (orthonormalFactor hkn G) +
        nystromFirstOrderPerturb A (orthonormalFactor hkn G) Δ)‖ ≤
      ‖A - psdNystromApprox A (orthonormalFactor hkn G)‖ +
        nystromFinPrecEstimate c n u_p A * nystromSketchScale n k A t α *
          (2 + nystromSketchScale n k A t α) := by
  obtain ⟨hσW, hB_le, _⟩ := goodEvent_ratio_and_gram_le hk hkn hA hσA hα hG_norm hσ_ge
  obtain ⟨hG_fac, _⟩ := orthonormalFactor_mul_sqrt_of_topEigenvectors hk hkn hA hσW
  have hdet := l2_opNorm_sub_add_nystromFirstOrderPerturb_qr_le hk hkn hA hσA hG_fac.symm
    (transpose_orthonormalFactor_mul_self hkn G) hσW hΔ
  have hest_nn : 0 ≤ nystromFinPrecEstimate c n u_p A := (norm_nonneg Δ).trans hΔ
  have hB_nn : 0 ≤ Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) * ‖G‖ /
      (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1) := by positivity
  have hpoly : Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) * ‖G‖ /
        (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1) *
        (2 + Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) * ‖G‖ /
          (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1)) ≤
      nystromSketchScale n k A t α * (2 + nystromSketchScale n k A t α) := by nlinarith
  have hstep := mul_le_mul_of_nonneg_left hpoly hest_nn
  rw [← mul_assoc] at hstep; rw [psdNystromError_def] at hdet
  exact ⟨psdNystromError_orthonormalFactor_eq hk hkn hA hσW, by linarith⟩

/-- **Probabilistic first-order finite-precision Nyström error bound (`B * (2 + B)` form)**:
for `1 ≤ k ≤ n`, positive semidefinite `A` with `0 < σ_{k-1}(A)`, `0 ≤ t`, `0 < α`, and any
perturbation family `Δ` satisfying `∀ G, ‖Δ G‖ ≤ nystromFinPrecEstimate c n u_p A`, the Gaussian
probability that `‖A - (psdNystromApprox A (Q G) + nystromFirstOrderPerturb A (Q G) (Δ G))‖`
exceeds `‖A - psdNystromApprox A (Q G)‖ + nystromFinPrecEstimate c n u_p A * B * (2 + B)`
(`Q = orthonormalFactor hkn`, `B = nystromSketchScale n k A t α`) is at most
`exp (-t² / 2) + exp 1 * α`. -/
theorem measureReal_firstOrder_error_gt_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1)) {t α c u_p : ℝ}
    (ht : 0 ≤ t) (hα : 0 < α) {Δ : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hΔ : ∀ G, ‖Δ G‖ ≤ nystromFinPrecEstimate c n u_p A) :
    (TauCeti.Probability.stdGaussianMatrix n k).real
        {G | ‖A - psdNystromApprox A (orthonormalFactor hkn G)‖ +
            nystromFinPrecEstimate c n u_p A * nystromSketchScale n k A t α *
              (2 + nystromSketchScale n k A t α) <
          ‖A - (psdNystromApprox A (orthonormalFactor hkn G) +
            nystromFirstOrderPerturb A (orthonormalFactor hkn G) (Δ G))‖} ≤
      Real.exp (-t ^ 2 / 2) + Real.exp 1 * α := by
  refine (measureReal_mono fun G hbad ↦ ?_).trans
    (measureReal_norm_ge_or_topEigenvectors_singularValues_lt_le hk hkn hA ht hα.le)
  by_contra hgood; simp only [Set.mem_ofPred, not_or, not_le, not_lt] at hgood
  linarith [(firstOrder_error_le_on_goodEvent hk hkn hA hσA hα (hΔ G) hgood.1 hgood.2).2,
    Set.mem_ofPred.mp hbad]

/-- **Probabilistic first-order finite-precision Nyström error bound relative to
`psdNystromApprox A G`**: since `psdNystromApprox A (orthonormalFactor hkn G)` equals
`psdNystromApprox A G` on the good event, the same `exp (-t² / 2) + exp 1 * α` bound holds with
`‖A - psdNystromApprox A G‖` as baseline. -/
theorem measureReal_firstOrder_error_sketch_gt_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1)) {t α c u_p : ℝ}
    (ht : 0 ≤ t) (hα : 0 < α) {Δ : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hΔ : ∀ G, ‖Δ G‖ ≤ nystromFinPrecEstimate c n u_p A) :
    (TauCeti.Probability.stdGaussianMatrix n k).real
        {G | ‖A - psdNystromApprox A G‖ +
            nystromFinPrecEstimate c n u_p A * nystromSketchScale n k A t α *
              (2 + nystromSketchScale n k A t α) <
          ‖A - (psdNystromApprox A (orthonormalFactor hkn G) +
            nystromFirstOrderPerturb A (orthonormalFactor hkn G) (Δ G))‖} ≤
      Real.exp (-t ^ 2 / 2) + Real.exp 1 * α := by
  refine (measureReal_mono fun G hbad ↦ ?_).trans
    (measureReal_norm_ge_or_topEigenvectors_singularValues_lt_le hk hkn hA ht hα.le)
  by_contra hgood; simp only [Set.mem_ofPred, not_or, not_le, not_lt] at hgood
  obtain ⟨herr, hle⟩ := firstOrder_error_le_on_goodEvent hk hkn hA hσA hα (hΔ G) hgood.1 hgood.2
  simp only [psdNystromError_def] at herr
  rw [herr] at hle; linarith [Set.mem_ofPred.mp hbad]

/-- **Asymptotic monomial form of the probabilistic first-order Nyström bound**: under
`2 ≤ nystromSketchScale n k A t α`, `B * (2 + B) ≤ 2 * B ^ 2`, yielding the explicit `α⁻¹ ^ 2`
monomial bound with failure probability at most `exp (-t² / 2) + exp 1 * α`. -/
theorem measureReal_firstOrder_error_asymptotic_gt_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1)) {t α c u_p : ℝ}
    (ht : 0 ≤ t) (hα : 0 < α) (hscale : 2 ≤ nystromSketchScale n k A t α)
    {Δ : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hΔ : ∀ G, ‖Δ G‖ ≤ nystromFinPrecEstimate c n u_p A) :
    (TauCeti.Probability.stdGaussianMatrix n k).real
        {G | ‖A - psdNystromApprox A (orthonormalFactor hkn G)‖ +
            2 * α⁻¹ ^ 2 * Real.sqrt n * (k : ℝ) * (Real.sqrt n + Real.sqrt k + t) ^ 2 *
              FloatingPoint.highamTildeGamma c n u_p * ‖A‖ *
              l2PinvCondNumber (A.truncatedSVD k) <
          ‖A - (psdNystromApprox A (orthonormalFactor hkn G) +
            nystromFirstOrderPerturb A (orthonormalFactor hkn G) (Δ G))‖} ≤
      Real.exp (-t ^ 2 / 2) + Real.exp 1 * α := by
  refine (measureReal_mono fun G hbad ↦ ?_).trans
    (measureReal_firstOrder_error_gt_le hk hkn hA hσA ht hα hΔ)
  have hest_nn : 0 ≤ nystromFinPrecEstimate c n u_p A := (norm_nonneg (Δ G)).trans (hΔ G)
  have hquad : nystromSketchScale n k A t α * (2 + nystromSketchScale n k A t α) ≤
      2 * nystromSketchScale n k A t α ^ 2 := by nlinarith
  have hmul : nystromFinPrecEstimate c n u_p A * nystromSketchScale n k A t α *
        (2 + nystromSketchScale n k A t α) ≤
      2 * α⁻¹ ^ 2 * Real.sqrt n * (k : ℝ) * (Real.sqrt n + Real.sqrt k + t) ^ 2 *
        FloatingPoint.highamTildeGamma c n u_p * ‖A‖ * l2PinvCondNumber (A.truncatedSVD k) := by
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hquad hest_nn).trans_eq ?_
    rw [nystromSketchScale_sq, nystromFinPrecEstimate_def]; ring
  exact Set.mem_ofPred.mpr (by linarith [Set.mem_ofPred.mp hbad])

private lemma nonlinear_error_le_on_goodEvent {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1)) {t α c u_p : ℝ}
    (hα : 0 < α)
    (hsmall : α⁻¹ ^ 2 * Real.sqrt n * (k : ℝ) * (Real.sqrt n + Real.sqrt k + t) ^ 2 *
        FloatingPoint.highamTildeGamma c n u_p * l2PinvCondNumber (A.truncatedSVD k) ≤ 1 / 2)
    {Δ : Matrix (Fin n) (Fin k) ℝ} (hΔ : ‖Δ‖ ≤ nystromFinPrecEstimate c n u_p A)
    {G : Matrix (Fin n) (Fin k) ℝ} (hG_norm : ‖G‖ < Real.sqrt n + Real.sqrt k + t)
    (hσ_ge : α / Real.sqrt k ≤
      (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1)) :
    psdNystromError A (orthonormalFactor hkn G) = psdNystromError A G ∧
    ‖A - perturbedPsdNystromApprox A (orthonormalFactor hkn G) Δ‖ ≤
      ‖A - psdNystromApprox A (orthonormalFactor hkn G)‖ +
        nystromFinPrecEstimate c n u_p A *
          (1 + 4 * nystromSketchScale n k A t α + 2 * nystromSketchScale n k A t α ^ 2) := by
  obtain ⟨hσW, hB_le, hgram_le⟩ := goodEvent_ratio_and_gram_le hk hkn hA hσA hα hG_norm hσ_ge
  obtain ⟨hG_fac, _⟩ := orthonormalFactor_mul_sqrt_of_topEigenvectors hk hkn hA hσW
  have hest_nn : 0 ≤ nystromFinPrecEstimate c n u_p A := (norm_nonneg Δ).trans hΔ
  have hprod_half : ‖((orthonormalFactor hkn G)ᵀ * A * orthonormalFactor hkn G)⁻¹‖ * ‖Δ‖ ≤
      1 / 2 := by
    refine (mul_le_mul hgram_le hΔ (norm_nonneg _) (by positivity)).trans
      ((le_of_eq ?_).trans hsmall)
    rw [nystromFinPrecEstimate_def, l2PinvCondNumber_truncatedSVD hk hσA]; ring
  have hdet := l2_opNorm_sub_perturbedPsdNystromApprox_qr_le hk hkn hA hσA hG_fac.symm
    (transpose_orthonormalFactor_mul_self hkn G) hσW hΔ hprod_half
  rw [psdNystromError_def] at hdet
  have hB_nn : 0 ≤ Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) * ‖G‖ /
      (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1) := by positivity
  have hpoly : 1 + 4 * (Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) * ‖G‖ /
        (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1)) +
      2 * (Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) * ‖G‖ /
        (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1)) ^ 2 ≤
      1 + 4 * nystromSketchScale n k A t α + 2 * nystromSketchScale n k A t α ^ 2 := by
    nlinarith [pow_le_pow_left₀ hB_nn hB_le 2]
  exact ⟨psdNystromError_orthonormalFactor_eq hk hkn hA hσW,
    by linarith [mul_le_mul_of_nonneg_left hpoly hest_nn]⟩

/-- **Probabilistic exact nonlinear finite-precision Nyström error bound (polynomial form)**:
under `α⁻¹ ^ 2 * √n * k * (√n + √k + t) ^ 2 * highamTildeGamma c n u_p * κ(A_k) ≤ 1 / 2`, the true
nonlinear approximation `perturbedPsdNystromApprox A (orthonormalFactor hkn G) (Δ G)` satisfies the
`(1 + 4 B + 2 B²)` bound with failure probability at most `exp (-t² / 2) + exp 1 * α`. -/
theorem measureReal_perturbedPsdNystromApprox_error_poly_gt_le {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1)) {t α c u_p : ℝ}
    (ht : 0 ≤ t) (hα : 0 < α)
    (hsmall : α⁻¹ ^ 2 * Real.sqrt n * (k : ℝ) * (Real.sqrt n + Real.sqrt k + t) ^ 2 *
        FloatingPoint.highamTildeGamma c n u_p * l2PinvCondNumber (A.truncatedSVD k) ≤ 1 / 2)
    {Δ : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hΔ : ∀ G, ‖Δ G‖ ≤ nystromFinPrecEstimate c n u_p A) :
    (TauCeti.Probability.stdGaussianMatrix n k).real
        {G | ‖A - psdNystromApprox A (orthonormalFactor hkn G)‖ +
            nystromFinPrecEstimate c n u_p A *
              (1 + 4 * nystromSketchScale n k A t α + 2 * nystromSketchScale n k A t α ^ 2) <
          ‖A - perturbedPsdNystromApprox A (orthonormalFactor hkn G) (Δ G)‖} ≤
      Real.exp (-t ^ 2 / 2) + Real.exp 1 * α := by
  refine (measureReal_mono fun G hbad ↦ ?_).trans
    (measureReal_norm_ge_or_topEigenvectors_singularValues_lt_le hk hkn hA ht hα.le)
  by_contra hgood; simp only [Set.mem_ofPred, not_or, not_le, not_lt] at hgood
  linarith [(nonlinear_error_le_on_goodEvent hk hkn hA hσA hα hsmall (hΔ G) hgood.1 hgood.2).2,
    Set.mem_ofPred.mp hbad]

/-- **Repaired probabilistic finite-precision Nyström error bound (monomial `7 * α⁻¹ ^ 2` form)**
under `hsmall ≤ 1 / 2` and `1 ≤ nystromSketchScale n k A t α` (`1 + 4 B + 2 B² ≤ 7 B²`). -/
theorem measureReal_perturbedPsdNystromApprox_error_gt_le {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1)) {t α c u_p : ℝ}
    (ht : 0 ≤ t) (hα : 0 < α) (hscale : 1 ≤ nystromSketchScale n k A t α)
    (hsmall : α⁻¹ ^ 2 * Real.sqrt n * (k : ℝ) * (Real.sqrt n + Real.sqrt k + t) ^ 2 *
        FloatingPoint.highamTildeGamma c n u_p * l2PinvCondNumber (A.truncatedSVD k) ≤ 1 / 2)
    {Δ : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hΔ : ∀ G, ‖Δ G‖ ≤ nystromFinPrecEstimate c n u_p A) :
    (TauCeti.Probability.stdGaussianMatrix n k).real
        {G | ‖A - psdNystromApprox A (orthonormalFactor hkn G)‖ +
            7 * α⁻¹ ^ 2 * Real.sqrt n * (k : ℝ) * (Real.sqrt n + Real.sqrt k + t) ^ 2 *
              FloatingPoint.highamTildeGamma c n u_p * ‖A‖ *
              l2PinvCondNumber (A.truncatedSVD k) <
          ‖A - perturbedPsdNystromApprox A (orthonormalFactor hkn G) (Δ G)‖} ≤
      Real.exp (-t ^ 2 / 2) + Real.exp 1 * α := by
  refine (measureReal_mono fun G hbad ↦ ?_).trans
    (measureReal_perturbedPsdNystromApprox_error_poly_gt_le hk hkn hA hσA ht hα hsmall hΔ)
  have hest_nn : 0 ≤ nystromFinPrecEstimate c n u_p A := (norm_nonneg (Δ G)).trans (hΔ G)
  have hpoly : 1 + 4 * nystromSketchScale n k A t α + 2 * nystromSketchScale n k A t α ^ 2 ≤
      7 * nystromSketchScale n k A t α ^ 2 := by
    nlinarith [sq_nonneg (nystromSketchScale n k A t α - 1)]
  have hmul : nystromFinPrecEstimate c n u_p A *
        (1 + 4 * nystromSketchScale n k A t α + 2 * nystromSketchScale n k A t α ^ 2) ≤
      7 * α⁻¹ ^ 2 * Real.sqrt n * (k : ℝ) * (Real.sqrt n + Real.sqrt k + t) ^ 2 *
        FloatingPoint.highamTildeGamma c n u_p * ‖A‖ * l2PinvCondNumber (A.truncatedSVD k) := by
    refine (mul_le_mul_of_nonneg_left hpoly hest_nn).trans_eq ?_
    rw [nystromSketchScale_sq, nystromFinPrecEstimate_def]; ring
  exact Set.mem_ofPred.mpr (by linarith [Set.mem_ofPred.mp hbad])

/-- **Repaired probabilistic finite-precision Nyström error bound relative to
`psdNystromApprox A G`**: since `psdNystromApprox A (orthonormalFactor hkn G)` equals
`psdNystromApprox A G` on the good event, the same `7 * α⁻¹ ^ 2` bound holds with
`‖A - psdNystromApprox A G‖` as baseline. -/
theorem measureReal_perturbedPsdNystromApprox_error_sketch_gt_le {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1)) {t α c u_p : ℝ}
    (ht : 0 ≤ t) (hα : 0 < α) (hscale : 1 ≤ nystromSketchScale n k A t α)
    (hsmall : α⁻¹ ^ 2 * Real.sqrt n * (k : ℝ) * (Real.sqrt n + Real.sqrt k + t) ^ 2 *
        FloatingPoint.highamTildeGamma c n u_p * l2PinvCondNumber (A.truncatedSVD k) ≤ 1 / 2)
    {Δ : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hΔ : ∀ G, ‖Δ G‖ ≤ nystromFinPrecEstimate c n u_p A) :
    (TauCeti.Probability.stdGaussianMatrix n k).real
        {G | ‖A - psdNystromApprox A G‖ +
            7 * α⁻¹ ^ 2 * Real.sqrt n * (k : ℝ) * (Real.sqrt n + Real.sqrt k + t) ^ 2 *
              FloatingPoint.highamTildeGamma c n u_p * ‖A‖ *
              l2PinvCondNumber (A.truncatedSVD k) <
          ‖A - perturbedPsdNystromApprox A (orthonormalFactor hkn G) (Δ G)‖} ≤
      Real.exp (-t ^ 2 / 2) + Real.exp 1 * α := by
  refine (measureReal_mono fun G hbad ↦ ?_).trans
    (measureReal_norm_ge_or_topEigenvectors_singularValues_lt_le hk hkn hA ht hα.le)
  by_contra hgood; simp only [Set.mem_ofPred, not_or, not_le, not_lt] at hgood
  obtain ⟨herr, hle⟩ :=
    nonlinear_error_le_on_goodEvent hk hkn hA hσA hα hsmall (hΔ G) hgood.1 hgood.2
  simp only [psdNystromError_def] at herr
  have hest_nn : 0 ≤ nystromFinPrecEstimate c n u_p A := (norm_nonneg (Δ G)).trans (hΔ G)
  have hpoly : 1 + 4 * nystromSketchScale n k A t α + 2 * nystromSketchScale n k A t α ^ 2 ≤
      7 * nystromSketchScale n k A t α ^ 2 := by
    nlinarith [sq_nonneg (nystromSketchScale n k A t α - 1)]
  have hmul : nystromFinPrecEstimate c n u_p A *
        (1 + 4 * nystromSketchScale n k A t α + 2 * nystromSketchScale n k A t α ^ 2) ≤
      7 * α⁻¹ ^ 2 * Real.sqrt n * (k : ℝ) * (Real.sqrt n + Real.sqrt k + t) ^ 2 *
        FloatingPoint.highamTildeGamma c n u_p * ‖A‖ * l2PinvCondNumber (A.truncatedSVD k) := by
    refine (mul_le_mul_of_nonneg_left hpoly hest_nn).trans_eq ?_
    rw [nystromSketchScale_sq, nystromFinPrecEstimate_def]; ring
  rw [herr] at hle; linarith [Set.mem_ofPred.mp hbad]

/-- **Tightened asymptotic monomial nonlinear bound (`17 / 4` constant)** when
`2 ≤ nystromSketchScale n k A t α` (`1 + 4 B + 2 B² ≤ (17 / 4) B²`). -/
theorem measureReal_perturbedPsdNystromApprox_error_asymptotic_gt_le {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1)) {t α c u_p : ℝ}
    (ht : 0 ≤ t) (hα : 0 < α) (hscale : 2 ≤ nystromSketchScale n k A t α)
    (hsmall : α⁻¹ ^ 2 * Real.sqrt n * (k : ℝ) * (Real.sqrt n + Real.sqrt k + t) ^ 2 *
        FloatingPoint.highamTildeGamma c n u_p * l2PinvCondNumber (A.truncatedSVD k) ≤ 1 / 2)
    {Δ : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hΔ : ∀ G, ‖Δ G‖ ≤ nystromFinPrecEstimate c n u_p A) :
    (TauCeti.Probability.stdGaussianMatrix n k).real
        {G | ‖A - psdNystromApprox A (orthonormalFactor hkn G)‖ +
            (17 / 4 : ℝ) * α⁻¹ ^ 2 * Real.sqrt n * (k : ℝ) *
              (Real.sqrt n + Real.sqrt k + t) ^ 2 *
              FloatingPoint.highamTildeGamma c n u_p * ‖A‖ *
              l2PinvCondNumber (A.truncatedSVD k) <
          ‖A - perturbedPsdNystromApprox A (orthonormalFactor hkn G) (Δ G)‖} ≤
      Real.exp (-t ^ 2 / 2) + Real.exp 1 * α := by
  refine (measureReal_mono fun G hbad ↦ ?_).trans
    (measureReal_perturbedPsdNystromApprox_error_poly_gt_le hk hkn hA hσA ht hα hsmall hΔ)
  have hest_nn : 0 ≤ nystromFinPrecEstimate c n u_p A := (norm_nonneg (Δ G)).trans (hΔ G)
  have hpoly : 1 + 4 * nystromSketchScale n k A t α + 2 * nystromSketchScale n k A t α ^ 2 ≤
      (17 / 4 : ℝ) * nystromSketchScale n k A t α ^ 2 := by
    nlinarith [sq_nonneg (nystromSketchScale n k A t α - 2)]
  have hmul : nystromFinPrecEstimate c n u_p A *
        (1 + 4 * nystromSketchScale n k A t α + 2 * nystromSketchScale n k A t α ^ 2) ≤
      (17 / 4 : ℝ) * α⁻¹ ^ 2 * Real.sqrt n * (k : ℝ) * (Real.sqrt n + Real.sqrt k + t) ^ 2 *
        FloatingPoint.highamTildeGamma c n u_p * ‖A‖ * l2PinvCondNumber (A.truncatedSVD k) := by
    refine (mul_le_mul_of_nonneg_left hpoly hest_nn).trans_eq ?_
    rw [nystromSketchScale_sq, nystromFinPrecEstimate_def]; ring
  exact Set.mem_ofPred.mpr (by linarith [Set.mem_ofPred.mp hbad])

private lemma measurable_flSum {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x η : Ω → Fin m → ℝ} (hx : ∀ i, Measurable fun ω ↦ x ω i)
    (hη : ∀ i, Measurable fun ω ↦ η ω i) :
    Measurable fun ω ↦ FloatingPoint.flSum (x ω) (η ω) := by
  induction m with
  | zero => simp [FloatingPoint.flSum_zero]
  | succ r ih =>
    cases r with
    | zero => simpa [FloatingPoint.flSum_one] using hx 0
    | succ d =>
      simp_rw [FloatingPoint.flSum_succ_succ]
      exact ((ih (fun i ↦ hx i.castSucc) (fun i ↦ hη i.castSucc)).add (hx (Fin.last _))).mul
        (measurable_const.add (hη (Fin.last _)))

/-- Borel measurability of floating-point matrix multiplication `FloatingPoint.flMatMul` when the
matrix factors and rounding schedules are measurable. -/
theorem measurable_flMatMul {m n l : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Matrix (Fin m) (Fin n) ℝ} {N : Ω → Matrix (Fin n) (Fin l) ℝ}
    {δ η : Ω → Fin m → Fin l → Fin n → ℝ} (hM : Measurable M) (hN : Measurable N)
    (hδ : ∀ i j r, Measurable fun ω ↦ δ ω i j r) (hη : ∀ i j r, Measurable fun ω ↦ η ω i j r) :
    Measurable fun ω ↦ FloatingPoint.flMatMul (M ω) (N ω) (δ ω) (η ω) :=
  Measurable.of_eval_matrix _ fun i j ↦ by
    simp_rw [FloatingPoint.flMatMul_apply, FloatingPoint.flDot_def]
    exact measurable_flSum
      (fun r ↦ ((Matrix.measurable_apply.comp hM).mul (Matrix.measurable_apply.comp hN)).mul
        (measurable_const.add (hδ i j r)))
      (fun r ↦ hη i j r)

/-- **Concrete `FloatingPoint.flMatMul` mixed-precision Nyström error bound** for stabilized
single-pass Nyström sketching with sketch product
`Ŷ = FloatingPoint.flMatMul A (orthonormalFactor hkn G) (δ G) (η G)` computed in precision `u_p`
(`|δ G i j m| ≤ u_p`, `|η G i j m| ≤ u_p`, `√k * n * u_p < 1`). -/
theorem measureReal_perturbedPsdNystromApprox_flMatMul_error_gt_le {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1)) {t α u_p : ℝ}
    (ht : 0 ≤ t) (hα : 0 < α) (hu : 0 ≤ u_p) (hnu : Real.sqrt k * (n : ℝ) * u_p < 1)
    (hscale : 1 ≤ nystromSketchScale n k A t α)
    (hsmall : α⁻¹ ^ 2 * Real.sqrt n * (k : ℝ) * (Real.sqrt n + Real.sqrt k + t) ^ 2 *
        FloatingPoint.highamTildeGamma (Real.sqrt k) n u_p *
        l2PinvCondNumber (A.truncatedSVD k) ≤ 1 / 2)
    (δ η : Matrix (Fin n) (Fin k) ℝ → Fin n → Fin k → Fin n → ℝ)
    (hδ : ∀ G i j m, |δ G i j m| ≤ u_p) (hη : ∀ G i j m, |η G i j m| ≤ u_p) :
    (TauCeti.Probability.stdGaussianMatrix n k).real
        {G | ‖A - psdNystromApprox A (orthonormalFactor hkn G)‖ +
            7 * α⁻¹ ^ 2 * Real.sqrt n * (k : ℝ) * (Real.sqrt n + Real.sqrt k + t) ^ 2 *
              FloatingPoint.highamTildeGamma (Real.sqrt k) n u_p * ‖A‖ *
              l2PinvCondNumber (A.truncatedSVD k) <
          ‖A - perturbedPsdNystromApprox A (orthonormalFactor hkn G)
            (FloatingPoint.flMatMul A (orthonormalFactor hkn G) (δ G) (η G) -
              A * orthonormalFactor hkn G)‖} ≤
      Real.exp (-t ^ 2 / 2) + Real.exp 1 * α := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine measureReal_perturbedPsdNystromApprox_error_gt_le hk hkn hA hσA ht hα hscale hsmall
    fun G ↦ ?_
  rw [norm_sub_rev]
  simpa only [Fintype.card_fin] using l2_opNorm_sub_flMatMul_le_nystromFinPrecEstimate A
    (transpose_orthonormalFactor_mul_self hkn G) hu
    (by simpa only [Fintype.card_fin] using hnu) (hδ G) (hη G)

/-- **Concrete `FloatingPoint.flMatMul` mixed-precision Nyström error bound relative to
`psdNystromApprox A G`** with sketch product
`Ŷ = FloatingPoint.flMatMul A (orthonormalFactor hkn G) (δ G) (η G)` computed in precision `u_p`. -/
theorem measureReal_perturbedPsdNystromApprox_flMatMul_sketch_error_gt_le {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1)) {t α u_p : ℝ}
    (ht : 0 ≤ t) (hα : 0 < α) (hu : 0 ≤ u_p) (hnu : Real.sqrt k * (n : ℝ) * u_p < 1)
    (hscale : 1 ≤ nystromSketchScale n k A t α)
    (hsmall : α⁻¹ ^ 2 * Real.sqrt n * (k : ℝ) * (Real.sqrt n + Real.sqrt k + t) ^ 2 *
        FloatingPoint.highamTildeGamma (Real.sqrt k) n u_p *
        l2PinvCondNumber (A.truncatedSVD k) ≤ 1 / 2)
    (δ η : Matrix (Fin n) (Fin k) ℝ → Fin n → Fin k → Fin n → ℝ)
    (hδ : ∀ G i j m, |δ G i j m| ≤ u_p) (hη : ∀ G i j m, |η G i j m| ≤ u_p) :
    (TauCeti.Probability.stdGaussianMatrix n k).real
        {G | ‖A - psdNystromApprox A G‖ +
            7 * α⁻¹ ^ 2 * Real.sqrt n * (k : ℝ) * (Real.sqrt n + Real.sqrt k + t) ^ 2 *
              FloatingPoint.highamTildeGamma (Real.sqrt k) n u_p * ‖A‖ *
              l2PinvCondNumber (A.truncatedSVD k) <
          ‖A - perturbedPsdNystromApprox A (orthonormalFactor hkn G)
            (FloatingPoint.flMatMul A (orthonormalFactor hkn G) (δ G) (η G) -
              A * orthonormalFactor hkn G)‖} ≤
      Real.exp (-t ^ 2 / 2) + Real.exp 1 * α := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine measureReal_perturbedPsdNystromApprox_error_sketch_gt_le hk hkn hA hσA ht hα hscale hsmall
    fun G ↦ ?_
  rw [norm_sub_rev]
  simpa only [Fintype.card_fin] using l2_opNorm_sub_flMatMul_le_nystromFinPrecEstimate A
    (transpose_orthonormalFactor_mul_self hkn G) hu
    (by simpa only [Fintype.card_fin] using hnu) (hδ G) (hη G)

end ProbabilisticErrorBounds

end Papers.arxiv_2205_13355
