module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Asher Roberts, "The Multivariate Rate of Convergence for Selberg's Central Limit Theorem",
arXiv:2212.01411 (Ann. Appl. Probab., 2024), https://arxiv.org/abs/2212.01411
(DOI: https://doi.org/10.1214/23-aap2042). Original paper copyright (c) 2024 Asher Roberts,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2212_01411.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Papers.arxiv_2212_01411.PrimeCovariance
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian Comparison (Proposition 7), Refutation, and Bivariate Density

This module proves the repaired Gaussian comparison bound for Proposition 7 of Asher Roberts
(`arXiv:2212.01411`), refutes the literal
`O(1 / log log T)` bound stated in the paper, and establishes the explicit bivariate Gaussian
density integral formula for `targetCovMatrix α` used in Corollary 1.

## Main declarations

- `SelbergCLT.dudleyDist_multivariateGaussian_tildeCovMatrix_targetCovMatrix_isBigO`:
  repaired upper bound `O(log log log T / log log T)` on the Dudley distance between the
  centered Gaussian with covariance `tildeCovMatrix` and the target Gaussian with covariance
  `targetCovMatrix α`.
- `SelbergCLT.dudleyDist_multivariateGaussian_tildeCovMatrix_targetCovMatrix_isLittleO_rate`:
  consequence that this Dudley distance is `o((log log log T)² / √(log log T))`.
- `SelbergCLT.not_dudleyDist_multivariateGaussian_tildeCovMatrix_isBigO_inv_log_log`:
  refutation of the literal `O(1 / log log T)` rate in Proposition 7, proved via the explicit
  bounded `1`-Lipschitz test function `x ↦ (1 / 2) * sin (x 0) * sin (x 1)`.
- `SelbergCLT.multivariateGaussian_targetCovMatrix_apply_toReal`:
  explicit bivariate Gaussian density integral formula for `multivariateGaussian 0
  (targetCovMatrix α)`.

## Source correspondence

- Proposition :
  `SelbergCLT.dudleyDist_multivariateGaussian_tildeCovMatrix_targetCovMatrix_isBigO`,
  `SelbergCLT.dudleyDist_multivariateGaussian_tildeCovMatrix_targetCovMatrix_isLittleO_rate`,
  and `SelbergCLT.not_dudleyDist_multivariateGaussian_tildeCovMatrix_isBigO_inv_log_log`.
- Corollary 1 density representation:
  `SelbergCLT.multivariateGaussian_targetCovMatrix_apply_toReal`.

## Formalization Notes

In Proposition 7 of `arXiv:2212.01411`, the Dudley distance
between the empirical-covariance Gaussian and the limiting Gaussian is claimed to be
`O(1 / log log T)`. Because the truncation at `Y = T ^ (1 / (K' log log T))` shifts the prime
sum `∑_{p ≤ Y} 1 / p` by `-log log log T`, the off-diagonal entry of `tildeCovMatrix` differs
from `α` by `α * (log log log T / log log T) + O(1 / log log T)`, forcing the Dudley distance to
be of exact order `Θ(log log log T / log log T)`.
`SelbergCLT.not_dudleyDist_multivariateGaussian_tildeCovMatrix_isBigO_inv_log_log` refutes the
literal `O(1 / log log T)` claim, while
`SelbergCLT.dudleyDist_multivariateGaussian_tildeCovMatrix_targetCovMatrix_isBigO` establishes
the sharp repaired bound `O(log log log T / log log T)`, which remains
`o((log log log T)² / √(log log T))` and therefore preserves Theorem 1 and Corollary 1.
-/

public section

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Real Topology RealInnerProductSpace

namespace Papers.arxiv_2212_01411

namespace SelbergCLT

open Papers.arxiv_2212_01411.MeasureTheory
open Papers.arxiv_2212_01411.ProbabilityTheory

noncomputable section

/-! ### Part 1: Explicit `2 × 2` Cholesky Factorization and Gaussian Coupling -/

private def chol2 (a b d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt a, 0; b / Real.sqrt a, Real.sqrt (d - b ^ 2 / a)]

private lemma toEuclideanLin_apply_coord (A : Matrix (Fin 2) (Fin 2) ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    Matrix.toEuclideanLin A z i = A.mulVec z i := by
  simp [Matrix.toEuclideanLin]

private lemma chol2_mul_transpose {a b d : ℝ} (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    chol2 a b d * (chol2 a b d)ᵀ = !![a, b; b, d] := by
  have hsqa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  have hsqa_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
  have hsub_pos : 0 < d - b ^ 2 / a := by
    have : d - b ^ 2 / a = (a * d - b ^ 2) / a := by field_simp [ha.ne']
    rw [this]; exact div_pos hdet ha
  have hsqd : Real.sqrt (d - b ^ 2 / a) * Real.sqrt (d - b ^ 2 / a) = d - b ^ 2 / a :=
    Real.mul_self_sqrt hsub_pos.le
  ext i j
  fin_cases i <;> fin_cases j
  · suffices Real.sqrt a * Real.sqrt a = a by
      simpa [chol2, Matrix.mul_apply, Fin.sum_univ_two] using this
    exact hsqa
  · suffices Real.sqrt a * (b / Real.sqrt a) = b by
      simpa [chol2, Matrix.mul_apply, Fin.sum_univ_two] using this
    field_simp [hsqa_ne]
  · suffices b / Real.sqrt a * Real.sqrt a = b by
      simpa [chol2, Matrix.mul_apply, Fin.sum_univ_two] using this
    field_simp [hsqa_ne]
  · suffices b / Real.sqrt a * (b / Real.sqrt a) +
        Real.sqrt (d - b ^ 2 / a) * Real.sqrt (d - b ^ 2 / a) = d by
      simpa [chol2, Matrix.mul_apply, Fin.sum_univ_two] using this
    rw [hsqd, div_mul_div_comm, hsqa, sq]; ring

private lemma posDef_fin2_entries {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    M 1 0 = M 0 1 ∧ 0 < M 0 0 ∧ 0 < M 0 0 * M 1 1 - M 0 1 ^ 2 := by
  have hpd := Matrix.posDef_iff_dotProduct_mulVec.1 hM
  have hsym : M 1 0 = M 0 1 := by
    have h := congrFun (congrFun hpd.1.eq 0) 1
    simpa [Matrix.conjTranspose_apply] using h
  have hM00 : 0 < M 0 0 := by
    have hv_ne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
      intro h0
      have := congrFun h0 0
      norm_num at this
    have h := hpd.2 hv_ne
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  have hdet : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2 := by
    have hv_ne : (![-M 0 1, M 0 0] : Fin 2 → ℝ) ≠ 0 := by
      intro h0
      have := congrFun h0 1
      simp at this
      linarith
    have h := hpd.2 hv_ne
    have hval : star ![-M 0 1, M 0 0] ⬝ᵥ M.mulVec ![-M 0 1, M 0 0] =
        M 0 0 * (M 0 0 * M 1 1 - M 0 1 ^ 2) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsym]; ring
    rw [hval] at h
    exact (mul_pos_iff_of_pos_left hM00).1 h
  exact ⟨hsym, hM00, hdet⟩

private lemma map_chol2_stdGaussian {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).map
        (Matrix.toEuclideanLin (chol2 (M 0 0) (M 0 1) (M 1 1))) =
      multivariateGaussian 0 M := by
  obtain ⟨hsym, hM00, hdet⟩ := posDef_fin2_entries hM
  set L : Matrix (Fin 2) (Fin 2) ℝ := chol2 (M 0 0) (M 0 1) (M 1 1)
  have hLLt : L * Lᵀ = M := by
    have h := chol2_mul_transpose hM00 hdet
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hsym]
  have hcont : Continuous (Matrix.toEuclideanLin L) :=
    (Matrix.toEuclideanLin L).continuous_of_finiteDimensional
  have : IsFiniteMeasure ((stdGaussian (EuclideanSpace ℝ (Fin 2))).map
      (Matrix.toEuclideanLin L)) :=
    Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, charFun_multivariateGaussian hM.posSemidef, inner_zero_right,
    Complex.ofReal_zero, zero_mul, zero_sub]
  have hmeas_exp : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp ((⟪x, t⟫ : ℂ) * Complex.I))
      ((stdGaussian (EuclideanSpace ℝ (Fin 2))).map (Matrix.toEuclideanLin L)) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).aestronglyMeasurable
  rw [integral_map hcont.measurable.aemeasurable hmeas_exp]
  have hinner : ∀ z : EuclideanSpace ℝ (Fin 2),
      ⟪Matrix.toEuclideanLin L z, t⟫ = ⟪z, Matrix.toEuclideanLin Lᵀ t⟫ := fun z ↦ by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, toEuclideanLin_apply_coord, Matrix.mulVec, Matrix.transpose_apply]
    ring
  simp_rw [hinner]
  rw [← charFun_apply, charFun_stdGaussian]
  congr 1
  have hnorm : ‖Matrix.toEuclideanLin Lᵀ t‖ ^ 2 = t ⬝ᵥ M *ᵥ t := by
    have hmul : t ⬝ᵥ M *ᵥ t = t ⬝ᵥ (L * Lᵀ) *ᵥ t := by rw [hLLt]
    rw [hmul, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, toEuclideanLin_apply_coord,
      dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
    ring
  rw [← Complex.ofReal_pow, hnorm]
  ring

private lemma integral_eval_sq_stdGaussian (i : Fin 2) :
    ∫ z : EuclideanSpace ℝ (Fin 2), (z i) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) = 1 := by
  have hmp : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i)
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) (gaussianReal 0 1) := by
    simpa [multivariateGaussian_zero_one] using
      (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
        (S := (1 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.PosSemidef.one (i := i))
  have hmeas_eval : AEMeasurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i)
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
    (EuclideanSpace.proj i).continuous.measurable.aemeasurable
  have hsq : ∫ z : EuclideanSpace ℝ (Fin 2), (z i) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) =
      ∫ u : ℝ, u ^ 2 ∂(gaussianReal 0 1) := by
    rw [← hmp.map_eq, integral_map hmeas_eval (continuous_pow 2).aestronglyMeasurable]
  rw [hsq]
  have hvar : Var[id; gaussianReal 0 1] = 1 := by simp
  have hmean : ∫ u : ℝ, u ∂(gaussianReal 0 1) = 0 := by simp
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal 2
  rw [variance_eq_sub hmem] at hvar
  simpa [hmean] using hvar

private lemma integrable_eval_sq_stdGaussian (i : Fin 2) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z i) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  have hmp : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i)
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) (gaussianReal 0 1) := by
    simpa [multivariateGaussian_zero_one] using
      (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
        (S := (1 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.PosSemidef.one (i := i))
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hint_g : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs, sq_abs] using hmem.integrable_sq
  exact hmp.integrable_comp_of_integrable hint_g

private lemma integral_norm_sq_stdGaussian :
    ∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) = 2 := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) =
      fun z ↦ (z 0) ^ 2 + (z 1) ^ 2 := by
    funext z
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  rw [heq, integral_add (integrable_eval_sq_stdGaussian 0) (integrable_eval_sq_stdGaussian 1),
    integral_eval_sq_stdGaussian 0, integral_eval_sq_stdGaussian 1]
  norm_num

private lemma dudleyDist_multivariateGaussian_le_chol2
    {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ} (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef) :
    dudleyDist (multivariateGaussian 0 M₁) (multivariateGaussian 0 M₂) ≤
      Real.sqrt 2 *
        (|Real.sqrt (M₁ 0 0) - Real.sqrt (M₂ 0 0)| +
          |M₁ 0 1 / Real.sqrt (M₁ 0 0) - M₂ 0 1 / Real.sqrt (M₂ 0 0)| +
          |Real.sqrt (M₁ 1 1 - M₁ 0 1 ^ 2 / M₁ 0 0) -
            Real.sqrt (M₂ 1 1 - M₂ 0 1 ^ 2 / M₂ 0 0)|) := by
  set L₁ := chol2 (M₁ 0 0) (M₁ 0 1) (M₁ 1 1)
  set L₂ := chol2 (M₂ 0 0) (M₂ 0 1) (M₂ 1 1)
  set P := stdGaussian (EuclideanSpace ℝ (Fin 2))
  have h1 : P.map (Matrix.toEuclideanLin L₁) = multivariateGaussian 0 M₁ :=
    map_chol2_stdGaussian hM₁
  have h2 : P.map (Matrix.toEuclideanLin L₂) = multivariateGaussian 0 M₂ :=
    map_chol2_stdGaussian hM₂
  rw [← h1, ← h2, ← dudleyDistRV_def]
  set δ₀₀ : ℝ := Real.sqrt (M₁ 0 0) - Real.sqrt (M₂ 0 0)
  set δ₁₀ : ℝ := M₁ 0 1 / Real.sqrt (M₁ 0 0) - M₂ 0 1 / Real.sqrt (M₂ 0 0)
  set δ₁₁ : ℝ := Real.sqrt (M₁ 1 1 - M₁ 0 1 ^ 2 / M₁ 0 0) -
    Real.sqrt (M₂ 1 1 - M₂ 0 1 ^ 2 / M₂ 0 0)
  have hcoord (z : EuclideanSpace ℝ (Fin 2)) :
      (Matrix.toEuclideanLin L₁ z 0 - Matrix.toEuclideanLin L₂ z 0) ^ 2 +
        (Matrix.toEuclideanLin L₁ z 1 - Matrix.toEuclideanLin L₂ z 1) ^ 2 =
        (δ₀₀ * z 0) ^ 2 + (δ₁₀ * z 0 + δ₁₁ * z 1) ^ 2 := by
    simp only [toEuclideanLin_apply_coord, L₁, L₂, chol2, δ₀₀, δ₁₀, δ₁₁, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    ring
  have hpt (z : EuclideanSpace ℝ (Fin 2)) :
      (Matrix.toEuclideanLin L₁ z 0 - Matrix.toEuclideanLin L₂ z 0) ^ 2 +
        (Matrix.toEuclideanLin L₁ z 1 - Matrix.toEuclideanLin L₂ z 1) ^ 2 ≤
        (δ₀₀ ^ 2 + 2 * δ₁₀ ^ 2) * (z 0) ^ 2 + (2 * δ₁₁ ^ 2) * (z 1) ^ 2 := by
    rw [hcoord z]
    nlinarith [sq_nonneg (δ₁₀ * z 0 - δ₁₁ * z 1)]
  have hint_dom : Integrable
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (δ₀₀ ^ 2 + 2 * δ₁₀ ^ 2) * (z 0) ^ 2 + (2 * δ₁₁ ^ 2) * (z 1) ^ 2) P :=
    ((integrable_eval_sq_stdGaussian 0).const_mul _).add
      ((integrable_eval_sq_stdGaussian 1).const_mul _)
  have hcont₁ : Continuous (Matrix.toEuclideanLin L₁) :=
    (Matrix.toEuclideanLin L₁).continuous_of_finiteDimensional
  have hcont₂ : Continuous (Matrix.toEuclideanLin L₂) :=
    (Matrix.toEuclideanLin L₂).continuous_of_finiteDimensional
  have hsq_cont : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦
      (Matrix.toEuclideanLin L₁ z 0 - Matrix.toEuclideanLin L₂ z 0) ^ 2 +
        (Matrix.toEuclideanLin L₁ z 1 - Matrix.toEuclideanLin L₂ z 1) ^ 2 := by
    have h0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦
        Matrix.toEuclideanLin L₁ z 0 - Matrix.toEuclideanLin L₂ z 0 :=
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp hcont₁).sub
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp hcont₂)
    have h1' : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦
        Matrix.toEuclideanLin L₁ z 1 - Matrix.toEuclideanLin L₂ z 1 :=
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp hcont₁).sub
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp hcont₂)
    exact (h0.pow 2).add (h1'.pow 2)
  have hsq_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (Matrix.toEuclideanLin L₁ z 0 - Matrix.toEuclideanLin L₂ z 0) ^ 2 +
        (Matrix.toEuclideanLin L₁ z 1 - Matrix.toEuclideanLin L₂ z 1) ^ 2) P :=
    hint_dom.mono' hsq_cont.aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpt z)
  have hL2 := dudleyDistRV_fin2_le_L2 P hcont₁.measurable.aemeasurable
    hcont₂.measurable.aemeasurable hsq_int
  have hint_le : ∫ z, ((Matrix.toEuclideanLin L₁ z 0 - Matrix.toEuclideanLin L₂ z 0) ^ 2 +
        (Matrix.toEuclideanLin L₁ z 1 - Matrix.toEuclideanLin L₂ z 1) ^ 2) ∂P ≤
      2 * (|δ₀₀| + |δ₁₀| + |δ₁₁|) ^ 2 := by
    calc ∫ z, ((Matrix.toEuclideanLin L₁ z 0 - Matrix.toEuclideanLin L₂ z 0) ^ 2 +
            (Matrix.toEuclideanLin L₁ z 1 - Matrix.toEuclideanLin L₂ z 1) ^ 2) ∂P
        ≤ ∫ z, ((δ₀₀ ^ 2 + 2 * δ₁₀ ^ 2) * (z 0) ^ 2 + (2 * δ₁₁ ^ 2) * (z 1) ^ 2) ∂P :=
          integral_mono hsq_int hint_dom hpt
      _ = (δ₀₀ ^ 2 + 2 * δ₁₀ ^ 2) * (∫ z, (z 0) ^ 2 ∂P) +
            (2 * δ₁₁ ^ 2) * (∫ z, (z 1) ^ 2 ∂P) := by
          rw [integral_add ((integrable_eval_sq_stdGaussian 0).const_mul _)
            ((integrable_eval_sq_stdGaussian 1).const_mul _),
            integral_const_mul, integral_const_mul]
      _ = δ₀₀ ^ 2 + 2 * δ₁₀ ^ 2 + 2 * δ₁₁ ^ 2 := by
          rw [integral_eval_sq_stdGaussian 0, integral_eval_sq_stdGaussian 1]; ring
      _ ≤ 2 * (|δ₀₀| + |δ₁₀| + |δ₁₁|) ^ 2 := by
          rw [show δ₀₀ ^ 2 = |δ₀₀| ^ 2 from (sq_abs _).symm,
            show δ₁₀ ^ 2 = |δ₁₀| ^ 2 from (sq_abs _).symm,
            show δ₁₁ ^ 2 = |δ₁₁| ^ 2 from (sq_abs _).symm]
          nlinarith [abs_nonneg δ₀₀, abs_nonneg δ₁₀, abs_nonneg δ₁₁]
  calc dudleyDistRV P (Matrix.toEuclideanLin L₁) (Matrix.toEuclideanLin L₂)
      ≤ Real.sqrt (∫ z, ((Matrix.toEuclideanLin L₁ z 0 - Matrix.toEuclideanLin L₂ z 0) ^ 2 +
          (Matrix.toEuclideanLin L₁ z 1 - Matrix.toEuclideanLin L₂ z 1) ^ 2) ∂P) := hL2
    _ ≤ Real.sqrt (2 * (|δ₀₀| + |δ₁₀| + |δ₁₁|) ^ 2) := Real.sqrt_le_sqrt hint_le
    _ = Real.sqrt 2 * (|δ₀₀| + |δ₁₀| + |δ₁₁|) := by
        rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (by positivity)]

/-! ### Part 2: Proposition 7 Repaired Upper Bound -/

private lemma abs_sqrt_sub_sqrt_le {x y c : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ |x - y| / (2 * Real.sqrt c) := by
  have hsum : 2 * Real.sqrt c ≤ Real.sqrt x + Real.sqrt y := by
    linarith [Real.sqrt_le_sqrt hx, Real.sqrt_le_sqrt hy]
  have hsum_pos : 0 < Real.sqrt x + Real.sqrt y := lt_of_lt_of_le (by positivity) hsum
  have hmul : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
    nlinarith [Real.sq_sqrt (hc.le.trans hx), Real.sq_sqrt (hc.le.trans hy)]
  have habs : |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) = |x - y| := by
    rw [← abs_of_pos hsum_pos, ← abs_mul, hmul]
  rw [le_div_iff₀ (by positivity)]
  calc |Real.sqrt x - Real.sqrt y| * (2 * Real.sqrt c)
      ≤ |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |x - y| := habs

private lemma tendsto_log_log_atTop :
    Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma tendsto_log_log_log_atTop :
    Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log T))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_log_atTop

private lemma tendsto_log_log_log_div_log_log :
    Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log T)) / Real.log (Real.log T))
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr fun u ↦ by
      rw [Real.rpow_one]
  exact h0.comp tendsto_log_log_atTop

/-- Repaired Proposition 7: the Dudley distance between the
centered bivariate Gaussian with empirical covariance `tildeCovMatrix K K' T (h T) (h' T)` and
the target centered bivariate Gaussian with covariance `targetCovMatrix α` is
`O(log log log T / log log T)`. -/
theorem dudleyDist_multivariateGaussian_tildeCovMatrix_targetCovMatrix_isBigO {K K' α : ℝ}
    (hK : 0 < K) (hK' : 0 < K') (hα0 : 0 < α) (hα1 : α < 1) {h h' : ℝ → ℝ}
    (hsep : (fun T ↦ |h T - h' T|) ~[atTop] (fun T ↦ (Real.log T) ^ (-α))) :
    (fun T ↦ dudleyDist
        (multivariateGaussian 0 (tildeCovMatrix K K' T (h T) (h' T)))
        (multivariateGaussian 0 (targetCovMatrix α))) =O[atTop]
      (fun T ↦ Real.log (Real.log (Real.log T)) / Real.log (Real.log T)) := by
  have hC_posDef : (targetCovMatrix α).PosDef :=
    targetCovMatrix_posDef (by rw [abs_of_pos hα0]; exact hα1)
  have hrat := tendsto_log_log_log_div_log_log
  have hsq : Tendsto
      (fun T : ℝ ↦ (Real.log (Real.log (Real.log T))) ^ 2 / (Real.log (Real.log T)) ^ 2)
      atTop (𝓝 0) := by
    simpa [div_pow] using hrat.pow 2
  have h00_O := tildeCovMatrix_zero_zero_sub_one_isBigO hK hK' h h'
  have h11_O := tildeCovMatrix_one_one_sub_one_isBigO hK hK' h h'
  have h01_O := tildeCovMatrix_zero_one_sub_alpha_isBigO hK hK' hα0 hα1 hsep
  have h00_t : Tendsto (fun T ↦ tildeCovMatrix K K' T (h T) (h' T) 0 0 - 1) atTop (𝓝 0) :=
    h00_O.trans_tendsto hsq
  have h11_t : Tendsto (fun T ↦ tildeCovMatrix K K' T (h T) (h' T) 1 1 - 1) atTop (𝓝 0) :=
    h11_O.trans_tendsto hsq
  have h01_t : Tendsto (fun T ↦ tildeCovMatrix K K' T (h T) (h' T) 0 1 - α) atTop (𝓝 0) :=
    h01_O.trans_tendsto hrat
  set c_det : ℝ := (1 - α ^ 2) / 2
  have hc_det : 0 < c_det := by dsimp [c_det]; nlinarith
  have hdet_tendsto : Tendsto
      (fun T ↦ tildeCovMatrix K K' T (h T) (h' T) 1 1 -
        (tildeCovMatrix K K' T (h T) (h' T) 0 1) ^ 2 /
          tildeCovMatrix K K' T (h T) (h' T) 0 0) atTop (𝓝 (1 - α ^ 2)) := by
    have h00_1 : Tendsto (fun T ↦ tildeCovMatrix K K' T (h T) (h' T) 0 0) atTop (𝓝 1) := by
      simpa using h00_t.add_const 1
    have h11_1 : Tendsto (fun T ↦ tildeCovMatrix K K' T (h T) (h' T) 1 1) atTop (𝓝 1) := by
      simpa using h11_t.add_const 1
    have h01_a : Tendsto (fun T ↦ tildeCovMatrix K K' T (h T) (h' T) 0 1) atTop (𝓝 α) := by
      simpa using h01_t.add_const α
    simpa using h11_1.sub ((h01_a.pow 2).div h00_1 one_ne_zero)
  have hsum_O : (fun T ↦ |tildeCovMatrix K K' T (h T) (h' T) 0 0 - 1| +
        |tildeCovMatrix K K' T (h T) (h' T) 1 1 - 1| +
        |tildeCovMatrix K K' T (h T) (h' T) 0 1 - α|) =O[atTop]
      (fun T ↦ Real.log (Real.log (Real.log T)) / Real.log (Real.log T)) := by
    have hsq_O :
        (fun T ↦ (Real.log (Real.log (Real.log T))) ^ 2 / (Real.log (Real.log T)) ^ 2) =O[atTop]
        (fun T ↦ Real.log (Real.log (Real.log T)) / Real.log (Real.log T)) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [tendsto_log_log_atTop.eventually_gt_atTop 0,
        eventually_log_log_log_pos,
        hrat.eventually (gt_mem_nhds zero_lt_one)] with T hll hlll hsmall
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
      have hsq_eq : (Real.log (Real.log (Real.log T))) ^ 2 / (Real.log (Real.log T)) ^ 2 =
          (Real.log (Real.log (Real.log T)) / Real.log (Real.log T)) *
            (Real.log (Real.log (Real.log T)) / Real.log (Real.log T)) := by ring
      rw [hsq_eq]
      exact mul_le_of_le_one_left (by positivity) hsmall.le
    have h00_abs : (fun T ↦ |tildeCovMatrix K K' T (h T) (h' T) 0 0 - 1|) =O[atTop]
        (fun T ↦ Real.log (Real.log (Real.log T)) / Real.log (Real.log T)) :=
      (h00_O.norm_left).trans hsq_O
    have h11_abs : (fun T ↦ |tildeCovMatrix K K' T (h T) (h' T) 1 1 - 1|) =O[atTop]
        (fun T ↦ Real.log (Real.log (Real.log T)) / Real.log (Real.log T)) :=
      (h11_O.norm_left).trans hsq_O
    have h01_abs : (fun T ↦ |tildeCovMatrix K K' T (h T) (h' T) 0 1 - α|) =O[atTop]
        (fun T ↦ Real.log (Real.log (Real.log T)) / Real.log (Real.log T)) :=
      h01_O.norm_left
    exact (h00_abs.add h11_abs).add h01_abs
  set K_lip : ℝ := Real.sqrt 2 * (1 + 1 / Real.sqrt (1 / 2) + 8 / (2 * Real.sqrt c_det))
  have hK_lip_pos : 0 < K_lip := by positivity
  refine (IsBigO.of_bound K_lip ?_).trans hsum_O
  filter_upwards [eventually_tildeCovMatrix_posDef hK hK' hα0 hα1 hsep,
    h00_t.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)),
    h01_t.eventually (Metric.ball_mem_nhds 0 zero_lt_one),
    hdet_tendsto.eventually (lt_mem_nhds (by dsimp [c_det]; nlinarith : c_det < 1 - α ^ 2))]
    with T hT_pd hT00 hT01 hTdet
  rw [Real.dist_eq, sub_zero] at hT00 hT01
  set a := tildeCovMatrix K K' T (h T) (h' T) 0 0
  set b := tildeCovMatrix K K' T (h T) (h' T) 0 1
  set d := tildeCovMatrix K K' T (h T) (h' T) 1 1
  have ha_ge : (1 / 2 : ℝ) ≤ a := by linarith [(abs_le.1 hT00.le).1]
  have ha_pos : 0 < a := by linarith
  have hsqa_ge : Real.sqrt (1 / 2) ≤ Real.sqrt a := Real.sqrt_le_sqrt ha_ge
  have hsqa_pos : 0 < Real.sqrt a := Real.sqrt_pos.2 ha_pos
  have hb_abs : |b| ≤ 2 := by
    have htri := abs_sub_abs_le_abs_sub b α
    rw [abs_of_pos hα0] at htri; linarith
  have h1 : |Real.sqrt a - 1| ≤ |a - 1| := by
    have h := abs_sqrt_sub_sqrt_le (x := a) (y := 1) (c := 1 / 2) (by norm_num) ha_ge (by norm_num)
    rw [Real.sqrt_one] at h
    have hden : 1 ≤ 2 * Real.sqrt (1 / 2) := by
      have : (1 : ℝ) ≤ (2 * Real.sqrt (1 / 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (1 / 2)]
    exact h.trans (div_le_self (abs_nonneg _) hden)
  have h2 : |b / Real.sqrt a - α| ≤ (1 / Real.sqrt (1 / 2)) * (|b - α| + |a - 1|) := by
    have hrew : b / Real.sqrt a - α = ((b - α) + α * (1 - Real.sqrt a)) / Real.sqrt a := by
      field_simp [hsqa_pos.ne']; ring
    rw [hrew, abs_div, abs_of_pos hsqa_pos]
    have hnum : |(b - α) + α * (1 - Real.sqrt a)| ≤ |b - α| + |a - 1| := by
      calc |(b - α) + α * (1 - Real.sqrt a)|
          ≤ |b - α| + |α * (1 - Real.sqrt a)| := abs_add_le _ _
        _ = |b - α| + α * |Real.sqrt a - 1| := by
            rw [abs_mul, abs_of_pos hα0, abs_sub_comm 1 (Real.sqrt a)]
        _ ≤ |b - α| + 1 * |a - 1| := by
            gcongr
        _ = |b - α| + |a - 1| := by ring
    calc |(b - α) + α * (1 - Real.sqrt a)| / Real.sqrt a
        ≤ (|b - α| + |a - 1|) / Real.sqrt a := div_le_div_of_nonneg_right hnum hsqa_pos.le
      _ ≤ (|b - α| + |a - 1|) / Real.sqrt (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsqa_ge
      _ = (1 / Real.sqrt (1 / 2)) * (|b - α| + |a - 1|) := by ring
  have h3_arg : |(d - b ^ 2 / a) - (1 - α ^ 2)| ≤ |d - 1| + 6 * |b - α| + 2 * |a - 1| := by
    have hrew : (d - b ^ 2 / a) - (1 - α ^ 2) =
        (d - 1) - ((b - α) * (b + α) - α ^ 2 * (a - 1)) / a := by
      field_simp [ha_pos.ne']; ring
    rw [hrew]
    have hba : |b + α| ≤ 3 := by
      calc |b + α| ≤ |b| + |α| := abs_add_le b α
        _ ≤ 2 + 1 := by rw [abs_of_pos hα0]; linarith
        _ = 3 := by norm_num
    have hnum : |(b - α) * (b + α) - α ^ 2 * (a - 1)| ≤ 3 * |b - α| + |a - 1| := by
      calc |(b - α) * (b + α) - α ^ 2 * (a - 1)|
          ≤ |(b - α) * (b + α)| + |α ^ 2 * (a - 1)| := abs_sub _ _
        _ = |b - α| * |b + α| + α ^ 2 * |a - 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg α)]
        _ ≤ |b - α| * 3 + 1 * |a - 1| := by
            have hα2 : α ^ 2 ≤ 1 := by nlinarith
            gcongr
        _ = 3 * |b - α| + |a - 1| := by ring
    have hdiv : |((b - α) * (b + α) - α ^ 2 * (a - 1)) / a| ≤ 6 * |b - α| + 2 * |a - 1| := by
      rw [abs_div, abs_of_pos ha_pos]
      calc |(b - α) * (b + α) - α ^ 2 * (a - 1)| / a
          ≤ (3 * |b - α| + |a - 1|) / (1 / 2) := by
            calc |(b - α) * (b + α) - α ^ 2 * (a - 1)| / a
                ≤ (3 * |b - α| + |a - 1|) / a := div_le_div_of_nonneg_right hnum ha_pos.le
              _ ≤ (3 * |b - α| + |a - 1|) / (1 / 2) :=
                  div_le_div_of_nonneg_left (by positivity) (by norm_num) ha_ge
        _ = 6 * |b - α| + 2 * |a - 1| := by ring
    exact (abs_sub _ _).trans (by linarith)
  have h3 : |Real.sqrt (d - b ^ 2 / a) - Real.sqrt (1 - α ^ 2)| ≤
      (8 / (2 * Real.sqrt c_det)) * (|a - 1| + |d - 1| + |b - α|) := by
    have hsq_le := abs_sqrt_sub_sqrt_le (x := d - b ^ 2 / a) (y := 1 - α ^ 2)
      hc_det hTdet.le (by dsimp [c_det]; nlinarith)
    have hnum_le : |(d - b ^ 2 / a) - (1 - α ^ 2)| ≤ 8 * (|a - 1| + |d - 1| + |b - α|) := by
      linarith [h3_arg, abs_nonneg (a - 1), abs_nonneg (d - 1), abs_nonneg (b - α)]
    calc |Real.sqrt (d - b ^ 2 / a) - Real.sqrt (1 - α ^ 2)|
        ≤ |(d - b ^ 2 / a) - (1 - α ^ 2)| / (2 * Real.sqrt c_det) := hsq_le
      _ ≤ (8 * (|a - 1| + |d - 1| + |b - α|)) / (2 * Real.sqrt c_det) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = (8 / (2 * Real.sqrt c_det)) * (|a - 1| + |d - 1| + |b - α|) := by ring
  have hdud := dudleyDist_multivariateGaussian_le_chol2 hT_pd hC_posDef
  simp only [targetCovMatrix_apply, ↓reduceIte, Fin.reduceEq, Real.sqrt_one, div_one] at hdud
  rw [Real.norm_of_nonneg (dudleyDist_nonneg _ _), Real.norm_of_nonneg (by positivity)]
  refine hdud.trans ?_
  have hsum_chol :
      |Real.sqrt a - 1| + |b / Real.sqrt a - α| +
          |Real.sqrt (d - b ^ 2 / a) - Real.sqrt (1 - α ^ 2)| ≤
        (1 + 1 / Real.sqrt (1 / 2) + 8 / (2 * Real.sqrt c_det)) *
          (|a - 1| + |d - 1| + |b - α|) := by
    have h1' : |Real.sqrt a - 1| ≤ 1 * (|a - 1| + |d - 1| + |b - α|) := by
      linarith [abs_nonneg (d - 1), abs_nonneg (b - α)]
    have h2' : |b / Real.sqrt a - α| ≤
        (1 / Real.sqrt (1 / 2)) * (|a - 1| + |d - 1| + |b - α|) :=
      h2.trans (mul_le_mul_of_nonneg_left
        (by linarith [abs_nonneg (d - 1)]) (by positivity))
    linarith
  calc Real.sqrt 2 * (|Real.sqrt a - 1| + |b / Real.sqrt a - α| +
          |Real.sqrt (d - b ^ 2 / a) - Real.sqrt (1 - α ^ 2)|)
      ≤ Real.sqrt 2 * ((1 + 1 / Real.sqrt (1 / 2) + 8 / (2 * Real.sqrt c_det)) *
          (|a - 1| + |d - 1| + |b - α|)) :=
        mul_le_mul_of_nonneg_left hsum_chol (Real.sqrt_nonneg 2)
    _ = K_lip * (|a - 1| + |d - 1| + |b - α|) := by dsimp [K_lip]; ring

/-- Consequence of the repaired Proposition 7: the Gaussian comparison Dudley distance is
`o((log log log T)² / √(log log T))`, strictly smaller than the main Theorem 1 rate. -/
theorem dudleyDist_multivariateGaussian_tildeCovMatrix_targetCovMatrix_isLittleO_rate
    {K K' α : ℝ} (hK : 0 < K) (hK' : 0 < K') (hα0 : 0 < α) (hα1 : α < 1) {h h' : ℝ → ℝ}
    (hsep : (fun T ↦ |h T - h' T|) ~[atTop] (fun T ↦ (Real.log T) ^ (-α))) :
    (fun T ↦ dudleyDist
        (multivariateGaussian 0 (tildeCovMatrix K K' T (h T) (h' T)))
        (multivariateGaussian 0 (targetCovMatrix α))) =o[atTop]
      (fun T ↦ (Real.log (Real.log (Real.log T))) ^ 2 / Real.sqrt (Real.log (Real.log T))) := by
  refine (dudleyDist_multivariateGaussian_tildeCovMatrix_targetCovMatrix_isBigO
    hK hK' hα0 hα1 hsep).trans_isLittleO ?_
  rw [isLittleO_iff_tendsto']
  · have hsqrt : Tendsto (fun T : ℝ ↦ Real.sqrt (Real.log (Real.log T))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_log_log_atTop
    have hprod : Tendsto
        (fun T : ℝ ↦ Real.log (Real.log (Real.log T)) * Real.sqrt (Real.log (Real.log T)))
        atTop atTop :=
      tendsto_log_log_log_atTop.atTop_mul_atTop₀ hsqrt
    have hinv : Tendsto
        (fun T : ℝ ↦ (Real.log (Real.log (Real.log T)) *
          Real.sqrt (Real.log (Real.log T)))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hprod
    refine hinv.congr' ?_
    filter_upwards [tendsto_log_log_atTop.eventually_gt_atTop 0,
      eventually_log_log_log_pos] with T hll hlll
    have hsq : Real.sqrt (Real.log (Real.log T)) ^ 2 = Real.log (Real.log T) :=
      Real.sq_sqrt hll.le
    have hsq_ne : Real.sqrt (Real.log (Real.log T)) ≠ 0 := (Real.sqrt_pos.2 hll).ne'
    field_simp [hll.ne', hlll.ne', hsq_ne]
    rw [hsq]
  · filter_upwards [tendsto_log_log_atTop.eventually_gt_atTop 0,
      eventually_log_log_log_pos] with T hll hlll h0
    exfalso
    exact (div_pos (pow_pos hlll 2) (Real.sqrt_pos.2 hll)).ne' h0

/-! ### Part 3: Refutation of the Literal `O(1 / log log T)` Bound in Proposition 7 -/

private def testSinProd (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * Real.sin (x 0) * Real.sin (x 1)

private lemma abs_testSinProd_le_one (x : EuclideanSpace ℝ (Fin 2)) : |testSinProd x| ≤ 1 := by
  dsimp only [testSinProd]
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h0 := Real.abs_sin_le_one (x 0)
  have h1 := Real.abs_sin_le_one (x 1)
  nlinarith [abs_nonneg (Real.sin (x 0)), abs_nonneg (Real.sin (x 1))]

private lemma lipschitzWith_testSinProd : LipschitzWith 1 testSinProd := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  dsimp only [testSinProd]
  have hrew : (1 / 2) * Real.sin (x 0) * Real.sin (x 1) -
      (1 / 2) * Real.sin (y 0) * Real.sin (y 1) =
      (1 / 2) * ((Real.sin (x 0) - Real.sin (y 0)) * Real.sin (x 1) +
        Real.sin (y 0) * (Real.sin (x 1) - Real.sin (y 1))) := by ring
  rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsin0 : |Real.sin (x 0) - Real.sin (y 0)| ≤ |x 0 - y 0| :=
    Real.abs_sin_sub_sin_le (x 0) (y 0)
  have hsin1 : |Real.sin (x 1) - Real.sin (y 1)| ≤ |x 1 - y 1| :=
    Real.abs_sin_sub_sin_le (x 1) (y 1)
  have htri : |(Real.sin (x 0) - Real.sin (y 0)) * Real.sin (x 1) +
      Real.sin (y 0) * (Real.sin (x 1) - Real.sin (y 1))| ≤
      |x 0 - y 0| + |x 1 - y 1| := by
    calc |(Real.sin (x 0) - Real.sin (y 0)) * Real.sin (x 1) +
            Real.sin (y 0) * (Real.sin (x 1) - Real.sin (y 1))|
        ≤ |(Real.sin (x 0) - Real.sin (y 0)) * Real.sin (x 1)| +
            |Real.sin (y 0) * (Real.sin (x 1) - Real.sin (y 1))| := abs_add_le _ _
      _ = |Real.sin (x 0) - Real.sin (y 0)| * |Real.sin (x 1)| +
            |Real.sin (y 0)| * |Real.sin (x 1) - Real.sin (y 1)| := by rw [abs_mul, abs_mul]
      _ ≤ |x 0 - y 0| * 1 + 1 * |x 1 - y 1| := by
          gcongr
          · exact Real.abs_sin_le_one (x 1)
          · exact Real.abs_sin_le_one (y 0)
      _ = |x 0 - y 0| + |x 1 - y 1| := by ring
  have hsq : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hcs : ((1 / 2) * (|x 0 - y 0| + |x 1 - y 1|)) ^ 2 ≤ dist x y ^ 2 := by
    rw [hsq]
    nlinarith [sq_nonneg (|x 0 - y 0| - |x 1 - y 1|), sq_abs (x 0 - y 0), sq_abs (x 1 - y 1)]
  have hhalf : (1 / 2) * (|x 0 - y 0| + |x 1 - y 1|) ≤ dist x y := by
    nlinarith [dist_nonneg (x := x) (y := y), abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1)]
  linarith

private lemma integral_cos_inner_multivariateGaussian {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) (v : EuclideanSpace ℝ (Fin 2)) :
    ∫ x, Real.cos ⟪x, v⟫ ∂(multivariateGaussian 0 M) =
      Real.exp (-(v ⬝ᵥ M.mulVec v) / 2) := by
  have hint : Integrable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp ((⟪x, v⟫ : ℂ) * Complex.I))
      (multivariateGaussian 0 M) :=
    Integrable.of_bound
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hre := congrArg Complex.re (charFun_multivariateGaussian (μ := 0) hM v)
  rw [charFun_apply, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub] at hre
  have hre_int : (∫ x, Complex.exp ((⟪x, v⟫ : ℂ) * Complex.I) ∂(multivariateGaussian 0 M)).re =
      ∫ x, Real.cos ⟪x, v⟫ ∂(multivariateGaussian 0 M) := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [Complex.exp_ofReal_mul_I, Complex.cos_ofReal_re]
  rw [hre_int] at hre
  rw [hre]
  have hrhs : -(((v ⬝ᵥ M *ᵥ v : ℝ) : ℂ) / 2) = ((-(v ⬝ᵥ M *ᵥ v) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hrhs, ← Complex.ofReal_exp, Complex.ofReal_re]

private lemma integral_testSinProd_multivariateGaussian {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) :
    ∫ x, testSinProd x ∂(multivariateGaussian 0 M) =
      (1 / 4) * Real.exp (-(M 0 0 + M 1 1) / 2) * (Real.exp (M 0 1) - Real.exp (-M 0 1)) := by
  have hsym : M 1 0 = M 0 1 := by
    have h := congrFun (congrFun hM.isHermitian.eq 0) 1
    simpa [Matrix.conjTranspose_apply] using h
  set v₁ : EuclideanSpace ℝ (Fin 2) := euclideanPair 1 (-1)
  set v₂ : EuclideanSpace ℝ (Fin 2) := euclideanPair 1 1
  have hident : ∀ x : EuclideanSpace ℝ (Fin 2),
      testSinProd x = (1 / 4) * (Real.cos ⟪x, v₁⟫ - Real.cos ⟪x, v₂⟫) := fun x ↦ by
    have h1 : ⟪x, v₁⟫ = x 0 - x 1 := by
      simp [v₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        sub_eq_add_neg]
    have h2 : ⟪x, v₂⟫ = x 0 + x 1 := by
      simp [v₂, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    dsimp only [testSinProd]; ring
  have hint_cos : ∀ v : EuclideanSpace ℝ (Fin 2),
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos ⟪x, v⟫)
        (multivariateGaussian 0 M) := fun v ↦
    Integrable.of_bound
      (Real.continuous_cos.comp (continuous_id.inner continuous_const)).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  simp_rw [hident]
  rw [integral_const_mul, integral_sub (hint_cos v₁) (hint_cos v₂),
    integral_cos_inner_multivariateGaussian hM v₁,
    integral_cos_inner_multivariateGaussian hM v₂]
  have hq1 : v₁ ⬝ᵥ M.mulVec v₁ = M 0 0 + M 1 1 - 2 * M 0 1 := by
    simp [v₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsym]; ring
  have hq2 : v₂ ⬝ᵥ M.mulVec v₂ = M 0 0 + M 1 1 + 2 * M 0 1 := by
    simp [v₂, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsym]; ring
  rw [hq1, hq2,
    show -(M 0 0 + M 1 1 - 2 * M 0 1) / 2 = -(M 0 0 + M 1 1) / 2 + M 0 1 by ring,
    show -(M 0 0 + M 1 1 + 2 * M 0 1) / 2 = -(M 0 0 + M 1 1) / 2 + (-M 0 1) by ring,
    Real.exp_add, Real.exp_add]
  ring

/-- Refutation of the literal `O(1 / log log T)` bound in Proposition 7 of `arXiv:2212.01411`:
for every `K > 0`, `K' > 0`,
`0 < α < 1`, and shifts `h, h'` satisfying `|h T - h' T| ~ (log T) ^ (-α)`, the Dudley distance
between the empirical-covariance Gaussian and the target Gaussian is not `O(1 / log log T)`. -/
theorem not_dudleyDist_multivariateGaussian_tildeCovMatrix_isBigO_inv_log_log {K K' α : ℝ}
    (hK : 0 < K) (hK' : 0 < K') (hα0 : 0 < α) (hα1 : α < 1) {h h' : ℝ → ℝ}
    (hsep : (fun T ↦ |h T - h' T|) ~[atTop] (fun T ↦ (Real.log T) ^ (-α))) :
    ¬ ((fun T ↦ dudleyDist
          (multivariateGaussian 0 (tildeCovMatrix K K' T (h T) (h' T)))
          (multivariateGaussian 0 (targetCovMatrix α))) =O[atTop]
        (fun T ↦ 1 / Real.log (Real.log T))) := by
  intro hBigO
  obtain ⟨C₀, hC₀⟩ := hBigO.bound
  have hC_psd : (targetCovMatrix α).PosSemidef :=
    targetCovMatrix_posSemidef (by rw [abs_of_pos hα0]; exact hα1.le)
  have hrat := tendsto_log_log_log_div_log_log
  have hsq : Tendsto
      (fun T : ℝ ↦ (Real.log (Real.log (Real.log T))) ^ 2 / (Real.log (Real.log T)) ^ 2)
      atTop (𝓝 0) := by
    simpa [div_pow] using hrat.pow 2
  have h00_O := tildeCovMatrix_zero_zero_sub_one_isBigO hK hK' h h'
  have h11_O := tildeCovMatrix_one_one_sub_one_isBigO hK hK' h h'
  have h01_O := tildeCovMatrix_zero_one_sub_alpha_isBigO hK hK' hα0 hα1 hsep
  have h00_t : Tendsto (fun T ↦ tildeCovMatrix K K' T (h T) (h' T) 0 0 - 1) atTop (𝓝 0) :=
    h00_O.trans_tendsto hsq
  have h11_t : Tendsto (fun T ↦ tildeCovMatrix K K' T (h T) (h' T) 1 1 - 1) atTop (𝓝 0) :=
    h11_O.trans_tendsto hsq
  have h01_t : Tendsto (fun T ↦ tildeCovMatrix K K' T (h T) (h' T) 0 1 - α) atTop (𝓝 0) :=
    h01_O.trans_tendsto hrat
  obtain ⟨C₁, hC₁⟩ := h00_O.bound
  obtain ⟨C₂, hC₂⟩ := h11_O.bound
  set M_diag : ℝ := max C₁ 0 + max C₂ 0
  set c_lo : ℝ := α * Real.exp (-1) / 16
  have hc_lo : 0 < c_lo := by positivity
  have hthresh : ∀ᶠ T : ℝ in atTop,
      M_diag * Real.exp 2 *
          ((Real.log (Real.log (Real.log T))) ^ 2 / (Real.log (Real.log T)) ^ 2) ≤
        c_lo * (Real.log (Real.log (Real.log T)) / Real.log (Real.log T)) := by
    filter_upwards [tendsto_log_log_atTop.eventually_gt_atTop 0,
      eventually_log_log_log_pos,
      hrat.eventually (gt_mem_nhds (div_pos hc_lo (by positivity : 0 < M_diag * Real.exp 2 + 1)))]
      with T hll hlll hsmall
    have hsq_eq : (Real.log (Real.log (Real.log T))) ^ 2 / (Real.log (Real.log T)) ^ 2 =
        (Real.log (Real.log (Real.log T)) / Real.log (Real.log T)) *
          (Real.log (Real.log (Real.log T)) / Real.log (Real.log T)) := by ring
    rw [hsq_eq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hle : (M_diag * Real.exp 2) *
        (Real.log (Real.log (Real.log T)) / Real.log (Real.log T)) ≤
        (M_diag * Real.exp 2 + 1) *
          (Real.log (Real.log (Real.log T)) / Real.log (Real.log T)) := by
      gcongr; linarith
    exact hle.trans ((lt_div_iff₀' (by positivity : 0 < M_diag * Real.exp 2 + 1)).1 hsmall).le
  have hcontra_ev : ∀ᶠ T : ℝ in atTop, False := by
    filter_upwards [hC₀, hC₁, hC₂,
      eventually_le_tildeCovMatrix_zero_one_sub_alpha hK hK' hα0 hα1 hsep,
      h00_t.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)),
      h11_t.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)),
      h01_t.eventually (Metric.ball_mem_nhds 0 zero_lt_one),
      tendsto_log_log_atTop.eventually_gt_atTop 0,
      eventually_log_log_log_pos,
      tendsto_log_log_log_atTop.eventually_gt_atTop (max C₀ 0 / c_lo),
      hthresh] with T hbd0 hbd1 hbd2 h01_lo h00_s h11_s h01_s hll hlll hlll_big hdiag_small
    rw [Real.dist_eq, sub_zero] at h00_s h11_s h01_s
    set M := tildeCovMatrix K K' T (h T) (h' T)
    have hM_psd : M.PosSemidef := tildeCovMatrix_posSemidef K K' T (h T) (h' T)
    set L := Real.log (Real.log T)
    set L₃ := Real.log (Real.log (Real.log T))
    have hdud_ge : |∫ x, testSinProd x ∂(multivariateGaussian 0 M) -
        ∫ x, testSinProd x ∂(multivariateGaussian 0 (targetCovMatrix α))| ≤
        dudleyDist (multivariateGaussian 0 M) (multivariateGaussian 0 (targetCovMatrix α)) :=
      abs_integral_sub_integral_le_dudleyDist lipschitzWith_testSinProd abs_testSinProd_le_one
    rw [integral_testSinProd_multivariateGaussian hM_psd,
      integral_testSinProd_multivariateGaussian hC_psd] at hdud_ge
    simp only [targetCovMatrix_apply, ↓reduceIte, Fin.reduceEq] at hdud_ge
    have hsplit : (1 / 4) * Real.exp (-(M 0 0 + M 1 1) / 2) *
          (Real.exp (M 0 1) - Real.exp (-M 0 1)) -
        (1 / 4) * Real.exp (-(1 + 1) / 2) * (Real.exp α - Real.exp (-α)) =
        (1 / 4) * Real.exp (-1) *
          ((Real.exp (M 0 1) - Real.exp (-M 0 1)) - (Real.exp α - Real.exp (-α))) +
        (1 / 4) * (Real.exp (-(M 0 0 + M 1 1) / 2) - Real.exp (-1)) *
          (Real.exp (M 0 1) - Real.exp (-M 0 1)) := by
      have : -(1 + 1 : ℝ) / 2 = -1 := by norm_num
      rw [this]; ring
    have hmain_ge : 2 * c_lo * (L₃ / L) ≤
        (1 / 4) * Real.exp (-1) *
          ((Real.exp (M 0 1) - Real.exp (-M 0 1)) - (Real.exp α - Real.exp (-α))) := by
      have hba : 0 ≤ M 0 1 - α := le_trans (by positivity) h01_lo
      have hexp1 : M 0 1 - α ≤ Real.exp (M 0 1) - Real.exp α := by
        have h1 := Real.add_one_le_exp (M 0 1 - α)
        have h2 : Real.exp (M 0 1) - Real.exp α = Real.exp α * (Real.exp (M 0 1 - α) - 1) := by
          rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
        have h3 : 1 ≤ Real.exp α := Real.one_le_exp hα0.le
        rw [h2]; nlinarith
      have hexp2 : 0 ≤ Real.exp (-α) - Real.exp (-M 0 1) :=
        sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
      have hdiff_ge : (α / 2) * (L₃ / L) ≤
          (Real.exp (M 0 1) - Real.exp (-M 0 1)) - (Real.exp α - Real.exp (-α)) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff_ge
        (by positivity : 0 ≤ (1 / 4) * Real.exp (-1))
      dsimp only [c_lo]; linarith
    have herr_le : |(1 / 4) * (Real.exp (-(M 0 0 + M 1 1) / 2) - Real.exp (-1)) *
          (Real.exp (M 0 1) - Real.exp (-M 0 1))| ≤ c_lo * (L₃ / L) := by
      set δ : ℝ := -((M 0 0 - 1) + (M 1 1 - 1)) / 2
      have hδ_eq : -(M 0 0 + M 1 1) / 2 = -1 + δ := by dsimp [δ]; ring
      have hδ_abs : |δ| ≤ (|M 0 0 - 1| + |M 1 1 - 1|) / 2 := by
        dsimp [δ]
        rw [abs_div, abs_neg, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]
        exact div_le_div_of_nonneg_right (abs_add_le _ _) two_pos.le
      have hδ_le1 : |δ| ≤ 1 := by linarith
      have hexp_δ : |Real.exp δ - 1| ≤ 2 * |δ| := by
        have h := Real.abs_exp_sub_one_le hδ_le1
        linarith [abs_nonneg δ]
      have hfactor1 : |Real.exp (-(M 0 0 + M 1 1) / 2) - Real.exp (-1)| ≤
          Real.exp (-1) * (|M 0 0 - 1| + |M 1 1 - 1|) := by
        rw [hδ_eq, Real.exp_add, show Real.exp (-1) * Real.exp δ - Real.exp (-1) =
            Real.exp (-1) * (Real.exp δ - 1) by ring, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-1) * |Real.exp δ - 1|
            ≤ Real.exp (-1) * (2 * |δ|) := mul_le_mul_of_nonneg_left hexp_δ (Real.exp_pos _).le
          _ ≤ Real.exp (-1) * (|M 0 0 - 1| + |M 1 1 - 1|) := by
              gcongr; linarith
      have hb_le2 : |M 0 1| ≤ 2 := by
        have htri := abs_sub_abs_le_abs_sub (M 0 1) α
        rw [abs_of_pos hα0] at htri; linarith
      have hfactor2 : |Real.exp (M 0 1) - Real.exp (-M 0 1)| ≤ 2 * Real.exp 2 := by
        have h1 : Real.exp (M 0 1) ≤ Real.exp 2 :=
          Real.exp_le_exp.2 (le_trans (le_abs_self _) hb_le2)
        have h2 : Real.exp (-M 0 1) ≤ Real.exp 2 :=
          Real.exp_le_exp.2 (le_trans (neg_le_abs _) hb_le2)
        have htri := abs_sub (Real.exp (M 0 1)) (Real.exp (-M 0 1))
        rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at htri
        linarith
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hbd1 hbd2
      have hdiag_bd : |M 0 0 - 1| + |M 1 1 - 1| ≤ M_diag * (L₃ ^ 2 / L ^ 2) := by
        dsimp [M_diag]
        have h1' : |M 0 0 - 1| ≤ max C₁ 0 * (L₃ ^ 2 / L ^ 2) :=
          hbd1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        have h2' : |M 1 1 - 1| ≤ max C₂ 0 * (L₃ ^ 2 / L ^ 2) :=
          hbd2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        linarith
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have he1_le1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      calc (1 / 4) * |Real.exp (-(M 0 0 + M 1 1) / 2) - Real.exp (-1)| *
              |Real.exp (M 0 1) - Real.exp (-M 0 1)|
          ≤ (1 / 4) * (Real.exp (-1) * (|M 0 0 - 1| + |M 1 1 - 1|)) * (2 * Real.exp 2) := by
            gcongr
        _ ≤ (1 / 4) * (1 * (M_diag * (L₃ ^ 2 / L ^ 2))) * (2 * Real.exp 2) := by
            gcongr
        _ ≤ M_diag * Real.exp 2 * (L₃ ^ 2 / L ^ 2) := by
            have : 0 ≤ M_diag * Real.exp 2 * (L₃ ^ 2 / L ^ 2) := by positivity
            linarith
        _ ≤ c_lo * (L₃ / L) := hdiag_small
    have hlow : c_lo * (L₃ / L) ≤
        dudleyDist (multivariateGaussian 0 M) (multivariateGaussian 0 (targetCovMatrix α)) := by
      refine le_trans ?_ hdud_ge
      rw [hsplit]
      have htri := abs_add_le
        ((1 / 4) * Real.exp (-1) *
          ((Real.exp (M 0 1) - Real.exp (-M 0 1)) - (Real.exp α - Real.exp (-α))) +
          (1 / 4) * (Real.exp (-(M 0 0 + M 1 1) / 2) - Real.exp (-1)) *
            (Real.exp (M 0 1) - Real.exp (-M 0 1)))
        (-((1 / 4) * (Real.exp (-(M 0 0 + M 1 1) / 2) - Real.exp (-1)) *
            (Real.exp (M 0 1) - Real.exp (-M 0 1))))
      rw [add_neg_cancel_right, abs_neg] at htri
      have hpos_m : 0 ≤ (1 / 4) * Real.exp (-1) *
          ((Real.exp (M 0 1) - Real.exp (-M 0 1)) - (Real.exp α - Real.exp (-α))) :=
        le_trans (by positivity) hmain_ge
      rw [abs_of_nonneg hpos_m] at htri
      linarith
    rw [Real.norm_of_nonneg (dudleyDist_nonneg _ _), Real.norm_of_nonneg (by positivity)] at hbd0
    have hupper : c_lo * (L₃ / L) ≤ max C₀ 0 * (1 / L) :=
      hlow.trans (hbd0.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity)))
    have hmulL : c_lo * L₃ ≤ max C₀ 0 := by
      have h := mul_le_mul_of_nonneg_right hupper hll.le
      field_simp [hll.ne'] at h
      exact h
    have hcontra : max C₀ 0 < c_lo * L₃ := by
      have h := (div_lt_iff₀ hc_lo).1 hlll_big
      linarith
    linarith
  exact hcontra_ev.exists.choose_spec

/-! ### Part 4: Bivariate Gaussian Density Integral Formula -/

/-- Explicit bivariate Gaussian density integral formula for `multivariateGaussian 0
(targetCovMatrix α)` when `|α| < 1` and `B` is measurable. -/
theorem multivariateGaussian_targetCovMatrix_apply_toReal {α : ℝ} (hα : |α| < 1)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : MeasurableSet B) :
    ((multivariateGaussian 0 (targetCovMatrix α) B).toReal : ℝ) =
      ∫ x in B,
        Real.exp (-(x ⬝ᵥ (targetCovMatrix α)⁻¹.mulVec x) / 2) /
          (2 * Real.pi * Real.sqrt (targetCovMatrix α).det) := by
  have hpd : (targetCovMatrix α).PosDef := targetCovMatrix_posDef hα
  have hdet_pos : 0 < (targetCovMatrix α).det := by
    rw [targetCovMatrix_det]
    have hsq : α ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg α]
    linarith
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hpd 0,
    withDensity_apply _ hB]
  have hpdf_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      TauCeti.Probability.multivariateGaussianPDFReal 0 (targetCovMatrix α) x =
        Real.exp (-(x ⬝ᵥ (targetCovMatrix α)⁻¹.mulVec x) / 2) /
          (2 * Real.pi * Real.sqrt (targetCovMatrix α).det) := fun x ↦ by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [Fintype.card_fin, Nat.cast_ofNat, sub_zero]
    have hpi : (2 * Real.pi) ^ (-(2 : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
      rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    have hdet : (targetCovMatrix α).det ^ (-(1 : ℝ) / 2) =
        (Real.sqrt (targetCovMatrix α).det)⁻¹ := by
      rw [show -(1 : ℝ) / 2 = -((1 / 2 : ℝ)) by ring, Real.rpow_neg hdet_pos.le,
        Real.sqrt_eq_rpow]
    have hinner : ⟪x, (targetCovMatrix α)⁻¹.toEuclideanLin x⟫ =
        x ⬝ᵥ (targetCovMatrix α)⁻¹.mulVec x := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, toEuclideanLin_apply_coord,
        Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hpi, hdet, hinner]
    ring
  have hlint_eq : ∫⁻ x in B, TauCeti.Probability.multivariateGaussianPDF 0 (targetCovMatrix α) x =
      ∫⁻ x in B, ENNReal.ofReal
        (Real.exp (-(x ⬝ᵥ (targetCovMatrix α)⁻¹.mulVec x) / 2) /
          (2 * Real.pi * Real.sqrt (targetCovMatrix α).det)) := by
    refine setLIntegral_congr_fun hB fun x _ ↦ ?_
    rw [TauCeti.Probability.multivariateGaussianPDF_def]
    dsimp only
    rw [hpdf_eq x]
  rw [hlint_eq]
  have hf_meas : AEMeasurable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-(x ⬝ᵥ (targetCovMatrix α)⁻¹.mulVec x) / 2) /
          (2 * Real.pi * Real.sqrt (targetCovMatrix α).det))
      (volume.restrict B) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-(x ⬝ᵥ (targetCovMatrix α)⁻¹.mulVec x) / 2) /
          (2 * Real.pi * Real.sqrt (targetCovMatrix α).det)) =
        TauCeti.Probability.multivariateGaussianPDFReal 0 (targetCovMatrix α) :=
      funext fun x ↦ (hpdf_eq x).symm
    rw [heq]
    exact (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 _).aemeasurable
  have hf_nn : 0 ≤ᵐ[volume.restrict B]
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-(x ⬝ᵥ (targetCovMatrix α)⁻¹.mulVec x) / 2) /
          (2 * Real.pi * Real.sqrt (targetCovMatrix α).det)) :=
    ae_of_all _ fun x ↦ by positivity
  rw [integral_eq_lintegral_of_nonneg_ae hf_nn hf_meas.aestronglyMeasurable]

end

end SelbergCLT

end Papers.arxiv_2212_01411
