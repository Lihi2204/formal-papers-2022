module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Mordant, "About limiting spectral
   distributions of block-rescaled empirical covariance matrices", arXiv:2201.07621,
   https://arxiv.org/abs/2201.07621. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2201_07621.FisherContour
public import TauCeti.Probability.Distributions.MatrixNormal.Basic

import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Source-Discrepancy Counterexamples and Repairs for `arXiv:2201.07621v1`

This module provides machine-checked counterexamples and verified repairs for two source
discrepancies in Gilles Mordant's paper `arXiv:2201.07621v1` (*About limiting spectral
distributions of block-rescaled empirical covariance matrices*):

1. **Equation `\eqref{eq: M}` (`LSD_blockCov.tex:245`)**: The printed formula places `(Y Yᵀ)⁻¹`
   instead of `(X Xᵀ)⁻¹` as the final factor. We give both a deterministic `1 × 1` positive-
   definite counterexample (`erratum_eqM_deterministic_counterexample`) and a distributional
   counterexample under independent standard matrix-normal laws at `p = q = 1, m = 2`
   (`erratum_eqM_distributional_counterexample`).
2. **Line 364 parameter formula `t = p / (p - 1)` (`LSD_blockCov.tex:364`)**: We prove that
   `p / (n - 1 - p) = p / (p - 1)` holds iff `n = 2 * p` (`erratum_t_eq_p_div_p_sub_one`),
   which violates `2 * p < n`, forces `1 < t`, and makes `fisherLSDDensity 1 t` vanish
   identically (`erratum_t_eq_p_div_p_sub_one_violates_dim_and_fisher`), and we prove the
   repaired convergence `t_n = p_n / (n - 1 - p_n) → 1` with `t_n ≤ 1` (`< 1` when
   `2 * p_n + 1 < n`) together with an explicit witness sequence (`t_fisher_eq_and_tendsto`,
   `t_fisher_witness`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped Matrix ENNReal Topology

namespace Papers.arxiv_2201_07621

/-! ### Part 1: Counterexamples to `\eqref{eq: M}` (`LSD_blockCov.tex:245`) -/

section EqMCounterexamples

private theorem fin_one_inv_apply (A : Matrix (Fin 1) (Fin 1) ℝ) :
    (A⁻¹) 0 0 = (A 0 0)⁻¹ := by
  by_cases hA : A 0 0 = 0
  · have hA0 : A = 0 := by ext i j; fin_cases i; fin_cases j; exact hA
    rw [hA0, Matrix.inv_zero, Matrix.zero_apply, inv_zero]
  · have hdet : IsUnit A.det := by
      rw [Matrix.det_unique]
      exact isUnit_iff_ne_zero.mpr hA
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv A hdet) 0) 0
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.one_apply_eq] at hmul
    exact eq_inv_of_mul_eq_one_right hmul

/-- Deterministic counterexample to `\eqref{eq: M}` (`LSD_blockCov.tex` line 245): for `X = 1`
and `Y = (2 : ℝ) • 1` in `Matrix (Fin 1) (Fin 1) ℝ`, both `X * Xᵀ` and `Y * Yᵀ` are positive
definite, yet the misprinted product ending in `(Y * Yᵀ)⁻¹` has trace `1 / 4` whereas the true
product ending in `(X * Xᵀ)⁻¹` has trace `1`. -/
theorem erratum_eqM_deterministic_counterexample :
    ∃ X Y : Matrix (Fin 1) (Fin 1) ℝ,
      (X * Xᵀ).PosDef ∧ (Y * Yᵀ).PosDef ∧
      ((X * Yᵀ) * (Y * Yᵀ)⁻¹ * (Y * Xᵀ) * (Y * Yᵀ)⁻¹).trace = 1 / 4 ∧
      ((X * Yᵀ) * (Y * Yᵀ)⁻¹ * (Y * Xᵀ) * (X * Xᵀ)⁻¹).trace = 1 ∧
      (X * Yᵀ) * (Y * Yᵀ)⁻¹ * (Y * Xᵀ) * (Y * Yᵀ)⁻¹ ≠
        (X * Yᵀ) * (Y * Yᵀ)⁻¹ * (Y * Xᵀ) * (X * Xᵀ)⁻¹ := by
  let X : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Y : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  have hX : (X * Xᵀ).PosDef := by
    simpa [X] using (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef)
  have hYY : Y * Yᵀ = (4 : ℝ) • 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [Y, Matrix.mul_apply]
    norm_num
  have hY : (Y * Yᵀ).PosDef := by
    rw [hYY]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hlhs : ((X * Yᵀ) * (Y * Yᵀ)⁻¹ * (Y * Xᵀ) * (Y * Yᵀ)⁻¹).trace = 1 / 4 := by
    simp only [X, Y, Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.mul_apply, Matrix.transpose_apply, fin_one_inv_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    norm_num
  have hrhs : ((X * Yᵀ) * (Y * Yᵀ)⁻¹ * (Y * Xᵀ) * (X * Xᵀ)⁻¹).trace = 1 := by
    simp only [X, Y, Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.mul_apply, Matrix.transpose_apply, fin_one_inv_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    norm_num
  refine ⟨X, Y, hX, hY, hlhs, hrhs, fun heq ↦ ?_⟩
  have htr := congrArg Matrix.trace heq
  rw [hlhs, hrhs] at htr
  norm_num at htr

private theorem trace_cross_gram_rhs_le_one (X Y : Matrix (Fin 1) (Fin 2) ℝ) :
    ((X * Yᵀ) * (Y * Yᵀ)⁻¹ * (Y * Xᵀ) * (X * Xᵀ)⁻¹).trace ≤ 1 := by
  set a : ℝ := X 0 0
  set c : ℝ := X 0 1
  set b : ℝ := Y 0 0
  set d : ℝ := Y 0 1
  have htr : ((X * Yᵀ) * (Y * Yᵀ)⁻¹ * (Y * Xᵀ) * (X * Xᵀ)⁻¹).trace =
      (a * b + c * d) ^ 2 / ((b ^ 2 + d ^ 2) * (a ^ 2 + c ^ 2)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      fin_one_inv_apply]
    change (a * b + c * d) * (b * b + d * d)⁻¹ * (b * a + d * c) * (a * a + c * c)⁻¹ = _
    rw [div_eq_mul_inv, mul_inv]
    ring
  rw [htr]
  by_cases hX : a ^ 2 + c ^ 2 = 0
  · simp [hX]
  · by_cases hY : b ^ 2 + d ^ 2 = 0
    · simp [hY]
    · have hXpos : 0 < a ^ 2 + c ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hX)
      have hYpos : 0 < b ^ 2 + d ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hY)
      rw [div_le_one (mul_pos hYpos hXpos)]
      nlinarith [sq_nonneg (a * d - c * b)]

private theorem one_lt_trace_cross_gram_lhs_of_mem
    {xy : Matrix (Fin 1) (Fin 2) ℝ × Matrix (Fin 1) (Fin 2) ℝ}
    (h1 : 4 < xy.1 0 0) (h2 : |xy.1 0 1| < 1 / 2)
    (h3 : xy.2 0 0 ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2)) (h4 : |xy.2 0 1| < 1 / 4) :
    1 < ((xy.1 * xy.2ᵀ) * (xy.2 * xy.2ᵀ)⁻¹ * (xy.2 * xy.1ᵀ) * (xy.2 * xy.2ᵀ)⁻¹).trace := by
  set a : ℝ := xy.1 0 0
  set c : ℝ := xy.1 0 1
  set b : ℝ := xy.2 0 0
  set d : ℝ := xy.2 0 1
  have hc : -1 / 2 < c ∧ c < 1 / 2 := by simpa [neg_div] using abs_lt.mp h2
  have hd : -1 / 4 < d ∧ d < 1 / 4 := by simpa [neg_div] using abs_lt.mp h4
  have htr : ((xy.1 * xy.2ᵀ) * (xy.2 * xy.2ᵀ)⁻¹ * (xy.2 * xy.1ᵀ) *
        (xy.2 * xy.2ᵀ)⁻¹).trace =
      (a * b + c * d) ^ 2 / (b ^ 2 + d ^ 2) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      fin_one_inv_apply]
    change (a * b + c * d) * (b * b + d * d)⁻¹ * (b * a + d * c) * (b * b + d * d)⁻¹ = _
    rw [div_eq_mul_inv, sq (b ^ 2 + d ^ 2), mul_inv]
    ring
  rw [htr]
  have hcd : -(1 / 8 : ℝ) < c * d := by
    have hmul : |c * d| < 1 / 8 := by
      rw [abs_mul]
      have hbd1 : |c| * |d| ≤ (1 / 2) * |d| := mul_le_mul_of_nonneg_right h2.le (abs_nonneg d)
      have hbd2 : (1 / 2 : ℝ) * |d| < (1 / 2) * (1 / 4) := by linarith
      linarith
    exact (abs_lt.mp hmul).1
  have hab : 1 < a * b := by nlinarith [h3.1]
  have hnum_pos : (7 / 8 : ℝ) < a * b + c * d := by linarith
  have hnum_sq : (49 / 64 : ℝ) < (a * b + c * d) ^ 2 := by nlinarith
  have hden_pos : 0 < b ^ 2 + d ^ 2 := by nlinarith [h3.1, sq_nonneg d]
  have hden_lt : b ^ 2 + d ^ 2 < 5 / 16 := by nlinarith [h3.1, h3.2, hd.1, hd.2]
  have hden_sq_pos : 0 < (b ^ 2 + d ^ 2) ^ 2 := sq_pos_of_pos hden_pos
  have hden_sq_lt : (b ^ 2 + d ^ 2) ^ 2 < 25 / 256 := by nlinarith
  rw [one_lt_div hden_sq_pos]
  linarith

private theorem matrixNormalMeasure_zero_one_one_eq_map_pi
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    TauCeti.Probability.matrixNormalMeasure (0 : Matrix ι κ ℝ) 1 1 =
      (Measure.pi fun _ : κ × ι ↦ gaussianReal 0 1).map
        (fun z ↦ Matrix.of fun i j ↦ z (j, i)) := by
  rw [TauCeti.Probability.matrixNormalMeasure_of_posSemidef 0
      Matrix.PosSemidef.one Matrix.PosSemidef.one,
    Matrix.one_kronecker_one, Matrix.vec_zero, WithLp.toLp_zero,
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]
  simp_rw [WithLp.ofLp_zero, Pi.zero_apply]
  have hm : Measurable (fun z : κ × ι → ℝ ↦ WithLp.toLp (2 : ℝ≥0∞) z) := by fun_prop
  rw [Measure.map_map (MeasurableEquiv.measurable _) hm]
  congr 1; funext z
  exact TauCeti.matrixVecMeasurableEquiv_symm_apply 2 (WithLp.toLp 2 z)

private theorem gaussianReal_zero_one_pos_of_isOpen {s : Set ℝ}
    (hs : IsOpen s) (hne : s.Nonempty) : 0 < gaussianReal 0 1 s := by
  rw [gaussianReal_apply 0 one_ne_zero s, setLIntegral_pos_iff]
  · have hsupp : Function.support (gaussianPDF 0 1) = Set.univ := by
      ext x
      simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]
      exact (gaussianPDF_pos 0 one_ne_zero x).ne'
    rw [hsupp, Set.univ_inter]
    exact hs.measure_pos volume hne
  · simp only [gaussianPDF_def]
    exact (by fun_prop : Measurable (gaussianPDFReal 0 1)).ennreal_ofReal

private theorem measurable_matrix_transpose {α β : Type*} :
    Measurable (Matrix.transpose : Matrix α β ℝ → Matrix β α ℝ) := by
  rw [Matrix.measurable_iff]
  intro _ _
  exact Matrix.measurable_apply

/-- Distributional counterexample to `\eqref{eq: M}` (`LSD_blockCov.tex` line 245) at
`p = q = 1, m = 2`: under `P = matrixNormalMeasure 0 1 1 ×ˢ matrixNormalMeasure 0 1 1`,
the misprinted matrix product ending in `(Y * Yᵀ)⁻¹` and the true product ending in `(X * Xᵀ)⁻¹`
have distinct pushforward distributions, since the true product always has trace `≤ 1` while the
misprinted product has strictly positive probability of having trace `> 1`. -/
theorem erratum_eqM_distributional_counterexample :
    let μ := TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin 1) (Fin 2) ℝ) 1 1
    let P := μ.prod μ
    P.map (fun xy : Matrix (Fin 1) (Fin 2) ℝ × Matrix (Fin 1) (Fin 2) ℝ ↦
        (xy.1 * xy.2ᵀ) * (xy.2 * xy.2ᵀ)⁻¹ * (xy.2 * xy.1ᵀ) * (xy.2 * xy.2ᵀ)⁻¹) ≠
      P.map (fun xy : Matrix (Fin 1) (Fin 2) ℝ × Matrix (Fin 1) (Fin 2) ℝ ↦
        (xy.1 * xy.2ᵀ) * (xy.2 * xy.2ᵀ)⁻¹ * (xy.2 * xy.1ᵀ) * (xy.1 * xy.1ᵀ)⁻¹) := by
  intro μ P heq
  let lhs : Matrix (Fin 1) (Fin 2) ℝ × Matrix (Fin 1) (Fin 2) ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
    fun xy ↦ (xy.1 * xy.2ᵀ) * (xy.2 * xy.2ᵀ)⁻¹ * (xy.2 * xy.1ᵀ) * (xy.2 * xy.2ᵀ)⁻¹
  let rhs : Matrix (Fin 1) (Fin 2) ℝ × Matrix (Fin 1) (Fin 2) ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
    fun xy ↦ (xy.1 * xy.2ᵀ) * (xy.2 * xy.2ᵀ)⁻¹ * (xy.2 * xy.1ᵀ) * (xy.1 * xy.1ᵀ)⁻¹
  have hlhs_meas : Measurable lhs := by
    have hXYt : Measurable fun xy : Matrix (Fin 1) (Fin 2) ℝ × Matrix (Fin 1) (Fin 2) ℝ ↦
        xy.1 * xy.2ᵀ :=
      TauCeti.measurable_matrix_mul.comp
        (measurable_fst.prodMk (measurable_matrix_transpose.comp measurable_snd))
    have hYXt : Measurable fun xy : Matrix (Fin 1) (Fin 2) ℝ × Matrix (Fin 1) (Fin 2) ℝ ↦
        xy.2 * xy.1ᵀ :=
      TauCeti.measurable_matrix_mul.comp
        (measurable_snd.prodMk (measurable_matrix_transpose.comp measurable_fst))
    have hYYi : Measurable fun xy : Matrix (Fin 1) (Fin 2) ℝ × Matrix (Fin 1) (Fin 2) ℝ ↦
        (xy.2 * xy.2ᵀ)⁻¹ :=
      TauCeti.measurable_matrix_inv.comp (TauCeti.measurable_matrix_mul.comp
        (measurable_snd.prodMk (measurable_matrix_transpose.comp measurable_snd)))
    exact TauCeti.measurable_matrix_mul.comp ((TauCeti.measurable_matrix_mul.comp
      ((TauCeti.measurable_matrix_mul.comp (hXYt.prodMk hYYi)).prodMk hYXt)).prodMk hYYi)
  have hrhs_meas : Measurable rhs := by
    have hXYt : Measurable fun xy : Matrix (Fin 1) (Fin 2) ℝ × Matrix (Fin 1) (Fin 2) ℝ ↦
        xy.1 * xy.2ᵀ :=
      TauCeti.measurable_matrix_mul.comp
        (measurable_fst.prodMk (measurable_matrix_transpose.comp measurable_snd))
    have hYXt : Measurable fun xy : Matrix (Fin 1) (Fin 2) ℝ × Matrix (Fin 1) (Fin 2) ℝ ↦
        xy.2 * xy.1ᵀ :=
      TauCeti.measurable_matrix_mul.comp
        (measurable_snd.prodMk (measurable_matrix_transpose.comp measurable_fst))
    have hYYi : Measurable fun xy : Matrix (Fin 1) (Fin 2) ℝ × Matrix (Fin 1) (Fin 2) ℝ ↦
        (xy.2 * xy.2ᵀ)⁻¹ :=
      TauCeti.measurable_matrix_inv.comp (TauCeti.measurable_matrix_mul.comp
        (measurable_snd.prodMk (measurable_matrix_transpose.comp measurable_snd)))
    have hXXi : Measurable fun xy : Matrix (Fin 1) (Fin 2) ℝ × Matrix (Fin 1) (Fin 2) ℝ ↦
        (xy.1 * xy.1ᵀ)⁻¹ :=
      TauCeti.measurable_matrix_inv.comp (TauCeti.measurable_matrix_mul.comp
        (measurable_fst.prodMk (measurable_matrix_transpose.comp measurable_fst)))
    exact TauCeti.measurable_matrix_mul.comp ((TauCeti.measurable_matrix_mul.comp
      ((TauCeti.measurable_matrix_mul.comp (hXYt.prodMk hYYi)).prodMk hYXt)).prodMk hXXi)
  let S : Set (Matrix (Fin 1) (Fin 1) ℝ) := {A | 1 < A.trace}
  have htr_meas : Measurable (Matrix.trace : Matrix (Fin 1) (Fin 1) ℝ → ℝ) := by
    have htr_eq : (Matrix.trace : Matrix (Fin 1) (Fin 1) ℝ → ℝ) = fun A ↦ A 0 0 := by
      ext A
      simp [Matrix.trace, Matrix.diag_apply]
    rw [htr_eq]
    exact Matrix.measurable_apply
  have hS_meas : MeasurableSet S := measurableSet_Ioi.preimage htr_meas
  have hmeas_eq := congrArg (fun ν : Measure (Matrix (Fin 1) (Fin 1) ℝ) ↦ ν S) heq
  rw [Measure.map_apply hlhs_meas hS_meas, Measure.map_apply hrhs_meas hS_meas] at hmeas_eq
  have hrhs_empty : rhs ⁻¹' S = ∅ := by
    ext xy
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact trace_cross_gram_rhs_le_one xy.1 xy.2
  rw [hrhs_empty, measure_empty] at hmeas_eq
  let E₁ : Set (Matrix (Fin 1) (Fin 2) ℝ) := {X | 4 < X 0 0 ∧ |X 0 1| < 1 / 2}
  let E₂ : Set (Matrix (Fin 1) (Fin 2) ℝ) :=
    {Y | Y 0 0 ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2) ∧ |Y 0 1| < 1 / 4}
  have hE_sub : E₁ ×ˢ E₂ ⊆ lhs ⁻¹' S := by
    rintro ⟨X, Y⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact one_lt_trace_cross_gram_lhs_of_mem h1 h2 h3 h4
  have hE1_eq : E₁ = ((fun X : Matrix (Fin 1) (Fin 2) ℝ ↦ X 0 0) ⁻¹' Set.Ioi 4) ∩
      ((fun X : Matrix (Fin 1) (Fin 2) ℝ ↦ X 0 1) ⁻¹' Set.Ioo (-1 / 2) (1 / 2)) := by
    ext X
    simp [E₁, abs_lt, neg_div]
  have hE2_eq : E₂ = ((fun Y : Matrix (Fin 1) (Fin 2) ℝ ↦ Y 0 0) ⁻¹' Set.Ioo (1 / 4) (1 / 2)) ∩
      ((fun Y : Matrix (Fin 1) (Fin 2) ℝ ↦ Y 0 1) ⁻¹' Set.Ioo (-1 / 4) (1 / 4)) := by
    ext Y
    simp [E₂, abs_lt, neg_div]
  have hE1_meas : MeasurableSet E₁ := by
    rw [hE1_eq]
    exact (measurableSet_Ioi.preimage Matrix.measurable_apply).inter
      (measurableSet_Ioo.preimage Matrix.measurable_apply)
  have hE2_meas : MeasurableSet E₂ := by
    rw [hE2_eq]
    exact (measurableSet_Ioo.preimage Matrix.measurable_apply).inter
      (measurableSet_Ioo.preimage Matrix.measurable_apply)
  let toMat : (Fin 2 × Fin 1 → ℝ) → Matrix (Fin 1) (Fin 2) ℝ :=
    fun z ↦ Matrix.of fun i j ↦ z (j, i)
  have htoMat : Measurable toMat := by
    rw [Matrix.measurable_iff]; intro i j; exact measurable_pi_apply (j, i)
  let s₁ : Fin 2 × Fin 1 → Set ℝ := fun k ↦
    if k.1 = 0 then Set.Ioi 4 else Set.Ioo (-1 / 2) (1 / 2)
  let s₂ : Fin 2 × Fin 1 → Set ℝ := fun k ↦
    if k.1 = 0 then Set.Ioo (1 / 4) (1 / 2) else Set.Ioo (-1 / 4) (1 / 4)
  have hpre₁ : toMat ⁻¹' E₁ = Set.pi Set.univ s₁ := by
    ext z
    simp only [Set.mem_preimage, E₁, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
      Prod.forall, Fin.forall_fin_two, Fin.forall_fin_one]
    constructor
    · intro hz
      refine ⟨?_, ?_⟩
      · simpa [s₁, toMat] using hz.1
      · simpa [s₁, toMat, abs_lt, neg_div] using hz.2
    · intro hz
      refine ⟨?_, ?_⟩
      · simpa [s₁, toMat] using hz.1
      · simpa [s₁, toMat, abs_lt, neg_div] using hz.2
  have hpre₂ : toMat ⁻¹' E₂ = Set.pi Set.univ s₂ := by
    ext z
    simp only [Set.mem_preimage, E₂, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
      Prod.forall, Fin.forall_fin_two, Fin.forall_fin_one]
    constructor
    · intro hz
      refine ⟨?_, ?_⟩
      · simpa [s₂, toMat] using hz.1
      · simpa [s₂, toMat, abs_lt, neg_div] using hz.2
    · intro hz
      refine ⟨?_, ?_⟩
      · simpa [s₂, toMat] using hz.1
      · simpa [s₂, toMat, abs_lt, neg_div] using hz.2
  have hμ1 : 0 < μ E₁ := by
    dsimp only [μ]
    rw [matrixNormalMeasure_zero_one_one_eq_map_pi, Measure.map_apply htoMat hE1_meas, hpre₁,
      Measure.pi_pi]
    rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro k _
    refine ne_of_gt ?_
    dsimp only [s₁]
    split_ifs
    · exact gaussianReal_zero_one_pos_of_isOpen isOpen_Ioi ⟨5, by norm_num⟩
    · exact gaussianReal_zero_one_pos_of_isOpen isOpen_Ioo ⟨0, by norm_num, by norm_num⟩
  have hμ2 : 0 < μ E₂ := by
    dsimp only [μ]
    rw [matrixNormalMeasure_zero_one_one_eq_map_pi, Measure.map_apply htoMat hE2_meas, hpre₂,
      Measure.pi_pi]
    rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro k _
    refine ne_of_gt ?_
    dsimp only [s₂]
    split_ifs
    · exact gaussianReal_zero_one_pos_of_isOpen isOpen_Ioo ⟨3 / 8, by norm_num, by norm_num⟩
    · exact gaussianReal_zero_one_pos_of_isOpen isOpen_Ioo ⟨0, by norm_num, by norm_num⟩
  have hPpos : 0 < P (E₁ ×ˢ E₂) := by
    dsimp only [P]
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hμ1.ne' hμ2.ne'
  have hmono : P (E₁ ×ˢ E₂) ≤ P (lhs ⁻¹' S) := measure_mono hE_sub
  rw [hmeas_eq] at hmono
  exact not_lt_of_ge hmono hPpos

end EqMCounterexamples

/-! ### Part 2: Counterexample and repair for `t = q / (n - 1 - p) = p / (p - 1)` (`L364`) -/

section Line364Erratum

/-- Characterization of the line 364 equality (`LSD_blockCov.tex` line 364): for `2 ≤ p` and
`p + 1 < n` (so `n - 1 - p > 0`), `(p : ℝ) / (n - 1 - p) = p / (p - 1)` holds if and only if
`n = 2 * p`. -/
theorem erratum_t_eq_p_div_p_sub_one {p n : ℕ} (hp : 2 ≤ p) (hn : p + 1 < n) :
    (p : ℝ) / ((n : ℝ) - 1 - p) = (p : ℝ) / ((p : ℝ) - 1) ↔ n = 2 * p := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hden_pos : (0 : ℝ) < (n : ℝ) - 1 - p := by
    have : (p : ℝ) + 1 < n := by exact_mod_cast hn
    linarith
  rw [div_eq_div_iff hden_pos.ne' hp1_pos.ne']
  constructor
  · intro heq
    have hsub : (p : ℝ) * (((p : ℝ) - 1) - ((n : ℝ) - 1 - p)) = 0 := by linarith
    rcases mul_eq_zero.mp hsub with h0 | hdiff
    · exact absurd h0 hp_pos.ne'
    · have hn_real : (n : ℝ) = (2 * p : ℕ) := by push_cast; linarith
      exact_mod_cast hn_real
  · intro hn_eq
    subst hn_eq
    push_cast
    ring

/-- When `2 ≤ p`, `n = 2 * p`, and `t = p / (p - 1)`, the standing dimension condition `2 * p < n`
fails, `1 < t`, and `fisherLSDDensity 1 t` vanishes identically on `ℝ`. -/
theorem erratum_t_eq_p_div_p_sub_one_violates_dim_and_fisher {p n : ℕ} (hp : 2 ≤ p)
    (hn : n = 2 * p) {t : ℝ} (ht : t = (p : ℝ) / ((p : ℝ) - 1)) :
    ¬ (2 * p < n) ∧ 1 < t ∧ ∀ x : ℝ, fisherLSDDensity 1 t x = 0 := by
  have ht1 : 1 < t := by
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp
      linarith
    rw [ht, one_lt_div hp1_pos]
    linarith
  exact ⟨by omega, ht1, fun x ↦ fisherLSDDensity_eq_zero_of_one_le ht1.le x⟩

/-- Repair for line 364 (`LSD_blockCov.tex` line 364): whenever `p n / n → 1 / 2` (i.e.
`2 * p n / n → 1`) and `2 * p n < n` eventually, `t n = p n / (n - 1 - p n)` satisfies `t n ≤ 1`
eventually (with `t n < 1` whenever `2 * p n + 1 < n`) and `t n → 1` as `n → ∞`. -/
theorem t_fisher_eq_and_tendsto {p : ℕ → ℕ}
    (htend : Tendsto (fun n ↦ (2 * p n : ℝ) / n) atTop (𝓝 1))
    (hdim : ∀ᶠ n in atTop, 2 * p n < n) :
    (∀ᶠ n in atTop, (p n : ℝ) / ((n : ℝ) - 1 - p n) ≤ 1) ∧
      (∀ n : ℕ, 2 * p n + 1 < n → (p n : ℝ) / ((n : ℝ) - 1 - p n) < 1) ∧
      Tendsto (fun n ↦ (p n : ℝ) / ((n : ℝ) - 1 - p n)) atTop (𝓝 1) := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hdim] with n hn
    have hle : (p n : ℝ) ≤ (n : ℝ) - 1 - p n := by
      have : (2 * p n + 1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact div_le_one_of_le₀ hle (le_trans (Nat.cast_nonneg _) hle)
  · intro n hn
    have hlt : (p n : ℝ) < (n : ℝ) - 1 - p n := by
      have : (2 * p n + 1 : ℝ) < n := by exact_mod_cast hn
      linarith
    have hpos : (0 : ℝ) < (n : ℝ) - 1 - p n := lt_of_le_of_lt (Nat.cast_nonneg _) hlt
    exact (div_lt_one hpos).mpr hlt
  · have hev : (fun n : ℕ ↦ (p n : ℝ) / ((n : ℝ) - 1 - p n)) =ᶠ[atTop]
        fun n : ℕ ↦ (((2 * p n : ℝ) / n) / 2) /
          (1 - (n : ℝ)⁻¹ - ((2 * p n : ℝ) / n) / 2) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp [hn0]
    refine Tendsto.congr' hev.symm ?_
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hnum : Tendsto (fun n : ℕ ↦ ((2 * p n : ℝ) / n) / 2) atTop (𝓝 (1 / 2)) :=
      htend.div_const 2
    have hden : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹ - ((2 * p n : ℝ) / n) / 2)
        atTop (𝓝 (1 - 0 - 1 / 2)) :=
      (tendsto_const_nhds.sub hinv).sub hnum
    have hq := hnum.div hden (by norm_num)
    convert hq using 2
    norm_num

/-- Explicit witness sequence `p n := n / 2 - 1` satisfying `2 * p n + 1 < n`,
`(2 * p n : ℝ) / n → 1` with `(2 * p n : ℝ) / n < 1`, `0 < t n < 1`, `t n ≠ p n / (p n - 1)`
for all `n ≥ 4`, and `t n → 1`. -/
theorem t_fisher_witness :
    let p : ℕ → ℕ := fun n ↦ n / 2 - 1
    let t : ℕ → ℝ := fun n ↦ (p n : ℝ) / ((n : ℝ) - 1 - p n)
    (∀ n ≥ 4, 2 * p n + 1 < n) ∧
      (∀ n ≥ 4, (2 * p n : ℝ) / n < 1) ∧
      Tendsto (fun n ↦ (2 * p n : ℝ) / n) atTop (𝓝 1) ∧
      (∀ n ≥ 4, 0 < t n ∧ t n < 1) ∧
      (∀ n ≥ 4, t n ≠ (p n : ℝ) / ((p n : ℝ) - 1)) ∧
      Tendsto t atTop (𝓝 1) := by
  intro p t
  have hdim_all : ∀ n ≥ 4, 2 * p n + 1 < n := fun n hn ↦ by dsimp [p]; omega
  have h2p_lt : ∀ n ≥ 4, (2 * p n : ℝ) / n < 1 := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [div_lt_one hn_pos]
    exact_mod_cast (by have := hdim_all n hn; omega : 2 * p n < n)
  have h2p_tend : Tendsto (fun n ↦ (2 * p n : ℝ) / n) atTop (𝓝 1) := by
    have hlow : ∀ᶠ n : ℕ in atTop, 1 - 3 / (n : ℝ) ≤ (2 * p n : ℝ) / n := by
      filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hnat : n - 3 ≤ 2 * p n := by dsimp [p]; omega
      have hreal : (n : ℝ) - 3 ≤ 2 * p n := by
        have h1 : ((n - 3 : ℕ) : ℝ) ≤ ((2 * p n : ℕ) : ℝ) := by exact_mod_cast hnat
        have hn3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        push_cast at h1 ⊢
        linarith
      rw [le_div_iff₀ hn_pos]
      calc (1 - 3 / (n : ℝ)) * n = n - 3 := by field_simp [hn_pos.ne']
        _ ≤ _ := hreal
    have hhigh : ∀ᶠ n : ℕ in atTop, (2 * p n : ℝ) / n ≤ 1 := by
      filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
      exact (h2p_lt n hn).le
    have h3 : Tendsto (fun n : ℕ ↦ 1 - 3 / (n : ℝ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ 3 * (n : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv] using tendsto_const_nhds.sub hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 tendsto_const_nhds hlow hhigh
  have hmain := t_fisher_eq_and_tendsto h2p_tend
    (by filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn; have := hdim_all n hn; omega)
  refine ⟨hdim_all, h2p_lt, h2p_tend, ?_, ?_, hmain.2.2⟩
  · intro n hn
    have hp_pos : (0 : ℝ) < p n := by exact_mod_cast (by dsimp [p]; omega : 0 < p n)
    have hden_pos : (0 : ℝ) < (n : ℝ) - 1 - p n := by
      have : (2 * p n + 1 : ℝ) < n := by exact_mod_cast hdim_all n hn
      linarith
    exact ⟨div_pos hp_pos hden_pos, hmain.2.1 n (hdim_all n hn)⟩
  · intro n hn
    by_cases hp2 : 2 ≤ p n
    · have hpn : p n + 1 < n := by have := hdim_all n hn; omega
      have hne : n ≠ 2 * p n := by have := hdim_all n hn; omega
      exact mt (erratum_t_eq_p_div_p_sub_one hp2 hpn).mp hne
    · have hp1 : p n = 1 := by dsimp [p] at hp2 ⊢; omega
      have hp_pos : (0 : ℝ) < p n := by exact_mod_cast (by rw [hp1]; omega : 0 < p n)
      have hden_pos : (0 : ℝ) < (n : ℝ) - 1 - p n := by
        have : (2 * p n + 1 : ℝ) < n := by exact_mod_cast hdim_all n hn
        linarith
      have ht_pos : 0 < t n := div_pos hp_pos hden_pos
      rw [hp1]
      norm_num
      exact ht_pos.ne'

end Line364Erratum

end Papers.arxiv_2201_07621
