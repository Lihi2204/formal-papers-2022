module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asuman Ozdaglar, Sarath Pattathil, Jiawei
   Zhang, Kaiqing Zhang, "What is a Good Metric to Study Generalization of Minimax Learners?",
   arXiv:2206.04502 (v1), https://arxiv.org/abs/2206.04502. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2206_04502.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Basic

/-!
# Analytical Example: Primal Risk vs. Primal Gap

Formalizes the one-dimensional minimax counterexample of Ozdaglar, Pattathil, Zhang, and Zhang,
*What is a Good Metric to Study Generalization of Minimax Learners?* (`arXiv:2206.04502v1`), where
`ζ_{gen}^P(A) ≤ 0` while `E_S[r(w_S) - min_W r] ≥ 0.02`, `E_S[min_W r_S - min_W r] ≥ 0.005`,
and `ζ_{gen}^{PG}(A) ≥ 0.02`.

## Main declarations

* `symTrunc`, `truncGaussMeasure`, `exRisk`, `exW`, `exTheta`, `exEmpMinimizer`: symmetric
  truncation to `[-b, b]`, law `P_z`, objective `f(w, θ; z)`, `W = [0, 1]`, `Θ = [-λ n, λ n]`,
  and empirical minimizer `w_S`.
* `popRisk_exRisk_asymmTrunc_ne`: one-sided truncation `min y b` fails `\eqref{rw}`.
* `popRisk_exRisk`, `primalPopRisk_exRisk`, `isMinOn_primalPopRisk_one`,
  `eq_one_of_isMinOn_primalPopRisk`, `sInf_primalPopRisk_exRisk`: population risk & minimizer `1`.
* `empRisk_exRisk`, `primalEmpRisk_exRisk_of_abs_le`, `primalEmpRisk_exRisk_of_lt_abs`,
  `isMinOn_exEmpMinimizer`, `sInf_primalEmpRisk_exRisk`, `empPrimalGap_exEmpMinimizer`: empirical
  risk, unique minimizer `w_S`, and minimum `-w_S^2 / 2`.
* `primalPopRisk_le_primalEmpRisk_exRisk`, `genErrPrimalRisk_exRisk_nonpos`,
  `popThetaCapacity_exRisk`, `empThetaCapacity_exRisk`, `lipschitzOn_exRisk_theta`,
  `not_lipschitzOn_exRisk_theta_log_div_sqrt`, `example_empThetaCapacity_and_lipschitz`:
  `ζ_{gen}^P ≤ 0`, `C_p = 0`, `C_e = λ n`, and exact `L_θ^*`.
* `prob_abs_sum_truncGauss_Icc_half_gt`, `prob_abs_sum_truncGauss_Icc_two_gt`, `lemma_interval`,
  `exEmpMinimizer_le_of_mem_Icc_half`, `example_pop_risk_gap_ge`, `example_min_gap_ge`,
  `genErrPrimalGap_exEmpMinimizer_ge`: concentration bounds and risk/gap lower bounds.

## Source correspondence

* `Metric.tex:20-39` (`\label{example:main_ex}`), `Metric.tex:196-205`: `popRisk_exRisk`,
  `primalPopRisk_exRisk`, `genErrPrimalRisk_exRisk_nonpos`, `example_pop_risk_gap_ge`,
  `example_min_gap_ge`, `example_empThetaCapacity_and_lipschitz`,
  `genErrPrimalGap_exEmpMinimizer_ge`.
* `Appendix.tex:53-129` (`\label{sec:example_analysis}`, `\label{interval}`,
  `\label{example-min-gap}`): `integral_primalPopRisk_sub_primalEmpRisk_exRisk_nonpos`,
  `lemma_interval`, `exEmpMinimizer_le_of_mem_Icc_half`, `example_pop_risk_gap_ge`,
  `example_min_gap_ge`.

## Formalization notes

* `Metric.tex:22` writes `y ~ N(0, 1/√n)` (std dev `1/√n`, variance `1/n`) and omits `-λ log n / √n`
  and `n ≥ 2`; one-sided `min y b` violates `\eqref{rw}` (`popRisk_exRisk_asymmTrunc_ne`).
* `Appendix.tex:80-91` mixes `3 log n / √n` with `λ log n / √n`, omits `n ≥ 2`, `λ ≥ 6`, and
  repeats `[0.5, λ]` for `[2, λ]`.
* `Appendix.tex:100-111` writes `0.9` (exact `0.875`) and `0.05` for `0.005` on `[0.5, λ]`; `≥ 0.02`
  follows from `[2, λ]` (`r(w_S) - r(1) = 1/2` with probability `> 0.04`).
* `Metric.tex:204` states `L_θ^* = λ log n / √n` and `4 L_θ^* C_e / √n = 4 log n`; the exact
  Lipschitz constant on `Θ` is `λ (log n / √n + 1/n)` (`lipschitzOn_exRisk_theta`,
  `not_lipschitzOn_exRisk_theta_log_div_sqrt`), and `4 L_θ^* C_e / √n` scales with `λ^2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace Papers.arxiv_2206_04502

section TruncationAndModel

/-- Symmetric two-sided truncation to `[-b, b]`: `max (-b) (min b y)`. -/
def symTrunc (b y : ℝ) : ℝ := max (-b) (min b y)
theorem symTrunc_def (b y : ℝ) : symTrunc b y = max (-b) (min b y) := by rfl

/-- `symTrunc b` is continuous. -/
theorem continuous_symTrunc (b : ℝ) : Continuous (symTrunc b) := by
  rw [show symTrunc b = fun y ↦ max (-b) (min b y) from funext (symTrunc_def b)]
  exact continuous_const.max (continuous_const.min continuous_id)

/-- `symTrunc b` is measurable. -/
theorem measurable_symTrunc (b : ℝ) : Measurable (symTrunc b) := (continuous_symTrunc b).measurable

/-- Symmetric truncation is odd whenever `0 ≤ b`. -/
theorem symTrunc_neg {b : ℝ} (hb : 0 ≤ b) (y : ℝ) : symTrunc b (-y) = -symTrunc b y := by
  rw [symTrunc_def, symTrunc_def]; simp only [min_def, max_def]; split_ifs <;> linarith

/-- For `0 ≤ b`, `symTrunc b y` lies in `[-b, b]`. -/
theorem abs_symTrunc_le {b : ℝ} (hb : 0 ≤ b) (y : ℝ) : |symTrunc b y| ≤ b := by
  rw [symTrunc_def, abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Unconditionally, `|symTrunc b y| ≤ |b|`. -/
theorem abs_symTrunc_le_abs (b y : ℝ) : |symTrunc b y| ≤ |b| := by
  rcases le_or_gt 0 b with hb | hb
  · simpa [abs_of_nonneg hb] using abs_symTrunc_le hb y
  · rw [symTrunc_def, max_eq_left ((min_le_left _ _).trans (by linarith)), abs_neg, abs_of_neg hb]

/-- Inside `[-b, b]`, symmetric truncation acts as the identity. -/
theorem symTrunc_eq_self {b y : ℝ} (hy : |y| ≤ b) : symTrunc b y = y := by
  rcases abs_le.mp hy with ⟨hy₁, hy₂⟩; rw [symTrunc_def, min_eq_right hy₂, max_eq_right hy₁]

private lemma integrable_min_gaussianReal (b : ℝ) (v : ℝ≥0) :
    Integrable (fun y ↦ min y b) (gaussianReal 0 v) := by
  have hid : Integrable (fun y : ℝ ↦ |y|) (gaussianReal 0 v) :=
    ((memLp_id_gaussianReal' (μ := 0) (v := v) 1 (by simp)).integrable le_rfl).norm
  refine (hid.add (integrable_const |b|)).mono'
    (continuous_id.min continuous_const).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_le, min_def]
  split_ifs <;> constructor <;> linarith [neg_abs_le y, le_abs_self y, neg_abs_le b, abs_nonneg b]

private lemma asymmTruncGauss_integral_neg {v : ℝ≥0} (hv : 0 < v) (b : ℝ) :
    ∫ y, min y b ∂(gaussianReal 0 v) < 0 := by
  set μ := gaussianReal 0 v
  have hid : Integrable (fun y : ℝ ↦ y) μ :=
    (memLp_id_gaussianReal' (μ := 0) (v := v) 1 (by simp)).integrable le_rfl
  have hmin := integrable_min_gaussianReal b v
  have hpos : 0 < μ.real (Set.Ioi (b + 1)) := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv.ne' (b + 1)]
    exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  have h1 : μ.real (Set.Ioi (b + 1)) ≤ ∫ y in Set.Ioi (b + 1), (y - min y b) ∂μ := by
    rw [← show ∫ _ in Set.Ioi (b + 1), (1 : ℝ) ∂μ = μ.real (Set.Ioi (b + 1)) by simp]
    refine setIntegral_mono_on (integrable_const 1).integrableOn (hid.sub hmin).integrableOn
      measurableSet_Ioi fun y hy ↦ ?_
    rw [min_eq_right (by linarith [Set.mem_Ioi.mp hy])]; linarith [Set.mem_Ioi.mp hy]
  have h2 : ∫ y in Set.Ioi (b + 1), (y - min y b) ∂μ ≤ ∫ y, (y - min y b) ∂μ :=
    setIntegral_le_integral (hid.sub hmin) (ae_of_all _ fun y ↦ sub_nonneg.mpr (min_le_left y b))
  have h3 := integral_sub hid hmin; rw [integral_id_gaussianReal, zero_sub] at h3; linarith

/-- Symmetrically truncated Gaussian law `P_z` clamping `N(0, 1/n)` to `[-b, b]`. -/
def truncGaussMeasure (n : ℕ) (lam : ℝ) : Measure ℝ :=
  (gaussianReal 0 ((n : ℝ)⁻¹.toNNReal)).map (symTrunc (lam * Real.log n / Real.sqrt n))
theorem truncGaussMeasure_def (n : ℕ) (lam : ℝ) : truncGaussMeasure n lam =
    (gaussianReal 0 ((n : ℝ)⁻¹.toNNReal)).map (symTrunc (lam * Real.log n / Real.sqrt n)) := by
  rfl

/-- `truncGaussMeasure n lam` is a probability measure. -/
instance instIsProbabilityMeasureTruncGaussMeasure (n : ℕ) (lam : ℝ) :
    IsProbabilityMeasure (truncGaussMeasure n lam) :=
  truncGaussMeasure_def n lam ▸
    (Measure.isProbabilityMeasure_map_iff (measurable_symTrunc _).aemeasurable).mpr inferInstance

/-- The identity function is integrable under `truncGaussMeasure n lam`. -/
theorem integrable_id_truncGaussMeasure (n : ℕ) (lam : ℝ) :
    Integrable id (truncGaussMeasure n lam) := by
  set b := lam * Real.log n / Real.sqrt n
  rw [truncGaussMeasure_def, integrable_map_measure aestronglyMeasurable_id
    (measurable_symTrunc b).aemeasurable]
  exact (integrable_const |b|).mono' (measurable_symTrunc b).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using abs_symTrunc_le_abs b y)

/-- The truncated Gaussian variable `z ~ P_z` has mean zero for `0 ≤ λ`. -/
theorem integral_truncGaussMeasure_eq_zero {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ z, z ∂(truncGaussMeasure n lam) = 0 := by
  set b := lam * Real.log n / Real.sqrt n
  set μ := gaussianReal 0 ((n : ℝ)⁻¹.toNNReal)
  have hb : 0 ≤ b := div_nonneg (mul_nonneg hlam (Real.log_natCast_nonneg n)) (Real.sqrt_nonneg n)
  have hneg : ∫ y, symTrunc b y ∂μ = -(∫ y, symTrunc b y ∂μ) := calc
    ∫ y, symTrunc b y ∂μ = ∫ y, symTrunc b y ∂(μ.map fun x : ℝ ↦ -x) := by
      rw [show μ.map (fun y : ℝ ↦ -y) = μ by
        simpa using gaussianReal_map_neg (μ := 0) (v := (n : ℝ)⁻¹.toNNReal)]
    _ = ∫ y, symTrunc b (-y) ∂μ :=
      integral_map measurable_neg.aemeasurable (measurable_symTrunc b).aestronglyMeasurable
    _ = -(∫ y, symTrunc b y ∂μ) := by simp_rw [symTrunc_neg hb]; exact integral_neg _
  have hid : (∫ z : ℝ, z ∂truncGaussMeasure n lam) = ∫ y, symTrunc b y ∂μ :=
    truncGaussMeasure_def n lam ▸
      integral_map (measurable_symTrunc b).aemeasurable aestronglyMeasurable_id
  linarith

/-- Objective function `f(w, θ; z) = w^2 / 2 - (θ^2 / (2 n^2) - z θ + 1) w`. -/
def exRisk (n : ℕ) (w θ z : ℝ) : ℝ := w ^ 2 / 2 - (θ ^ 2 / (2 * (n : ℝ) ^ 2) - z * θ + 1) * w
theorem exRisk_def (n : ℕ) (w θ z : ℝ) :
    exRisk n w θ z = w ^ 2 / 2 - (θ ^ 2 / (2 * (n : ℝ) ^ 2) - z * θ + 1) * w := by rfl

/-- Primal constraint set `W = [0, 1]`. -/
def exW : Set ℝ := Set.Icc 0 1
theorem exW_def : exW = Set.Icc (0 : ℝ) 1 := by rfl

/-- Dual constraint set `Θ = [-λ n, λ n]`. -/
def exTheta (n : ℕ) (lam : ℝ) : Set ℝ := Set.Icc (-lam * n) (lam * n)
theorem exTheta_def (n : ℕ) (lam : ℝ) : exTheta n lam = Set.Icc (-lam * n) (lam * n) := by rfl

/-- Empirical minimizer `w_S` of `r_S(w)` on `W = [0, 1]`. -/
def exEmpMinimizer (lam : ℝ) {n : ℕ} (S : Fin n → ℝ) : ℝ :=
  if |∑ i, S i| ≤ lam then max 0 (1 - (∑ i, S i) ^ 2 / 2) else 0
theorem exEmpMinimizer_def (lam : ℝ) {n : ℕ} (S : Fin n → ℝ) : exEmpMinimizer lam S =
    if |∑ i, S i| ≤ lam then max 0 (1 - (∑ i, S i) ^ 2 / 2) else 0 := by rfl

private lemma one_mem_exW : (1 : ℝ) ∈ exW := by rw [exW_def, Set.mem_Icc]; norm_num
private lemma zero_mem_exW : (0 : ℝ) ∈ exW := by rw [exW_def, Set.mem_Icc]; norm_num
private lemma zero_mem_exTheta {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) : (0 : ℝ) ∈ exTheta n lam := by
  rw [exTheta_def, Set.mem_Icc]; exact ⟨by nlinarith, mul_nonneg hlam (Nat.cast_nonneg n)⟩

end TruncationAndModel

section ExactRiskAndCapacity

/-- One-sided truncation `z = min y (λ log n / √n)` disagrees with
`w^2 / 2 - (θ^2 / (2 n^2) + 1) w` whenever `w ≠ 0` and `θ ≠ 0`. -/
theorem popRisk_exRisk_asymmTrunc_ne {n : ℕ} (hn : 1 ≤ n) (lam : ℝ) {w θ : ℝ}
    (hw : w ≠ 0) (hθ : θ ≠ 0) :
    popRisk (exRisk n) ((gaussianReal 0 ((n : ℝ)⁻¹.toNNReal)).map
        (fun y ↦ min y (lam * Real.log n / Real.sqrt n))) w θ ≠
      w ^ 2 / 2 - (θ ^ 2 / (2 * (n : ℝ) ^ 2) + 1) * w := by
  set b := lam * Real.log n / Real.sqrt n
  set μ := gaussianReal 0 ((n : ℝ)⁻¹.toNNReal)
  have hmean := asymmTruncGauss_integral_neg (v := (n : ℝ)⁻¹.toNNReal)
    (Real.toNNReal_pos.mpr (by positivity)) b
  have hm : (∫ z, w ^ 2 / 2 - (θ ^ 2 / (2 * (n : ℝ) ^ 2) - z * θ + 1) * w
        ∂(μ.map fun y ↦ min y b)) =
      ∫ y, (w ^ 2 / 2 - (θ ^ 2 / (2 * (n : ℝ) ^ 2) + 1) * w) + (θ * w) * min y b ∂μ := by
    rw [integral_map (by fun_prop : Continuous fun y : ℝ ↦ min y b).measurable.aemeasurable
      (by fun_prop : Continuous fun z : ℝ ↦
        w ^ 2 / 2 - (θ ^ 2 / (2 * (n : ℝ) ^ 2) - z * θ + 1) * w).aestronglyMeasurable]
    congr 1; ext y; ring
  rw [popRisk_def]; simp_rw [exRisk_def]
  rw [hm, integral_add (integrable_const _) ((integrable_min_gaussianReal b _).const_mul _),
    integral_const, integral_const_mul, probReal_univ, smul_eq_mul, one_mul]
  intro hEq; exact mul_ne_zero (mul_ne_zero hθ hw) hmean.ne (by linarith)

/-- Exact population minimax objective `r(w, θ) = w^2 / 2 - (θ^2 / (2 n^2) + 1) w`. -/
theorem popRisk_exRisk {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (w θ : ℝ) :
    popRisk (exRisk n) (truncGaussMeasure n lam) w θ =
      w ^ 2 / 2 - (θ ^ 2 / (2 * (n : ℝ) ^ 2) + 1) * w := by
  have heq : (fun z ↦ exRisk n w θ z) =
      fun z ↦ (w ^ 2 / 2 - (θ ^ 2 / (2 * (n : ℝ) ^ 2) + 1) * w) + (θ * w) * id z := by
    ext z; rw [exRisk_def]; simp [id]; ring
  rw [popRisk_def, heq, integral_add (integrable_const _)
    ((integrable_id_truncGaussMeasure n lam).const_mul _), integral_const, integral_const_mul,
    probReal_univ, smul_eq_mul, one_mul,
    show ∫ a : ℝ, id a ∂truncGaussMeasure n lam = 0 from integral_truncGaussMeasure_eq_zero hlam,
    mul_zero, add_zero]

/-- Exact primal population risk on `W = [0, 1]`: `r(w) = w^2 / 2 - w`. -/
theorem primalPopRisk_exRisk {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ℝ} (hw : w ∈ exW) :
    primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) w = w ^ 2 / 2 - w := by
  rw [exW_def, Set.mem_Icc] at hw; rw [primalPopRisk_def]
  refine IsGreatest.csSup_eq
    ⟨⟨0, zero_mem_exTheta hlam, by dsimp only; rw [popRisk_exRisk hlam]; ring⟩, ?_⟩
  rintro _ ⟨θ, _, rfl⟩; dsimp only; rw [popRisk_exRisk hlam]
  nlinarith [mul_nonneg (by positivity : 0 ≤ θ ^ 2 / (2 * (n : ℝ) ^ 2)) hw.1]

/-- `w^* = 1` minimizes `r(w)` on `W = [0, 1]`. -/
theorem isMinOn_primalPopRisk_one {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsMinOn (primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam)) exW 1 := by
  intro w hw; change primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) 1 ≤ _
  rw [primalPopRisk_exRisk hn hlam one_mem_exW, primalPopRisk_exRisk hn hlam hw]
  nlinarith [sq_nonneg (w - 1)]

/-- `w^* = 1` is the unique minimizer of `r(w)` on `W = [0, 1]`. -/
theorem eq_one_of_isMinOn_primalPopRisk {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ℝ} (hw : w ∈ exW)
    (hmin : IsMinOn (primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam)) exW w) :
    w = 1 := by
  have hle : primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) w ≤ _ :=
    hmin one_mem_exW
  rw [primalPopRisk_exRisk hn hlam hw, primalPopRisk_exRisk hn hlam one_mem_exW] at hle
  nlinarith [sq_nonneg (w - 1)]

/-- Exact optimal population primal risk: `min_{w ∈ W} r(w) = -1 / 2`. -/
theorem sInf_primalPopRisk_exRisk {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) :
    sInf (primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) '' exW) = -1 / 2 := by
  have hv : primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) 1 = -1 / 2 := by
    rw [primalPopRisk_exRisk hn hlam one_mem_exW]; ring
  exact IsLeast.csInf_eq ⟨⟨1, one_mem_exW, hv⟩, by
    rintro _ ⟨w, hw, rfl⟩; rw [← hv]; exact isMinOn_primalPopRisk_one hn hlam hw⟩

/-- Exact empirical minimax objective `r_S(w, θ)`. -/
theorem empRisk_exRisk {n : ℕ} (hn : 1 ≤ n) (S : Fin n → ℝ) (w θ : ℝ) :
    empRisk (exRisk n) S w θ =
      w ^ 2 / 2 - (θ ^ 2 / (2 * (n : ℝ) ^ 2) - ((∑ i, S i) / n) * θ + 1) * w := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [empRisk_def]; simp_rw [exRisk_def]
  have hsum : ∑ i : Fin n, (θ ^ 2 / (2 * (n : ℝ) ^ 2) - S i * θ + 1) * w =
      (n : ℝ) * (θ ^ 2 / (2 * (n : ℝ) ^ 2) + 1) * w - (θ * w) * ∑ i : Fin n, S i := by
    simp_rw [show ∀ i : Fin n, (θ ^ 2 / (2 * (n : ℝ) ^ 2) - S i * θ + 1) * w =
      (θ ^ 2 / (2 * (n : ℝ) ^ 2) + 1) * w - (θ * w) * S i from fun _ ↦ by ring,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]; ring
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    hsum]; field_simp [hn0]; ring

private lemma empRisk_exRisk_complete_square {n : ℕ} (hn : 1 ≤ n) (S : Fin n → ℝ) (w θ : ℝ) :
    empRisk (exRisk n) S w θ = w ^ 2 / 2 - (1 - (∑ i, S i) ^ 2 / 2) * w -
        w / (2 * (n : ℝ) ^ 2) * (θ - n * ∑ i, S i) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [empRisk_exRisk hn]; field_simp [hn0]; ring

private lemma primalEmpRisk_exRisk_eq_symTrunc {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam)
    (S : Fin n → ℝ) {w : ℝ} (hw : w ∈ exW) :
    primalEmpRisk (exRisk n) (exTheta n lam) S w =
      empRisk (exRisk n) S w (symTrunc (lam * n) (n * ∑ i, S i)) := by
  rw [exW_def, Set.mem_Icc] at hw; set θ₀ := symTrunc (lam * n) (n * ∑ i, S i)
  have hθ₀ : θ₀ ∈ exTheta n lam := by
    rw [exTheta_def, Set.mem_Icc, neg_mul, ← abs_le]
    exact abs_symTrunc_le (mul_nonneg hlam (Nat.cast_nonneg n)) _
  rw [primalEmpRisk_def]; refine IsGreatest.csSup_eq ⟨⟨θ₀, hθ₀, rfl⟩, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩; rw [exTheta_def, Set.mem_Icc, neg_mul] at hθ; dsimp only
  rw [empRisk_exRisk_complete_square hn, empRisk_exRisk_complete_square hn]
  have hsq : (θ₀ - n * ∑ i, S i) ^ 2 ≤ (θ - n * ∑ i, S i) ^ 2 := by
    refine sq_le_sq.mpr ?_; rw [abs_sub_le_iff]; simp only [θ₀, symTrunc_def, min_def, max_def]
    split_ifs <;> constructor <;> linarith [le_abs_self (θ - n * ∑ i, S i),
      neg_le_abs (θ - n * ∑ i, S i), abs_nonneg (θ - n * ∑ i, S i), hθ.1, hθ.2]
  nlinarith [div_nonneg hw.1 (by positivity : 0 ≤ 2 * (n : ℝ) ^ 2)]

/-- Exact empirical primal risk when `|∑ z_i| ≤ λ`: `r_S(w) = w^2 / 2 - (1 - (∑ z_i)^2 / 2) w`. -/
theorem primalEmpRisk_exRisk_of_abs_le {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam)
    (S : Fin n → ℝ) {w : ℝ} (hw : w ∈ exW) (hs : |∑ i, S i| ≤ lam) :
    primalEmpRisk (exRisk n) (exTheta n lam) S w =
      w ^ 2 / 2 - (1 - (∑ i, S i) ^ 2 / 2) * w := by
  rw [primalEmpRisk_exRisk_eq_symTrunc hn hlam S hw]
  have hns : |n * ∑ i, S i| ≤ lam * n := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), mul_comm (n : ℝ)]
    exact mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)
  rw [symTrunc_eq_self hns, empRisk_exRisk_complete_square hn]; ring

/-- Exact empirical primal risk when `|∑ z_i| > λ`. -/
theorem primalEmpRisk_exRisk_of_lt_abs {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam)
    (S : Fin n → ℝ) {w : ℝ} (hw : w ∈ exW) (hs : lam < |∑ i, S i|) :
    primalEmpRisk (exRisk n) (exTheta n lam) S w =
      w ^ 2 / 2 + (|∑ i, S i| * lam - lam ^ 2 / 2 - 1) * w := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [primalEmpRisk_exRisk_eq_symTrunc hn hlam S hw]
  rcases le_or_gt 0 (∑ i, S i) with hs_nn | hs_neg
  · have hgt : lam * n < n * ∑ i, S i := by rw [abs_of_nonneg hs_nn] at hs; nlinarith
    rw [symTrunc_def, min_eq_left hgt.le, max_eq_right (by nlinarith), empRisk_exRisk hn,
      abs_of_nonneg hs_nn]; field_simp [hn0]; ring
  · have hlt : n * ∑ i, S i < -(lam * n) := by rw [abs_of_neg hs_neg] at hs; nlinarith
    rw [symTrunc_def, min_eq_right (by linarith [mul_nonneg hlam hn_pos.le]), max_eq_left hlt.le,
      empRisk_exRisk hn, abs_of_neg hs_neg]; field_simp [hn0]; ring

/-- The empirical minimizer `exEmpMinimizer lam S` always lies in `W = [0, 1]`. -/
theorem exEmpMinimizer_mem_exW (lam : ℝ) {n : ℕ} (S : Fin n → ℝ) : exEmpMinimizer lam S ∈ exW := by
  rw [exW_def, Set.mem_Icc, exEmpMinimizer_def]; split_ifs
  · exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [sq_nonneg (∑ i, S i)])⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- `exEmpMinimizer lam S` is measurable in `S`. -/
theorem measurable_exEmpMinimizer (lam : ℝ) {n : ℕ} : Measurable (exEmpMinimizer lam (n := n)) := by
  have hsum : Measurable fun S : Fin n → ℝ ↦ ∑ i, S i :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  simp_rw [funext (exEmpMinimizer_def lam)]
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hsum) measurable_const)
    (measurable_const.max (measurable_const.sub ((hsum.pow_const 2).div_const 2))) measurable_const

private lemma primalEmpRisk_exRisk_min_gap {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 2 ≤ lam)
    (S : Fin n → ℝ) {w : ℝ} (hw : w ∈ exW) :
    0 ≤ primalEmpRisk (exRisk n) (exTheta n lam) S w -
      primalEmpRisk (exRisk n) (exTheta n lam) S (exEmpMinimizer lam S) ∧
    (primalEmpRisk (exRisk n) (exTheta n lam) S w ≤
        primalEmpRisk (exRisk n) (exTheta n lam) S (exEmpMinimizer lam S) →
      w = exEmpMinimizer lam S) := by
  have hlam0 : 0 ≤ lam := by linarith
  have hwS := exEmpMinimizer_mem_exW lam S
  have hw01 := hw; rw [exW_def, Set.mem_Icc] at hw01
  by_cases hs : |∑ i, S i| ≤ lam
  · rw [primalEmpRisk_exRisk_of_abs_le hn hlam0 S hw hs,
      primalEmpRisk_exRisk_of_abs_le hn hlam0 S hwS hs, exEmpMinimizer_def]
    simp only [hs, ↓reduceIte]; set a := 1 - (∑ i, S i) ^ 2 / 2
    rcases le_or_gt 0 a with ha | ha
    · rw [max_eq_right ha]
      exact ⟨by nlinarith [sq_nonneg (w - a)], fun _ ↦ by nlinarith [sq_nonneg (w - a)]⟩
    · rw [max_eq_left ha.le]
      exact ⟨by nlinarith [sq_nonneg w, hw01.1], fun _ ↦ by nlinarith [sq_nonneg w, hw01.1]⟩
  · have hgt := lt_of_not_ge hs
    rw [primalEmpRisk_exRisk_of_lt_abs hn hlam0 S hw hgt,
      primalEmpRisk_exRisk_of_lt_abs hn hlam0 S hwS hgt, exEmpMinimizer_def]
    simp only [hs, ↓reduceIte]
    have hcoeff : 0 < |∑ i, S i| * lam - lam ^ 2 / 2 - 1 := by nlinarith [hlam, hgt]
    exact ⟨by nlinarith [sq_nonneg w, hw01.1], fun _ ↦ by nlinarith [sq_nonneg w, hw01.1]⟩

/-- For `n ≥ 1` and `λ ≥ 2`, `exEmpMinimizer lam S` minimizes `r_S(w)` on `W = [0, 1]`. -/
theorem isMinOn_exEmpMinimizer {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 2 ≤ lam) (S : Fin n → ℝ) :
    IsMinOn (primalEmpRisk (exRisk n) (exTheta n lam) S) exW (exEmpMinimizer lam S) :=
  fun _ hw ↦ sub_nonneg.mp (primalEmpRisk_exRisk_min_gap hn hlam S hw).1

/-- For `n ≥ 1` and `λ ≥ 2`, `exEmpMinimizer lam S` is the unique minimizer of `r_S(w)` on `W`. -/
theorem exEmpMinimizer_eq_of_isMinOn {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 2 ≤ lam)
    (S : Fin n → ℝ) {w : ℝ} (hw : w ∈ exW)
    (hmin : IsMinOn (primalEmpRisk (exRisk n) (exTheta n lam) S) exW w) :
    w = exEmpMinimizer lam S :=
  (primalEmpRisk_exRisk_min_gap hn hlam S hw).2 (hmin (exEmpMinimizer_mem_exW lam S))

private lemma primalEmpRisk_exEmpMinimizer {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 2 ≤ lam)
    (S : Fin n → ℝ) :
    primalEmpRisk (exRisk n) (exTheta n lam) S (exEmpMinimizer lam S) =
      -(exEmpMinimizer lam S) ^ 2 / 2 := by
  have hlam0 : 0 ≤ lam := by linarith
  have hwS := exEmpMinimizer_mem_exW lam S
  by_cases hs : |∑ i, S i| ≤ lam
  · rw [primalEmpRisk_exRisk_of_abs_le hn hlam0 S hwS hs, exEmpMinimizer_def]
    simp only [hs, ↓reduceIte]
    rcases le_or_gt 0 (1 - (∑ i, S i) ^ 2 / 2) with ha | ha <;>
      [rw [max_eq_right ha]; rw [max_eq_left ha.le]] <;> ring
  · rw [primalEmpRisk_exRisk_of_lt_abs hn hlam0 S hwS (lt_of_not_ge hs), exEmpMinimizer_def]
    simp only [hs, ↓reduceIte]; ring

/-- Exact minimum of the empirical primal risk on `W = [0, 1]`: `min_W r_S = -w_S^2 / 2`. -/
theorem sInf_primalEmpRisk_exRisk {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 2 ≤ lam) (S : Fin n → ℝ) :
    sInf (primalEmpRisk (exRisk n) (exTheta n lam) S '' exW) = -(exEmpMinimizer lam S) ^ 2 / 2 :=
  IsLeast.csInf_eq ⟨⟨exEmpMinimizer lam S, exEmpMinimizer_mem_exW lam S,
      primalEmpRisk_exEmpMinimizer hn hlam S⟩, by
    rintro _ ⟨w, hw, rfl⟩; rw [← primalEmpRisk_exEmpMinimizer hn hlam S]
    exact isMinOn_exEmpMinimizer hn hlam S hw⟩

/-- For `n ≥ 1` and `λ ≥ 2`, `exEmpMinimizer lam S` has zero empirical primal gap. -/
theorem empPrimalGap_exEmpMinimizer {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 2 ≤ lam)
    (S : Fin n → ℝ) :
    empPrimalGap (exRisk n) exW (exTheta n lam) S (exEmpMinimizer lam S) = 0 := by
  rw [empPrimalGap_def, primalEmpRisk_exEmpMinimizer hn hlam S,
    sInf_primalEmpRisk_exRisk hn hlam S, sub_self]

/-- Pointwise dominance `r(w) ≤ r_S(w)` for every `w ∈ [0, 1]` and sample `S`. -/
theorem primalPopRisk_le_primalEmpRisk_exRisk {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam)
    (S : Fin n → ℝ) {w : ℝ} (hw : w ∈ exW) :
    primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) w ≤
      primalEmpRisk (exRisk n) (exTheta n lam) S w := by
  rw [primalPopRisk_exRisk hn hlam hw,
    ← show empRisk (exRisk n) S w 0 = w ^ 2 / 2 - w by rw [empRisk_exRisk hn]; ring,
    primalEmpRisk_def]
  exact le_csSup (isCompact_Icc.image (by simp_rw [empRisk_exRisk hn]; fun_prop)).bddAbove
    ⟨0, zero_mem_exTheta hlam, rfl⟩

/-- The expected primal-risk gap at any fixed `w ∈ W` is nonpositive. -/
theorem integral_primalPopRisk_sub_primalEmpRisk_exRisk_nonpos {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 ≤ lam) {w : ℝ} (hw : w ∈ exW) :
    ∫ S, (primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) w -
        primalEmpRisk (exRisk n) (exTheta n lam) S w)
      ∂(Measure.pi fun _ : Fin n ↦ truncGaussMeasure n lam) ≤ 0 :=
  integral_nonpos fun S ↦ sub_nonpos.mpr (primalPopRisk_le_primalEmpRisk_exRisk hn hlam S hw)

/-- The primal-risk generalization error `ζ_{gen}^P(A)` is nonpositive for any learner in `W`. -/
theorem genErrPrimalRisk_exRisk_nonpos {ΩA : Type*} [MeasurableSpace ΩA] {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 ≤ lam) (PA : Measure ΩA) (alg : (Fin n → ℝ) → ΩA → ℝ × ℝ)
    (halg : ∀ S ω, (alg S ω).1 ∈ exW) :
    genErrPrimalRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) PA alg ≤ 0 := by
  rw [genErrPrimalRisk_def]
  exact integral_nonpos fun S ↦ integral_nonpos fun ω ↦
    sub_nonpos.mpr (primalPopRisk_le_primalEmpRisk_exRisk hn hlam S (halg S ω))

/-- Population capacity vanishes: `C_p = 0` for `n ≥ 1`, `λ ≥ 0`. -/
theorem popThetaCapacity_exRisk {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) :
    popThetaCapacity (exRisk n) (truncGaussMeasure n lam) exW (exTheta n lam) = 0 := by
  have hmax : ∀ w ∈ exW,
      (0 : ℝ) ∈ popMaxSet (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) w := by
    intro w hw; rw [exW_def, Set.mem_Icc] at hw; refine ⟨zero_mem_exTheta hlam, fun θ _ ↦ ?_⟩
    change popRisk (exRisk n) (truncGaussMeasure n lam) w θ ≤
      popRisk (exRisk n) (truncGaussMeasure n lam) w 0
    rw [popRisk_exRisk hlam, popRisk_exRisk hlam, zero_pow two_ne_zero, zero_div, zero_add, one_mul]
    nlinarith [mul_nonneg (by positivity : 0 ≤ θ ^ 2 / (2 * (n : ℝ) ^ 2)) hw.1]
  rw [popThetaCapacity_def]
  have him : (fun w ↦ Metric.infDist 0
      (popMaxSet (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) w)) '' exW = {0} := by
    ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨w, hw, rfl⟩; exact Metric.infDist_zero_of_mem (hmax w hw),
      by rintro rfl; exact ⟨0, zero_mem_exW, Metric.infDist_zero_of_mem (hmax 0 zero_mem_exW)⟩⟩
  rw [him, csSup_singleton]

/-- Empirical capacity equals `λ n`: `C_e = λ n` for `n ≥ 1`, `λ ≥ 0`. -/
theorem empThetaCapacity_exRisk {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) :
    empThetaCapacity (exRisk n) exW (exTheta n lam) n = lam * n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hln_nn : 0 ≤ lam * n := mul_nonneg hlam hn_pos.le
  have hln_mem : lam * n ∈ exTheta n lam := by
    rw [exTheta_def, Set.mem_Icc]; exact ⟨by linarith, le_rfl⟩
  have hub : ∀ p ∈ (univ ×ˢ exW : Set ((Fin n → ℝ) × ℝ)),
      Metric.infDist 0 (empMaxSet (exRisk n) (exTheta n lam) p.1 p.2) ≤ lam * n := by
    rintro ⟨S, w⟩ ⟨_, hw⟩; have hw_m := hw; rw [exW_def, Set.mem_Icc] at hw
    rcases eq_or_lt_of_le hw.1 with rfl | _
    · have h0 : (0 : ℝ) ∈ empMaxSet (exRisk n) (exTheta n lam) S 0 :=
        ⟨zero_mem_exTheta hlam, fun θ _ ↦ by
          change empRisk (exRisk n) S 0 θ ≤ empRisk (exRisk n) S 0 0; simp [empRisk_exRisk hn]⟩
      rwa [Metric.infDist_zero_of_mem h0]
    · have hθ₀ : symTrunc (lam * n) (n * ∑ i, S i) ∈ empMaxSet (exRisk n) (exTheta n lam) S w :=
        ⟨by rw [exTheta_def, Set.mem_Icc, neg_mul, ← abs_le]; exact abs_symTrunc_le hln_nn _,
          fun θ hθ ↦ by
            change empRisk (exRisk n) S w θ ≤ _
            rw [← primalEmpRisk_exRisk_eq_symTrunc hn hlam S hw_m, primalEmpRisk_def]
            exact le_csSup (isCompact_Icc.image (by simp_rw [empRisk_exRisk hn]; fun_prop)).bddAbove
              ⟨θ, hθ, rfl⟩⟩
      exact (Metric.infDist_le_dist_of_mem hθ₀).trans
        (by rw [Real.dist_eq, zero_sub, abs_neg]; exact abs_symTrunc_le hln_nn _)
  have hbdd : BddAbove ((fun p : (Fin n → ℝ) × ℝ ↦
      Metric.infDist 0 (empMaxSet (exRisk n) (exTheta n lam) p.1 p.2)) '' (univ ×ˢ exW)) :=
    ⟨lam * n, by rintro _ ⟨p, hp, rfl⟩; exact hub p hp⟩
  refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨(fun _ ↦ 0, 0), mem_univ _, zero_mem_exW⟩)
    (by rintro _ ⟨p, hp, rfl⟩; exact hub p hp)) ?_
  set S₀ : Fin n → ℝ := fun _ ↦ lam
  have hs₀ : ∑ i : Fin n, S₀ i = n * lam := by simp [S₀, nsmul_eq_mul]
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmax : empMaxSet (exRisk n) (exTheta n lam) S₀ 1 = {lam * n} := by
    ext θ; simp only [mem_empMaxSet_iff, Set.mem_singleton_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨hθ, hm⟩
      have hle : empRisk (exRisk n) S₀ 1 (lam * n) ≤ empRisk (exRisk n) S₀ 1 θ := hm hln_mem
      rw [empRisk_exRisk_complete_square hn, empRisk_exRisk_complete_square hn, hs₀] at hle
      have hsq : (θ - n * (n * lam)) ^ 2 ≤ (lam * n - n * (n * lam)) ^ 2 :=
        le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < 1 / (2 * (n : ℝ) ^ 2))
      rw [exTheta_def, Set.mem_Icc] at hθ
      rcases eq_or_lt_of_le hθ.2 with rfl | hlt
      · rfl
      · exfalso; nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr hlt)
          (by nlinarith : θ + lam * n - 2 * (n * (n * lam)) < 0)]
    · rintro rfl; refine ⟨hln_mem, fun θ hθ ↦ ?_⟩
      change empRisk (exRisk n) S₀ 1 θ ≤ empRisk (exRisk n) S₀ 1 (lam * n)
      rw [empRisk_exRisk_complete_square hn, empRisk_exRisk_complete_square hn, hs₀]
      rw [exTheta_def, Set.mem_Icc] at hθ
      have hsq : (lam * n - n * (n * lam)) ^ 2 ≤ (θ - n * (n * lam)) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonpos (by nlinarith), abs_of_nonpos (by nlinarith [hθ.2])]; linarith [hθ.2])
      nlinarith [div_nonneg zero_le_one (by positivity : 0 ≤ 2 * (n : ℝ) ^ 2)]
  have hinf : Metric.infDist 0 (empMaxSet (exRisk n) (exTheta n lam) S₀ 1) = lam * n := by
    rw [hmax, Metric.infDist_singleton, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hln_nn]
  exact hinf ▸ le_csSup hbdd ⟨(S₀, 1), ⟨mem_univ _, one_mem_exW⟩, rfl⟩

/-- Exact Lipschitz constant of `θ ↦ exRisk n 1 θ z` on `Θ = [-λ n, λ n]` for
`|z| ≤ λ log n / √n` is `λ (log n / √n + 1 / n)`. -/
theorem lipschitzOn_exRisk_theta {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) {z : ℝ}
    (hz : |z| ≤ lam * Real.log n / Real.sqrt n) :
    LipschitzOnWith (Real.toNNReal (lam * (Real.log n / Real.sqrt n + (n : ℝ)⁻¹)))
      (fun θ ↦ exRisk n 1 θ z) (exTheta n lam) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hK : 0 ≤ lam * (Real.log n / Real.sqrt n + (n : ℝ)⁻¹) := mul_nonneg hlam
    (add_nonneg (div_nonneg (Real.log_natCast_nonneg n) (Real.sqrt_nonneg n)) (by positivity))
  rw [lipschitzOnWith_iff_dist_le_mul]; intro θ₁ hθ₁ θ₂ hθ₂
  rw [exTheta_def, Set.mem_Icc] at hθ₁ hθ₂
  have ha₁ : |θ₁| ≤ lam * n := abs_le.mpr ⟨by linarith [hθ₁.1], hθ₁.2⟩
  have ha₂ : |θ₂| ≤ lam * n := abs_le.mpr ⟨by linarith [hθ₂.1], hθ₂.2⟩
  have hdiff : exRisk n 1 θ₁ z - exRisk n 1 θ₂ z =
      (z - (θ₁ + θ₂) / (2 * (n : ℝ) ^ 2)) * (θ₁ - θ₂) := by rw [exRisk_def, exRisk_def]; ring
  have hdiv : |(θ₁ + θ₂) / (2 * (n : ℝ) ^ 2)| ≤ lam * (n : ℝ)⁻¹ := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (n : ℝ) ^ 2)]
    calc |θ₁ + θ₂| / (2 * (n : ℝ) ^ 2) ≤ (|θ₁| + |θ₂|) / (2 * (n : ℝ) ^ 2) := by
          gcongr; exact abs_add_le θ₁ θ₂
      _ ≤ (lam * n + lam * n) / (2 * (n : ℝ) ^ 2) := by gcongr
      _ = lam * (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']; ring
  rw [Real.dist_eq, hdiff, abs_mul, Real.dist_eq, Real.coe_toNNReal _ hK]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ((add_le_add hz hdiv).trans_eq (by ring)))
    (abs_nonneg _)

/-- Sharpness: at `z = -(λ log n / √n)`, `θ ↦ exRisk n 1 θ z` fails `(λ log n / √n)`-Lipschitz. -/
theorem not_lipschitzOn_exRisk_theta_log_div_sqrt {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) :
    let z : ℝ := -(lam * Real.log n / Real.sqrt n)
    |z| ≤ lam * Real.log n / Real.sqrt n ∧
      (lam * Real.log n / Real.sqrt n) * dist (lam * n) 0 <
        dist (exRisk n 1 (lam * n) z) (exRisk n 1 0 z) := by
  intro z; have hn_pos : (0 : ℝ) < n := by positivity
  have hz_nn : 0 ≤ lam * Real.log n / Real.sqrt n :=
    div_nonneg (mul_nonneg hlam.le (Real.log_natCast_nonneg n)) (Real.sqrt_nonneg n)
  refine ⟨by rw [abs_neg, abs_of_nonneg hz_nn], ?_⟩
  have hdiff : exRisk n 1 (lam * n) z - exRisk n 1 0 z =
      -(lam ^ 2 / 2 + (lam * Real.log n / Real.sqrt n) * (lam * n)) := by
    dsimp only [z]; rw [exRisk_def, exRisk_def]; field_simp [hn_pos.ne']; ring
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hlam.le hn_pos.le), hdiff,
    abs_neg, abs_of_nonneg (by positivity)]
  linarith [sq_pos_of_pos hlam]

/-- Combined empirical capacity `C_e = λ n` and dual Lipschitz bound at `w^* = 1`. -/
theorem example_empThetaCapacity_and_lipschitz {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) :
    empThetaCapacity (exRisk n) exW (exTheta n lam) n = lam * n ∧
      ∀ z, |z| ≤ lam * Real.log n / Real.sqrt n →
        LipschitzOnWith (Real.toNNReal (lam * (Real.log n / Real.sqrt n + (n : ℝ)⁻¹)))
          (fun θ ↦ exRisk n 1 θ z) (exTheta n lam) :=
  ⟨empThetaCapacity_exRisk hn hlam, fun _ hz ↦ lipschitzOn_exRisk_theta hn hlam hz⟩

end ExactRiskAndCapacity

section GaussianConcentration

private lemma hasLaw_sum_pi_gaussianReal {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i) (gaussianReal 0 1)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 ((n : ℝ)⁻¹.toNNReal)) := by
  set Pz := gaussianReal 0 ((n : ℝ)⁻¹.toNNReal)
  set μ := Measure.pi fun _ : Fin n ↦ Pz
  have hX_indep : iIndepFun (fun (i : Fin n) (y : Fin n → ℝ) ↦ y i) μ :=
    iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ measurable_id.aemeasurable
  have hind : ∀ s : Finset (Fin n), HasLaw (fun y : Fin n → ℝ ↦ ∑ i ∈ s, y i)
      (gaussianReal 0 (s.card • (n : ℝ)⁻¹.toNNReal)) μ := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.card_empty, zero_smul, gaussianReal_zero_var]
      exact ⟨aemeasurable_const, by simp [Measure.map_const]⟩
    | insert a s ha ih =>
      have ih' : HasLaw (∑ j ∈ s, fun y : Fin n → ℝ ↦ y j)
          (gaussianReal 0 (s.card • (n : ℝ)⁻¹.toNNReal)) μ := by convert ih using 1; ext y; simp
      have h_map := gaussianReal_add_gaussianReal_of_indepFun
        (hX_indep.indepFun_finsetSum_of_notMem measurable_pi_apply ha) ih'
        (measurePreserving_eval (fun _ : Fin n ↦ Pz) a).hasLaw
      refine ⟨(Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).aemeasurable, ?_⟩
      rw [show (fun y : Fin n → ℝ ↦ ∑ i ∈ insert a s, y i) =
          (∑ j ∈ s, fun y : Fin n → ℝ ↦ y j) + (fun y ↦ y a) by
        ext y; simp [Finset.sum_insert ha, add_comm],
        h_map, zero_add, Finset.card_insert_of_notMem ha, succ_nsmul']; congr 1; ring
  have hcard : (Finset.univ : Finset (Fin n)).card • (n : ℝ)⁻¹.toNNReal = 1 :=
    NNReal.coe_injective (by
      simp [nsmul_eq_mul, Real.coe_toNNReal _ (inv_nonneg.mpr (Nat.cast_nonneg n)),
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)])
  have hfin := hind Finset.univ; rwa [hcard] at hfin

private lemma birnbaum_rat_lt_gaussianQ {x a d : ℝ} (ha0 : 0 < a)
    (ha : a ≤ Real.exp (-x ^ 2 / 2)) (hd0 : 0 < Real.sqrt (x ^ 2 + 4) + x)
    (hd : Real.sqrt (x ^ 2 + 4) + x < d) : 2 * ((1000 : ℝ) / 2507 * a) / d < gaussianQ x := by
  have hsqrt : (1000 : ℝ) / 2507 < (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [show (1000 : ℝ) / 2507 = (2507 / 1000 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity))
      (by rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_d4])
  have hpdf : (1000 : ℝ) / 2507 * a < gaussianPDFReal 0 1 x := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]
    exact (mul_lt_mul_of_pos_right hsqrt ha0).trans_le
      (mul_le_mul_of_nonneg_left ha (by positivity))
  have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * ((1000 : ℝ) / 2507 * a))
    hd0 hd.le
  have h2 : 2 * ((1000 : ℝ) / 2507 * a) / (Real.sqrt (x ^ 2 + 4) + x) <
      2 * gaussianPDFReal 0 1 x / (Real.sqrt (x ^ 2 + 4) + x) :=
    div_lt_div_of_pos_right (by linarith) hd0
  exact (h1.trans_lt h2).trans (two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ x)

private lemma gaussianQ_half_gt : (0.27 : ℝ) < gaussianQ 0.5 := by
  have hrad : Real.sqrt ((0.5 : ℝ) ^ 2 + 4) < 2062 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith [birnbaum_rat_lt_gaussianQ (x := (0.5 : ℝ)) (a := (7 : ℝ) / 8) (d := 2562 / 1000)
    (by norm_num) (by linarith [Real.add_one_le_exp (-(0.5 : ℝ) ^ 2 / 2)])
    (by positivity) (by linarith)]

private lemma gaussianQ_three_lt : gaussianQ 3 < 0.006 := by
  have hch := gaussianQ_lt_half_mul_exp_neg_sq_div_two (x := (3 : ℝ)) (by norm_num)
  have hexp9 : (85 : ℝ) ^ 2 < Real.exp 9 := by
    have h := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2.71 : ℝ) < Real.exp 1)
      (by norm_num) (show 9 ≠ 0 by norm_num)
    rw [← Real.exp_nat_mul, mul_one] at h; norm_num at h; linarith
  have h45 : (85 : ℝ) < Real.exp (9 / 2 : ℝ) := lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le
    (by rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (9 / 2) = 9 by norm_num]; exact hexp9)
  have hub : Real.exp (-(3 : ℝ) ^ 2 / 2) < 1 / 85 := by
    rw [show -(3 : ℝ) ^ 2 / 2 = -(9 / 2 : ℝ) by norm_num, Real.exp_neg,
      inv_lt_comm₀ (Real.exp_pos _) (by norm_num), one_div, inv_inv]; exact h45
  linarith

private lemma two_mul_gaussianQ_two_gt : (0.042 : ℝ) < 2 * gaussianQ 2 := by
  have hexp2 : Real.exp 2 < 739 / 100 := by
    have h := pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 2.7183)
      (Real.exp_pos _).le (show 2 ≠ 0 by norm_num)
    rw [← Real.exp_nat_mul, mul_one] at h; norm_num at h; linarith
  have hexp_lb : (100 : ℝ) / 739 ≤ Real.exp (-(2 : ℝ) ^ 2 / 2) := by
    rw [show -(2 : ℝ) ^ 2 / 2 = -(2 : ℝ) by norm_num, Real.exp_neg,
      le_inv_comm₀ (by norm_num) (Real.exp_pos _), inv_div]; exact hexp2.le
  have hrad : Real.sqrt ((2 : ℝ) ^ 2 + 4) < 2829 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith [birnbaum_rat_lt_gaussianQ (x := (2 : ℝ)) (a := (100 : ℝ) / 739) (d := 4829 / 1000)
    (by norm_num) hexp_lb (by positivity) (by linarith)]

private lemma gaussianQ_six_lt : gaussianQ 6 < 0.0001 := by
  have hch := gaussianQ_lt_half_mul_exp_neg_sq_div_two (x := (6 : ℝ)) (by norm_num)
  have h18 : (2 : ℝ) ^ 18 < Real.exp 18 := by
    have h := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (show 18 ≠ 0 by norm_num)
    rwa [← Real.exp_nat_mul, mul_one, show ((18 : ℕ) : ℝ) = 18 by norm_num] at h
  have hub : Real.exp (-(6 : ℝ) ^ 2 / 2) < (2 ^ 18 : ℝ)⁻¹ := by
    rw [show -(6 : ℝ) ^ 2 / 2 = -(18 : ℝ) by norm_num, Real.exp_neg]
    exact inv_strictAnti₀ (by positivity) h18
  linarith [show (1 / 2 : ℝ) * (2 ^ 18 : ℝ)⁻¹ < 0.0001 by norm_num]

private lemma two_mul_gaussianQ_sub_le_measureReal_abs_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    2 * (gaussianQ a - gaussianQ b) ≤ (gaussianReal 0 1).real {x : ℝ | |x| ∈ Set.Icc a b} := by
  set μ := gaussianReal 0 1
  have hIoc : μ.real (Set.Ioc a b) = gaussianQ a - gaussianQ b := by
    rw [← Set.Ioi_sdiff_Ioi, measureReal_sdiff (Set.Ioi_subset_Ioi hab) measurableSet_Ioi,
      gaussianQ_eq_measureReal_Ioi, gaussianQ_eq_measureReal_Ioi]
  have hIco : μ.real (Set.Ico (-b) (-a)) = gaussianQ a - gaussianQ b := by
    have hsym : μ.map (fun x : ℝ ↦ -x) = μ := by simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ico (-b) (-a) = Set.Ioc a b := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
      exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
    rw [← hIoc, ← hpre, ← map_measureReal_apply measurable_neg measurableSet_Ico, hsym]
  calc 2 * (gaussianQ a - gaussianQ b) = μ.real (Set.Ioc a b) + μ.real (Set.Ico (-b) (-a)) := by
        rw [hIoc, hIco]; ring
    _ = μ.real (Set.Ioc a b ∪ Set.Ico (-b) (-a)) := (measureReal_union
      (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.1, hx2.2]) measurableSet_Ico).symm
    _ ≤ μ.real {x : ℝ | |x| ∈ Set.Icc a b} := measureReal_mono (Set.union_subset
      (fun x hx ↦ by
        rw [Set.mem_ofPred_eq, Set.mem_Icc, abs_of_pos (ha.trans_lt hx.1)]; exact ⟨hx.1.le, hx.2⟩)
      (fun x hx ↦ by
        rw [Set.mem_ofPred_eq, Set.mem_Icc, abs_of_neg (lt_of_lt_of_le hx.2 (neg_nonpos.mpr ha))]
        exact ⟨by linarith [hx.2], by linarith [hx.1]⟩))

private lemma union_bound_truncation {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 6 ≤ lam) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 ((n : ℝ)⁻¹.toNNReal)).real
        {y : Fin n → ℝ | ∃ i : Fin n, lam * Real.log n / Real.sqrt n ≤ |y i|} ≤
      (2048 : ℝ)⁻¹ := by
  set b := lam * Real.log n / Real.sqrt n
  set Pz := gaussianReal 0 ((n : ℝ)⁻¹.toNNReal)
  set Py := Measure.pi fun _ : Fin n ↦ Pz
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hv_ne : ((n : ℝ)⁻¹.toNNReal) ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  have hlog2 : (2 : ℝ) / 3 < Real.log n :=
    (lt_trans (by norm_num) Real.log_two_gt_d9).trans_le (Real.log_le_log (by norm_num) hn_ge2)
  have hcoord : ∀ i : Fin n,
      Py.real {y : Fin n → ℝ | b ≤ |y i|} ≤ 2 * gaussianQ (lam * Real.log n) := by
    intro i; have hlaw := (measurePreserving_eval (fun _ : Fin n ↦ Pz) i).hasLaw
    rw [show {y : Fin n → ℝ | b ≤ |y i|} = {y : Fin n → ℝ | (fun x ↦ b ≤ |x|) (y i)} from rfl,
      hlaw.measureReal_eq (measurableSet_le measurable_const continuous_abs.measurable)]
    have hsplit : {x : ℝ | b ≤ |x|} ⊆ Set.Ici b ∪ Set.Iic (-b) := fun x hx ↦ by
      rw [Set.mem_ofPred_eq] at hx; rcases le_or_gt 0 x with hx0 | hx0
      · exact Or.inl (by rwa [Set.mem_Ici, ← abs_of_nonneg hx0])
      · exact Or.inr (by rw [Set.mem_Iic]; rw [abs_of_neg hx0] at hx; linarith)
    have hsym : Pz.map (fun x : ℝ ↦ -x) = Pz := by
      simpa using gaussianReal_map_neg (μ := 0) (v := (n : ℝ)⁻¹.toNNReal)
    have hIic : Pz.real (Set.Iic (-b)) = Pz.real (Set.Ici b) := by
      rw [← show (fun x : ℝ ↦ -x) ⁻¹' Set.Iic (-b) = Set.Ici b by ext x; simp,
        ← map_measureReal_apply measurable_neg measurableSet_Iic, hsym]
    have hIci_eq : Pz.real (Set.Ici b) = Pz.real (Set.Ioi b) := by
      have h1 : Pz.real (Set.Ioi b) ≤ Pz.real (Set.Ici b) :=
        measureReal_mono Set.Ioi_subset_Ici_self
      have hsub_u : Set.Ici b ⊆ Set.Ioi b ∪ {b} :=
        fun _ (hx : b ≤ _) ↦ (lt_or_eq_of_le hx).imp_right Eq.symm
      have h2 := (measureReal_mono hsub_u).trans (measureReal_union_le (μ := Pz) (Set.Ioi b) {b})
      have hnull : Pz {b} = 0 := by
        have := nullSingletonClass_gaussianReal (μ := 0) hv_ne; exact measure_singleton b
      have h3 : Pz.real {b} = 0 := by simp [measureReal_def, hnull]
      linarith
    have hIci : Pz.real (Set.Ici b) = gaussianQ (lam * Real.log n) := by
      rw [hIci_eq, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv_ne b, zero_sub,
        neg_div, ← gaussianQ_eq_cdf_neg, Real.coe_toNNReal _ (inv_nonneg.mpr hn_pos.le),
        Real.sqrt_inv]
      congr 1; dsimp only [b]; rw [div_inv_eq_mul, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hn_pos).ne']
    calc Pz.real {x : ℝ | b ≤ |x|} ≤ Pz.real (Set.Ici b ∪ Set.Iic (-b)) := measureReal_mono hsplit
      _ ≤ Pz.real (Set.Ici b) + Pz.real (Set.Iic (-b)) := measureReal_union_le _ _
      _ = 2 * gaussianQ (lam * Real.log n) := by rw [hIic, hIci]; ring
  have hQ_ub : 2 * gaussianQ (lam * Real.log n) ≤ Real.exp (-(lam * Real.log n) ^ 2 / 2) := by
    have hlt := gaussianQ_lt_half_mul_exp_neg_sq_div_two (x := lam * Real.log n)
      (mul_pos (by linarith) (by linarith))
    rw [show -((lam * Real.log n) ^ 2) / 2 = -(lam * Real.log n) ^ 2 / 2 by ring] at hlt; linarith
  have hexp_ub : Real.exp (-(lam * Real.log n) ^ 2 / 2) ≤ ((n : ℝ) ^ 12)⁻¹ := by
    have hlog_nn : 0 ≤ Real.log n := by linarith
    have hlam2 : (36 : ℝ) ≤ lam ^ 2 := by nlinarith
    have harg : 12 * Real.log n ≤ (lam * Real.log n) ^ 2 / 2 := calc
      12 * Real.log n = 36 * (2 / 3) * Real.log n / 2 := by ring
      _ ≤ lam ^ 2 * Real.log n * Real.log n / 2 := by gcongr
      _ = (lam * Real.log n) ^ 2 / 2 := by ring
    rw [← Real.exp_log (pow_pos hn_pos 12), Real.log_pow, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by norm_num at *; linarith)
  rw [show {y : Fin n → ℝ | ∃ i : Fin n, b ≤ |y i|} = ⋃ i : Fin n, {y : Fin n → ℝ | b ≤ |y i|}
    by ext y; simp]
  calc Py.real (⋃ i : Fin n, {y : Fin n → ℝ | b ≤ |y i|})
      ≤ ∑ i : Fin n, Py.real {y : Fin n → ℝ | b ≤ |y i|} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin n, ((n : ℝ) ^ 12)⁻¹ :=
      Finset.sum_le_sum fun i _ ↦ (hcoord i).trans (hQ_ub.trans hexp_ub)
    _ = ((n : ℝ) ^ 11)⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    _ ≤ (2048 : ℝ)⁻¹ := inv_anti₀ (by norm_num)
      ((by norm_num : (2048 : ℝ) = (2 : ℝ) ^ 11) ▸ pow_le_pow_left₀ (by norm_num) hn_ge2 11)

private lemma prob_abs_sum_truncGauss_Icc_ge {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 6 ≤ lam)
    (a : ℝ) :
    (gaussianReal 0 1).real {x : ℝ | |x| ∈ Set.Icc a lam} - (2048 : ℝ)⁻¹ ≤
      (Measure.pi fun _ : Fin n ↦ truncGaussMeasure n lam).real
        {S : Fin n → ℝ | |∑ i, S i| ∈ Set.Icc a lam} := by
  set b := lam * Real.log n / Real.sqrt n
  set Py := Measure.pi fun _ : Fin n ↦ gaussianReal 0 ((n : ℝ)⁻¹.toNNReal)
  have hpi : (Measure.pi fun _ : Fin n ↦ truncGaussMeasure n lam) =
      Py.map (fun y i ↦ symTrunc b (y i)) := by
    simp only [truncGaussMeasure_def]
    exact (Measure.pi_map_pi fun _ ↦ (measurable_symTrunc b).aemeasurable).symm
  have hmeas_E : MeasurableSet {S : Fin n → ℝ | |∑ i, S i| ∈ Set.Icc a lam} :=
    (continuous_abs.measurable.comp
      (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)) measurableSet_Icc
  have hmeas_sym : Measurable (fun (y : Fin n → ℝ) (i : Fin n) ↦ symTrunc b (y i)) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_symTrunc b).comp (measurable_pi_apply i)
  rw [hpi, map_measureReal_apply hmeas_sym hmeas_E]
  set A : Set (Fin n → ℝ) := {y : Fin n → ℝ | |∑ i, y i| ∈ Set.Icc a lam}
  set B : Set (Fin n → ℝ) := {y : Fin n → ℝ | ∃ i : Fin n, b ≤ |y i|}
  have hsub : A \ B ⊆ (fun y i ↦ symTrunc b (y i)) ⁻¹'
      {S : Fin n → ℝ | |∑ i, S i| ∈ Set.Icc a lam} := by
    rintro y ⟨hyA, hyB⟩; rw [Set.mem_preimage, Set.mem_ofPred_eq]
    have hlt : ∀ i : Fin n, |y i| < b := fun i ↦ by by_contra hle; exact hyB ⟨i, not_lt.mp hle⟩
    rwa [Finset.sum_congr rfl fun i _ ↦ symTrunc_eq_self (hlt i).le]
  have hA_eq : Py.real A = (gaussianReal 0 1).real {x : ℝ | |x| ∈ Set.Icc a lam} :=
    (hasLaw_sum_pi_gaussianReal (by omega)).measureReal_eq
      (measurableSet_Icc.preimage continuous_abs.measurable)
  have hAB : Py.real A ≤ Py.real (A \ B) + Py.real B :=
    (measureReal_mono fun y hy ↦ by
      by_cases hyB : y ∈ B <;> [exact Or.inr hyB; exact Or.inl ⟨hy, hyB⟩]).trans
      (measureReal_union_le _ _)
  have hunion := union_bound_truncation hn hlam
  have hmono := measureReal_mono (μ := Py) hsub
  linarith

/-- For `n ≥ 2` and `λ ≥ 6`, `P(|∑_{i=1}^n z_i| ∈ [0.5, λ]) > 0.4`. -/
theorem prob_abs_sum_truncGauss_Icc_half_gt {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 6 ≤ lam) :
    (0.4 : ℝ) < (Measure.pi fun _ : Fin n ↦ truncGaussMeasure n lam).real
      {S : Fin n → ℝ | |∑ i, S i| ∈ Set.Icc (0.5 : ℝ) lam} := by
  have h1 := prob_abs_sum_truncGauss_Icc_ge hn hlam 0.5
  have hsub : {x : ℝ | |x| ∈ Set.Icc (0.5 : ℝ) 3} ⊆ {x : ℝ | |x| ∈ Set.Icc (0.5 : ℝ) lam} :=
    fun _ hx ↦ ⟨hx.1, hx.2.trans (by linarith)⟩
  have h2 := (two_mul_gaussianQ_sub_le_measureReal_abs_Icc (a := 0.5) (b := 3) (by norm_num)
    (by norm_num)).trans (measureReal_mono (μ := gaussianReal 0 1) hsub)
  linarith [gaussianQ_half_gt, gaussianQ_three_lt, show (2048 : ℝ)⁻¹ < 0.001 by norm_num]

/-- For `n ≥ 2` and `λ ≥ 6`, `P(|∑_{i=1}^n z_i| ∈ [2, λ]) > 0.04`. -/
theorem prob_abs_sum_truncGauss_Icc_two_gt {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 6 ≤ lam) :
    (0.04 : ℝ) < (Measure.pi fun _ : Fin n ↦ truncGaussMeasure n lam).real
      {S : Fin n → ℝ | |∑ i, S i| ∈ Set.Icc (2 : ℝ) lam} := by
  have h1 := prob_abs_sum_truncGauss_Icc_ge hn hlam 2
  have hsub : {x : ℝ | |x| ∈ Set.Icc (2 : ℝ) 6} ⊆ {x : ℝ | |x| ∈ Set.Icc (2 : ℝ) lam} :=
    fun _ hx ↦ ⟨hx.1, hx.2.trans hlam⟩
  have h2 := (two_mul_gaussianQ_sub_le_measureReal_abs_Icc (a := 2) (b := 6) (by norm_num)
    (by norm_num)).trans (measureReal_mono (μ := gaussianReal 0 1) hsub)
  linarith [two_mul_gaussianQ_two_gt, gaussianQ_six_lt, show (2048 : ℝ)⁻¹ < 0.0005 by norm_num]

/-- Uniform concentration of `|∑_{i=1}^n z_i|` on `[0.5, λ]` (`> 0.4`) and `[2, λ]` (`> 0.01`)
for all `n ≥ 2` and sufficiently large `λ > 2`. -/
theorem lemma_interval :
    ∃ lam₀ > (2 : ℝ), ∀ n ≥ 2, ∀ lam ≥ lam₀,
      (0.4 : ℝ) < (Measure.pi fun _ : Fin n ↦ truncGaussMeasure n lam).real
        {S : Fin n → ℝ | |∑ i, S i| ∈ Set.Icc (0.5 : ℝ) lam} ∧
      (0.01 : ℝ) < (Measure.pi fun _ : Fin n ↦ truncGaussMeasure n lam).real
        {S : Fin n → ℝ | |∑ i, S i| ∈ Set.Icc (2 : ℝ) lam} :=
  ⟨6, by norm_num, fun _ hn _ hlam ↦
    ⟨prob_abs_sum_truncGauss_Icc_half_gt hn hlam,
      lt_trans (by norm_num) (prob_abs_sum_truncGauss_Icc_two_gt hn hlam)⟩⟩

end GaussianConcentration

section MainExampleLowerBounds

/-- On `|∑ z_i| ∈ [0.5, λ]`, `w_S ≤ 0.875` and `r(w_S) - min_W r ≥ 0.005`. -/
theorem exEmpMinimizer_le_of_mem_Icc_half {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam)
    {S : Fin n → ℝ} (hS : |∑ i, S i| ∈ Set.Icc (0.5 : ℝ) lam) :
    exEmpMinimizer lam S ≤ 0.875 ∧
      (0.005 : ℝ) ≤
        primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) (exEmpMinimizer lam S) -
          sInf (primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) '' exW) := by
  have hw_le : exEmpMinimizer lam S ≤ 0.875 := by
    rw [exEmpMinimizer_def]; simp only [hS.2, ↓reduceIte]
    have hsq : (0.25 : ℝ) ≤ (∑ i, S i) ^ 2 := by rw [← sq_abs]; nlinarith [hS.1]
    exact max_le (by norm_num) (by linarith)
  refine ⟨hw_le, ?_⟩
  rw [primalPopRisk_exRisk hn hlam (exEmpMinimizer_mem_exW lam S),
    sInf_primalPopRisk_exRisk hn hlam]; nlinarith

private lemma exEmpMinimizer_eq_zero_of_mem_Icc_two {n : ℕ} {lam : ℝ} {S : Fin n → ℝ}
    (hS : |∑ i, S i| ∈ Set.Icc (2 : ℝ) lam) : exEmpMinimizer lam S = 0 := by
  rw [exEmpMinimizer_def]; simp only [hS.2, ↓reduceIte]
  have hsq : (4 : ℝ) ≤ (∑ i, S i) ^ 2 := by rw [← sq_abs]; nlinarith [hS.1]
  exact max_eq_left (by linarith)

private lemma integral_ge_point02_of_Icc_two {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 6 ≤ lam)
    {φ : (Fin n → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_bd : ∀ S, 0 ≤ φ S ∧ φ S ≤ 1 / 2)
    (hφ_two : ∀ S, |∑ i, S i| ∈ Set.Icc (2 : ℝ) lam → (1 / 2 : ℝ) ≤ φ S) :
    (0.02 : ℝ) ≤ ∫ S, φ S ∂(Measure.pi fun _ : Fin n ↦ truncGaussMeasure n lam) := by
  set Pn := Measure.pi fun _ : Fin n ↦ truncGaussMeasure n lam
  set A : Set (Fin n → ℝ) := {S : Fin n → ℝ | |∑ i, S i| ∈ Set.Icc (2 : ℝ) lam}
  have hφ_int : Integrable φ Pn := (integrable_const (1 / 2 : ℝ)).mono'
    hφ_meas.aestronglyMeasurable (ae_of_all _ fun S ↦ by
      rw [Real.norm_of_nonneg (hφ_bd S).1]; exact (hφ_bd S).2)
  have hmeas_A : MeasurableSet A := (continuous_abs.measurable.comp
    (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)) measurableSet_Icc
  have hset_le : ∫ _ in A, (1 / 2 : ℝ) ∂Pn ≤ ∫ S in A, φ S ∂Pn :=
    setIntegral_mono_on (integrable_const (1 / 2)).integrableOn hφ_int.integrableOn hmeas_A
      fun S hS ↦ hφ_two S hS
  have hconst_A : ∫ _ in A, (1 / 2 : ℝ) ∂Pn = (1 / 2 : ℝ) * Pn.real A := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hint_le := setIntegral_le_integral hφ_int (ae_of_all _ fun S ↦ (hφ_bd S).1) (s := A)
  linarith [prob_abs_sum_truncGauss_Icc_two_gt hn hlam]

/-- Population risk gap `E_S[r(w_S) - min_W r] ≥ 0.02` for `n ≥ 2` and `λ ≥ 6`. -/
theorem example_pop_risk_gap_ge_of_six_le {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 6 ≤ lam) :
    (0.02 : ℝ) ≤
      ∫ S, (primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam)
            (exEmpMinimizer lam S) -
          sInf (primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) '' exW))
        ∂(Measure.pi fun _ : Fin n ↦ truncGaussMeasure n lam) := by
  have hn1 : 1 ≤ n := by omega
  have hlam0 : 0 ≤ lam := by linarith
  have hg_eq : (fun S : Fin n → ℝ ↦
      primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) (exEmpMinimizer lam S) -
        sInf (primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) '' exW)) =
      fun S ↦ (exEmpMinimizer lam S - 1) ^ 2 / 2 := funext fun S ↦ by
    rw [primalPopRisk_exRisk hn1 hlam0 (exEmpMinimizer_mem_exW lam S),
      sInf_primalPopRisk_exRisk hn1 hlam0]; ring
  rw [hg_eq]
  refine integral_ge_point02_of_Icc_two hn hlam
    (((measurable_exEmpMinimizer lam).sub measurable_const).pow_const 2 |>.div_const 2)
    (fun S ↦ by
      have hw := exEmpMinimizer_mem_exW lam S; rw [exW_def, Set.mem_Icc] at hw
      exact ⟨by positivity, by nlinarith [sq_nonneg (exEmpMinimizer lam S - 1)]⟩)
    (fun S hS ↦ by rw [exEmpMinimizer_eq_zero_of_mem_Icc_two hS]; norm_num)

/-- Population risk suboptimality `E_S[r(w_S) - min_W r] ≥ 0.02` (and `≥ 0.001`) for all `n ≥ 2`
and sufficiently large `λ > 2`. -/
theorem example_pop_risk_gap_ge :
    ∃ lam₀ > (2 : ℝ), ∀ n ≥ 2, ∀ lam ≥ lam₀,
      (0.02 : ℝ) ≤
        ∫ S, (primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam)
              (exEmpMinimizer lam S) -
            sInf (primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) '' exW))
          ∂(Measure.pi fun _ : Fin n ↦ truncGaussMeasure n lam) ∧
      (0.001 : ℝ) ≤
        ∫ S, (primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam)
              (exEmpMinimizer lam S) -
            sInf (primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) '' exW))
          ∂(Measure.pi fun _ : Fin n ↦ truncGaussMeasure n lam) :=
  ⟨6, by norm_num, fun _ hn _ hlam ↦
    ⟨example_pop_risk_gap_ge_of_six_le hn hlam,
      le_trans (by norm_num) (example_pop_risk_gap_ge_of_six_le hn hlam)⟩⟩

/-- Primal min error `E_S[min_W r_S - min_W r] ≥ 0.005` for `n ≥ 2` and `λ ≥ 6`. -/
theorem example_min_gap_ge_of_six_le {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 6 ≤ lam) :
    (0.005 : ℝ) ≤
      ∫ S, (sInf (primalEmpRisk (exRisk n) (exTheta n lam) S '' exW) -
          sInf (primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) '' exW))
        ∂(Measure.pi fun _ : Fin n ↦ truncGaussMeasure n lam) := by
  have hn1 : 1 ≤ n := by omega
  have hlam0 : 0 ≤ lam := by linarith
  have hlam2 : 2 ≤ lam := by linarith
  have hh_eq : (fun S : Fin n → ℝ ↦
      sInf (primalEmpRisk (exRisk n) (exTheta n lam) S '' exW) -
        sInf (primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) '' exW)) =
      fun S ↦ 1 / 2 - (exEmpMinimizer lam S) ^ 2 / 2 := funext fun S ↦ by
    rw [sInf_primalEmpRisk_exRisk hn1 hlam2 S, sInf_primalPopRisk_exRisk hn1 hlam0]; ring
  rw [hh_eq]
  have hge02 : (0.02 : ℝ) ≤
      ∫ S, (1 / 2 - (exEmpMinimizer lam S) ^ 2 / 2)
        ∂(Measure.pi fun _ : Fin n ↦ truncGaussMeasure n lam) :=
    integral_ge_point02_of_Icc_two hn hlam
      (measurable_const.sub (((measurable_exEmpMinimizer lam).pow_const 2).div_const 2))
      (fun S ↦ by
        have hw := exEmpMinimizer_mem_exW lam S; rw [exW_def, Set.mem_Icc] at hw
        exact ⟨by nlinarith [hw.1, hw.2], by linarith [sq_nonneg (exEmpMinimizer lam S)]⟩)
      (fun S hS ↦ by rw [exEmpMinimizer_eq_zero_of_mem_Icc_two hS]; norm_num)
  linarith

/-- Primal min error `E_S[min_W r_S - min_W r] ≥ 0.005` for all `n ≥ 2` and sufficiently large
`λ > 2`. -/
theorem example_min_gap_ge :
    ∃ lam₀ > (2 : ℝ), ∀ n ≥ 2, ∀ lam ≥ lam₀,
      (0.005 : ℝ) ≤
        ∫ S, (sInf (primalEmpRisk (exRisk n) (exTheta n lam) S '' exW) -
            sInf (primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) '' exW))
          ∂(Measure.pi fun _ : Fin n ↦ truncGaussMeasure n lam) :=
  ⟨6, by norm_num, fun _ hn _ hlam ↦ example_min_gap_ge_of_six_le hn hlam⟩

/-- Any learner returning the empirical minimizer `exEmpMinimizer lam S` suffers primal-gap
generalization error at least `0.02` for `n ≥ 2` and `λ ≥ 6`. -/
theorem genErrPrimalGap_exEmpMinimizer_ge_of_six_le {ΩA : Type*} [MeasurableSpace ΩA]
    (PA : Measure ΩA) [IsProbabilityMeasure PA] {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 6 ≤ lam)
    (alg : (Fin n → ℝ) → ΩA → ℝ × ℝ) (halg : ∀ S ω, (alg S ω).1 = exEmpMinimizer lam S) :
    (0.02 : ℝ) ≤
      genErrPrimalGap (exRisk n) (truncGaussMeasure n lam) exW (exTheta n lam) PA alg := by
  have hn1 : 1 ≤ n := by omega
  have hlam2 : 2 ≤ lam := by linarith
  have hcongr : ∀ S, ∫ ω, (popPrimalGap (exRisk n) (truncGaussMeasure n lam) exW (exTheta n lam)
        (alg S ω).1 - empPrimalGap (exRisk n) exW (exTheta n lam) S (alg S ω).1) ∂PA =
      primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) (exEmpMinimizer lam S) -
        sInf (primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) '' exW) := by
    intro S
    simp_rw [halg S, empPrimalGap_exEmpMinimizer hn1 hlam2 S, sub_zero, popPrimalGap_def,
      integral_const, smul_eq_mul, probReal_univ, one_mul]
  rw [genErrPrimalGap_def]; simp_rw [hcongr]; exact example_pop_risk_gap_ge_of_six_le hn hlam

/-- Any learner returning the empirical minimizer `exEmpMinimizer lam S` suffers primal-gap
generalization error at least `0.02` for all `n ≥ 2` and sufficiently large `λ > 2`. -/
theorem genErrPrimalGap_exEmpMinimizer_ge {ΩA : Type*} [MeasurableSpace ΩA] (PA : Measure ΩA)
    [IsProbabilityMeasure PA] :
    ∃ lam₀ > (2 : ℝ), ∀ n ≥ 2, ∀ lam ≥ lam₀,
      ∀ (alg : (Fin n → ℝ) → ΩA → ℝ × ℝ), (∀ S ω, (alg S ω).1 = exEmpMinimizer lam S) →
      (0.02 : ℝ) ≤
        genErrPrimalGap (exRisk n) (truncGaussMeasure n lam) exW (exTheta n lam) PA alg :=
  ⟨6, by norm_num, fun _ hn _ hlam alg halg ↦
    genErrPrimalGap_exEmpMinimizer_ge_of_six_le PA hn hlam alg halg⟩

end MainExampleLowerBounds

end Papers.arxiv_2206_04502
