module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Babaei, Kimia Mohammadi Mohammadi,
   Zeinab Hajimohammadi, Kourosh Parand, "JDNN: Jacobi Deep Neural Network for Solving Telegraph
   Equation", arXiv:2212.12700, https://arxiv.org/abs/2212.12700. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2212_12700.JacobiBasis
public import Papers.arxiv_2212_12700.TelegraphPDE

import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Difference Discretization, JDNN Architecture, and Benchmark Instantiations

Formalizes the finite-difference time discretization, the Jacobi Deep Neural Network (JDNN)
architecture and loss functionals, the four discrete error metrics, and concrete non-degenerate
benchmark network instantiations from Sections 3.2, 4, and 5 of Babaei, Mohammadi Mohammadi,
Hajimohammadi, and Parand, *JDNN: Jacobi Deep Neural Network for Solving Telegraph Equation*
(`arXiv:2212.12700`), proved under standard Lean axioms.

## Main declarations

- **Finite differences and semi-discrete telegraph residuals**: `forwardDiff`, `forwardDiff_def`,
  `hasDerivAt_sub_mul_isLittleO`, `forwardDiff_sub_isLittleO`, `abs_forwardDiff_sub_deriv_le`,
  `centeredSecondDiff`, `centeredSecondDiff_def`, `centeredSecondDiff_eq_evenCenteredDiff_div_sq`,
  `abs_centeredSecondDiff_sub_iteratedDeriv_le`, `centeredSecondDiff_sub_iteratedDeriv_isBigO_sq`,
  `centeredSecondDiff_sub_iteratedDeriv_isBigO`, `centeredSecondDiff_taylor_fourth_isBigO`,
  `telegraphSpatialOp`, `semidiscreteTelegraphEq`, `semidiscreteResidual`,
  `semidiscreteResidual_eq_mul_sq`, `semidiscreteResidual_eq_zero_iff`,
  `tendsto_semidiscreteResidual_div_sq`, `stepSpatialOp`, `stepResidual`,
  `stepResidual_eq_physicsResidual`, `stepResidual_eq_semidiscreteResidual`.
- **Semi-discrete benchmark behavior**: `ex1Exact_semidiscreteResidual_tendsto`,
  `ex1Exact_semidiscreteResidual_isBigO`, `ex2Exact_semidiscreteResidual_eq_zero`,
  `ex3Exact_semidiscreteResidual_eq_zero`, `ex4Exact_semidiscreteResidual_tendsto`,
  `ex4Exact_semidiscreteResidual_isBigO`.
- **JDNN architecture and losses**: `minMaxNormalize`, `minMaxNormalize_mem_Icc`,
  `contDiff_minMaxNormalize`, `jacobiActLayer`, `contDiff_jacobiActLayer`, `JDNN`,
  `JDNN.inputLayer`, `JDNN.orthoLayer`, `JDNN.eval`, `JDNN.evalScalar`, `JDNN.layerDims`,
  `JDNN.paramCount`, `JDNN.toSimpleANN`, `JDNN.HasOrderedBounds`, `JDNN.HasCanonicalJacobiParams`,
  `JDNN.HasPosLayerDims`, `JDNN.contDiff_eval`, `JDNN.contDiff_evalScalar`, `jdnnResLoss`,
  `jdnnBCLoss`, `jdnnBCLoss1D_eq`, `jdnnLoss`, `jdnnLoss_nonneg`, `jdnnLoss_eq_zero_iff`,
  `isMinOn_jdnnLoss_of_exact`.
- **Discrete error metrics and benchmark networks**: `l2GridError`,
  `l2GridError_eq_sqrt_card_mul_rms`, `rms_le_l2GridError`, `discreteError_chain`, `ex1JDNN`,
  `ex2JDNN`, `ex3JDNN`, `ex4JDNN`, their layer-dimension, validity, and `C^∞` theorems, and
  non-vacuity / global-optimality witnesses `ex1_jdnnLoss_nonneg_witness`,
  `ex2Exact_jdnnLoss_eq_zero`, `ex2_jdnnLoss_pos_witness`, `ex3Exact_jdnnLoss_eq_zero`,
  `ex3_jdnnLoss_pos_witness`, and `ex2_discreteError_chain_witness`.

## Source correspondence

- `main.tex` (up to `\end{document}`):
  - Section 3.2: `forwardDiff`, `centeredSecondDiff`,
    `hasDerivAt_sub_mul_isLittleO`, `abs_centeredSecondDiff_sub_iteratedDeriv_le`,
    `centeredSecondDiff_sub_iteratedDeriv_isBigO`.
  - Section 3.2 (`\label{qlm11}`, Eq. (10)–`\label{qlm1236}`): `telegraphSpatialOp`,
    `semidiscreteTelegraphEq`, `semidiscreteResidual`, `stepResidual`,
    `tendsto_semidiscreteResidual_div_sq`.
  - Section 4 (`\mathcal{H}_0`–`\mathcal{H}_n`, `\label{loss}`–`\label{mse2}`):
    `minMaxNormalize`, `jacobiActLayer`, `JDNN`, `jdnnResLoss`, `jdnnBCLoss`, `jdnnLoss`.
  - Section 5 (error formulas and Tables `\label{1.1}`–`\label{1.4}`): `l2GridError`,
    `discreteError_chain`, `ex1JDNN`, `ex2JDNN`, `ex3JDNN`, `ex4JDNN`.

## Formalization Notes

- For the Section 5 Example 3 velocity initial condition discrepancy, see
  `Papers/arxiv_2212_12700/TelegraphPDE.lean` and `README.md#formalization-notes`. None
  additional in Sections 3.2, 4, or the Section 5 architectures and tables.
-/

@[expose] public section

namespace Papers.arxiv_2212_12700

noncomputable section

open Filter Set InnerProductSpace Laplacian
open scoped Asymptotics Topology

/-! ### 1. Finite Difference Discretization and Telegraph Residuals -/

section FiniteDifferences

/-- First-order forward finite difference `(U (t + h) - U t) / h`.
At `h = 0`, real division totalizes this quantity to `0`. -/
def forwardDiff (h : ℝ) (U : ℝ → ℝ) (t : ℝ) : ℝ := (U (t + h) - U t) / h

/-- Definitional expansion of `forwardDiff`. -/
theorem forwardDiff_def (h : ℝ) (U : ℝ → ℝ) (t : ℝ) :
    forwardDiff h U t = (U (t + h) - U t) / h := rfl

/-- Degenerate totalized-division behavior at `h = 0` for `forwardDiff`. -/
theorem forwardDiff_eq_zero_of_step_zero (U : ℝ → ℝ) (t : ℝ) : forwardDiff 0 U t = 0 := by
  simp [forwardDiff_def]

/-- First-order Taylor remainder in `o(h)` form: when `HasDerivAt U U' t`,
`U (t + h) - U t - U' * h = o(h)` as `h → 0`. -/
theorem hasDerivAt_sub_mul_isLittleO {U : ℝ → ℝ} {U' t : ℝ} (hU : HasDerivAt U U' t) :
    (fun h : ℝ ↦ U (t + h) - U t - U' * h) =o[𝓝 0] (fun h : ℝ ↦ h) := by
  have hlo : (fun y : ℝ ↦ U y - U t - U' * (y - t)) =o[𝓝 t] (fun y : ℝ ↦ y - t) := by
    refine (hU.isLittleO.congr_left fun y ↦ ?_)
    simp only [smul_eq_mul]; ring
  have htend : Tendsto (fun h : ℝ ↦ t + h) (𝓝 0) (𝓝 t) := by
    simpa using (continuous_const_add t).tendsto 0
  exact (hlo.comp_tendsto htend).congr (fun h ↦ by simp [add_sub_cancel_left])
    (fun h ↦ by simp [add_sub_cancel_left])

/-- Limit convergence of the forward difference quotient to `U'` as `h → 0`, `h ≠ 0`. -/
theorem forwardDiff_sub_tendsto {U : ℝ → ℝ} {U' t : ℝ} (hU : HasDerivAt U U' t) :
    Tendsto (fun h : ℝ ↦ forwardDiff h U t) (𝓝[≠] 0) (𝓝 U') := by
  have hlo : (fun h : ℝ ↦ U (t + h) - U t - U' * h) =o[𝓝[≠] 0] (fun h : ℝ ↦ h) :=
    (hasDerivAt_sub_mul_isLittleO hU).mono nhdsWithin_le_nhds
  have hq : (fun h : ℝ ↦ (U (t + h) - U t - U' * h) * h⁻¹) =o[𝓝[≠] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine (hlo.mul_isBigO (Asymptotics.isBigO_refl (fun h : ℝ ↦ h⁻¹) (𝓝[≠] 0))).congr'
      (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact mul_inv_cancel₀ hh
  rw [Asymptotics.isLittleO_one_iff, tendsto_zero_iff_norm_tendsto_zero] at hq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  rw [forwardDiff_def, ← div_eq_mul_inv, sub_div, mul_div_cancel_right₀ _ hh]

/-- Little-o consistency of the forward finite difference under `HasDerivAt U U' t`:
`forwardDiff h U t - U' = o(1)` as `h → 0`, `h ≠ 0`. -/
theorem forwardDiff_sub_isLittleO {U : ℝ → ℝ} {U' t : ℝ} (hU : HasDerivAt U U' t) :
    (fun h : ℝ ↦ forwardDiff h U t - U') =o[𝓝[≠] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_one_iff, tendsto_sub_nhds_zero_iff]
  exact forwardDiff_sub_tendsto hU

private lemma iteratedDerivWithin_uIcc_eq_iteratedDeriv {f : ℝ → ℝ} {x₀ x : ℝ} {m k : ℕ}
    (hx : x₀ ≠ x) (hf : ContDiffAt ℝ m f x₀) (hkm : k ≤ m) :
    iteratedDerivWithin k f (uIcc x₀ x) x₀ = iteratedDeriv k f x₀ := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hx)
      (hf.of_le (by exact_mod_cast hkm)) left_mem_uIcc]

private lemma uIcc_add_subset_Icc_abs (t h : ℝ) :
    uIcc t (t + h) ⊆ Set.Icc (t - |h|) (t + |h|) := by
  intro y ⟨hy1, hy2⟩
  exact ⟨le_trans (le_min (sub_le_self t (abs_nonneg h)) (by linarith [neg_abs_le h])) hy1,
    le_trans hy2 (max_le (le_add_of_nonneg_right (abs_nonneg h)) (by linarith [le_abs_self h]))⟩

private lemma uIcc_sub_subset_Icc_abs (t h : ℝ) :
    uIcc t (t - h) ⊆ Set.Icc (t - |h|) (t + |h|) := by
  simpa [sub_eq_add_neg, abs_neg] using uIcc_add_subset_Icc_abs t (-h)

private lemma uIoo_add_subset_Ioo_abs {t h : ℝ} (hh : h ≠ 0) :
    uIoo t (t + h) ⊆ Set.Ioo (t - |h|) (t + |h|) := by
  intro y ⟨hy1, hy2⟩
  have habs : 0 < |h| := abs_pos.mpr hh
  exact ⟨lt_of_le_of_lt (le_min (by linarith) (by linarith [neg_abs_le h])) hy1,
    lt_of_lt_of_le hy2 (max_le (by linarith) (by linarith [le_abs_self h]))⟩

private lemma uIoo_sub_subset_Ioo_abs {t h : ℝ} (hh : h ≠ 0) :
    uIoo t (t - h) ⊆ Set.Ioo (t - |h|) (t + |h|) := by
  simpa [sub_eq_add_neg, abs_neg] using uIoo_add_subset_Ioo_abs (t := t) (neg_ne_zero.mpr hh)

/-- Quantitative `C^2` truncation-error bound for `forwardDiff` via Lagrange Taylor remainder:
`|forwardDiff h U t - deriv U t| ≤ M * |h| / 2`. -/
theorem abs_forwardDiff_sub_deriv_le {U : ℝ → ℝ} {t h M : ℝ} (hh : h ≠ 0)
    (hU : ContDiffOn ℝ 2 U (Set.Icc (t - |h|) (t + |h|)))
    (hM : ∀ s ∈ Set.Ioo (t - |h|) (t + |h|), |iteratedDeriv 2 U s| ≤ M) :
    |forwardDiff h U t - deriv U t| ≤ M * |h| / 2 := by
  have hx : t ≠ t + h := fun heq ↦ hh (by linarith)
  have hmem : Set.Icc (t - |h|) (t + |h|) ∈ 𝓝 t :=
    Icc_mem_nhds (by linarith [abs_pos.mpr hh]) (by linarith [abs_pos.mpr hh])
  have hUat : ContDiffAt ℝ 2 U t := hU.contDiffAt hmem
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx
    (hU.mono (uIcc_add_subset_Icc_abs t h) : ContDiffOn ℝ ((1 : ℕ) + 1) U (uIcc t (t + h)))
  have htay : taylorWithinEval U 1 (uIcc t (t + h)) t (t + h) = U t + h * deriv U t := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one,
      iteratedDerivWithin_uIcc_eq_iteratedDeriv hx hUat (by norm_num : 0 ≤ 2),
      iteratedDerivWithin_uIcc_eq_iteratedDeriv hx hUat (by norm_num : 1 ≤ 2),
      iteratedDeriv_zero, iteratedDeriv_one]
    simp [smul_eq_mul, add_sub_cancel_left]
  rw [htay, show (t + h - t) ^ (1 + 1) = h ^ 2 by ring,
    show ((1 + 1 : ℕ).factorial : ℝ) = 2 by norm_num] at hξ_eq
  have hdiff : forwardDiff h U t - deriv U t = iteratedDeriv 2 U ξ * h / 2 := by
    rw [forwardDiff_def]
    have hrem : U (t + h) - U t - h * deriv U t = iteratedDeriv 2 U ξ * h ^ 2 / 2 := by linarith
    field_simp [hh]; linarith
  rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hξ_bnd : |iteratedDeriv 2 U ξ| ≤ M := hM ξ (uIoo_add_subset_Ioo_abs hh hξ_mem)
  gcongr

/-- Global `C^2` `O(h)` consistency bound for `forwardDiff`:
`forwardDiff h U t - deriv U t = O(h)` as `h → 0`, `h ≠ 0`. -/
theorem forwardDiff_sub_isBigO {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (t : ℝ) :
    (fun h : ℝ ↦ forwardDiff h U t - deriv U t) =O[𝓝[≠] 0] (fun h : ℝ ↦ h) := by
  have hcont2 : Continuous (iteratedDeriv 2 U) :=
    ContDiff.continuous_iteratedDeriv 2 hU (by norm_num)
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith : t - 1 ≤ t + 1)) hcont2.continuousOn.abs
  set M : ℝ := |iteratedDeriv 2 U s₀|
  refine Asymptotics.isBigO_iff.mpr ⟨M / 2, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos),
    self_mem_nhdsWithin] with h hh_ball hh_ne
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh_ball
  have hsub : Set.Icc (t - |h|) (t + |h|) ⊆ Set.Icc (t - 1) (t + 1) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hle := abs_forwardDiff_sub_deriv_le hh_ne (hU.contDiffOn)
    fun s hs ↦ hs₀ (hsub (Set.Ioo_subset_Icc_self hs))
  simpa [Real.norm_eq_abs, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hle

/-- Second-order centered finite difference `(U (t - h) - 2 * U t + U (t + h)) / h ^ 2`.
At `h = 0`, real division totalizes this quantity to `0`. -/
def centeredSecondDiff (h : ℝ) (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  (U (t - h) - 2 * U t + U (t + h)) / h ^ 2

/-- Definitional expansion of `centeredSecondDiff`. -/
theorem centeredSecondDiff_def (h : ℝ) (U : ℝ → ℝ) (t : ℝ) :
    centeredSecondDiff h U t = (U (t - h) - 2 * U t + U (t + h)) / h ^ 2 := rfl

/-- Degenerate totalized-division behavior at `h = 0` for `centeredSecondDiff`. -/
theorem centeredSecondDiff_eq_zero_of_step_zero (U : ℝ → ℝ) (t : ℝ) :
    centeredSecondDiff 0 U t = 0 := by
  simp [centeredSecondDiff_def]

/-- Exact algebraic bridge between `centeredSecondDiff` and Layer 3's
`NumericalAnalysis.evenCenteredDiff 1`. -/
theorem centeredSecondDiff_eq_evenCenteredDiff_div_sq (h : ℝ) (U : ℝ → ℝ) (t : ℝ) :
    centeredSecondDiff h U t = NumericalAnalysis.evenCenteredDiff 1 h U t / h ^ 2 := by
  rw [centeredSecondDiff_def, NumericalAnalysis.evenCenteredDiff_one, two_nsmul]
  ring_nf

/-- Quantitative `C^4` truncation-error bound for `centeredSecondDiff` via Lagrange Taylor
remainder: `|centeredSecondDiff h U t - iteratedDeriv 2 U t| ≤ M * h ^ 2 / 12`. -/
theorem abs_centeredSecondDiff_sub_iteratedDeriv_le {U : ℝ → ℝ} {t h M : ℝ} (hh : h ≠ 0)
    (hU : ContDiffOn ℝ 4 U (Set.Icc (t - |h|) (t + |h|)))
    (hM : ∀ s ∈ Set.Ioo (t - |h|) (t + |h|), |iteratedDeriv 4 U s| ≤ M) :
    |centeredSecondDiff h U t - iteratedDeriv 2 U t| ≤ M * h ^ 2 / 12 := by
  have hx1 : t ≠ t + h := fun heq ↦ hh (by linarith)
  have hx2 : t ≠ t - h := fun heq ↦ hh (by linarith)
  have hmem : Set.Icc (t - |h|) (t + |h|) ∈ 𝓝 t :=
    Icc_mem_nhds (by linarith [abs_pos.mpr hh]) (by linarith [abs_pos.mpr hh])
  have hUat : ContDiffAt ℝ 4 U t := hU.contDiffAt hmem
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx1
    (hU.mono (uIcc_add_subset_Icc_abs t h) : ContDiffOn ℝ ((3 : ℕ) + 1) U (uIcc t (t + h)))
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx2
    (hU.mono (uIcc_sub_subset_Icc_abs t h) : ContDiffOn ℝ ((3 : ℕ) + 1) U (uIcc t (t - h)))
  have htay_sum : ∀ {x : ℝ} (hx : t ≠ x),
      taylorWithinEval U 3 (uIcc t x) t x =
        U t + (x - t) * iteratedDeriv 1 U t + ((x - t) ^ 2 / 2) * iteratedDeriv 2 U t +
          ((x - t) ^ 3 / 6) * iteratedDeriv 3 U t := fun {x} hx ↦ by
    rw [taylor_within_apply, show (3 + 1 : ℕ) = 4 by norm_num]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [iteratedDerivWithin_uIcc_eq_iteratedDeriv hx hUat (by norm_num : 0 ≤ 4),
      iteratedDerivWithin_uIcc_eq_iteratedDeriv hx hUat (by norm_num : 1 ≤ 4),
      iteratedDerivWithin_uIcc_eq_iteratedDeriv hx hUat (by norm_num : 2 ≤ 4),
      iteratedDerivWithin_uIcc_eq_iteratedDeriv hx hUat (by norm_num : 3 ≤ 4),
      iteratedDeriv_zero]
    norm_num [Nat.factorial]; ring
  rw [htay_sum hx1, show t + h - t = h by ring,
    show ((3 + 1 : ℕ).factorial : ℝ) = 24 by norm_num] at hξ₁_eq
  rw [htay_sum hx2, show t - h - t = -h by ring,
    show ((3 + 1 : ℕ).factorial : ℝ) = 24 by norm_num] at hξ₂_eq
  have hcomb : U (t - h) - 2 * U t + U (t + h) - h ^ 2 * iteratedDeriv 2 U t =
      (iteratedDeriv 4 U ξ₁ + iteratedDeriv 4 U ξ₂) * h ^ 4 / 24 := by
    have hrem1 : U (t + h) - (U t + h * iteratedDeriv 1 U t + h ^ 2 / 2 * iteratedDeriv 2 U t +
        h ^ 3 / 6 * iteratedDeriv 3 U t) = iteratedDeriv 4 U ξ₁ * h ^ 4 / 24 := by linarith
    have hrem2 : U (t - h) - (U t + -h * iteratedDeriv 1 U t + (-h) ^ 2 / 2 * iteratedDeriv 2 U t +
        (-h) ^ 3 / 6 * iteratedDeriv 3 U t) = iteratedDeriv 4 U ξ₂ * (-h) ^ 4 / 24 := by linarith
    linarith
  have hdiff : centeredSecondDiff h U t - iteratedDeriv 2 U t =
      (iteratedDeriv 4 U ξ₁ + iteratedDeriv 4 U ξ₂) * h ^ 2 / 24 := by
    rw [centeredSecondDiff_def]
    have hsq : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
    field_simp [hsq]; linarith
  rw [hdiff, abs_div, abs_mul, abs_sq, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  have hsum_bnd : |iteratedDeriv 4 U ξ₁ + iteratedDeriv 4 U ξ₂| ≤ 2 * M :=
    ((abs_add_le _ _).trans (add_le_add (hM ξ₁ (uIoo_add_subset_Ioo_abs hh hξ₁_mem))
      (hM ξ₂ (uIoo_sub_subset_Ioo_abs hh hξ₂_mem)))).trans_eq (two_mul M).symm
  calc |iteratedDeriv 4 U ξ₁ + iteratedDeriv 4 U ξ₂| * h ^ 2 / 24
      ≤ (2 * M) * h ^ 2 / 24 := by gcongr
    _ = M * h ^ 2 / 12 := by ring

/-- Second-order `O(h^2)` consistency of `centeredSecondDiff` for `C^4` functions. -/
theorem centeredSecondDiff_sub_iteratedDeriv_isBigO_sq {U : ℝ → ℝ} (hU : ContDiff ℝ 4 U)
    (t : ℝ) :
    (fun h : ℝ ↦ centeredSecondDiff h U t - iteratedDeriv 2 U t) =O[𝓝[≠] 0]
      (fun h : ℝ ↦ h ^ 2) := by
  have hcont4 : Continuous (iteratedDeriv 4 U) :=
    ContDiff.continuous_iteratedDeriv 4 hU (by norm_num)
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith : t - 1 ≤ t + 1)) hcont4.continuousOn.abs
  set M : ℝ := |iteratedDeriv 4 U s₀|
  refine Asymptotics.isBigO_iff.mpr ⟨M / 12, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos),
    self_mem_nhdsWithin] with h hh_ball hh_ne
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh_ball
  have hsub : Set.Icc (t - |h|) (t + |h|) ⊆ Set.Icc (t - 1) (t + 1) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hle := abs_centeredSecondDiff_sub_iteratedDeriv_le hh_ne (hU.contDiffOn)
    fun s hs ↦ hs₀ (hsub (Set.Ioo_subset_Icc_self hs))
  simpa [Real.norm_eq_abs, abs_sq, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hle

/-- First-order `O(h)` consistency of `centeredSecondDiff` for `C^4` functions. -/
theorem centeredSecondDiff_sub_iteratedDeriv_isBigO {U : ℝ → ℝ} (hU : ContDiff ℝ 4 U) (t : ℝ) :
    (fun h : ℝ ↦ centeredSecondDiff h U t - iteratedDeriv 2 U t) =O[𝓝[≠] 0]
      (fun h : ℝ ↦ h) := by
  have hsq_O : (fun h : ℝ ↦ h ^ 2) =O[𝓝[≠] 0] (fun h : ℝ ↦ h) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with h hh_ball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh_ball
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, sq]
    exact mul_le_of_le_one_left (abs_nonneg h) hh_ball.le
  exact (centeredSecondDiff_sub_iteratedDeriv_isBigO_sq hU t).trans hsq_O

/-- Fourth-order Taylor expansion of `centeredSecondDiff` for `C^6` functions via
`NumericalAnalysis.evenCenteredDiff_one_taylor_isBigO`. -/
theorem centeredSecondDiff_taylor_fourth_isBigO {U : ℝ → ℝ} (hU : ContDiff ℝ 6 U) (t : ℝ) :
    (fun h : ℝ ↦ centeredSecondDiff h U t -
      (iteratedDeriv 2 U t + (1 / 12 : ℝ) * iteratedDeriv 4 U t * h ^ 2)) =O[𝓝[≠] 0]
      (fun h : ℝ ↦ h ^ 4) := by
  have hev := (NumericalAnalysis.evenCenteredDiff_one_taylor_isBigO hU t).mono
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have hinv : (fun h : ℝ ↦ h ^ (-2 : ℤ)) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ (-2 : ℤ)) :=
    Asymptotics.isBigO_refl _ _
  refine (hinv.mul hev).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [centeredSecondDiff_eq_evenCenteredDiff_div_sq, zpow_neg, zpow_ofNat]
    field_simp [pow_ne_zero 2 hh]
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [zpow_neg, zpow_ofNat, show (6 : ℕ) = 2 + 4 by norm_num, pow_add]
    field_simp [pow_ne_zero 2 hh]

/-- Spatial operator `N(u)(x, t + Δt) = -β^2 U(x, t + Δt) + Δ_x U(·, t + Δt)(x) + f(x, t + Δt)`
of the semi-discrete telegraph scheme. -/
def telegraphSpatialOp (d : ℕ) (β : ℝ) (U f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t Δt : ℝ) : ℝ :=
  -(β ^ 2) * U x (t + Δt) + Δ (fun y ↦ U y (t + Δt)) x + f x (t + Δt)

/-- Definitional expansion of `telegraphSpatialOp`. -/
theorem telegraphSpatialOp_def (d : ℕ) (β : ℝ) (U f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t Δt : ℝ) :
    telegraphSpatialOp d β U f x t Δt =
      -(β ^ 2) * U x (t + Δt) + Δ (fun y ↦ U y (t + Δt)) x + f x (t + Δt) := rfl

/-- Semi-discrete time-stepping telegraph equation at `(x, t)` with step `Δt`. -/
def semidiscreteTelegraphEq (d : ℕ) (α β : ℝ)
    (U f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t Δt : ℝ) : Prop :=
  centeredSecondDiff Δt (U x) t + 2 * α * forwardDiff Δt (U x) t =
    telegraphSpatialOp d β U f x t Δt

/-- Characterization of `semidiscreteTelegraphEq`. -/
theorem semidiscreteTelegraphEq_iff (d : ℕ) (α β : ℝ)
    (U f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t Δt : ℝ) :
    semidiscreteTelegraphEq d α β U f x t Δt ↔
      centeredSecondDiff Δt (U x) t + 2 * α * forwardDiff Δt (U x) t =
        telegraphSpatialOp d β U f x t Δt := Iff.rfl

/-- Semi-discrete telegraph residual `Res(x, t + Δt)` obtained by clearing denominators by `Δt^2`.
-/
def semidiscreteResidual (d : ℕ) (α β : ℝ)
    (U f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t Δt : ℝ) : ℝ :=
  (1 + 2 * α * Δt) * U x (t + Δt) - 2 * (1 + α * Δt) * U x t + U x (t - Δt) -
    Δt ^ 2 * telegraphSpatialOp d β U f x t Δt

/-- Definitional expansion of `semidiscreteResidual`. -/
theorem semidiscreteResidual_def (d : ℕ) (α β : ℝ)
    (U f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t Δt : ℝ) :
    semidiscreteResidual d α β U f x t Δt =
      (1 + 2 * α * Δt) * U x (t + Δt) - 2 * (1 + α * Δt) * U x t + U x (t - Δt) -
        Δt ^ 2 * telegraphSpatialOp d β U f x t Δt := rfl

/-- Exact scaling identity relating `semidiscreteResidual` to the difference between the
time-difference telegraph operator and `telegraphSpatialOp` when `Δt ≠ 0`. -/
theorem semidiscreteResidual_eq_mul_sq (d : ℕ) (α β : ℝ)
    (U f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) {Δt : ℝ} (hΔt : Δt ≠ 0) :
    semidiscreteResidual d α β U f x t Δt =
      Δt ^ 2 * (centeredSecondDiff Δt (U x) t + 2 * α * forwardDiff Δt (U x) t -
        telegraphSpatialOp d β U f x t Δt) := by
  rw [semidiscreteResidual_def, centeredSecondDiff_def, forwardDiff_def]
  field_simp [hΔt]; ring

/-- For `Δt ≠ 0`, `semidiscreteResidual` vanishes if and only if the semi-discrete telegraph
equation `semidiscreteTelegraphEq` holds. -/
@[simp, grind =]
theorem semidiscreteResidual_eq_zero_iff (d : ℕ) (α β : ℝ)
    (U f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) {Δt : ℝ} (hΔt : Δt ≠ 0) :
    semidiscreteResidual d α β U f x t Δt = 0 ↔
      semidiscreteTelegraphEq d α β U f x t Δt := by
  rw [semidiscreteResidual_eq_mul_sq d α β U f x t hΔt, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 hΔt), sub_eq_zero, semidiscreteTelegraphEq_iff]

/-- Consistency of the semi-discrete residual with `telegraphResidual` as `Δt → 0`, `Δt ≠ 0`. -/
theorem tendsto_semidiscreteResidual_div_sq (d : ℕ) (α β : ℝ)
    (U f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hUt : ContDiff ℝ 4 (U x)) (hf : ContinuousAt (f x) t)
    (hLap : Tendsto (fun Δt : ℝ ↦ Δ (fun y ↦ U y (t + Δt)) x) (𝓝 0)
      (𝓝 (Δ (fun y ↦ U y t) x))) :
    Tendsto (fun Δt : ℝ ↦ semidiscreteResidual d α β U f x t Δt / Δt ^ 2)
      (𝓝[≠] 0) (𝓝 (telegraphResidual d α β U f x t)) := by
  have h1 : Tendsto (fun Δt : ℝ ↦ forwardDiff Δt (U x) t) (𝓝[≠] 0)
      (𝓝 (iteratedDeriv 1 (U x) t)) := by
    rw [iteratedDeriv_one]
    exact forwardDiff_sub_tendsto ((hUt.differentiable (by norm_num)).differentiableAt.hasDerivAt)
  have h2 : Tendsto (fun Δt : ℝ ↦ centeredSecondDiff Δt (U x) t) (𝓝[≠] 0)
      (𝓝 (iteratedDeriv 2 (U x) t)) := by
    have hlo : (fun Δt : ℝ ↦ centeredSecondDiff Δt (U x) t - iteratedDeriv 2 (U x) t)
        =o[𝓝[≠] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
      refine (centeredSecondDiff_sub_iteratedDeriv_isBigO hUt t).trans_isLittleO ?_
      rw [Asymptotics.isLittleO_one_iff]
      exact tendsto_id.mono_left nhdsWithin_le_nhds
    rw [Asymptotics.isLittleO_one_iff, tendsto_sub_nhds_zero_iff] at hlo
    exact hlo
  have htshift : Tendsto (fun Δt : ℝ ↦ t + Δt) (𝓝[≠] 0) (𝓝 t) :=
    ((continuous_const_add t).tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by simp)
  have hsp : Tendsto (fun Δt : ℝ ↦ telegraphSpatialOp d β U f x t Δt) (𝓝[≠] 0)
      (𝓝 (-(β ^ 2) * U x t + Δ (fun y ↦ U y t) x + f x t)) := by
    simp_rw [telegraphSpatialOp_def]
    exact ((tendsto_const_nhds.mul ((hUt.continuous.continuousAt.tendsto).comp htshift)).add
      (hLap.mono_left nhdsWithin_le_nhds)).add (hf.tendsto.comp htshift)
  have hcomb : Tendsto (fun Δt : ℝ ↦ centeredSecondDiff Δt (U x) t +
        2 * α * forwardDiff Δt (U x) t - telegraphSpatialOp d β U f x t Δt)
      (𝓝[≠] 0) (𝓝 (telegraphResidual d α β U f x t)) := by
    have hlim : iteratedDeriv 2 (U x) t + 2 * α * iteratedDeriv 1 (U x) t -
        (-(β ^ 2) * U x t + Δ (fun y ↦ U y t) x + f x t) =
        telegraphResidual d α β U f x t := by rw [telegraphResidual_def]; ring
    rw [← hlim]
    exact (h2.add (tendsto_const_nhds.mul h1)).sub hsp
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δt (hΔt : Δt ≠ 0)
  rw [semidiscreteResidual_eq_mul_sq d α β U f x t hΔt, mul_div_cancel_left₀ _ (pow_ne_zero 2 hΔt)]

/-- Joint `C^2` regularity in `(x, t)` implies continuity of `Δ_x U(·, s)(x)` in time `s`. -/
theorem continuous_laplacian_in_time {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hU : ContDiff ℝ 2 (Function.uncurry U)) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun s : ℝ ↦ Δ (fun y ↦ U y s) x) := by
  let inl : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ :=
    ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ
  have h2U : Continuous (fderiv ℝ (fderiv ℝ (Function.uncurry U))) :=
    (hU.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hcomp_deriv : ∀ s : ℝ, ∀ v w : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fderiv ℝ (fun y ↦ U y s)) x v w =
        fderiv ℝ (fderiv ℝ (Function.uncurry U)) (x, s) (inl v) (inl w) := by
    intro s v w
    have hf1 : (fun y ↦ fderiv ℝ (fun z ↦ U z s) y) =
        fun y ↦ (fderiv ℝ (Function.uncurry U) (y, s)).comp inl := by
      ext y z
      have hcd : HasFDerivAt (Function.uncurry U) (fderiv ℝ (Function.uncurry U) (y, s))
          ((fun p : EuclideanSpace ℝ (Fin d) ↦ (p, s)) y) :=
        ((hU.differentiable (by norm_num)).differentiableAt (x := (y, s))).hasFDerivAt
      have hinl : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) ↦ (p, s)) inl y :=
        (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
      change fderiv ℝ (Function.uncurry U ∘ fun p ↦ (p, s)) y z = _
      rw [(hcd.comp y hinl).fderiv]
    have hcd2 : HasFDerivAt (fderiv ℝ (Function.uncurry U))
        (fderiv ℝ (fderiv ℝ (Function.uncurry U)) (x, s))
        ((fun p : EuclideanSpace ℝ (Fin d) ↦ (p, s)) x) :=
      (((hU.fderiv_right (m := 1) (by norm_num)).differentiable
        (by norm_num)).differentiableAt (x := (x, s))).hasFDerivAt
    have hinlx : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) ↦ (p, s)) inl x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)
    have hf2 : HasFDerivAt (fun y ↦ fderiv ℝ (fun z ↦ U z s) y)
        ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d) × ℝ) ℝ).flip inl |>.comp
          ((fderiv ℝ (fderiv ℝ (Function.uncurry U)) (x, s)).comp inl)) x := by
      rw [hf1]
      exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d) × ℝ) ℝ).flip inl |>.hasFDerivAt.comp x (hcd2.comp x hinlx)
    rw [hf2.fderiv]; rfl
  have heq : (fun s : ℝ ↦ Δ (fun y ↦ U y s) x) = fun s ↦
      ∑ i : Fin d, fderiv ℝ (fderiv ℝ (Function.uncurry U)) (x, s)
        (inl (EuclideanSpace.basisFun (Fin d) ℝ i))
        (inl (EuclideanSpace.basisFun (Fin d) ℝ i)) := by
    ext s
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin d) ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hcomp_deriv s]
  rw [heq]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  let eᵢ := inl (EuclideanSpace.basisFun (Fin d) ℝ i)
  have h1 : Continuous (fun s : ℝ ↦ fderiv ℝ (fderiv ℝ (Function.uncurry U)) (x, s) eᵢ) :=
    (ContinuousLinearMap.apply ℝ _ eᵢ).continuous.comp
      (h2U.comp (continuous_const.prodMk continuous_id))
  exact (ContinuousLinearMap.apply ℝ ℝ eᵢ).continuous.comp h1

/-- Consistency corollary of `tendsto_semidiscreteResidual_div_sq` assuming joint `C^2`
regularity in `(x, t)` together with `C^4` regularity in time `t`. -/
theorem tendsto_semidiscreteResidual_div_sq_of_joint_contDiff (d : ℕ) (α β : ℝ)
    (U f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hUt : ContDiff ℝ 4 (U x)) (hU_joint : ContDiff ℝ 2 (Function.uncurry U))
    (hf : ContinuousAt (f x) t) :
    Tendsto (fun Δt : ℝ ↦ semidiscreteResidual d α β U f x t Δt / Δt ^ 2)
      (𝓝[≠] 0) (𝓝 (telegraphResidual d α β U f x t)) := by
  refine tendsto_semidiscreteResidual_div_sq d α β U f x t hUt hf ?_
  have hcont : Continuous (fun Δt : ℝ ↦ Δ (fun y ↦ U y (t + Δt)) x) :=
    (continuous_laplacian_in_time hU_joint x).comp (continuous_const_add t)
  simpa using hcont.tendsto 0

/-- Spatial operator evaluated on a candidate next-time-step profile `uHat : ℝ^d → ℝ`. -/
def stepSpatialOp (d : ℕ) (β : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (t Δt : ℝ) (uHat : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(β ^ 2) * uHat x + Δ uHat x + f x (t + Δt)

/-- Definitional expansion of `stepSpatialOp`. -/
theorem stepSpatialOp_def (d : ℕ) (β : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (t Δt : ℝ) (uHat : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stepSpatialOp d β f t Δt uHat x = -(β ^ 2) * uHat x + Δ uHat x + f x (t + Δt) := rfl

/-- Time-step residual operator `Res(x, t + Δt)` evaluated on a candidate next-time-step output
`uHat` given previous-step spatial profiles `u₁` (at `t - Δt`) and `u₂` (at `t`). -/
def stepResidual (d : ℕ) (α β : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t Δt : ℝ)
    (uHat : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + 2 * α * Δt) * uHat x - 2 * (1 + α * Δt) * u₂ x + u₁ x -
    Δt ^ 2 * stepSpatialOp d β f t Δt uHat x

/-- Definitional expansion of `stepResidual`. -/
theorem stepResidual_def (d : ℕ) (α β : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t Δt : ℝ)
    (uHat : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stepResidual d α β u₁ u₂ f t Δt uHat x =
      (1 + 2 * α * Δt) * uHat x - 2 * (1 + α * Δt) * u₂ x + u₁ x -
        Δt ^ 2 * stepSpatialOp d β f t Δt uHat x := rfl

/-- Exact bridge expressing `stepResidual` as a Layer 3 `NeuralNetwork.physicsResidual`. -/
theorem stepResidual_eq_physicsResidual (d : ℕ) (α β : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (t Δt : ℝ) (uHat : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stepResidual d α β u₁ u₂ f t Δt uHat x =
      NeuralNetwork.physicsResidual (stepResidual d α β u₁ u₂ f t Δt) (fun _ ↦ 0) uHat x := by
  rw [NeuralNetwork.physicsResidual_def, sub_zero]

/-- Exact bridge identifying `stepResidual` with `semidiscreteResidual` when `U` matches `u₁`,
`u₂`, and `uHat` at times `t - Δt`, `t`, and `t + Δt`. -/
theorem stepResidual_eq_semidiscreteResidual (d : ℕ) (α β : ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (u₁ u₂ uHat : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t Δt : ℝ)
    (h₁ : ∀ y, U y (t - Δt) = u₁ y) (h₂ : ∀ y, U y t = u₂ y) (h₃ : ∀ y, U y (t + Δt) = uHat y)
    (x : EuclideanSpace ℝ (Fin d)) :
    stepResidual d α β u₁ u₂ f t Δt uHat x = semidiscreteResidual d α β U f x t Δt := by
  have hfun : (fun y ↦ U y (t + Δt)) = uHat := funext h₃
  rw [stepResidual_def, stepSpatialOp_def, semidiscreteResidual_def, telegraphSpatialOp_def,
    h₁ x, h₂ x, h₃ x, hfun]

end FiniteDifferences

/-! ### 2. Semi-Discrete Behavior on Examples 1–4 -/

section ExampleSemidiscrete

private lemma ex1_laplacian_eq (x : EuclideanSpace ℝ (Fin 1)) (s : ℝ) :
    Δ (fun y ↦ ex1Exact y s) x = Real.exp (x 0 - s) := by
  rw [laplacian_finOne_eq_iteratedDeriv_coord]
  have hfun : (fun r : ℝ ↦ ex1Exact (WithLp.toLp 2 ![r]) s) = fun r ↦ Real.exp (r - s) := by
    funext r; simp [ex1Exact_def]
  have h1 : iteratedDeriv 1 (fun r : ℝ ↦ Real.exp (r - s)) = fun r ↦ Real.exp (r - s) := by
    funext r; rw [iteratedDeriv_one]; simp
  rw [hfun, iteratedDeriv_succ, h1]; simp

private lemma ex4_laplacian_eq (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    Δ (fun y ↦ ex4Exact y s) x = -2 * Real.cos s * Real.sin (x 0) * Real.sin (x 1) := by
  have hcd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ex4Exact y s) x :=
    ((contDiff_ex4Exact_space s).of_le le_top).contDiffAt
  rw [laplacian_finTwo_eq_iteratedDeriv_coord hcd]
  have h0 : (fun r : ℝ ↦ ex4Exact (WithLp.toLp 2 ![r, x 1]) s) =
      fun r ↦ (Real.cos s * Real.sin (x 1)) * Real.sin r := by
    funext r; simp [ex4Exact_def]; ring
  have h1 : (fun r : ℝ ↦ ex4Exact (WithLp.toLp 2 ![x 0, r]) s) =
      fun r ↦ (Real.cos s * Real.sin (x 0)) * Real.sin r := by
    funext r; simp [ex4Exact_def]
  have hsin2 : ∀ c r : ℝ, iteratedDeriv 2 (fun u : ℝ ↦ c * Real.sin u) r = -(c * Real.sin r) :=
    fun c r ↦ by
      have hd1 : iteratedDeriv 1 (fun u : ℝ ↦ c * Real.sin u) = fun u ↦ c * Real.cos u := by
        funext u; rw [iteratedDeriv_one]; exact ((Real.hasDerivAt_sin u).const_mul c).deriv
      rw [iteratedDeriv_succ, hd1]; simp [mul_neg]
  rw [h0, h1, hsin2, hsin2]; ring

/-- Consistency of the semi-discrete residual for Example 1 (`u(x, t) = exp(x - t)`). -/
theorem ex1Exact_semidiscreteResidual_tendsto (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    Tendsto (fun Δt : ℝ ↦
        semidiscreteResidual 1 (1 / 2) 1 ex1Exact (fun _ _ ↦ 0) x t Δt / Δt ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
  have hlim := tendsto_semidiscreteResidual_div_sq 1 (1 / 2) 1 ex1Exact (fun _ _ ↦ 0) x t
    ((contDiff_ex1Exact_time x).of_le le_top) continuousAt_const ?_
  · rwa [ex1Exact_residual_eq_zero] at hlim
  · simp_rw [ex1_laplacian_eq]
    have hc : Continuous (fun Δt : ℝ ↦ Real.exp (x 0 - (t + Δt))) :=
      Real.continuous_exp.comp (continuous_const.sub (continuous_const_add t))
    simpa using hc.tendsto 0

/-- First-order `O(Δt)` semi-discrete truncation error for Example 1 (`u(x, t) = exp(x - t)`). -/
theorem ex1Exact_semidiscreteResidual_isBigO (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    (fun Δt : ℝ ↦ semidiscreteResidual 1 (1 / 2) 1 ex1Exact (fun _ _ ↦ 0) x t Δt / Δt ^ 2)
      =O[𝓝[≠] 0] (fun Δt : ℝ ↦ Δt) := by
  have hU4 : ContDiff ℝ 4 (ex1Exact x) := (contDiff_ex1Exact_time x).of_le le_top
  have hU2 : ContDiff ℝ 2 (ex1Exact x) := (contDiff_ex1Exact_time x).of_le le_top
  have hsum := (centeredSecondDiff_sub_iteratedDeriv_isBigO hU4 t).add
    (forwardDiff_sub_isBigO hU2 t)
  refine hsum.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with Δt (hΔt : Δt ≠ 0)
  rw [semidiscreteResidual_eq_mul_sq _ _ _ _ _ _ _ hΔt,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hΔt), telegraphSpatialOp_def, ex1_laplacian_eq,
    ex1Exact_def]
  have hres := ex1Exact_residual_eq_zero x t
  rw [telegraphResidual_def, ex1_laplacian_eq, ex1Exact_def, iteratedDeriv_one] at hres
  linear_combination -hres

/-- Exact vanishing of `semidiscreteResidual` for Example 2 (`u(x, t) = x^2 + t`, `α = 1/2`,
`β = 1`) for every spatial point `x`, time `t`, and step `Δt`. -/
theorem ex2Exact_semidiscreteResidual_eq_zero (x : EuclideanSpace ℝ (Fin 1)) (t Δt : ℝ) :
    semidiscreteResidual 1 (1 / 2) 1 ex2Exact ex2RHS x t Δt = 0 := by
  rw [semidiscreteResidual_def, telegraphSpatialOp_def, laplacian_finOne_eq_iteratedDeriv_coord]
  have hfun : (fun r : ℝ ↦ ex2Exact (WithLp.toLp 2 ![r]) (t + Δt)) =
      fun r ↦ r ^ 2 + (t + Δt) := by funext r; simp [ex2Exact_def]
  have h1 : iteratedDeriv 1 (fun r : ℝ ↦ r ^ 2 + (t + Δt)) = fun r ↦ 2 * r := by
    funext r; rw [iteratedDeriv_one]; simp
  have h2 : iteratedDeriv 2 (fun r : ℝ ↦ r ^ 2 + (t + Δt)) (x 0) = 2 := by
    rw [iteratedDeriv_succ, h1, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
  rw [hfun, h2, ex2Exact_def, ex2Exact_def, ex2Exact_def, ex2RHS_def]
  ring

/-- Exact vanishing of `semidiscreteResidual` for Example 3 (`u(x₁, x₂, t) = x₁^2 + x₂^2 + t`,
`α = 1`, `β = 1`) for every spatial point `x`, time `t`, and step `Δt`. -/
theorem ex3Exact_semidiscreteResidual_eq_zero (x : EuclideanSpace ℝ (Fin 2)) (t Δt : ℝ) :
    semidiscreteResidual 2 1 1 ex3Exact ex3RHS x t Δt = 0 := by
  have hcd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ex3Exact y (t + Δt)) x :=
    ((contDiff_ex3Exact_space (t + Δt)).of_le le_top).contDiffAt
  rw [semidiscreteResidual_def, telegraphSpatialOp_def, laplacian_finTwo_eq_iteratedDeriv_coord hcd]
  have h0 : (fun r : ℝ ↦ ex3Exact (WithLp.toLp 2 ![r, x 1]) (t + Δt)) =
      fun r ↦ r ^ 2 + ((x 1) ^ 2 + (t + Δt)) := by funext r; simp [ex3Exact_def, add_assoc]
  have h1 : (fun r : ℝ ↦ ex3Exact (WithLp.toLp 2 ![x 0, r]) (t + Δt)) =
      fun r ↦ r ^ 2 + ((x 0) ^ 2 + (t + Δt)) := by funext r; simp [ex3Exact_def]; ring
  have hd2 : ∀ c r : ℝ, iteratedDeriv 2 (fun s : ℝ ↦ s ^ 2 + c) r = 2 := fun c r ↦ by
    have hd1 : iteratedDeriv 1 (fun s : ℝ ↦ s ^ 2 + c) = fun s ↦ 2 * s := by
      funext s; rw [iteratedDeriv_one]; simp
    rw [iteratedDeriv_succ, hd1, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
  rw [h0, h1, hd2, hd2, ex3Exact_def, ex3Exact_def, ex3Exact_def, ex3RHS_def]
  ring

/-- Consistency of the semi-discrete residual for Example 4 (`u = cos(t) sin(x₁) sin(x₂)`). -/
theorem ex4Exact_semidiscreteResidual_tendsto (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Tendsto (fun Δt : ℝ ↦
        semidiscreteResidual 2 1 1 ex4Exact ex4RHS x t Δt / Δt ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
  have hf_cont : Continuous (ex4RHS x) := by
    have heq : ex4RHS x = fun s ↦ 2 * Real.sin (x 0) * Real.sin (x 1) * (Real.cos s - Real.sin s) :=
      funext (ex4RHS_def x)
    rw [heq]
    exact continuous_const.mul (Real.continuous_cos.sub Real.continuous_sin)
  have hlim := tendsto_semidiscreteResidual_div_sq 2 1 1 ex4Exact ex4RHS x t
    ((contDiff_ex4Exact_time x).of_le le_top) hf_cont.continuousAt ?_
  · rwa [ex4Exact_residual_eq_zero] at hlim
  · simp_rw [ex4_laplacian_eq]
    have hc : Continuous (fun Δt : ℝ ↦
        -2 * Real.cos (t + Δt) * Real.sin (x 0) * Real.sin (x 1)) :=
      ((continuous_const.mul (Real.continuous_cos.comp
        (continuous_const_add t))).mul continuous_const).mul continuous_const
    simpa using hc.tendsto 0

/-- First-order `O(Δt)` semi-discrete truncation error for Example 4. -/
theorem ex4Exact_semidiscreteResidual_isBigO (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (fun Δt : ℝ ↦ semidiscreteResidual 2 1 1 ex4Exact ex4RHS x t Δt / Δt ^ 2)
      =O[𝓝[≠] 0] (fun Δt : ℝ ↦ Δt) := by
  have hU4 : ContDiff ℝ 4 (ex4Exact x) := (contDiff_ex4Exact_time x).of_le le_top
  have hU2 : ContDiff ℝ 2 (ex4Exact x) := (contDiff_ex4Exact_time x).of_le le_top
  set g : ℝ → ℝ := fun s ↦
    -3 * Real.cos s * Real.sin (x 0) * Real.sin (x 1) +
      2 * Real.sin (x 0) * Real.sin (x 1) * (Real.cos s - Real.sin s)
  have hg_cd : ContDiff ℝ 1 (fun Δt : ℝ ↦ g (t + Δt)) := by
    have hc : ContDiff ℝ 1 g :=
      (((contDiff_const.mul Real.contDiff_cos).mul contDiff_const).mul contDiff_const).add
        (contDiff_const.mul (Real.contDiff_cos.sub Real.contDiff_sin))
    exact hc.comp (contDiff_const.add contDiff_id)
  have hg_diff : DifferentiableAt ℝ (fun Δt : ℝ ↦ g (t + Δt)) 0 :=
    (hg_cd.differentiable (by norm_num)).differentiableAt
  have hg_O : (fun Δt : ℝ ↦ g (t + Δt) - g t) =O[𝓝[≠] 0] (fun Δt : ℝ ↦ Δt) := by
    have hlo : (fun Δt : ℝ ↦ g (t + Δt) - g t -
        deriv (fun r ↦ g (t + r)) 0 * Δt) =o[𝓝 0] (fun Δt : ℝ ↦ Δt) :=
      hg_diff.hasDerivAt.isLittleO.congr
        (fun Δt ↦ by simp only [smul_eq_mul, add_zero, sub_zero]; ring)
        (fun Δt ↦ by simp only [sub_zero])
    have hlin : (fun Δt : ℝ ↦ deriv (fun r ↦ g (t + r)) 0 * Δt) =O[𝓝 0] (fun Δt : ℝ ↦ Δt) :=
      (Asymptotics.isBigO_refl _ _).const_mul_left _
    exact ((hlo.isBigO.add hlin).mono nhdsWithin_le_nhds).congr'
      (Eventually.of_forall fun Δt ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  have hcomb := ((centeredSecondDiff_sub_iteratedDeriv_isBigO hU4 t).add
    ((forwardDiff_sub_isBigO hU2 t).const_mul_left (2 : ℝ))).sub hg_O
  refine hcomb.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with Δt (hΔt : Δt ≠ 0)
  rw [semidiscreteResidual_eq_mul_sq _ _ _ _ _ _ _ hΔt,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hΔt), telegraphSpatialOp_def, ex4_laplacian_eq,
    ex4Exact_def, ex4RHS_def]
  have hres := ex4Exact_residual_eq_zero x t
  rw [telegraphResidual_def, ex4_laplacian_eq, ex4Exact_def, ex4RHS_def, iteratedDeriv_one] at hres
  dsimp only [g]; linear_combination -hres

end ExampleSemidiscrete

/-! ### 3. JDNN Architecture and Loss Functionals -/

section JDNNArchitecture

/-- Componentwise min-max input normalization `x ↦ 2 (x - xMin) / (xMax - xMin) - 1`. -/
def minMaxNormalize {d : ℕ} (xMin xMax : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  fun i ↦ 2 * (x i - xMin i) / (xMax i - xMin i) - 1

/-- Definitional expansion of `minMaxNormalize`. -/
theorem minMaxNormalize_def {d : ℕ} (xMin xMax : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    minMaxNormalize xMin xMax x = fun i ↦ 2 * (x i - xMin i) / (xMax i - xMin i) - 1 := rfl

/-- Coordinate evaluation lemma for `minMaxNormalize`. -/
@[simp, grind =]
theorem minMaxNormalize_apply {d : ℕ} (xMin xMax : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    minMaxNormalize xMin xMax x i = 2 * (x i - xMin i) / (xMax i - xMin i) - 1 := rfl

/-- When `xMin i < xMax i` and `x i ∈ [xMin i, xMax i]`, `minMaxNormalize xMin xMax x i` lies in
`[-1, 1]`. -/
theorem minMaxNormalize_mem_Icc {d : ℕ} {xMin xMax : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {i : Fin d} (hord : xMin i < xMax i) (hx : x i ∈ Set.Icc (xMin i) (xMax i)) :
    minMaxNormalize xMin xMax x i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [minMaxNormalize_apply, Set.mem_Icc]
  have hden : 0 < xMax i - xMin i := sub_pos.mpr hord
  have h1 : 0 ≤ 2 * (x i - xMin i) / (xMax i - xMin i) :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.1)) hden.le
  have h2 : 2 * (x i - xMin i) / (xMax i - xMin i) ≤ 2 := by
    rw [div_le_iff₀ hden]; linarith [hx.2]
  exact ⟨by linarith, by linarith⟩

/-- At the lower bound `x i = xMin i`, normalization evaluates to `-1`. -/
theorem minMaxNormalize_eq_neg_one_of_eq_min {d : ℕ} {xMin xMax : Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {i : Fin d} (hx : x i = xMin i) :
    minMaxNormalize xMin xMax x i = -1 := by
  simp [minMaxNormalize_apply, hx]

/-- At the upper bound `x i = xMax i` (with `xMin i < xMax i`), normalization evaluates to `1`. -/
theorem minMaxNormalize_eq_one_of_eq_max {d : ℕ} {xMin xMax : Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {i : Fin d} (hord : xMin i < xMax i) (hx : x i = xMax i) :
    minMaxNormalize xMin xMax x i = 1 := by
  rw [minMaxNormalize_apply, hx, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hord.ne')]
  norm_num

/-- `minMaxNormalize xMin xMax` is `ContDiff ℝ k` for every regularity order `k`. -/
theorem contDiff_minMaxNormalize {d : ℕ} (xMin xMax : Fin d → ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (minMaxNormalize xMin xMax) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  change ContDiff ℝ k fun x : EuclideanSpace ℝ (Fin d) ↦
    2 * (x i - xMin i) / (xMax i - xMin i) - 1
  exact ((contDiff_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const)).div_const _).sub
    contDiff_const

/-- Coordinatewise orthogonal Jacobi activation layer mapping `z ↦ (J_{n_i}^{α, β}(z_i))_i`. -/
def jacobiActLayer (α β : ℝ) {J : ℕ} (degrees : Fin J → ℕ) (z : Fin J → ℝ) : Fin J → ℝ :=
  fun i ↦ (Polynomial.jacobiPoly ℝ α β (degrees i)).eval (z i)

/-- Definitional expansion of `jacobiActLayer`. -/
theorem jacobiActLayer_def (α β : ℝ) {J : ℕ} (degrees : Fin J → ℕ) (z : Fin J → ℝ) :
    jacobiActLayer α β degrees z =
      fun i ↦ (Polynomial.jacobiPoly ℝ α β (degrees i)).eval (z i) := rfl

/-- Coordinate evaluation lemma for `jacobiActLayer`. -/
@[simp, grind =]
theorem jacobiActLayer_apply (α β : ℝ) {J : ℕ} (degrees : Fin J → ℕ)
    (z : Fin J → ℝ) (i : Fin J) :
    jacobiActLayer α β degrees z i = (Polynomial.jacobiPoly ℝ α β (degrees i)).eval (z i) := rfl

/-- Every Jacobi polynomial activation layer `jacobiActLayer α β degrees` is `ContDiff ℝ k`. -/
theorem contDiff_jacobiActLayer (α β : ℝ) {J : ℕ} (degrees : Fin J → ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (jacobiActLayer α β degrees) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  change ContDiff ℝ k fun z : Fin J → ℝ ↦
    (Polynomial.jacobiPoly ℝ α β (degrees i)).aeval (z i)
  exact (Polynomial.contDiff_aeval (Polynomial.jacobiPoly ℝ α β (degrees i)) k).comp
    (contDiff_apply ℝ (fun _ : Fin J ↦ ℝ) i)

/-- Jacobi Deep Neural Network (JDNN) architecture with input dimension `inDim`, orthogonal Jacobi
layer width `jacobiWidth`, and output dimension `outDim`. -/
structure JDNN (inDim jacobiWidth outDim : ℕ) where
  /-- Componentwise lower input bounds for min-max normalization. -/
  xMin : Fin inDim → ℝ
  /-- Componentwise upper input bounds for min-max normalization. -/
  xMax : Fin inDim → ℝ
  /-- First Jacobi polynomial parameter `α`. -/
  alpha : ℝ
  /-- Second Jacobi polynomial parameter `β`. -/
  beta : ℝ
  /-- Polynomial degrees `[n_1, ..., n_J]` of the Jacobi hidden-layer neurons. -/
  jacobiDegrees : Fin jacobiWidth → ℕ
  /-- First affine layer `(W^(1), b^(1))` feeding the orthogonal Jacobi activation layer. -/
  firstLayer : NeuralNetwork.AffineLayer inDim jacobiWidth
  /-- Tail feedforward chain `(W^(2), b^(2)), ..., (W^(n), b^(n))` with `tanh` hidden layers and
  linear output layer. -/
  tailNetwork : NeuralNetwork.ANNChain jacobiWidth outDim

namespace JDNN

/-- Input normalization layer `H_0` of a `JDNN`. -/
def inputLayer {d J m : ℕ} (net : JDNN d J m) (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  minMaxNormalize net.xMin net.xMax x

/-- Definitional expansion of `JDNN.inputLayer`. -/
theorem inputLayer_def {d J m : ℕ} (net : JDNN d J m) (x : EuclideanSpace ℝ (Fin d)) :
    net.inputLayer x = minMaxNormalize net.xMin net.xMax x := rfl

/-- First hidden (orthogonal Jacobi) layer `H_1` of a `JDNN`. -/
def orthoLayer {d J m : ℕ} (net : JDNN d J m) (x : EuclideanSpace ℝ (Fin d)) : Fin J → ℝ :=
  jacobiActLayer net.alpha net.beta net.jacobiDegrees (net.firstLayer.eval (net.inputLayer x))

/-- Definitional expansion of `JDNN.orthoLayer`. -/
theorem orthoLayer_def {d J m : ℕ} (net : JDNN d J m) (x : EuclideanSpace ℝ (Fin d)) :
    net.orthoLayer x = jacobiActLayer net.alpha net.beta net.jacobiDegrees
      (net.firstLayer.eval (net.inputLayer x)) := rfl

/-- Full vector-valued realization `EuclideanSpace ℝ (Fin d) → Fin m → ℝ` of a `JDNN`. -/
def eval {d J m : ℕ} (net : JDNN d J m) (x : EuclideanSpace ℝ (Fin d)) : Fin m → ℝ :=
  net.tailNetwork.realize Real.tanh (net.orthoLayer x)

/-- Definitional expansion of `JDNN.eval`. -/
theorem eval_def {d J m : ℕ} (net : JDNN d J m) (x : EuclideanSpace ℝ (Fin d)) :
    net.eval x = net.tailNetwork.realize Real.tanh (net.orthoLayer x) := rfl

/-- Scalar-valued realization `EuclideanSpace ℝ (Fin d) → ℝ` of a single-output `JDNN`. -/
def evalScalar {d J : ℕ} (net : JDNN d J 1) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  net.eval x 0

/-- Definitional expansion of `JDNN.evalScalar`. -/
theorem evalScalar_def {d J : ℕ} (net : JDNN d J 1) (x : EuclideanSpace ℝ (Fin d)) :
    net.evalScalar x = net.eval x 0 := rfl

/-- Layer dimension tuple `[I, J, F_1, ..., F_n]` of a `JDNN`. -/
def layerDims {d J m : ℕ} (net : JDNN d J m) : List ℕ := d :: net.tailNetwork.dims

/-- Definitional expansion of `JDNN.layerDims`. -/
theorem layerDims_def {d J m : ℕ} (net : JDNN d J m) :
    net.layerDims = d :: net.tailNetwork.dims := rfl

/-- Total trainable affine parameter count of a `JDNN`. -/
def paramCount {d J m : ℕ} (net : JDNN d J m) : ℕ :=
  net.firstLayer.paramCount + net.tailNetwork.paramCount

/-- Definitional expansion of `JDNN.paramCount`. -/
theorem paramCount_def {d J m : ℕ} (net : JDNN d J m) :
    net.paramCount = net.firstLayer.paramCount + net.tailNetwork.paramCount := rfl

/-- Companion `Simple DNN` (`NeuralNetwork.ANN`) keeping the exact same affine layers and
dimension tuple `[I, J, F_1, ..., F_n]` while replacing the layer-1 Jacobi activation with `tanh`.
-/
def toSimpleANN {d J m : ℕ} (net : JDNN d J m) : NeuralNetwork.ANN :=
  ⟨d, m, NeuralNetwork.ANNChain.cons net.firstLayer net.tailNetwork⟩

/-- Definitional expansion of `JDNN.toSimpleANN`. -/
theorem toSimpleANN_def {d J m : ℕ} (net : JDNN d J m) :
    net.toSimpleANN = ⟨d, m, NeuralNetwork.ANNChain.cons net.firstLayer net.tailNetwork⟩ := rfl

/-- The companion `Simple DNN` has the exact same layer dimension tuple as `net`. -/
@[simp]
theorem toSimpleANN_dims {d J m : ℕ} (net : JDNN d J m) :
    net.toSimpleANN.dims = net.layerDims := by
  rw [toSimpleANN_def, NeuralNetwork.ANN.dims_mk, NeuralNetwork.ANNChain.dims_cons, layerDims_def]

/-- The companion `Simple DNN` has the exact same parameter count as `net`. -/
@[simp]
theorem toSimpleANN_paramCount {d J m : ℕ} (net : JDNN d J m) :
    net.toSimpleANN.paramCount = net.paramCount := by
  rw [toSimpleANN_def, NeuralNetwork.ANN.paramCount_mk, NeuralNetwork.ANNChain.paramCount_cons,
    paramCount_def, NeuralNetwork.AffineLayer.paramCount_eq]

/-- Proper ordering predicate on min-max bounds: `xMin i < xMax i` in every coordinate. -/
def HasOrderedBounds {d J m : ℕ} (net : JDNN d J m) : Prop :=
  ∀ i : Fin d, net.xMin i < net.xMax i

/-- Characterization of `JDNN.HasOrderedBounds`. -/
theorem hasOrderedBounds_iff {d J m : ℕ} (net : JDNN d J m) :
    net.HasOrderedBounds ↔ ∀ i : Fin d, net.xMin i < net.xMax i := Iff.rfl

/-- Canonical Jacobi parameter predicate `-1 < α ∧ -1 < β`. -/
def HasCanonicalJacobiParams {d J m : ℕ} (net : JDNN d J m) : Prop :=
  -1 < net.alpha ∧ -1 < net.beta

/-- Characterization of `JDNN.HasCanonicalJacobiParams`. -/
theorem hasCanonicalJacobiParams_iff {d J m : ℕ} (net : JDNN d J m) :
    net.HasCanonicalJacobiParams ↔ -1 < net.alpha ∧ -1 < net.beta := Iff.rfl

/-- Positive layer-dimension predicate for a `JDNN`: `0 < d` and `tailNetwork.HasPosDims`. -/
def HasPosLayerDims {d J m : ℕ} (net : JDNN d J m) : Prop :=
  0 < d ∧ net.tailNetwork.HasPosDims

/-- Characterization of `JDNN.HasPosLayerDims`. -/
theorem hasPosLayerDims_iff {d J m : ℕ} (net : JDNN d J m) :
    net.HasPosLayerDims ↔ 0 < d ∧ net.tailNetwork.HasPosDims := Iff.rfl

/-- Smoothness (`ContDiff ℝ k`) of `net.eval` for every `k`. -/
theorem contDiff_eval {d J m : ℕ} (net : JDNN d J m) {k : WithTop ℕ∞} :
    ContDiff ℝ k net.eval := by
  have h1 : ContDiff ℝ k net.orthoLayer :=
    (contDiff_jacobiActLayer net.alpha net.beta net.jacobiDegrees).comp
      (net.firstLayer.contDiff_eval.comp (contDiff_minMaxNormalize net.xMin net.xMax))
  exact (net.tailNetwork.contDiff_realize NeuralNetwork.contDiff_tanh).comp h1

/-- Smoothness (`ContDiff ℝ k`) of `net.evalScalar` for every `k`. -/
theorem contDiff_evalScalar {d J : ℕ} (net : JDNN d J 1) {k : WithTop ℕ∞} :
    ContDiff ℝ k net.evalScalar :=
  (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp net.contDiff_eval

/-- Smoothness (`ContDiff ℝ k`) of the companion `Simple DNN` scalar realization. -/
theorem toSimpleANN_contDiff {d J : ℕ} (net : JDNN d J 1) {k : WithTop ℕ∞} :
    ContDiff ℝ k (net.toSimpleANN.realizeEuclidScalar Real.tanh rfl rfl) :=
  NeuralNetwork.ANN.contDiff_realizeEuclidScalar_tanh net.toSimpleANN rfl rfl

end JDNN

end JDNNArchitecture

section JDNNLosses

variable {d : ℕ} {ι_p ι_b : Type*} [Fintype ι_p] [Fintype ι_b]

/-- Mean-squared semi-discrete telegraph residual loss `MSE_Res` via `NeuralNetwork.physicsLoss`.
-/
noncomputable def jdnnResLoss (α β : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t Δt : ℝ)
    (pts_p : ι_p → EuclideanSpace ℝ (Fin d)) (uHat : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  NeuralNetwork.physicsLoss (stepResidual d α β u₁ u₂ f t Δt) (fun _ ↦ 0) pts_p uHat

/-- Definitional expansion of `jdnnResLoss`. -/
theorem jdnnResLoss_def (α β : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t Δt : ℝ)
    (pts_p : ι_p → EuclideanSpace ℝ (Fin d)) (uHat : EuclideanSpace ℝ (Fin d) → ℝ) :
    jdnnResLoss α β u₁ u₂ f t Δt pts_p uHat =
      NeuralNetwork.physicsLoss (stepResidual d α β u₁ u₂ f t Δt) (fun _ ↦ 0) pts_p uHat := rfl

/-- Explicit finite-sum expansion of `jdnnResLoss`. -/
theorem jdnnResLoss_eq_sum (α β : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t Δt : ℝ)
    (pts_p : ι_p → EuclideanSpace ℝ (Fin d)) (uHat : EuclideanSpace ℝ (Fin d) → ℝ) :
    jdnnResLoss α β u₁ u₂ f t Δt pts_p uHat =
      (∑ i : ι_p, (stepResidual d α β u₁ u₂ f t Δt uHat (pts_p i)) ^ 2) /
        (Fintype.card ι_p : ℝ) := by
  rw [jdnnResLoss_def, NeuralNetwork.physicsLoss_def]
  simp only [NeuralNetwork.physicsResidual_apply, sub_zero, Real.norm_eq_abs, sq_abs]

/-- Nonnegativity of `jdnnResLoss`. -/
theorem jdnnResLoss_nonneg (α β : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t Δt : ℝ)
    (pts_p : ι_p → EuclideanSpace ℝ (Fin d)) (uHat : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ jdnnResLoss α β u₁ u₂ f t Δt pts_p uHat :=
  NeuralNetwork.physicsLoss_nonneg _ _ pts_p uHat

/-- Zero-loss characterization of `jdnnResLoss` on a nonempty collocation grid. -/
theorem jdnnResLoss_eq_zero_iff [Nonempty ι_p] (α β : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (t Δt : ℝ) (pts_p : ι_p → EuclideanSpace ℝ (Fin d))
    (uHat : EuclideanSpace ℝ (Fin d) → ℝ) :
    jdnnResLoss α β u₁ u₂ f t Δt pts_p uHat = 0 ↔
      ∀ i, stepResidual d α β u₁ u₂ f t Δt uHat (pts_p i) = 0 :=
  NeuralNetwork.physicsLoss_eq_zero_iff _ _ pts_p uHat

/-- Mean-squared Dirichlet boundary collocation loss `MSE_BC` via
`NeuralNetwork.dirichletBoundaryLoss`. -/
noncomputable def jdnnBCLoss (gB : EuclideanSpace ℝ (Fin d) → ℝ)
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d)) (uHat : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  NeuralNetwork.dirichletBoundaryLoss gB pts_b uHat

/-- Definitional expansion of `jdnnBCLoss`. -/
theorem jdnnBCLoss_def (gB : EuclideanSpace ℝ (Fin d) → ℝ)
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d)) (uHat : EuclideanSpace ℝ (Fin d) → ℝ) :
    jdnnBCLoss gB pts_b uHat = NeuralNetwork.dirichletBoundaryLoss gB pts_b uHat := rfl

/-- Explicit finite-sum expansion of `jdnnBCLoss`. -/
theorem jdnnBCLoss_eq_sum (gB : EuclideanSpace ℝ (Fin d) → ℝ)
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d)) (uHat : EuclideanSpace ℝ (Fin d) → ℝ) :
    jdnnBCLoss gB pts_b uHat =
      (∑ i : ι_b, (uHat (pts_b i) - gB (pts_b i)) ^ 2) / (Fintype.card ι_b : ℝ) := by
  rw [jdnnBCLoss_def, NeuralNetwork.dirichletBoundaryLoss_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Nonnegativity of `jdnnBCLoss`. -/
theorem jdnnBCLoss_nonneg (gB : EuclideanSpace ℝ (Fin d) → ℝ)
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d)) (uHat : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ jdnnBCLoss gB pts_b uHat :=
  NeuralNetwork.dirichletBoundaryLoss_nonneg gB pts_b uHat

/-- Zero-loss characterization of `jdnnBCLoss` on a nonempty boundary grid. -/
theorem jdnnBCLoss_eq_zero_iff [Nonempty ι_b] (gB : EuclideanSpace ℝ (Fin d) → ℝ)
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d)) (uHat : EuclideanSpace ℝ (Fin d) → ℝ) :
    jdnnBCLoss gB pts_b uHat = 0 ↔ ∀ i, uHat (pts_b i) = gB (pts_b i) :=
  NeuralNetwork.dirichletBoundaryLoss_eq_zero_iff gB pts_b uHat

/-- 1D two-endpoint boundary loss evaluation on `[A, B]`. -/
theorem jdnnBCLoss1D_eq (A B : ℝ) (gB : EuclideanSpace ℝ (Fin 1) → ℝ)
    (uHat : EuclideanSpace ℝ (Fin 1) → ℝ) :
    jdnnBCLoss gB ![WithLp.toLp 2 ![A], WithLp.toLp 2 ![B]] uHat =
      ((uHat (WithLp.toLp 2 ![A]) - gB (WithLp.toLp 2 ![A])) ^ 2 +
        (uHat (WithLp.toLp 2 ![B]) - gB (WithLp.toLp 2 ![B])) ^ 2) / 2 := by
  rw [jdnnBCLoss_eq_sum, Fin.sum_univ_two, Fintype.card_fin]; simp

/-- Total JDNN loss `Loss = MSE_Res + MSE_BC` built directly on `NeuralNetwork.pinnLoss`. -/
noncomputable def jdnnLoss (α β : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t Δt : ℝ)
    (gB : EuclideanSpace ℝ (Fin d) → ℝ) (pts_p : ι_p → EuclideanSpace ℝ (Fin d))
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d)) (uHat : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  NeuralNetwork.pinnLoss 1 1 (stepResidual d α β u₁ u₂ f t Δt) (fun _ ↦ 0)
    id gB pts_p pts_b uHat

/-- Decomposition of `jdnnLoss` as `jdnnResLoss + jdnnBCLoss`. -/
theorem jdnnLoss_def (α β : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t Δt : ℝ)
    (gB : EuclideanSpace ℝ (Fin d) → ℝ) (pts_p : ι_p → EuclideanSpace ℝ (Fin d))
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d)) (uHat : EuclideanSpace ℝ (Fin d) → ℝ) :
    jdnnLoss α β u₁ u₂ f t Δt gB pts_p pts_b uHat =
      jdnnResLoss α β u₁ u₂ f t Δt pts_p uHat + jdnnBCLoss gB pts_b uHat := by
  rw [jdnnLoss, NeuralNetwork.pinnLoss_def, one_mul, one_mul, jdnnResLoss_def, jdnnBCLoss_def,
    NeuralNetwork.dirichletBoundaryLoss_def]

/-- Nonnegativity of `jdnnLoss`. -/
theorem jdnnLoss_nonneg (α β : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t Δt : ℝ)
    (gB : EuclideanSpace ℝ (Fin d) → ℝ) (pts_p : ι_p → EuclideanSpace ℝ (Fin d))
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d)) (uHat : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ jdnnLoss α β u₁ u₂ f t Δt gB pts_p pts_b uHat :=
  NeuralNetwork.pinnLoss_nonneg zero_le_one zero_le_one _ _ _ _ pts_p pts_b uHat

/-- Zero-loss characterization of `jdnnLoss` on nonempty collocation and boundary grids. -/
theorem jdnnLoss_eq_zero_iff [Nonempty ι_p] [Nonempty ι_b] (α β : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (t Δt : ℝ) (gB : EuclideanSpace ℝ (Fin d) → ℝ)
    (pts_p : ι_p → EuclideanSpace ℝ (Fin d)) (pts_b : ι_b → EuclideanSpace ℝ (Fin d))
    (uHat : EuclideanSpace ℝ (Fin d) → ℝ) :
    jdnnLoss α β u₁ u₂ f t Δt gB pts_p pts_b uHat = 0 ↔
      (∀ i, stepResidual d α β u₁ u₂ f t Δt uHat (pts_p i) = 0) ∧
      (∀ j, uHat (pts_b j) = gB (pts_b j)) :=
  NeuralNetwork.pinnLoss_eq_zero_iff one_pos one_pos _ _ _ _ pts_p pts_b uHat

/-- Global optimality (`IsMinOn ... Set.univ`) of an exact semi-discrete solution. -/
theorem isMinOn_jdnnLoss_of_exact (α β : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t Δt : ℝ)
    (gB : EuclideanSpace ℝ (Fin d) → ℝ) (pts_p : ι_p → EuclideanSpace ℝ (Fin d))
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d)) {uHat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ∀ i, stepResidual d α β u₁ u₂ f t Δt uHat (pts_p i) = 0)
    (hb : ∀ j, uHat (pts_b j) = gB (pts_b j)) :
    IsMinOn (jdnnLoss α β u₁ u₂ f t Δt gB pts_p pts_b) Set.univ uHat :=
  NeuralNetwork.isMinOn_pinnLoss_of_exact zero_le_one zero_le_one _ _ _ _ pts_p pts_b hp hb

end JDNNLosses

/-! ### 4. Discrete Error Metrics and Benchmark Instantiations -/

section DiscreteErrorMetrics

variable {ι : Type*} [Fintype ι]

/-- Discrete `L_2` error `‖u - uHat‖_2 = √(∑ i, (u i - uHat i)^2)`. -/
noncomputable def l2GridError (u uHat : ι → ℝ) : ℝ :=
  NumericalAnalysis.l2GridNorm (u - uHat)

/-- Definitional expansion of `l2GridError`. -/
theorem l2GridError_def (u uHat : ι → ℝ) :
    l2GridError u uHat = NumericalAnalysis.l2GridNorm (u - uHat) := rfl

/-- Exact scaling relation `l2GridError u uHat = √|ι| * rootMeanSquareError uHat u`. -/
theorem l2GridError_eq_sqrt_card_mul_rms (u uHat : ι → ℝ) :
    l2GridError u uHat =
      Real.sqrt (Fintype.card ι : ℝ) * NumericalAnalysis.rootMeanSquareError uHat u := by
  by_cases hne : Nonempty ι
  · have hpos : (0 : ℝ) < Real.sqrt (Fintype.card ι : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    rw [l2GridError_def, NumericalAnalysis.rootMeanSquareError_eq_l2GridNorm_div_sqrt_card,
      mul_div_cancel₀ _ hpos.ne']
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    simp [l2GridError_def, NumericalAnalysis.l2GridNorm_def]

/-- On a nonempty finite grid, `RMS error ≤ L_2 error`. -/
theorem rms_le_l2GridError [Nonempty ι] (u uHat : ι → ℝ) :
    NumericalAnalysis.rootMeanSquareError uHat u ≤ l2GridError u uHat := by
  rw [l2GridError_eq_sqrt_card_mul_rms]
  have hcard : (1 : ℝ) ≤ Real.sqrt (Fintype.card ι : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos)
  calc NumericalAnalysis.rootMeanSquareError uHat u
      = 1 * NumericalAnalysis.rootMeanSquareError uHat u := (one_mul _).symm
    _ ≤ Real.sqrt (Fintype.card ι : ℝ) * NumericalAnalysis.rootMeanSquareError uHat u :=
        mul_le_mul_of_nonneg_right hcard (NumericalAnalysis.rootMeanSquareError_nonneg uHat u)

/-- On a nonempty finite grid, `L_2 error ≤ √|ι| * L_∞ error`. -/
theorem l2GridError_le_sqrt_card_mul_maxAbsError [Nonempty ι] (u uHat : ι → ℝ) :
    l2GridError u uHat ≤ Real.sqrt (Fintype.card ι : ℝ) * NeuralNetwork.maxAbsError uHat u := by
  rw [l2GridError_eq_sqrt_card_mul_rms]
  exact mul_le_mul_of_nonneg_left (NeuralNetwork.rootMeanSquareError_le_maxAbsError uHat u)
    (Real.sqrt_nonneg _)

/-- Discrete error hierarchy `MAE ≤ RMS ≤ L_∞` on a nonempty finite grid. -/
theorem discreteError_chain [Nonempty ι] (u uHat : ι → ℝ) :
    NeuralNetwork.meanAbsError uHat u ≤ NumericalAnalysis.rootMeanSquareError uHat u ∧
      NumericalAnalysis.rootMeanSquareError uHat u ≤ NeuralNetwork.maxAbsError uHat u :=
  ⟨NeuralNetwork.meanAbsError_le_rootMeanSquareError uHat u,
    NeuralNetwork.rootMeanSquareError_le_maxAbsError uHat u⟩

/-- Relative `L_2` error equals the ratio of `RMS` error to the reference `RMS` norm. -/
theorem relativeL2Error_eq_rms_div_rms [Nonempty ι] (u uHat : ι → ℝ) :
    NumericalAnalysis.relativeL2Error u uHat =
      NumericalAnalysis.rootMeanSquareError uHat u / NumericalAnalysis.rootMeanSquareError u 0 :=
  NumericalAnalysis.relativeL2Error_eq_rootMeanSquareError_div u uHat

end DiscreteErrorMetrics

section BenchmarkArchitectures

/-- Explicit non-zero affine layer `W_{ij} = 1 / (i + j + 1)`, `b_i = 1 / (i + 1)` used to
construct concrete non-degenerate benchmark JDNN instantiations. -/
def nonZeroAffineLayer (m n : ℕ) : NeuralNetwork.AffineLayer m n where
  weight := Matrix.of fun i j ↦ (1 : ℝ) / ((i.val + j.val + 1 : ℕ) : ℝ)
  bias := fun i ↦ (1 : ℝ) / ((i.val + 1 : ℕ) : ℝ)

/-- Every weight entry of `nonZeroAffineLayer m n` is strictly positive. -/
theorem nonZeroAffineLayer_weight_pos {m n : ℕ} (i : Fin n) (j : Fin m) :
    0 < (nonZeroAffineLayer m n).weight i j := by
  change 0 < (1 : ℝ) / ((i.val + j.val + 1 : ℕ) : ℝ)
  positivity

/-- Every bias entry of `nonZeroAffineLayer m n` is strictly positive. -/
theorem nonZeroAffineLayer_bias_pos {m n : ℕ} (i : Fin n) :
    0 < (nonZeroAffineLayer m n).bias i := by
  change 0 < (1 : ℝ) / ((i.val + 1 : ℕ) : ℝ)
  positivity

/-- Concrete Legendre JDNN instantiation for Example 1 (`[1, 8, 16, 16, 32, 16, 16, 8, 1]` on
`[0, 4]`, `α = β = 0`). -/
def ex1JDNN : JDNN 1 8 1 where
  xMin := ![0]; xMax := ![4]; alpha := 0; beta := 0; jacobiDegrees := fun i ↦ i.val
  firstLayer := nonZeroAffineLayer 1 8
  tailNetwork :=
    .cons (nonZeroAffineLayer 8 16) (.cons (nonZeroAffineLayer 16 16)
      (.cons (nonZeroAffineLayer 16 32) (.cons (nonZeroAffineLayer 32 16)
        (.cons (nonZeroAffineLayer 16 16) (.cons (nonZeroAffineLayer 16 8)
          (.single (nonZeroAffineLayer 8 1)))))))

/-- Layer dimension tuple of `ex1JDNN` matches `[1, 8, 16, 16, 32, 16, 16, 8, 1]`. -/
theorem ex1JDNN_layerDims : ex1JDNN.layerDims = [1, 8, 16, 16, 32, 16, 16, 8, 1] := rfl

/-- Total trainable parameter count of `ex1JDNN`. -/
theorem ex1JDNN_paramCount : ex1JDNN.paramCount = 1921 := by
  rw [JDNN.paramCount_def, NeuralNetwork.AffineLayer.paramCount_eq]
  simp only [ex1JDNN, NeuralNetwork.ANNChain.paramCount_cons,
    NeuralNetwork.ANNChain.paramCount_single]

/-- Structural validity of `ex1JDNN` (ordered bounds, canonical Jacobi parameters, positive
dimensions, matching `Simple DNN` dims, and strictly positive leading weight). -/
theorem ex1JDNN_valid_config :
    ex1JDNN.HasOrderedBounds ∧ ex1JDNN.HasCanonicalJacobiParams ∧ ex1JDNN.HasPosLayerDims ∧
      ex1JDNN.toSimpleANN.dims = [1, 8, 16, 16, 32, 16, 16, 8, 1] ∧
      0 < ex1JDNN.firstLayer.weight 0 0 := by
  refine ⟨fun i ↦ ?_, ⟨by norm_num [ex1JDNN], by norm_num [ex1JDNN]⟩, ⟨one_pos, ?_⟩,
    by rw [JDNN.toSimpleANN_dims, ex1JDNN_layerDims], nonZeroAffineLayer_weight_pos 0 0⟩
  · fin_cases i; norm_num [ex1JDNN]
  · simp [ex1JDNN]

/-- `ex1JDNN.evalScalar` is smooth (`C^∞`). -/
theorem ex1JDNN_contDiff : ContDiff ℝ ⊤ ex1JDNN.evalScalar := ex1JDNN.contDiff_evalScalar

/-- Min-max normalization in `ex1JDNN` maps `[0, 4]` into `[-1, 1]`. -/
theorem ex1JDNN_input_mem_Icc {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ∈ Set.Icc (0 : ℝ) 4) :
    ex1JDNN.inputLayer x 0 ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [JDNN.inputLayer_def]
  exact minMaxNormalize_mem_Icc (ex1JDNN_valid_config.1 0) hx

/-- Concrete Legendre JDNN instantiation for Example 2 (`[1, 10, 20, 60, 80, 60, 20, 10, 1]` on
`[0, 1]`, `α = β = 0`). -/
def ex2JDNN : JDNN 1 10 1 where
  xMin := ![0]; xMax := ![1]; alpha := 0; beta := 0; jacobiDegrees := fun i ↦ i.val
  firstLayer := nonZeroAffineLayer 1 10
  tailNetwork :=
    .cons (nonZeroAffineLayer 10 20) (.cons (nonZeroAffineLayer 20 60)
      (.cons (nonZeroAffineLayer 60 80) (.cons (nonZeroAffineLayer 80 60)
        (.cons (nonZeroAffineLayer 60 20) (.cons (nonZeroAffineLayer 20 10)
          (.single (nonZeroAffineLayer 10 1)))))))

/-- Layer dimension tuple of `ex2JDNN` matches `[1, 10, 20, 60, 80, 60, 20, 10, 1]`. -/
theorem ex2JDNN_layerDims : ex2JDNN.layerDims = [1, 10, 20, 60, 80, 60, 20, 10, 1] := rfl

/-- Total trainable parameter count of `ex2JDNN`. -/
theorem ex2JDNN_paramCount : ex2JDNN.paramCount = 12681 := by
  rw [JDNN.paramCount_def, NeuralNetwork.AffineLayer.paramCount_eq]
  simp only [ex2JDNN, NeuralNetwork.ANNChain.paramCount_cons,
    NeuralNetwork.ANNChain.paramCount_single]

/-- Structural validity of `ex2JDNN`. -/
theorem ex2JDNN_valid_config :
    ex2JDNN.HasOrderedBounds ∧ ex2JDNN.HasCanonicalJacobiParams ∧ ex2JDNN.HasPosLayerDims ∧
      ex2JDNN.toSimpleANN.dims = [1, 10, 20, 60, 80, 60, 20, 10, 1] ∧
      0 < ex2JDNN.firstLayer.weight 0 0 := by
  refine ⟨fun i ↦ ?_, ⟨by norm_num [ex2JDNN], by norm_num [ex2JDNN]⟩, ⟨one_pos, ?_⟩,
    by rw [JDNN.toSimpleANN_dims, ex2JDNN_layerDims], nonZeroAffineLayer_weight_pos 0 0⟩
  · fin_cases i; norm_num [ex2JDNN]
  · simp [ex2JDNN]

/-- `ex2JDNN.evalScalar` is smooth (`C^∞`). -/
theorem ex2JDNN_contDiff : ContDiff ℝ ⊤ ex2JDNN.evalScalar := ex2JDNN.contDiff_evalScalar

/-- Concrete Chebyshev JDNN instantiation for Example 3 (`[2, 8, 16, 32, 64, 32, 16, 8, 1]` on
`[0, 1]^2`, `α = β = -1 / 2`). -/
def ex3JDNN : JDNN 2 8 1 where
  xMin := ![0, 0]; xMax := ![1, 1]; alpha := -(1 / 2); beta := -(1 / 2)
  jacobiDegrees := fun i ↦ i.val; firstLayer := nonZeroAffineLayer 2 8
  tailNetwork :=
    .cons (nonZeroAffineLayer 8 16) (.cons (nonZeroAffineLayer 16 32)
      (.cons (nonZeroAffineLayer 32 64) (.cons (nonZeroAffineLayer 64 32)
        (.cons (nonZeroAffineLayer 32 16) (.cons (nonZeroAffineLayer 16 8)
          (.single (nonZeroAffineLayer 8 1)))))))

/-- Layer dimension tuple of `ex3JDNN` matches `[2, 8, 16, 32, 64, 32, 16, 8, 1]`. -/
theorem ex3JDNN_layerDims : ex3JDNN.layerDims = [2, 8, 16, 32, 64, 32, 16, 8, 1] := rfl

/-- Total trainable parameter count of `ex3JDNN`. -/
theorem ex3JDNN_paramCount : ex3JDNN.paramCount = 5577 := by
  rw [JDNN.paramCount_def, NeuralNetwork.AffineLayer.paramCount_eq]
  simp only [ex3JDNN, NeuralNetwork.ANNChain.paramCount_cons,
    NeuralNetwork.ANNChain.paramCount_single]

/-- Structural validity of `ex3JDNN`. -/
theorem ex3JDNN_valid_config :
    ex3JDNN.HasOrderedBounds ∧ ex3JDNN.HasCanonicalJacobiParams ∧ ex3JDNN.HasPosLayerDims ∧
      ex3JDNN.toSimpleANN.dims = [2, 8, 16, 32, 64, 32, 16, 8, 1] ∧
      0 < ex3JDNN.firstLayer.weight 0 0 := by
  refine ⟨fun i ↦ ?_, ⟨by norm_num [ex3JDNN], by norm_num [ex3JDNN]⟩, ⟨by norm_num, ?_⟩,
    by rw [JDNN.toSimpleANN_dims, ex3JDNN_layerDims], nonZeroAffineLayer_weight_pos 0 0⟩
  · fin_cases i <;> norm_num [ex3JDNN]
  · simp [ex3JDNN]

/-- `ex3JDNN.evalScalar` is smooth (`C^∞`). -/
theorem ex3JDNN_contDiff : ContDiff ℝ ⊤ ex3JDNN.evalScalar := ex3JDNN.contDiff_evalScalar

/-- Concrete Chebyshev JDNN instantiation for Example 4 (`[2, 4, 8, 16, 32, 32, 16, 8, 1]` on
`[0, 1]^2`, `α = β = -1 / 2`). -/
def ex4JDNN : JDNN 2 4 1 where
  xMin := ![0, 0]; xMax := ![1, 1]; alpha := -(1 / 2); beta := -(1 / 2)
  jacobiDegrees := fun i ↦ i.val; firstLayer := nonZeroAffineLayer 2 4
  tailNetwork :=
    .cons (nonZeroAffineLayer 4 8) (.cons (nonZeroAffineLayer 8 16)
      (.cons (nonZeroAffineLayer 16 32) (.cons (nonZeroAffineLayer 32 32)
        (.cons (nonZeroAffineLayer 32 16) (.cons (nonZeroAffineLayer 16 8)
          (.single (nonZeroAffineLayer 8 1)))))))

/-- Layer dimension tuple of `ex4JDNN` matches `[2, 4, 8, 16, 32, 32, 16, 8, 1]`. -/
theorem ex4JDNN_layerDims : ex4JDNN.layerDims = [2, 4, 8, 16, 32, 32, 16, 8, 1] := rfl

/-- Total trainable parameter count of `ex4JDNN`. -/
theorem ex4JDNN_paramCount : ex4JDNN.paramCount = 2469 := by
  rw [JDNN.paramCount_def, NeuralNetwork.AffineLayer.paramCount_eq]
  simp only [ex4JDNN, NeuralNetwork.ANNChain.paramCount_cons,
    NeuralNetwork.ANNChain.paramCount_single]

/-- Structural validity of `ex4JDNN`. -/
theorem ex4JDNN_valid_config :
    ex4JDNN.HasOrderedBounds ∧ ex4JDNN.HasCanonicalJacobiParams ∧ ex4JDNN.HasPosLayerDims ∧
      ex4JDNN.toSimpleANN.dims = [2, 4, 8, 16, 32, 32, 16, 8, 1] ∧
      0 < ex4JDNN.firstLayer.weight 0 0 := by
  refine ⟨fun i ↦ ?_, ⟨by norm_num [ex4JDNN], by norm_num [ex4JDNN]⟩, ⟨by norm_num, ?_⟩,
    by rw [JDNN.toSimpleANN_dims, ex4JDNN_layerDims], nonZeroAffineLayer_weight_pos 0 0⟩
  · fin_cases i <;> norm_num [ex4JDNN]
  · simp [ex4JDNN]

/-- `ex4JDNN.evalScalar` is smooth (`C^∞`). -/
theorem ex4JDNN_contDiff : ContDiff ℝ ⊤ ex4JDNN.evalScalar := ex4JDNN.contDiff_evalScalar

end BenchmarkArchitectures

section NonVacuityWitnesses

/-- Example 1 non-vacuity witness at `t₁ = 0.6`, `t₂ = 0.8`, `t₃ = 1` on `[0, 4]`. -/
theorem ex1_jdnnLoss_nonneg_witness :
    let pts_p : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![2], WithLp.toLp 2 ![3]]
    let pts_b : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![4]]
    (∀ i, ex1JDNN.inputLayer (pts_p i) 0 ∈ Set.Icc (-1 : ℝ) 1) ∧
    (∀ j, ex1JDNN.inputLayer (pts_b j) 0 ∈ Set.Icc (-1 : ℝ) 1) ∧
    0 ≤ jdnnLoss (1 / 2) 1 (fun y ↦ ex1Exact y (3 / 5)) (fun y ↦ ex1Exact y (4 / 5))
      (fun _ _ ↦ 0) (4 / 5) (1 / 5) (fun y ↦ ex1Exact y 1) pts_p pts_b ex1JDNN.evalScalar := by
  intro pts_p pts_b
  refine ⟨fun i ↦ ex1JDNN_input_mem_Icc ?_, fun j ↦ ex1JDNN_input_mem_Icc ?_,
    jdnnLoss_nonneg _ _ _ _ _ _ _ _ _ _ _⟩
  · fin_cases i <;> simp [pts_p] <;> norm_num
  · fin_cases j <;> simp [pts_b]

/-- Exact zero-loss and global-optimality theorem for Example 2 at arbitrary collocation and
boundary grids for `t₁ = 0.6`, `t₂ = 0.8`, `t₃ = 1`. -/
theorem ex2Exact_jdnnLoss_eq_zero {ι_p ι_b : Type*} [Fintype ι_p] [Fintype ι_b]
    (pts_p : ι_p → EuclideanSpace ℝ (Fin 1)) (pts_b : ι_b → EuclideanSpace ℝ (Fin 1)) :
    jdnnLoss (1 / 2) 1 (fun y ↦ ex2Exact y (3 / 5)) (fun y ↦ ex2Exact y (4 / 5))
        ex2RHS (4 / 5) (1 / 5) (fun y ↦ ex2Exact y 1) pts_p pts_b (fun y ↦ ex2Exact y 1) = 0 ∧
      IsMinOn (jdnnLoss (1 / 2) 1 (fun y ↦ ex2Exact y (3 / 5)) (fun y ↦ ex2Exact y (4 / 5))
        ex2RHS (4 / 5) (1 / 5) (fun y ↦ ex2Exact y 1) pts_p pts_b)
        Set.univ (fun y ↦ ex2Exact y 1) := by
  have hp : ∀ i, stepResidual 1 (1 / 2) 1 (fun y ↦ ex2Exact y (3 / 5))
      (fun y ↦ ex2Exact y (4 / 5)) ex2RHS (4 / 5) (1 / 5)
      (fun y ↦ ex2Exact y 1) (pts_p i) = 0 := by
    intro i
    rw [stepResidual_eq_semidiscreteResidual 1 (1 / 2) 1 ex2Exact
      (fun y ↦ ex2Exact y (3 / 5)) (fun y ↦ ex2Exact y (4 / 5)) (fun y ↦ ex2Exact y 1)
      ex2RHS (4 / 5) (1 / 5)
      (fun y ↦ by rw [show (4 / 5 : ℝ) - 1 / 5 = 3 / 5 by norm_num])
      (fun _ ↦ rfl)
      (fun y ↦ by rw [show (4 / 5 : ℝ) + 1 / 5 = 1 by norm_num])]
    exact ex2Exact_semidiscreteResidual_eq_zero (pts_p i) (4 / 5) (1 / 5)
  have hb : ∀ j, (fun y ↦ ex2Exact y 1) (pts_b j) = (fun y ↦ ex2Exact y 1) (pts_b j) :=
    fun _ ↦ rfl
  refine ⟨?_, isMinOn_jdnnLoss_of_exact _ _ _ _ _ _ _ _ _ _ hp hb⟩
  rw [jdnnLoss_def, jdnnResLoss_eq_sum, jdnnBCLoss_eq_sum,
    Finset.sum_eq_zero (fun i _ ↦ by rw [hp i]; norm_num), zero_div,
    Finset.sum_eq_zero (fun j _ ↦ by simp), zero_div, add_zero]

/-- Strict-positivity contrast witness for Example 2 on concrete `[0, 1]` grids. -/
theorem ex2_jdnnLoss_pos_witness :
    let pts_p : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![1 / 3], WithLp.toLp 2 ![2 / 3]]
    let pts_b : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
    (∀ i, ex2JDNN.inputLayer (pts_p i) 0 ∈ Set.Icc (-1 : ℝ) 1) ∧
    0 < jdnnLoss (1 / 2) 1 (fun y ↦ ex2Exact y (3 / 5)) (fun y ↦ ex2Exact y (4 / 5))
      ex2RHS (4 / 5) (1 / 5) (fun y ↦ ex2Exact y 1) pts_p pts_b
      (fun y ↦ ex2Exact y 1 + 1) := by
  intro pts_p pts_b
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [JDNN.inputLayer_def]
    refine minMaxNormalize_mem_Icc (ex2JDNN_valid_config.1 0) ?_
    fin_cases i <;> simp [pts_p, ex2JDNN] <;> norm_num
  · rw [jdnnLoss_def]
    have hbc : 0 < jdnnBCLoss (fun y ↦ ex2Exact y 1) pts_b (fun y ↦ ex2Exact y 1 + 1) := by
      rw [jdnnBCLoss_eq_sum, Fin.sum_univ_two, Fintype.card_fin]; norm_num
    linarith [jdnnResLoss_nonneg (1 / 2) 1 (fun y ↦ ex2Exact y (3 / 5))
      (fun y ↦ ex2Exact y (4 / 5)) ex2RHS (4 / 5) (1 / 5) pts_p (fun y ↦ ex2Exact y 1 + 1)]

/-- Exact zero-loss and global-optimality theorem for Example 3 at arbitrary collocation and
boundary grids on `[0, 1]^2` for `t₁ = 0.6`, `t₂ = 0.8`, `t₃ = 1`. -/
theorem ex3Exact_jdnnLoss_eq_zero {ι_p ι_b : Type*} [Fintype ι_p] [Fintype ι_b]
    (pts_p : ι_p → EuclideanSpace ℝ (Fin 2)) (pts_b : ι_b → EuclideanSpace ℝ (Fin 2)) :
    jdnnLoss 1 1 (fun y ↦ ex3Exact y (3 / 5)) (fun y ↦ ex3Exact y (4 / 5))
        ex3RHS (4 / 5) (1 / 5) (fun y ↦ ex3Exact y 1) pts_p pts_b (fun y ↦ ex3Exact y 1) = 0 ∧
      IsMinOn (jdnnLoss 1 1 (fun y ↦ ex3Exact y (3 / 5)) (fun y ↦ ex3Exact y (4 / 5))
        ex3RHS (4 / 5) (1 / 5) (fun y ↦ ex3Exact y 1) pts_p pts_b)
        Set.univ (fun y ↦ ex3Exact y 1) := by
  have hp : ∀ i, stepResidual 2 1 1 (fun y ↦ ex3Exact y (3 / 5))
      (fun y ↦ ex3Exact y (4 / 5)) ex3RHS (4 / 5) (1 / 5)
      (fun y ↦ ex3Exact y 1) (pts_p i) = 0 := by
    intro i
    rw [stepResidual_eq_semidiscreteResidual 2 1 1 ex3Exact
      (fun y ↦ ex3Exact y (3 / 5)) (fun y ↦ ex3Exact y (4 / 5)) (fun y ↦ ex3Exact y 1)
      ex3RHS (4 / 5) (1 / 5)
      (fun y ↦ by rw [show (4 / 5 : ℝ) - 1 / 5 = 3 / 5 by norm_num])
      (fun _ ↦ rfl)
      (fun y ↦ by rw [show (4 / 5 : ℝ) + 1 / 5 = 1 by norm_num])]
    exact ex3Exact_semidiscreteResidual_eq_zero (pts_p i) (4 / 5) (1 / 5)
  have hb : ∀ j, (fun y ↦ ex3Exact y 1) (pts_b j) = (fun y ↦ ex3Exact y 1) (pts_b j) :=
    fun _ ↦ rfl
  refine ⟨?_, isMinOn_jdnnLoss_of_exact _ _ _ _ _ _ _ _ _ _ hp hb⟩
  rw [jdnnLoss_def, jdnnResLoss_eq_sum, jdnnBCLoss_eq_sum,
    Finset.sum_eq_zero (fun i _ ↦ by rw [hp i]; norm_num), zero_div,
    Finset.sum_eq_zero (fun j _ ↦ by simp), zero_div, add_zero]

/-- Strict-positivity contrast and domain-membership witness for Example 3 on `unitSquare2D`. -/
theorem ex3_jdnnLoss_pos_witness :
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let b₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let pts_p : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![p₀]
    let pts_b : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![b₀]
    p₀ ∈ unitSquare2D ∧ (∀ k, ex3JDNN.inputLayer p₀ k ∈ Set.Icc (-1 : ℝ) 1) ∧
    0 < jdnnLoss 1 1 (fun y ↦ ex3Exact y (3 / 5)) (fun y ↦ ex3Exact y (4 / 5))
      ex3RHS (4 / 5) (1 / 5) (fun y ↦ ex3Exact y 1) pts_p pts_b
      (fun y ↦ ex3Exact y 1 + 1) := by
  intro p₀ b₀ pts_p pts_b
  have hp₀ : p₀ ∈ unitSquare2D := by
    rw [mem_unitSquare2D_iff]; intro k; fin_cases k <;> simp [p₀] <;> norm_num
  refine ⟨hp₀, fun k ↦ ?_, ?_⟩
  · rw [JDNN.inputLayer_def]
    refine minMaxNormalize_mem_Icc (ex3JDNN_valid_config.1 k) ?_
    have hk := (mem_unitSquare2D_iff p₀).mp hp₀ k
    fin_cases k <;> simpa [ex3JDNN] using hk
  · rw [jdnnLoss_def]
    have hbc : 0 < jdnnBCLoss (fun y ↦ ex3Exact y 1) pts_b (fun y ↦ ex3Exact y 1 + 1) := by
      rw [jdnnBCLoss_eq_sum]; simp [pts_b]
    linarith [jdnnResLoss_nonneg 1 1 (fun y ↦ ex3Exact y (3 / 5))
      (fun y ↦ ex3Exact y (4 / 5)) ex3RHS (4 / 5) (1 / 5) pts_p (fun y ↦ ex3Exact y 1 + 1)]

/-- Concrete discrete error evaluation witness on a 2-point grid in `[0, 1]` for Example 2. -/
theorem ex2_discreteError_chain_witness :
    let grid : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
    let u : Fin 2 → ℝ := fun i ↦ ex2Exact (grid i) 1
    let uPert : Fin 2 → ℝ := fun i ↦ if i = 0 then u 0 else u 1 + 1
    l2GridError u u = 0 ∧ NumericalAnalysis.relativeL2Error u u = 0 ∧
    NeuralNetwork.meanAbsError uPert u = 1 / 2 ∧
    NumericalAnalysis.rootMeanSquareError uPert u = 1 / Real.sqrt 2 ∧
    NeuralNetwork.maxAbsError uPert u = 1 ∧ l2GridError u uPert = 1 ∧
    NumericalAnalysis.relativeL2Error u uPert = 1 / Real.sqrt 5 := by
  intro grid u uPert
  have hu0 : u 0 = 1 := by simp [u, grid, ex2Exact_def]
  have hu1 : u 1 = 2 := by simp [u, grid, ex2Exact_def]; norm_num
  have hl2u : NumericalAnalysis.l2GridNorm u = Real.sqrt 5 := by
    rw [NumericalAnalysis.l2GridNorm_def, Fin.sum_univ_two, hu0, hu1]; norm_num
  have hrms : NumericalAnalysis.rootMeanSquareError uPert u = 1 / Real.sqrt 2 := by
    rw [NumericalAnalysis.rootMeanSquareError_def, Fin.sum_univ_two, Fintype.card_fin]
    norm_num [uPert, Real.sqrt_inv]
  have hmax : NeuralNetwork.maxAbsError uPert u = 1 := by
    refine le_antisymm ((NeuralNetwork.maxAbsError_le_iff _ _).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num [uPert]
    · calc (1 : ℝ) = |uPert 1 - u 1| := by norm_num [uPert]
        _ ≤ NeuralNetwork.maxAbsError uPert u := NeuralNetwork.abs_sub_le_maxAbsError _ _ 1
  have hl2diff : l2GridError u uPert = 1 := by
    rw [l2GridError_def, NumericalAnalysis.l2GridNorm_def, Fin.sum_univ_two]; norm_num [uPert]
  refine ⟨?_, NumericalAnalysis.relativeL2Error_self u, ?_, hrms, hmax, hl2diff, ?_⟩
  · rw [l2GridError_def, sub_self, NumericalAnalysis.l2GridNorm_zero]
  · rw [NeuralNetwork.meanAbsError_def, Fin.sum_univ_two, Fintype.card_fin]; norm_num [uPert]
  · rw [NumericalAnalysis.relativeL2Error_def, ← l2GridError_def, hl2diff, hl2u]

end NonVacuityWitnesses

end

end Papers.arxiv_2212_12700
