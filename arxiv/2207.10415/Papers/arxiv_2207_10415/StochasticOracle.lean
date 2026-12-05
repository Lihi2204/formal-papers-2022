module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilnura Usmanova, Yarden As, Maryam
   Kamgarpour, Andreas Krause, "Log Barriers for Safe Black-box Optimization with Application to
   Safe Reinforcement Learning", arXiv:2207.10415, https://arxiv.org/abs/2207.10415. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10415.Problem
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess

import TauCeti.Probability.Moments.SubGaussian.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Stochastic First-Order Oracle and Log-Barrier Gradient Estimator

This module formalizes batch-averaged stochastic value and gradient oracles, variance and
sub-Gaussian concentration scaling under i.i.d. mini-batch sampling, the log-barrier gradient
estimator `lbGradEst` (and its truncated slack variant `truncSlack`), high-probability deviation
bounds (repaired Lemma 1), expectation bias bounds via Cauchy–Schwarz, and a concrete Rademacher
witness on `Fin 2 → Bool` for `arXiv:2207.10415` (`ExtendedLogBarriers.tex`).

## Main declarations

- `Papers.«arxiv-2207.10415».batchAvgScalar`, `Papers.«arxiv-2207.10415».batchAvgVec`,
  `Papers.«arxiv-2207.10415».batchMeasure`: mini-batch averages and product probability measure.
- `Papers.«arxiv-2207.10415».integral_batchAvgScalar_eq`,
  `Papers.«arxiv-2207.10415».integral_batchAvgVec_eq`,
  `Papers.«arxiv-2207.10415».integral_sq_batchAvgScalar_sub_le`,
  `Papers.«arxiv-2207.10415».integral_norm_sq_batchAvgVec_sub_le`: exact unbiasedness and
  `1 / n` variance scaling under `batchMeasure`.
- `Papers.«arxiv-2207.10415».hasSubgaussianMGF_batchAvgScalar_sub`,
  `Papers.«arxiv-2207.10415».isSubgaussianVec_batchAvgVec_sub`,
  `Papers.«arxiv-2207.10415».probReal_abs_sub_le_sqrt_ge`,
  `Papers.«arxiv-2207.10415».probReal_norm_sub_le_sqrt_ge`: sub-Gaussian parameter `c / n`
  scaling and scalar / Euclidean-norm high-probability deviation bounds.
- `Papers.«arxiv-2207.10415».StochasticOracle`, `Papers.«arxiv-2207.10415».truncSlack`,
  `Papers.«arxiv-2207.10415».lbGradEst`, `Papers.«arxiv-2207.10415».oracleLBGradEst`,
  `Papers.«arxiv-2207.10415».truncOracleLBGradEst`: first-order stochastic oracle and log-barrier
  gradient estimators.
- `Papers.«arxiv-2207.10415».norm_lbGradEst_sub_logBarrierGrad_le`,
  `Papers.«arxiv-2207.10415».probReal_norm_lbGradEst_sub_le`,
  `Papers.«arxiv-2207.10415».norm_integral_lbGradEst_sub_le`,
  `Papers.«arxiv-2207.10415».norm_integral_lbGradEst_sub_le_of_ae_half`: deterministic error
  decomposition, repaired high-probability union bound, and expectation bias bounds.
- `Papers.«arxiv-2207.10415».exists_rademacher_stochasticOracle_witness`: concrete `Fin 2`
  Rademacher witness verifying sub-Gaussian and variance-scaling properties.

## Source correspondence

- `ExtendedLogBarriers.tex` (`\label{ssec:oracle}`, `\label{oracles:avg}`, `\label{eq:sigma_n}`,
  `\label{eq:hat_sigma_n}`, L111–141): `StochasticOracle`, `batchAvgScalar`, `batchAvgVec`,
  `batchMeasure`, `integral_sq_batchAvgScalar_sub_le`, `integral_norm_sq_batchAvgVec_sub_le`.
- `ExtendedLogBarriers.tex` (`\label{alg:oracle}`, L239–257; L1151–1156): `truncSlack`,
  `lbGradEst`, `oracleLBGradEst`, `truncOracleLBGradEst`.
- `ExtendedLogBarriers.tex` (`\label{lemma:LBGradEstimatorVarBias}`, `\label{eq:delta_bound}`,
  `\label{A:var}`, L266–279, L1476–1496): `norm_lbGradEst_sub_logBarrierGrad_le`,
  `probReal_norm_lbGradEst_sub_le`.
- `ExtendedLogBarriers.tex` (`\label{appendix:bias}`, L288–290, L1499–1516):
  `norm_integral_lbGradEst_sub_le`, `norm_integral_lbGradEst_sub_le_of_ae_half`.

## Formalization notes

- In `ExtendedLogBarriers.tex`, Lemma 1 (`\label{lemma:LBGradEstimatorVarBias}`, L266–279,
  L1476–1496) omits the union-bound factor `2m + 1` and the Euclidean dimension factor `d` in the
  vector concentration radius, and assumes `‖G_n^i‖ ≤ L_i` without proof; here
  `probReal_norm_lbGradEst_sub_le` establishes the repaired bound using the true Lipschitz gradient
  norm `‖∇ (P.con i) x‖ ≤ L i`, the Euclidean net radius, and union confidence
  `1 - (m * δVal + (m + 1) * δGrad)`.
- In `ExtendedLogBarriers.tex`, the bias bound (`\label{appendix:bias}`, L288–290, L1499–1516)
  requires lower truncation `barAlpha ≥ a > 0` (`a ≤ -P.con i x`) for integrability of the ratio
  and bounds the second moment via `√(∫ ‖G_n^i‖^2)` (yielding factor `2 / (-P.con i x)^2` when
  `(-P.con i x) / 2 ≤ barAlpha` a.e. and `∫ ‖G^i‖^2 ≤ L_i^2`).
-/

@[expose] public section

namespace Papers.arxiv_2207_10415

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Gradient InnerProductSpace NNReal ProbabilityTheory Topology

/-! ### 1. Batch-Averaged Estimators, Variance Scaling, and Sub-Gaussian Bounds -/

section BatchAverage

/-- Empirical mini-batch average of `n` scalar samples `n⁻¹ ∑ j, X (ω j)`. -/
noncomputable def batchAvgScalar {Ω : Type*} (X : Ω → ℝ) (n : ℕ) (ω : Fin n → Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, X (ω j)

/-- Definitional unfolding of `batchAvgScalar`. -/
theorem batchAvgScalar_def {Ω : Type*} (X : Ω → ℝ) (n : ℕ) :
    batchAvgScalar X n = fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, X (ω j) := rfl

@[simp, grind =]
theorem batchAvgScalar_apply {Ω : Type*} (X : Ω → ℝ) (n : ℕ) (ω : Fin n → Ω) :
    batchAvgScalar X n ω = (n : ℝ)⁻¹ * ∑ j : Fin n, X (ω j) := rfl

/-- Centering a scalar mini-batch average by a constant `m` when `0 < n`. -/
theorem batchAvgScalar_sub_const {Ω : Type*} (X : Ω → ℝ) {n : ℕ} (hn : 0 < n) (m : ℝ)
    (ω : Fin n → Ω) :
    batchAvgScalar X n ω - m = (n : ℝ)⁻¹ * ∑ j : Fin n, (X (ω j) - m) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [batchAvgScalar_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn0]

/-- Empirical mini-batch average of `n` vector samples `n⁻¹ • ∑ j, G (ω j)`. -/
noncomputable def batchAvgVec {Ω E : Type*} [AddCommMonoid E] [Module ℝ E] (G : Ω → E) (n : ℕ)
    (ω : Fin n → Ω) : E :=
  (n : ℝ)⁻¹ • ∑ j : Fin n, G (ω j)

/-- Definitional unfolding of `batchAvgVec`. -/
theorem batchAvgVec_def {Ω E : Type*} [AddCommMonoid E] [Module ℝ E] (G : Ω → E) (n : ℕ) :
    batchAvgVec G n = fun ω ↦ (n : ℝ)⁻¹ • ∑ j : Fin n, G (ω j) := rfl

@[simp, grind =]
theorem batchAvgVec_apply {Ω E : Type*} [AddCommMonoid E] [Module ℝ E] (G : Ω → E) (n : ℕ)
    (ω : Fin n → Ω) :
    batchAvgVec G n ω = (n : ℝ)⁻¹ • ∑ j : Fin n, G (ω j) := rfl

/-- Centering a vector mini-batch average by a constant vector `v` when `0 < n`. -/
theorem batchAvgVec_sub_const {Ω E : Type*} [AddCommGroup E] [Module ℝ E] (G : Ω → E)
    {n : ℕ} (hn : 0 < n) (v : E) (ω : Fin n → Ω) :
    batchAvgVec G n ω - v = (n : ℝ)⁻¹ • ∑ j : Fin n, (G (ω j) - v) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [batchAvgVec_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hn0,
    one_smul]

/-- Product measure modeling `n` i.i.d. draws from `μ`. -/
noncomputable def batchMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ) :
    Measure (Fin n → Ω) :=
  Measure.pi fun _ : Fin n ↦ μ

/-- Definitional unfolding of `batchMeasure`. -/
theorem batchMeasure_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ) :
    batchMeasure μ n = Measure.pi fun _ : Fin n ↦ μ := rfl

/-- `batchMeasure μ n` is a probability measure whenever `μ` is a probability measure. -/
instance instIsProbabilityMeasureBatchMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (batchMeasure μ n) := by
  rw [batchMeasure_def]; infer_instance

/-- Evaluating the `j`-th coordinate under `batchMeasure μ n` preserves `μ`. -/
theorem measurePreserving_eval_batchMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (j : Fin n) :
    MeasurePreserving (fun ω : Fin n → Ω ↦ ω j) (batchMeasure μ n) μ := by
  rw [batchMeasure_def]
  exact measurePreserving_eval (fun _ : Fin n ↦ μ) j

/-- Unbiasedness of vector mini-batch averages: `∫ ω, batchAvgVec G n ω ∂(batchMeasure μ n) =
∫ ξ, G ξ ∂μ`. -/
theorem integral_batchAvgVec_eq {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Ω → E} (hG : Integrable G μ) {n : ℕ} (hn : 0 < n) :
    ∫ ω, batchAvgVec G n ω ∂(batchMeasure μ n) = ∫ ξ, G ξ ∂μ := by
  have hcomp_eq : ∀ j : Fin n,
      ∫ ω, G (ω j) ∂(batchMeasure μ n) = ∫ ξ, G ξ ∂μ := fun j ↦ by
    have hmp := (measurePreserving_eval_batchMeasure μ n j).map_eq
    have hmap := integral_map (μ := batchMeasure μ n) (measurable_pi_apply j).aemeasurable
      (by rw [hmp]; exact hG.aestronglyMeasurable)
    rw [hmp] at hmap
    exact hmap.symm
  have hcomp_int : ∀ j : Fin n,
      Integrable (fun ω : Fin n → Ω ↦ G (ω j)) (batchMeasure μ n) := fun j ↦
    (measurePreserving_eval_batchMeasure μ n j).integrable_comp_of_integrable hG
  simp_rw [batchAvgVec_apply]
  rw [integral_smul, integral_finsetSum _ fun j _ ↦ hcomp_int j]
  simp_rw [hcomp_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]

/-- Unbiasedness of scalar mini-batch averages: `∫ ω, batchAvgScalar X n ω ∂(batchMeasure μ n) =
∫ ξ, X ξ ∂μ`. -/
theorem integral_batchAvgScalar_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ) {n : ℕ} (hn : 0 < n) :
    ∫ ω, batchAvgScalar X n ω ∂(batchMeasure μ n) = ∫ ξ, X ξ ∂μ := by
  simpa [batchAvgScalar_apply, batchAvgVec_apply, smul_eq_mul] using
    integral_batchAvgVec_eq hX hn

private lemma memLp_batchAvgVec {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Ω → E} (hG : MemLp G 2 μ) (n : ℕ) :
    MemLp (batchAvgVec G n) 2 (batchMeasure μ n) := by
  rw [batchAvgVec_def]
  exact (memLp_finsetSum Finset.univ fun j _ ↦
    hG.comp_measurePreserving (measurePreserving_eval_batchMeasure μ n j)).const_smul (n : ℝ)⁻¹

private lemma memLp_batchAvgScalar {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (n : ℕ) :
    MemLp (batchAvgScalar X n) 2 (batchMeasure μ n) := by
  simpa [batchAvgScalar_def, batchAvgVec_def, smul_eq_mul] using memLp_batchAvgVec hX n

private lemma integral_norm_add_const_sq {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Ω → H} (hX : MemLp X 2 μ) (c : H) :
    ∫ ω, ‖X ω + c‖ ^ 2 ∂μ =
      (∫ ω, ‖X ω‖ ^ 2 ∂μ) + 2 * ⟪∫ ω, X ω ∂μ, c⟫_ℝ + ‖c‖ ^ 2 := by
  have hX_int : Integrable X μ := hX.integrable one_le_two
  have hcross_int : Integrable (fun ω ↦ 2 * ⟪X ω, c⟫_ℝ) μ := by
    simpa [real_inner_comm] using ((innerSL ℝ c).integrable_comp hX_int).const_mul (2 : ℝ)
  have hsum_int : Integrable (fun ω ↦ ‖X ω‖ ^ 2 + 2 * ⟪X ω, c⟫_ℝ) μ :=
    hX.norm.integrable_sq.add hcross_int
  have hcross : ∫ ω, 2 * ⟪X ω, c⟫_ℝ ∂μ = 2 * ⟪∫ ω, X ω ∂μ, c⟫_ℝ := by
    rw [integral_const_mul, show (fun ω ↦ ⟪X ω, c⟫_ℝ) = fun ω ↦ ⟪c, X ω⟫_ℝ from
      funext fun ω ↦ real_inner_comm c (X ω), integral_inner hX_int c, real_inner_comm]
  rw [show (fun ω ↦ ‖X ω + c‖ ^ 2) = fun ω ↦ (‖X ω‖ ^ 2 + 2 * ⟪X ω, c⟫_ℝ) + ‖c‖ ^ 2 from
      funext fun ω ↦ norm_add_sq_real (X ω) c,
    integral_add hsum_int (integrable_const _), integral_add hX.norm.integrable_sq hcross_int,
    hcross, integral_const, probReal_univ, one_smul]

private lemma integral_norm_sub_mean_sq_eq {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Ω → H} (hX : MemLp X 2 μ) :
    ∫ ω, ‖X ω - ∫ ξ, X ξ ∂μ‖ ^ 2 ∂μ = (∫ ω, ‖X ω‖ ^ 2 ∂μ) - ‖∫ ω, X ω ∂μ‖ ^ 2 := by
  simp_rw [sub_eq_add_neg]
  rw [integral_norm_add_const_sq hX (-∫ ξ, X ξ ∂μ), inner_neg_right,
    real_inner_self_eq_norm_sq, norm_neg]
  ring

private lemma integral_norm_sum_mean_zero_sq_pi {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ξ : Ω → H} (hξ : MemLp ξ 2 μ) (hξ_mean : ∫ x, ξ x ∂μ = 0) (n : ℕ) :
    (∫ ω : Fin n → Ω, ‖∑ j : Fin n, ξ (ω j)‖ ^ 2 ∂(batchMeasure μ n)) =
      (n : ℝ) * ∫ x, ‖ξ x‖ ^ 2 ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let μn : Measure (Fin n → Ω) := batchMeasure μ n
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) 0
    have hmp : MeasurePreserving e.symm (μ.prod μn) (batchMeasure μ (n + 1)) := by
      rw [batchMeasure_def]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm
    let S : (Fin n → Ω) → H := fun w ↦ ∑ j : Fin n, ξ (w j)
    have hS_lp : MemLp S 2 μn := memLp_finsetSum Finset.univ fun j _ ↦
      hξ.comp_measurePreserving (measurePreserving_eval_batchMeasure μ n j)
    have hprod_lp : MemLp (fun p : Ω × (Fin n → Ω) ↦ ξ p.1 + S p.2) 2 (μ.prod μn) :=
      (hξ.comp_measurePreserving measurePreserving_fst).add
        (hS_lp.comp_measurePreserving measurePreserving_snd)
    rw [← hmp.integral_comp e.symm.measurableEmbedding
        (fun ω : Fin (n + 1) → Ω ↦ ‖∑ j : Fin (n + 1), ξ (ω j)‖ ^ 2),
      show (fun p : Ω × (Fin n → Ω) ↦ ‖∑ j : Fin (n + 1), ξ (e.symm p j)‖ ^ 2) =
        fun p ↦ ‖ξ p.1 + S p.2‖ ^ 2 from
        funext fun ⟨u, w⟩ ↦ by simp [e, S, Fin.sum_univ_succ],
      integral_prod_symm _ hprod_lp.norm.integrable_sq]
    simp_rw [fun w : Fin n → Ω ↦ show (∫ u : Ω, ‖ξ u + S w‖ ^ 2 ∂μ) =
        (∫ u : Ω, ‖ξ u‖ ^ 2 ∂μ) + ‖S w‖ ^ 2 by
      rw [integral_norm_add_const_sq hξ (S w), hξ_mean, inner_zero_left, mul_zero, add_zero]]
    rw [integral_add (integrable_const _) hS_lp.norm.integrable_sq, integral_const, probReal_univ,
      one_smul, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Exact `1 / n` variance identity for vector mini-batch averages in a Hilbert space. -/
theorem integral_norm_sq_batchAvgVec_sub_eq {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {G : Ω → E} (hG : MemLp G 2 μ) {n : ℕ} (hn : 0 < n) :
    ∫ ω, ‖batchAvgVec G n ω - ∫ ξ, G ξ ∂μ‖ ^ 2 ∂(batchMeasure μ n) =
      (n : ℝ)⁻¹ * ∫ ξ, ‖G ξ - ∫ ξ', G ξ' ∂μ‖ ^ 2 ∂μ := by
  set m : E := ∫ ξ, G ξ ∂μ
  let η : Ω → E := fun ξ ↦ G ξ - m
  have hη_lp : MemLp η 2 μ := hG.sub (memLp_const m)
  have hη_mean : ∫ ξ, η ξ ∂μ = 0 := by
    rw [integral_sub (hG.integrable one_le_two) (integrable_const m),
      integral_const, probReal_univ, one_smul, sub_self]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdiff : ∀ ω : Fin n → Ω,
      batchAvgVec G n ω - m = (n : ℝ)⁻¹ • ∑ j : Fin n, η (ω j) := fun ω ↦
    batchAvgVec_sub_const G hn m ω
  simp_rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), mul_pow]
  rw [integral_const_mul, integral_norm_sum_mean_zero_sq_pi hη_lp hη_mean n]
  dsimp only [η]
  field_simp [hn0]

/-- Vector mini-batch variance scaling (`eq:hat_sigma_n`): per-sample variance `≤ σHat ^ 2` gives
mini-batch variance `≤ σHat ^ 2 / n`. -/
theorem integral_norm_sq_batchAvgVec_sub_le {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {G : Ω → E} (hG : MemLp G 2 μ) {n : ℕ} (hn : 0 < n) {σHat : ℝ}
    (hvar : ∫ ξ, ‖G ξ - ∫ ξ', G ξ' ∂μ‖ ^ 2 ∂μ ≤ σHat ^ 2) :
    ∫ ω, ‖batchAvgVec G n ω - ∫ ξ, G ξ ∂μ‖ ^ 2 ∂(batchMeasure μ n) ≤ σHat ^ 2 / n := by
  rw [integral_norm_sq_batchAvgVec_sub_eq hG hn, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hvar (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Scalar mini-batch variance scaling (`eq:sigma_n`): per-sample variance `≤ σ ^ 2` gives
mini-batch variance `≤ σ ^ 2 / n`. -/
theorem integral_sq_batchAvgScalar_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {n : ℕ} (hn : 0 < n) {σ : ℝ}
    (hvar : ∫ ξ, (X ξ - ∫ ξ', X ξ' ∂μ) ^ 2 ∂μ ≤ σ ^ 2) :
    ∫ ω, (batchAvgScalar X n ω - ∫ ξ, X ξ ∂μ) ^ 2 ∂(batchMeasure μ n) ≤ σ ^ 2 / n := by
  have hvar' : ∫ ξ, ‖X ξ - ∫ ξ', X ξ' ∂μ‖ ^ 2 ∂μ ≤ σ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using hvar
  simpa only [batchAvgScalar_apply, batchAvgVec_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs] using
    integral_norm_sq_batchAvgVec_sub_le hX hn hvar'

/-- Second-moment monotonicity under mini-batch averaging: `∫ ‖batchAvgVec G n‖^2 ≤ ∫ ‖G‖^2`. -/
theorem integral_norm_sq_batchAvgVec_le {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {G : Ω → E} (hG : MemLp G 2 μ) {n : ℕ} (hn : 0 < n) :
    ∫ ω, ‖batchAvgVec G n ω‖ ^ 2 ∂(batchMeasure μ n) ≤ ∫ ξ, ‖G ξ‖ ^ 2 ∂μ := by
  have havg_var := integral_norm_sub_mean_sq_eq (memLp_batchAvgVec hG n)
  rw [integral_batchAvgVec_eq (hG.integrable one_le_two) hn,
    integral_norm_sq_batchAvgVec_sub_eq hG hn, integral_norm_sub_mean_sq_eq hG] at havg_var
  have hmean_le : ‖∫ ξ, G ξ ∂μ‖ ^ 2 ≤ ∫ ξ, ‖G ξ‖ ^ 2 ∂μ := by
    have hnn : 0 ≤ ∫ ξ, ‖G ξ - ∫ ξ', G ξ' ∂μ‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    linarith [integral_norm_sub_mean_sq_eq hG]
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hinv_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
  have heq : ∫ ω, ‖batchAvgVec G n ω‖ ^ 2 ∂(batchMeasure μ n) =
      (1 - (n : ℝ)⁻¹) * ‖∫ ξ, G ξ ∂μ‖ ^ 2 + (n : ℝ)⁻¹ * ∫ ξ, ‖G ξ‖ ^ 2 ∂μ := by
    linarith
  rw [heq]
  have h1n : 0 ≤ 1 - (n : ℝ)⁻¹ := sub_nonneg.mpr hinv_le
  calc (1 - (n : ℝ)⁻¹) * ‖∫ ξ, G ξ ∂μ‖ ^ 2 + (n : ℝ)⁻¹ * ∫ ξ, ‖G ξ‖ ^ 2 ∂μ
      ≤ (1 - (n : ℝ)⁻¹) * ∫ ξ, ‖G ξ‖ ^ 2 ∂μ + (n : ℝ)⁻¹ * ∫ ξ, ‖G ξ‖ ^ 2 ∂μ :=
        add_le_add (mul_le_mul_of_nonneg_left hmean_le h1n) le_rfl
    _ = ∫ ξ, ‖G ξ‖ ^ 2 ∂μ := by ring

/-- Sub-Gaussian parameter scaling for scalar mini-batch averages: if `X - m` is `c`-sub-Gaussian
under `μ`, then `batchAvgScalar X n - m` is `(c / n)`-sub-Gaussian under `batchMeasure μ n`. -/
theorem hasSubgaussianMGF_batchAvgScalar_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {m : ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF (fun ω ↦ X ω - m) c μ) {n : ℕ} (hn : 0 < n) :
    HasSubgaussianMGF (fun ω ↦ batchAvgScalar X n ω - m) (c / (n : ℝ≥0)) (batchMeasure μ n) := by
  have hindep : iIndepFun (fun (j : Fin n) (ω : Fin n → Ω) ↦ X (ω j) - m) (batchMeasure μ n) := by
    rw [batchMeasure_def]
    exact iIndepFun_pi fun _ ↦ hX.aemeasurable
  have hcoord : ∀ j : Fin n,
      HasSubgaussianMGF (fun ω : Fin n → Ω ↦ X (ω j) - m) c (batchMeasure μ n) := fun j ↦ by
    have hmp := (measurePreserving_eval_batchMeasure μ n j).map_eq
    have hmap : HasSubgaussianMGF (fun x ↦ X x - m) c
        ((batchMeasure μ n).map fun ω : Fin n → Ω ↦ ω j) := by rwa [hmp]
    exact HasSubgaussianMGF.of_map (X := fun x ↦ X x - m) (Y := fun ω : Fin n → Ω ↦ ω j)
      (measurable_pi_apply j).aemeasurable hmap
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep (c := fun _ ↦ c)
    (s := Finset.univ) fun j _ ↦ hcoord j
  have hmul := hsum.const_mul (n : ℝ)⁻¹
  refine (hmul.mono (c₂ := c / (n : ℝ≥0)) ?_).congr
    (ae_of_all _ fun ω ↦ (batchAvgScalar_sub_const X hn m ω).symm)
  refine le_of_eq (NNReal.eq ?_)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_div,
    NNReal.coe_natCast]
  change ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * (c : ℝ)) = (c : ℝ) / (n : ℝ)
  field_simp [hn0]

/-- Sub-Gaussian parameter scaling for vector mini-batch averages: if `G - v` is `c`-sub-Gaussian
under `μ`, then `batchAvgVec G n - v` is `(c / n)`-sub-Gaussian under `batchMeasure μ n`. -/
theorem isSubgaussianVec_batchAvgVec_sub {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : Ω → E} {v : E} {c : ℝ≥0} (hG : IsSubgaussianVec (fun ω ↦ G ω - v) c μ)
    {n : ℕ} (hn : 0 < n) :
    IsSubgaussianVec (fun ω ↦ batchAvgVec G n ω - v) (c / (n : ℝ≥0)) (batchMeasure μ n) := by
  rw [isSubgaussianVec_iff]
  intro u
  have hu : HasSubgaussianMGF (fun ω ↦ inner ℝ u (G ω - v) - 0) (‖u‖₊ ^ 2 * c) μ := by
    simpa only [sub_zero] using hG.hasSubgaussianMGF_inner u
  have havg := hasSubgaussianMGF_batchAvgScalar_sub hu hn
  rw [mul_div_assoc] at havg
  refine havg.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [sub_zero, batchAvgScalar_apply, batchAvgVec_sub_const G hn v ω,
    real_inner_smul_right, inner_sum]

private lemma measureReal_abs_sub_gt_sqrt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} {m : ℝ} {c : ℝ≥0}
    (hY : HasSubgaussianMGF (fun ω ↦ Y ω - m) c μ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    μ.real {ω | √(2 * (c : ℝ) * Real.log (2 / δ)) < |Y ω - m|} ≤ δ := by
  have ht : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hlog : Real.log 2 + Real.log (1 / δ) = Real.log (2 / δ) := by
    rw [← Real.log_mul two_ne_zero (one_div_ne_zero hδ0.ne'), mul_one_div]
  have hexp : Real.exp (-Real.log (1 / δ)) = δ := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
  simpa only [hlog, hexp] using hY.measure_abs_gt_sqrt_le ht

/-- High-probability scalar sub-Gaussian deviation bound for `0 < δ ≤ 1` (valid for all `c ≥ 0`). -/
theorem probReal_abs_sub_le_sqrt_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {m : ℝ} {c : ℝ≥0}
    (hY : HasSubgaussianMGF (fun ω ↦ Y ω - m) c μ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ μ.real {ω | |Y ω - m| ≤ √(2 * (c : ℝ) * Real.log (2 / δ))} := by
  let τ : ℝ := √(2 * (c : ℝ) * Real.log (2 / δ))
  have hnm : NullMeasurableSet {ω | τ < |Y ω - m|} μ :=
    hY.aemeasurable.norm.nullMeasurable measurableSet_Ioi
  rw [show {ω | |Y ω - m| ≤ τ} = {ω | τ < |Y ω - m|}ᶜ by ext ω; simp [not_lt],
    probReal_compl_eq_one_sub₀ hnm]
  linarith [measureReal_abs_sub_gt_sqrt_le hY hδ0 hδ1]

private lemma measureReal_norm_sub_gt_sqrt_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Ω → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} {c : ℝ≥0}
    (hV : IsSubgaussianVec (fun ω ↦ V ω - v) c μ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    μ.real {ω | √(8 * (c : ℝ) * (d * Real.log 5 + Real.log (1 / δ))) < ‖V ω - v‖} ≤ δ := by
  rcases eq_zero_or_pos c with rfl | hc
  · have hnull : μ {ω | √(8 * ((0 : ℝ≥0) : ℝ) * (d * Real.log 5 + Real.log (1 / δ))) <
        ‖V ω - v‖} = 0 := by
      simp only [NNReal.coe_zero, mul_zero, zero_mul, Real.sqrt_zero]
      refine measure_mono_null (t := ⋃ j : Fin d, {ω | 0 < |V ω j - v j|}) (fun ω hω ↦ ?_) ?_
      · by_contra hmem
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt, abs_nonpos_iff] at hmem
        have hzero : V ω - v = 0 := by
          ext j
          simpa using hmem j
        simp [hzero] at hω
      · exact measure_iUnion_null fun j ↦
          (hV.hasSubgaussianMGF_coord_euclideanSpace j).measure_abs_pos_eq_zero_of_zero
    simp only [Measure.real, hnull, ENNReal.toReal_zero]
    exact hδ0.le
  · let τ : ℝ := √(8 * (c : ℝ) * (d * Real.log 5 + Real.log (1 / δ)))
    have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    have hlogd : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
    have hrad : 0 ≤ 8 * (c : ℝ) * (d * Real.log 5 + Real.log (1 / δ)) := by positivity
    have hsub : {ω | τ < ‖V ω - v‖} ⊆ {ω | τ ≤ ‖V ω - v‖} := fun _ (h : τ < _) ↦ h.le
    have hc0 : (c : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hc).ne'
    calc μ.real {ω | τ < ‖V ω - v‖}
        ≤ μ.real {ω | τ ≤ ‖V ω - v‖} := measureReal_mono hsub (measure_ne_top μ _)
      _ ≤ 5 ^ d * Real.exp (-τ ^ 2 / (8 * c)) :=
          hV.measure_norm_ge_le_five_pow_mul_exp hc (Real.sqrt_nonneg _)
      _ = δ := by
          have hexp_eq : -τ ^ 2 / (8 * (c : ℝ)) = -(d * Real.log 5 + Real.log (1 / δ)) := by
            dsimp only [τ]
            rw [Real.sq_sqrt hrad]
            field_simp [hc0]
          rw [hexp_eq, one_div, Real.log_inv, neg_add, neg_neg, Real.exp_add, Real.exp_neg,
            Real.exp_log hδ0, ← Real.log_pow, Real.exp_log (by positivity),
            ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- High-probability Euclidean-norm sub-Gaussian deviation bound for `0 < δ ≤ 1`
(valid for all `c ≥ 0` and all dimensions `d`). -/
theorem probReal_norm_sub_le_sqrt_ge {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Ω → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} {c : ℝ≥0}
    (hV : IsSubgaussianVec (fun ω ↦ V ω - v) c μ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ μ.real {ω | ‖V ω - v‖ ≤ √(8 * (c : ℝ) * (d * Real.log 5 + Real.log (1 / δ)))} := by
  let τ : ℝ := √(8 * (c : ℝ) * (d * Real.log 5 + Real.log (1 / δ)))
  have hnm : NullMeasurableSet {ω | τ < ‖V ω - v‖} μ :=
    hV.integrable_norm_euclideanSpace.aemeasurable.nullMeasurable measurableSet_Ioi
  rw [show {ω | ‖V ω - v‖ ≤ τ} = {ω | τ < ‖V ω - v‖}ᶜ by ext ω; simp [not_lt],
    probReal_compl_eq_one_sub₀ hnm]
  linarith [measureReal_norm_sub_gt_sqrt_le hV hδ0 hδ1]

end BatchAverage

/-! ### 2. First-Order Stochastic Oracle and Log-Barrier Gradient Estimators -/

section OracleDefs

/-- First-order stochastic oracle `(F⁰, F¹, ..., Fᵐ, G⁰, G¹, ..., Gᵐ)` on `EuclideanSpace ℝ
(Fin d)` over sample space `Ω` (`ssec:oracle`). -/
@[ext]
structure StochasticOracle (d m : ℕ) (Ω : Type*) where
  /-- Stochastic objective value `F⁰(x, ξ)`. -/
  valObj : EuclideanSpace ℝ (Fin d) → Ω → ℝ
  /-- Stochastic constraint values `Fⁱ(x, ξ)` for `i ∈ Fin m`. -/
  valCon : Fin m → EuclideanSpace ℝ (Fin d) → Ω → ℝ
  /-- Stochastic objective gradient `G⁰(x, ξ)`. -/
  gradObj : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)
  /-- Stochastic constraint gradients `Gⁱ(x, ξ)` for `i ∈ Fin m`. -/
  gradCon : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)

/-- Lower-truncated slack `[v]_a := max a v` used to bound denominator slack estimates away from
zero (`section:experiments`, L1151–1154). -/
def truncSlack (a v : ℝ) : ℝ := max a v

/-- Definitional unfolding of `truncSlack`. -/
theorem truncSlack_def : truncSlack = fun a v ↦ max a v := rfl

@[simp, grind =]
theorem truncSlack_apply (a v : ℝ) : truncSlack a v = max a v := rfl

/-- `truncSlack a v` is bounded below by the truncation threshold `a`. -/
theorem le_truncSlack_left (a v : ℝ) : a ≤ truncSlack a v := le_max_left a v

/-- `truncSlack a v` is bounded below by the raw slack `v`. -/
theorem le_truncSlack_right (a v : ℝ) : v ≤ truncSlack a v := le_max_right a v

/-- Truncating below at `a ≤ u` never increases distance to `u`:
`|truncSlack a v - u| ≤ |v - u|`. -/
theorem abs_truncSlack_sub_le {a v u : ℝ} (hau : a ≤ u) :
    |truncSlack a v - u| ≤ |v - u| := by
  rw [truncSlack_apply]
  rcases le_total v a with hva | hav
  · rw [max_eq_left hva, abs_of_nonpos (sub_nonpos.mpr hau),
      abs_of_nonpos (sub_nonpos.mpr (hva.trans hau))]
    linarith
  · rw [max_eq_right hav]

/-- Algebraic log-barrier gradient estimator `g₀ + η • ∑ i, (barAlpha i)⁻¹ • gCon i`
(`alg:oracle`, L253). -/
noncomputable def lbGradEst {d m : ℕ} (η : ℝ) (g₀ : EuclideanSpace ℝ (Fin d))
    (gCon : Fin m → EuclideanSpace ℝ (Fin d)) (barAlpha : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  g₀ + η • ∑ i : Fin m, (barAlpha i)⁻¹ • gCon i

/-- Definitional unfolding of `lbGradEst`. -/
theorem lbGradEst_def {d m : ℕ} (η : ℝ) :
    lbGradEst (d := d) (m := m) η =
      fun g₀ gCon barAlpha ↦ g₀ + η • ∑ i : Fin m, (barAlpha i)⁻¹ • gCon i := rfl

@[simp, grind =]
theorem lbGradEst_apply {d m : ℕ} (η : ℝ) (g₀ : EuclideanSpace ℝ (Fin d))
    (gCon : Fin m → EuclideanSpace ℝ (Fin d)) (barAlpha : Fin m → ℝ) :
    lbGradEst η g₀ gCon barAlpha = g₀ + η • ∑ i : Fin m, (barAlpha i)⁻¹ • gCon i := rfl

/-- Mini-batch first-order log-barrier gradient estimator (`alg:oracle`, L253). -/
noncomputable def oracleLBGradEst {d m : ℕ} {Ω : Type*} (O : StochasticOracle d m Ω) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Fin n → Ω) : EuclideanSpace ℝ (Fin d) :=
  lbGradEst η (batchAvgVec (O.gradObj x) n ω) (fun i ↦ batchAvgVec (O.gradCon i x) n ω)
    (fun i ↦ -batchAvgScalar (O.valCon i x) n ω)

/-- Definitional unfolding of `oracleLBGradEst`. -/
theorem oracleLBGradEst_def {d m : ℕ} {Ω : Type*} (O : StochasticOracle d m Ω) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    oracleLBGradEst O η x n = fun ω ↦
      lbGradEst η (batchAvgVec (O.gradObj x) n ω) (fun i ↦ batchAvgVec (O.gradCon i x) n ω)
        (fun i ↦ -batchAvgScalar (O.valCon i x) n ω) := rfl

@[simp, grind =]
theorem oracleLBGradEst_apply {d m : ℕ} {Ω : Type*} (O : StochasticOracle d m Ω) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Fin n → Ω) :
    oracleLBGradEst O η x n ω =
      lbGradEst η (batchAvgVec (O.gradObj x) n ω) (fun i ↦ batchAvgVec (O.gradCon i x) n ω)
        (fun i ↦ -batchAvgScalar (O.valCon i x) n ω) := rfl

/-- Truncated mini-batch log-barrier gradient estimator clamping `-F^i_n(x, ω)` below by `a`
(`section:experiments`, L1151–1156). -/
noncomputable def truncOracleLBGradEst {d m : ℕ} {Ω : Type*} (O : StochasticOracle d m Ω) (η a : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Fin n → Ω) : EuclideanSpace ℝ (Fin d) :=
  lbGradEst η (batchAvgVec (O.gradObj x) n ω) (fun i ↦ batchAvgVec (O.gradCon i x) n ω)
    (fun i ↦ truncSlack a (-batchAvgScalar (O.valCon i x) n ω))

/-- Definitional unfolding of `truncOracleLBGradEst`. -/
theorem truncOracleLBGradEst_def {d m : ℕ} {Ω : Type*} (O : StochasticOracle d m Ω) (η a : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    truncOracleLBGradEst O η a x n = fun ω ↦
      lbGradEst η (batchAvgVec (O.gradObj x) n ω) (fun i ↦ batchAvgVec (O.gradCon i x) n ω)
        (fun i ↦ truncSlack a (-batchAvgScalar (O.valCon i x) n ω)) := rfl

@[simp, grind =]
theorem truncOracleLBGradEst_apply {d m : ℕ} {Ω : Type*} (O : StochasticOracle d m Ω) (η a : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Fin n → Ω) :
    truncOracleLBGradEst O η a x n ω =
      lbGradEst η (batchAvgVec (O.gradObj x) n ω) (fun i ↦ batchAvgVec (O.gradCon i x) n ω)
        (fun i ↦ truncSlack a (-batchAvgScalar (O.valCon i x) n ω)) := rfl

end OracleDefs

/-! ### 3. Deterministic Decomposition, Repaired Lemma 1, and Bias Bounds -/

section EstimatorBounds

private lemma norm_lbGradEst_sub_logBarrierGrad_tight_le {d m : ℕ} {P : BarrierProgram d m}
    {x g₀ : EuclideanSpace ℝ (Fin d)} {gCon : Fin m → EuclideanSpace ℝ (Fin d)}
    {barAlpha : Fin m → ℝ} {η e₀ : ℝ} {eCon rCon : Fin m → ℝ}
    (hx : x ∈ P.strictFeasibleSet) (hη : 0 < η) (hbar : ∀ i, 0 < barAlpha i)
    (hg₀ : ‖g₀ - ∇ P.obj x‖ ≤ e₀) (hgCon : ∀ i, ‖gCon i - ∇ (P.con i) x‖ ≤ eCon i)
    (hrCon : ∀ i, |barAlpha i - (-P.con i x)| ≤ rCon i) :
    ‖lbGradEst η g₀ gCon barAlpha - P.logBarrierGrad η x‖ ≤
      e₀ + ∑ i : Fin m, (η / barAlpha i) * eCon i +
        ∑ i : Fin m, η * ‖∇ (P.con i) x‖ * rCon i / ((-P.con i x) * barAlpha i) := by
  have hdiff : lbGradEst η g₀ gCon barAlpha - P.logBarrierGrad η x =
      (g₀ - ∇ P.obj x) +
        ∑ i : Fin m, (η * (barAlpha i)⁻¹) • (gCon i - ∇ (P.con i) x) +
        ∑ i : Fin m, (η * ((barAlpha i)⁻¹ - (-P.con i x)⁻¹)) • ∇ (P.con i) x := by
    rw [lbGradEst_apply, BarrierProgram.logBarrierGrad_apply]
    have hsum : η • ∑ i : Fin m, (barAlpha i)⁻¹ • gCon i -
        η • ∑ i : Fin m, (-P.con i x)⁻¹ • ∇ (P.con i) x =
        ∑ i : Fin m, (η * (barAlpha i)⁻¹) • (gCon i - ∇ (P.con i) x) +
          ∑ i : Fin m, (η * ((barAlpha i)⁻¹ - (-P.con i x)⁻¹)) • ∇ (P.con i) x := by
      rw [← smul_sub, ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [smul_sub, sub_smul, mul_sub, smul_smul]
      abel
    rw [show (g₀ + η • ∑ i : Fin m, (barAlpha i)⁻¹ • gCon i) -
          (∇ P.obj x + η • ∑ i : Fin m, (-P.con i x)⁻¹ • ∇ (P.con i) x) =
        (g₀ - ∇ P.obj x) + (η • ∑ i : Fin m, (barAlpha i)⁻¹ • gCon i -
          η • ∑ i : Fin m, (-P.con i x)⁻¹ • ∇ (P.con i) x) by abel, hsum]
    abel
  rw [hdiff]
  have hnorm_sum1 :
      ‖∑ i : Fin m, (η * (barAlpha i)⁻¹) • (gCon i - ∇ (P.con i) x)‖ ≤
        ∑ i : Fin m, (η / barAlpha i) * eCon i := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hη.le (inv_nonneg.mpr (hbar i).le)),
      ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hgCon i) (div_nonneg hη.le (hbar i).le)
  have hnorm_sum2 :
      ‖∑ i : Fin m, (η * ((barAlpha i)⁻¹ - (-P.con i x)⁻¹)) • ∇ (P.con i) x‖ ≤
        ∑ i : Fin m, η * ‖∇ (P.con i) x‖ * rCon i / ((-P.con i x) * barAlpha i) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hα : 0 < -P.con i x := neg_pos.mpr (hx i)
    have hbi := hbar i
    have hinv_diff : |(barAlpha i)⁻¹ - (-P.con i x)⁻¹| =
        |barAlpha i - (-P.con i x)| / ((-P.con i x) * barAlpha i) := by
      rw [inv_sub_inv hbi.ne' hα.ne', abs_div, abs_sub_comm,
        abs_of_pos (mul_pos hbi hα), mul_comm (barAlpha i) (-P.con i x)]
    rw [norm_smul, norm_mul, Real.norm_of_nonneg hη.le, Real.norm_eq_abs, hinv_diff]
    have hstep : η * (|barAlpha i - (-P.con i x)| / ((-P.con i x) * barAlpha i)) *
        ‖∇ (P.con i) x‖ ≤
        η * (rCon i / ((-P.con i x) * barAlpha i)) * ‖∇ (P.con i) x‖ := by
      gcongr
      exact hrCon i
    refine hstep.trans_eq ?_
    ring
  calc ‖(g₀ - ∇ P.obj x) +
          ∑ i : Fin m, (η * (barAlpha i)⁻¹) • (gCon i - ∇ (P.con i) x) +
          ∑ i : Fin m, (η * ((barAlpha i)⁻¹ - (-P.con i x)⁻¹)) • ∇ (P.con i) x‖
      ≤ ‖(g₀ - ∇ P.obj x) + ∑ i : Fin m, (η * (barAlpha i)⁻¹) • (gCon i - ∇ (P.con i) x)‖ +
          ‖∑ i : Fin m, (η * ((barAlpha i)⁻¹ - (-P.con i x)⁻¹)) • ∇ (P.con i) x‖ :=
        norm_add_le _ _
    _ ≤ (‖g₀ - ∇ P.obj x‖ + ‖∑ i : Fin m, (η * (barAlpha i)⁻¹) • (gCon i - ∇ (P.con i) x)‖) +
          ‖∑ i : Fin m, (η * ((barAlpha i)⁻¹ - (-P.con i x)⁻¹)) • ∇ (P.con i) x‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ e₀ + ∑ i : Fin m, (η / barAlpha i) * eCon i +
          ∑ i : Fin m, η * ‖∇ (P.con i) x‖ * rCon i / ((-P.con i x) * barAlpha i) := by
        gcongr

/-- Deterministic log-barrier gradient error decomposition (without assuming bounded stochastic
gradients `‖G^i‖ ≤ L_i`). -/
theorem norm_lbGradEst_sub_logBarrierGrad_le {d m : ℕ} {P : BarrierProgram d m}
    {x g₀ : EuclideanSpace ℝ (Fin d)} {gCon : Fin m → EuclideanSpace ℝ (Fin d)}
    {barAlpha : Fin m → ℝ} {η e₀ : ℝ} {eCon rCon : Fin m → ℝ}
    (hx : x ∈ P.strictFeasibleSet) (hη : 0 < η) (hbar : ∀ i, 0 < barAlpha i)
    (hg₀ : ‖g₀ - ∇ P.obj x‖ ≤ e₀) (hgCon : ∀ i, ‖gCon i - ∇ (P.con i) x‖ ≤ eCon i)
    (hrCon : ∀ i, |barAlpha i - (-P.con i x)| ≤ rCon i) :
    ‖lbGradEst η g₀ gCon barAlpha - P.logBarrierGrad η x‖ ≤
      e₀ + ∑ i : Fin m, (η / barAlpha i) * eCon i +
        ∑ i : Fin m, η * (‖∇ (P.con i) x‖ + eCon i) * rCon i / ((-P.con i x) * barAlpha i) := by
  refine (norm_lbGradEst_sub_logBarrierGrad_tight_le hx hη hbar hg₀ hgCon hrCon).trans ?_
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
  have hα : 0 < -P.con i x := neg_pos.mpr (hx i)
  have hr_nn : 0 ≤ rCon i := (abs_nonneg _).trans (hrCon i)
  have hle : ‖∇ (P.con i) x‖ ≤ ‖∇ (P.con i) x‖ + eCon i :=
    le_add_of_nonneg_right ((norm_nonneg _).trans (hgCon i))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hη.le) hr_nn)
    (mul_pos hα (hbar i)).le

/-- **Repaired Lemma 1 (`lemma:LBGradEstimatorVarBias`, `eq:delta_bound`)**: union bound over the
`2m + 1` stochastic value and gradient events with Euclidean dimension-dependent vector radii,
positive slack lower bound `0 < (-P.con i x) - radVal i ≤ barAlpha i`, and Lipschitz constraint
gradient norm `‖∇ (P.con i) x‖ ≤ L i`. -/
theorem probReal_norm_lbGradEst_sub_le {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : BarrierProgram d m}
    (O : StochasticOracle d m Ω) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictFeasibleSet)
    {η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 0 < n)
    {cVal : Fin m → ℝ≥0} {cGrad₀ : ℝ≥0} {cGrad : Fin m → ℝ≥0}
    {b₀ : ℝ} {bCon L : Fin m → ℝ} {δVal δGrad : ℝ}
    (hval : ∀ i, HasSubgaussianMGF (fun ξ ↦ O.valCon i x ξ - P.con i x) (cVal i) μ)
    (hgrad₀ : IsSubgaussianVec (fun ξ ↦ O.gradObj x ξ - ∫ ξ', O.gradObj x ξ' ∂μ) cGrad₀ μ)
    (hgrad : ∀ i, IsSubgaussianVec (fun ξ ↦ O.gradCon i x ξ - ∫ ξ', O.gradCon i x ξ' ∂μ)
      (cGrad i) μ)
    (hbias₀ : ‖(∫ ξ, O.gradObj x ξ ∂μ) - ∇ P.obj x‖ ≤ b₀)
    (hbiasCon : ∀ i, ‖(∫ ξ, O.gradCon i x ξ ∂μ) - ∇ (P.con i) x‖ ≤ bCon i)
    (hLip : ∀ i, ‖∇ (P.con i) x‖ ≤ L i)
    (hδVal0 : 0 < δVal) (hδVal1 : δVal ≤ 1)
    (hδGrad0 : 0 < δGrad) (hδGrad1 : δGrad ≤ 1)
    (hslack : ∀ i, 0 < (-P.con i x) - √(2 * ((cVal i : ℝ) / n) * Real.log (2 / δVal))) :
    1 - ((m : ℝ) * δVal + ((m : ℝ) + 1) * δGrad) ≤
      (batchMeasure μ n).real {ω |
        (∀ i, (-P.con i x) - √(2 * ((cVal i : ℝ) / n) * Real.log (2 / δVal)) ≤
          -batchAvgScalar (O.valCon i x) n ω) ∧
        ‖oracleLBGradEst O η x n ω - P.logBarrierGrad η x‖ ≤
          (b₀ + √(8 * ((cGrad₀ : ℝ) / n) * (d * Real.log 5 + Real.log (1 / δGrad)))) +
            ∑ i : Fin m, (η / (-batchAvgScalar (O.valCon i x) n ω)) *
              (bCon i + √(8 * ((cGrad i : ℝ) / n) * (d * Real.log 5 + Real.log (1 / δGrad)))) +
            ∑ i : Fin m, η * L i * √(2 * ((cVal i : ℝ) / n) * Real.log (2 / δVal)) /
              ((-P.con i x) * (-batchAvgScalar (O.valCon i x) n ω))} := by
  let μn := batchMeasure μ n
  let radVal : Fin m → ℝ := fun i ↦ √(2 * ((cVal i : ℝ) / n) * Real.log (2 / δVal))
  let radGrad₀ : ℝ := √(8 * ((cGrad₀ : ℝ) / n) * (d * Real.log 5 + Real.log (1 / δGrad)))
  let radGrad : Fin m → ℝ := fun i ↦
    √(8 * ((cGrad i : ℝ) / n) * (d * Real.log 5 + Real.log (1 / δGrad)))
  have hsubVal : ∀ i : Fin m,
      HasSubgaussianMGF (fun ω ↦ batchAvgScalar (O.valCon i x) n ω - P.con i x)
        (cVal i / (n : ℝ≥0)) μn := fun i ↦ hasSubgaussianMGF_batchAvgScalar_sub (hval i) hn
  have hsubGrad₀ :
      IsSubgaussianVec (fun ω ↦ batchAvgVec (O.gradObj x) n ω - ∫ ξ, O.gradObj x ξ ∂μ)
        (cGrad₀ / (n : ℝ≥0)) μn := isSubgaussianVec_batchAvgVec_sub hgrad₀ hn
  have hsubGrad : ∀ i : Fin m,
      IsSubgaussianVec (fun ω ↦ batchAvgVec (O.gradCon i x) n ω - ∫ ξ, O.gradCon i x ξ ∂μ)
        (cGrad i / (n : ℝ≥0)) μn := fun i ↦ isSubgaussianVec_batchAvgVec_sub (hgrad i) hn
  let Bval : Fin m → Set (Fin n → Ω) := fun i ↦
    {ω | radVal i < |batchAvgScalar (O.valCon i x) n ω - P.con i x|}
  let Bgrad₀ : Set (Fin n → Ω) :=
    {ω | radGrad₀ < ‖batchAvgVec (O.gradObj x) n ω - ∫ ξ, O.gradObj x ξ ∂μ‖}
  let Bgrad : Fin m → Set (Fin n → Ω) := fun i ↦
    {ω | radGrad i < ‖batchAvgVec (O.gradCon i x) n ω - ∫ ξ, O.gradCon i x ξ ∂μ‖}
  let B : Set (Fin n → Ω) := (⋃ i, Bval i) ∪ (Bgrad₀ ∪ ⋃ i, Bgrad i)
  have hB_nm : NullMeasurableSet B μn := by
    refine NullMeasurableSet.union ?_ (NullMeasurableSet.union ?_ ?_)
    · exact NullMeasurableSet.iUnion fun i ↦
        (hsubVal i).aemeasurable.norm.nullMeasurable measurableSet_Ioi
    · exact hsubGrad₀.integrable_norm_euclideanSpace.aemeasurable.nullMeasurable measurableSet_Ioi
    · exact NullMeasurableSet.iUnion fun i ↦
        (hsubGrad i).integrable_norm_euclideanSpace.aemeasurable.nullMeasurable measurableSet_Ioi
  have hB_le : μn.real B ≤ (m : ℝ) * δVal + ((m : ℝ) + 1) * δGrad := by
    have hVal_le : ∀ i : Fin m, μn.real (Bval i) ≤ δVal := fun i ↦ by
      simpa only [Bval, radVal, NNReal.coe_div, NNReal.coe_natCast] using
        measureReal_abs_sub_gt_sqrt_le (hsubVal i) hδVal0 hδVal1
    have hGrad₀_le : μn.real Bgrad₀ ≤ δGrad := by
      simpa only [Bgrad₀, radGrad₀, NNReal.coe_div, NNReal.coe_natCast] using
        measureReal_norm_sub_gt_sqrt_le hsubGrad₀ hδGrad0 hδGrad1
    have hGrad_le : ∀ i : Fin m, μn.real (Bgrad i) ≤ δGrad := fun i ↦ by
      simpa only [Bgrad, radGrad, NNReal.coe_div, NNReal.coe_natCast] using
        measureReal_norm_sub_gt_sqrt_le (hsubGrad i) hδGrad0 hδGrad1
    have hUval : μn.real (⋃ i : Fin m, Bval i) ≤ (m : ℝ) * δVal := by
      have hU : (⋃ i : Fin m, Bval i) = ⋃ i ∈ (Finset.univ : Finset (Fin m)), Bval i := by
        ext ω; simp
      rw [hU]
      calc μn.real (⋃ i ∈ (Finset.univ : Finset (Fin m)), Bval i)
          ≤ ∑ i ∈ Finset.univ, μn.real (Bval i) := measureReal_biUnion_finset_le Finset.univ _
        _ ≤ ∑ _i ∈ Finset.univ, δVal := Finset.sum_le_sum fun i _ ↦ hVal_le i
        _ = (m : ℝ) * δVal := by simp
    have hUgrad : μn.real (⋃ i : Fin m, Bgrad i) ≤ (m : ℝ) * δGrad := by
      have hU : (⋃ i : Fin m, Bgrad i) = ⋃ i ∈ (Finset.univ : Finset (Fin m)), Bgrad i := by
        ext ω; simp
      rw [hU]
      calc μn.real (⋃ i ∈ (Finset.univ : Finset (Fin m)), Bgrad i)
          ≤ ∑ i ∈ Finset.univ, μn.real (Bgrad i) := measureReal_biUnion_finset_le Finset.univ _
        _ ≤ ∑ _i ∈ Finset.univ, δGrad := Finset.sum_le_sum fun i _ ↦ hGrad_le i
        _ = (m : ℝ) * δGrad := by simp
    calc μn.real B
        ≤ μn.real (⋃ i, Bval i) + μn.real (Bgrad₀ ∪ ⋃ i, Bgrad i) :=
          measureReal_union_le _ _
      _ ≤ μn.real (⋃ i, Bval i) + (μn.real Bgrad₀ + μn.real (⋃ i, Bgrad i)) := by
          gcongr; exact measureReal_union_le _ _
      _ ≤ (m : ℝ) * δVal + (δGrad + (m : ℝ) * δGrad) := by gcongr
      _ = (m : ℝ) * δVal + ((m : ℝ) + 1) * δGrad := by ring
  have hsub_good : Bᶜ ⊆ {ω |
      (∀ i, (-P.con i x) - radVal i ≤ -batchAvgScalar (O.valCon i x) n ω) ∧
      ‖oracleLBGradEst O η x n ω - P.logBarrierGrad η x‖ ≤
        (b₀ + radGrad₀) +
          ∑ i : Fin m, (η / (-batchAvgScalar (O.valCon i x) n ω)) * (bCon i + radGrad i) +
          ∑ i : Fin m, η * L i * radVal i /
            ((-P.con i x) * (-batchAvgScalar (O.valCon i x) n ω))} := by
    intro ω hω
    have hval_ok : ∀ i, |(-batchAvgScalar (O.valCon i x) n ω) - (-P.con i x)| ≤ radVal i := by
      intro i
      have hnot : ¬ ω ∈ Bval i := fun hm ↦
        hω (Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i, hm⟩))
      have hle : |batchAvgScalar (O.valCon i x) n ω - P.con i x| ≤ radVal i := not_lt.mp hnot
      rwa [show (-batchAvgScalar (O.valCon i x) n ω) - (-P.con i x) =
        -(batchAvgScalar (O.valCon i x) n ω - P.con i x) by ring, abs_neg]
    have hgrad₀_ok : ‖batchAvgVec (O.gradObj x) n ω - ∇ P.obj x‖ ≤ b₀ + radGrad₀ := by
      have hnot : ¬ ω ∈ Bgrad₀ := fun hm ↦
        hω (Set.mem_union_right _ (Set.mem_union_left _ hm))
      have hle : ‖batchAvgVec (O.gradObj x) n ω - ∫ ξ, O.gradObj x ξ ∂μ‖ ≤ radGrad₀ :=
        not_lt.mp hnot
      calc ‖batchAvgVec (O.gradObj x) n ω - ∇ P.obj x‖
          = ‖(batchAvgVec (O.gradObj x) n ω - ∫ ξ, O.gradObj x ξ ∂μ) +
              ((∫ ξ, O.gradObj x ξ ∂μ) - ∇ P.obj x)‖ := by congr 1; abel
        _ ≤ ‖batchAvgVec (O.gradObj x) n ω - ∫ ξ, O.gradObj x ξ ∂μ‖ +
              ‖(∫ ξ, O.gradObj x ξ ∂μ) - ∇ P.obj x‖ := norm_add_le _ _
        _ ≤ radGrad₀ + b₀ := add_le_add hle hbias₀
        _ = b₀ + radGrad₀ := add_comm _ _
    have hgrad_ok : ∀ i, ‖batchAvgVec (O.gradCon i x) n ω - ∇ (P.con i) x‖ ≤
        bCon i + radGrad i := fun i ↦ by
      have hnot : ¬ ω ∈ Bgrad i := fun hm ↦
        hω (Set.mem_union_right _ (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, hm⟩)))
      have hle : ‖batchAvgVec (O.gradCon i x) n ω - ∫ ξ, O.gradCon i x ξ ∂μ‖ ≤ radGrad i :=
        not_lt.mp hnot
      calc ‖batchAvgVec (O.gradCon i x) n ω - ∇ (P.con i) x‖
          = ‖(batchAvgVec (O.gradCon i x) n ω - ∫ ξ, O.gradCon i x ξ ∂μ) +
              ((∫ ξ, O.gradCon i x ξ ∂μ) - ∇ (P.con i) x)‖ := by congr 1; abel
        _ ≤ ‖batchAvgVec (O.gradCon i x) n ω - ∫ ξ, O.gradCon i x ξ ∂μ‖ +
              ‖(∫ ξ, O.gradCon i x ξ ∂μ) - ∇ (P.con i) x‖ := norm_add_le _ _
        _ ≤ radGrad i + bCon i := add_le_add hle (hbiasCon i)
        _ = bCon i + radGrad i := add_comm _ _
    have hbar_ge : ∀ i, (-P.con i x) - radVal i ≤ -batchAvgScalar (O.valCon i x) n ω := fun i ↦ by
      linarith [(abs_le.mp (hval_ok i)).1]
    have hbar_pos : ∀ i, 0 < -batchAvgScalar (O.valCon i x) n ω := fun i ↦
      lt_of_lt_of_le (hslack i) (hbar_ge i)
    refine ⟨hbar_ge, ?_⟩
    rw [oracleLBGradEst_apply]
    refine (norm_lbGradEst_sub_logBarrierGrad_tight_le hx hη hbar_pos hgrad₀_ok hgrad_ok
      hval_ok).trans ?_
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
    have hα : 0 < -P.con i x := neg_pos.mpr (hx i)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hLip i) hη.le) (Real.sqrt_nonneg _))
      (mul_pos hα (hbar_pos i)).le
  calc 1 - ((m : ℝ) * δVal + ((m : ℝ) + 1) * δGrad)
      ≤ 1 - μn.real B := by linarith
    _ = μn.real Bᶜ := (probReal_compl_eq_one_sub₀ hB_nm).symm
    _ ≤ μn.real _ := measureReal_mono hsub_good (measure_ne_top μn _)

/-- General Cauchy–Schwarz bias bound for any measurable lower-bounded slack estimator `barAlpha`
satisfying `cLo i ≤ barAlpha i ω` and `|barAlpha i ω - (-P.con i x)| ≤ |F_n^i(x, ω) - f^i(x)|`
almost surely. -/
theorem norm_integral_lbGradEst_sub_le_of_ae_ge {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : BarrierProgram d m}
    (O : StochasticOracle d m Ω) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictFeasibleSet)
    {η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 0 < n)
    {barAlpha : Fin m → (Fin n → Ω) → ℝ} {cLo σ : Fin m → ℝ} {b₀ : ℝ} {bCon : Fin m → ℝ}
    (hbar_meas : ∀ i, AEStronglyMeasurable (barAlpha i) (batchMeasure μ n))
    (hcLo_pos : ∀ i, 0 < cLo i)
    (hbar_ge : ∀ i, ∀ᵐ ω ∂(batchMeasure μ n), cLo i ≤ barAlpha i ω)
    (hbar_err : ∀ i, ∀ᵐ ω ∂(batchMeasure μ n),
      |barAlpha i ω - (-P.con i x)| ≤ |batchAvgScalar (O.valCon i x) n ω - P.con i x|)
    (hval_lp : ∀ i, MemLp (O.valCon i x) 2 μ)
    (hval_mean : ∀ i, ∫ ξ, O.valCon i x ξ ∂μ = P.con i x)
    (hσ_nn : ∀ i, 0 ≤ σ i)
    (hval_var : ∀ i, ∫ ξ, (O.valCon i x ξ - P.con i x) ^ 2 ∂μ ≤ σ i ^ 2)
    (hgrad₀_int : Integrable (O.gradObj x) μ)
    (hgrad_lp : ∀ i, MemLp (O.gradCon i x) 2 μ)
    (hbias₀ : ‖(∫ ξ, O.gradObj x ξ ∂μ) - ∇ P.obj x‖ ≤ b₀)
    (hbiasCon : ∀ i, ‖(∫ ξ, O.gradCon i x ξ ∂μ) - ∇ (P.con i) x‖ ≤ bCon i) :
    ‖(∫ ω, lbGradEst η (batchAvgVec (O.gradObj x) n ω)
        (fun i ↦ batchAvgVec (O.gradCon i x) n ω) (fun i ↦ barAlpha i ω) ∂(batchMeasure μ n)) -
        P.logBarrierGrad η x‖ ≤
      b₀ + ∑ i : Fin m, (η / (-P.con i x)) * bCon i +
        ∑ i : Fin m, (η / (cLo i * (-P.con i x))) *
          √(∫ ω, ‖batchAvgVec (O.gradCon i x) n ω‖ ^ 2 ∂(batchMeasure μ n)) *
          (σ i / √n) := by
  let μn := batchMeasure μ n
  let g₀ : (Fin n → Ω) → EuclideanSpace ℝ (Fin d) := batchAvgVec (O.gradObj x) n
  let gCon : Fin m → (Fin n → Ω) → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ batchAvgVec (O.gradCon i x) n
  have hg₀_int : Integrable g₀ μn := by
    rw [show g₀ = fun ω ↦ (n : ℝ)⁻¹ • ∑ j : Fin n, O.gradObj x (ω j) from rfl]
    exact (integrable_finsetSum Finset.univ fun j _ ↦
      (measurePreserving_eval_batchMeasure μ n j).integrable_comp_of_integrable hgrad₀_int).smul
      (n : ℝ)⁻¹
  have hgCon_lp : ∀ i, MemLp (gCon i) 2 μn := fun i ↦ memLp_batchAvgVec (hgrad_lp i) n
  have hgCon_int : ∀ i, Integrable (gCon i) μn := fun i ↦ (hgCon_lp i).integrable one_le_two
  let termBias : Fin m → (Fin n → Ω) → EuclideanSpace ℝ (Fin d) := fun i ω ↦
    (-P.con i x)⁻¹ • (gCon i ω - ∇ (P.con i) x)
  let termVar : Fin m → (Fin n → Ω) → EuclideanSpace ℝ (Fin d) := fun i ω ↦
    ((barAlpha i ω)⁻¹ - (-P.con i x)⁻¹) • gCon i ω
  have htermBias_int : ∀ i, Integrable (termBias i) μn := fun i ↦
    ((hgCon_int i).sub (integrable_const _)).smul (-P.con i x)⁻¹
  have htermVar_int : ∀ i, Integrable (termVar i) μn := fun i ↦ by
    have haes : AEStronglyMeasurable (termVar i) μn :=
      ((hbar_meas i).aemeasurable.inv.sub aemeasurable_const).aestronglyMeasurable.smul
        (hgCon_lp i).aestronglyMeasurable
    have hbound : ∀ᵐ ω ∂μn,
        ‖termVar i ω‖ ≤ ((cLo i)⁻¹ + (-P.con i x)⁻¹) * ‖gCon i ω‖ := by
      filter_upwards [hbar_ge i] with ω hω
      have hpos : 0 < barAlpha i ω := lt_of_lt_of_le (hcLo_pos i) hω
      have hα : 0 < -P.con i x := neg_pos.mpr (hx i)
      have habs : |(barAlpha i ω)⁻¹ - (-P.con i x)⁻¹| ≤ (cLo i)⁻¹ + (-P.con i x)⁻¹ :=
        (abs_sub _ _).trans <| add_le_add
          (by rw [abs_of_pos (inv_pos.mpr hpos)]; exact inv_anti₀ (hcLo_pos i) hω)
          (by rw [abs_of_pos (inv_pos.mpr hα)])
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
    exact Integrable.mono' ((hgCon_int i).norm.const_mul _) haes hbound
  have hterm_int : ∀ i, Integrable (fun ω ↦ (barAlpha i ω)⁻¹ • gCon i ω) μn := fun i ↦ by
    have heq : (fun ω ↦ (barAlpha i ω)⁻¹ • gCon i ω) =
        fun ω ↦ termBias i ω + termVar i ω + (-P.con i x)⁻¹ • ∇ (P.con i) x := by
      ext ω; simp [termBias, termVar, smul_sub]; ring
    rw [heq]
    exact ((htermBias_int i).add (htermVar_int i)).add (integrable_const _)
  have hEst_int : Integrable (fun ω ↦ lbGradEst η (g₀ ω) (fun i ↦ gCon i ω)
      (fun i ↦ barAlpha i ω)) μn := by
    simp_rw [lbGradEst_apply]
    exact hg₀_int.add ((integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i).smul η)
  have hmean_eq :
      (∫ ω, lbGradEst η (g₀ ω) (fun i ↦ gCon i ω) (fun i ↦ barAlpha i ω) ∂μn) -
        P.logBarrierGrad η x =
      ((∫ ω, g₀ ω ∂μn) - ∇ P.obj x) +
        η • ∑ i : Fin m, ((∫ ω, termBias i ω ∂μn) + ∫ ω, termVar i ω ∂μn) := by
    have hsplit : ∀ ω,
        lbGradEst η (g₀ ω) (fun i ↦ gCon i ω) (fun i ↦ barAlpha i ω) - P.logBarrierGrad η x =
          (g₀ ω - ∇ P.obj x) + η • ∑ i : Fin m, (termBias i ω + termVar i ω) := fun ω ↦ by
      rw [lbGradEst_apply, BarrierProgram.logBarrierGrad_apply]
      have hterm_eq : ∀ i, termBias i ω + termVar i ω =
          (barAlpha i ω)⁻¹ • gCon i ω - (-P.con i x)⁻¹ • ∇ (P.con i) x := fun i ↦ by
        simp only [termBias, termVar, smul_sub, sub_smul]; abel
      simp_rw [hterm_eq, Finset.sum_sub_distrib, smul_sub]
      abel
    calc (∫ ω, lbGradEst η (g₀ ω) (fun i ↦ gCon i ω) (fun i ↦ barAlpha i ω) ∂μn) -
          P.logBarrierGrad η x
        = ∫ ω, (lbGradEst η (g₀ ω) (fun i ↦ gCon i ω) (fun i ↦ barAlpha i ω) -
            P.logBarrierGrad η x) ∂μn := by
          rw [integral_sub hEst_int (integrable_const _), integral_const, probReal_univ, one_smul]
      _ = ∫ ω, ((g₀ ω - ∇ P.obj x) + η • ∑ i : Fin m, (termBias i ω + termVar i ω)) ∂μn :=
          integral_congr_ae (ae_of_all _ hsplit)
      _ = (∫ ω, (g₀ ω - ∇ P.obj x) ∂μn) +
            η • ∑ i : Fin m, ((∫ ω, termBias i ω ∂μn) + ∫ ω, termVar i ω ∂μn) := by
          have hterm_sum_int : ∀ i : Fin m, Integrable (fun ω ↦ termBias i ω + termVar i ω) μn :=
            fun i ↦ (htermBias_int i).add (htermVar_int i)
          have hg₀_sub_int : Integrable (fun ω ↦ g₀ ω - ∇ P.obj x) μn :=
            hg₀_int.sub (integrable_const _)
          have hsum_int :
              Integrable (fun ω ↦ η • ∑ i : Fin m, (termBias i ω + termVar i ω)) μn :=
            (integrable_finsetSum Finset.univ fun i _ ↦ hterm_sum_int i).smul η
          rw [integral_add hg₀_sub_int hsum_int, integral_smul,
            integral_finsetSum Finset.univ fun i _ ↦ hterm_sum_int i]
          congr 2
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact integral_add (htermBias_int i) (htermVar_int i)
      _ = ((∫ ω, g₀ ω ∂μn) - ∇ P.obj x) +
            η • ∑ i : Fin m, ((∫ ω, termBias i ω ∂μn) + ∫ ω, termVar i ω ∂μn) := by
          rw [integral_sub hg₀_int (integrable_const _), integral_const, probReal_univ, one_smul]
  have hpart0 : ‖(∫ ω, g₀ ω ∂μn) - ∇ P.obj x‖ ≤ b₀ := by
    rwa [integral_batchAvgVec_eq hgrad₀_int hn]
  have hpartBias : ∀ i : Fin m, ‖η • ∫ ω, termBias i ω ∂μn‖ ≤ (η / (-P.con i x)) * bCon i :=
    fun i ↦ by
      have hα : 0 < -P.con i x := neg_pos.mpr (hx i)
      have hint_eq : ∫ ω, termBias i ω ∂μn =
          (-P.con i x)⁻¹ • ((∫ ξ, O.gradCon i x ξ ∂μ) - ∇ (P.con i) x) := by
        simp_rw [termBias]
        rw [integral_smul, integral_sub (hgCon_int i) (integrable_const _), integral_const,
          probReal_univ, one_smul,
          integral_batchAvgVec_eq ((hgrad_lp i).integrable one_le_two) hn]
      rw [hint_eq, smul_smul, norm_smul,
        Real.norm_of_nonneg (mul_nonneg hη.le (inv_nonneg.mpr hα.le)), ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (hbiasCon i) (div_nonneg hη.le hα.le)
  have hpartVar : ∀ i : Fin m,
      ‖η • ∫ ω, termVar i ω ∂μn‖ ≤
        (η / (cLo i * (-P.con i x))) * √(∫ ω, ‖gCon i ω‖ ^ 2 ∂μn) * (σ i / √n) := fun i ↦ by
    have hα : 0 < -P.con i x := neg_pos.mpr (hx i)
    have hden_pos : 0 < cLo i * (-P.con i x) := mul_pos (hcLo_pos i) hα
    let errVal : (Fin n → Ω) → ℝ := fun ω ↦ |batchAvgScalar (O.valCon i x) n ω - P.con i x|
    have herr_lp : MemLp errVal 2 μn :=
      ((memLp_batchAvgScalar (hval_lp i) n).sub (memLp_const (P.con i x))).norm
    have hprod_int : Integrable (fun ω ↦ (cLo i * (-P.con i x))⁻¹ * (‖gCon i ω‖ * errVal ω)) μn :=
      ((hgCon_lp i).norm.integrable_mul herr_lp).const_mul _
    have hpt_le : ∀ᵐ ω ∂μn,
        ‖termVar i ω‖ ≤ (cLo i * (-P.con i x))⁻¹ * (‖gCon i ω‖ * errVal ω) := by
      filter_upwards [hbar_ge i, hbar_err i] with ω hge herr
      have hbar_pos : 0 < barAlpha i ω := lt_of_lt_of_le (hcLo_pos i) hge
      have hinv : |(barAlpha i ω)⁻¹ - (-P.con i x)⁻¹| ≤
          errVal ω / (cLo i * (-P.con i x)) := by
        rw [inv_sub_inv hbar_pos.ne' hα.ne', abs_div, abs_sub_comm,
          abs_of_pos (mul_pos hbar_pos hα)]
        calc |barAlpha i ω - (-P.con i x)| / (barAlpha i ω * (-P.con i x))
            ≤ errVal ω / (barAlpha i ω * (-P.con i x)) :=
              div_le_div_of_nonneg_right herr (mul_pos hbar_pos hα).le
          _ ≤ errVal ω / (cLo i * (-P.con i x)) :=
              div_le_div_of_nonneg_left (abs_nonneg _) hden_pos
                (mul_le_mul_of_nonneg_right hge hα.le)
      rw [norm_smul, Real.norm_eq_abs]
      calc |(barAlpha i ω)⁻¹ - (-P.con i x)⁻¹| * ‖gCon i ω‖
          ≤ (errVal ω / (cLo i * (-P.con i x))) * ‖gCon i ω‖ := by gcongr
        _ = (cLo i * (-P.con i x))⁻¹ * (‖gCon i ω‖ * errVal ω) := by ring
    have hint_le : ∫ ω, ‖termVar i ω‖ ∂μn ≤
        (cLo i * (-P.con i x))⁻¹ * ∫ ω, ‖gCon i ω‖ * errVal ω ∂μn := by
      rw [← integral_const_mul]
      exact integral_mono_ae (htermVar_int i).norm hprod_int hpt_le
    have hcs : ∫ ω, ‖gCon i ω‖ * errVal ω ∂μn ≤
        √(∫ ω, ‖gCon i ω‖ ^ 2 ∂μn) * √(∫ ω, errVal ω ^ 2 ∂μn) := by
      have hpq : Real.HolderConjugate (2 : ℝ) 2 := ⟨by norm_num, by norm_num, by norm_num⟩
      have h2_mem_g : MemLp (fun ω ↦ ‖gCon i ω‖) (ENNReal.ofReal 2) μn := by
        simpa using (hgCon_lp i).norm
      have h2_mem_e : MemLp errVal (ENNReal.ofReal 2) μn := by simpa using herr_lp
      have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
        (ae_of_all _ fun ω ↦ norm_nonneg (gCon i ω))
        (ae_of_all _ fun ω ↦ abs_nonneg _) h2_mem_g h2_mem_e
      simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hholder
      exact hholder
    have hvar_err : ∫ ω, errVal ω ^ 2 ∂μn ≤ σ i ^ 2 / n := by
      have hsq_eq : (fun ω ↦ errVal ω ^ 2) =
          fun ω ↦ (batchAvgScalar (O.valCon i x) n ω - P.con i x) ^ 2 := by
        ext ω; simp [errVal, sq_abs]
      rw [hsq_eq, ← hval_mean i]
      exact integral_sq_batchAvgScalar_sub_le (hval_lp i) hn
        (by rw [hval_mean i]; exact hval_var i)
    have hsqrt_err : √(∫ ω, errVal ω ^ 2 ∂μn) ≤ σ i / √n := by
      calc √(∫ ω, errVal ω ^ 2 ∂μn)
          ≤ √(σ i ^ 2 / n) := Real.sqrt_le_sqrt hvar_err
        _ = √(σ i ^ 2) / √n := Real.sqrt_div (sq_nonneg _) _
        _ = σ i / √n := by rw [Real.sqrt_sq (hσ_nn i)]
    calc ‖η • ∫ ω, termVar i ω ∂μn‖
        = η * ‖∫ ω, termVar i ω ∂μn‖ := by rw [norm_smul, Real.norm_of_nonneg hη.le]
      _ ≤ η * ∫ ω, ‖termVar i ω‖ ∂μn := by
          gcongr; exact norm_integral_le_integral_norm _
      _ ≤ η * ((cLo i * (-P.con i x))⁻¹ * ∫ ω, ‖gCon i ω‖ * errVal ω ∂μn) := by
          gcongr
      _ ≤ η * ((cLo i * (-P.con i x))⁻¹ *
            (√(∫ ω, ‖gCon i ω‖ ^ 2 ∂μn) * (σ i / √n))) := by
          gcongr
          exact hcs.trans (mul_le_mul_of_nonneg_left hsqrt_err (Real.sqrt_nonneg _))
      _ = (η / (cLo i * (-P.con i x))) * √(∫ ω, ‖gCon i ω‖ ^ 2 ∂μn) * (σ i / √n) := by
          ring
  rw [hmean_eq]
  calc ‖((∫ ω, g₀ ω ∂μn) - ∇ P.obj x) +
          η • ∑ i : Fin m, ((∫ ω, termBias i ω ∂μn) + ∫ ω, termVar i ω ∂μn)‖
      ≤ ‖(∫ ω, g₀ ω ∂μn) - ∇ P.obj x‖ +
          ‖η • ∑ i : Fin m, ((∫ ω, termBias i ω ∂μn) + ∫ ω, termVar i ω ∂μn)‖ :=
        norm_add_le _ _
    _ = ‖(∫ ω, g₀ ω ∂μn) - ∇ P.obj x‖ +
          ‖∑ i : Fin m, (η • ∫ ω, termBias i ω ∂μn + η • ∫ ω, termVar i ω ∂μn)‖ := by
        congr 1
        rw [Finset.smul_sum]
        refine congrArg norm (Finset.sum_congr rfl fun i _ ↦ smul_add _ _ _)
    _ ≤ b₀ + ∑ i : Fin m, (‖η • ∫ ω, termBias i ω ∂μn‖ + ‖η • ∫ ω, termVar i ω ∂μn‖) := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_add_le _ _)
    _ ≤ b₀ + ∑ i : Fin m, ((η / (-P.con i x)) * bCon i +
          (η / (cLo i * (-P.con i x))) * √(∫ ω, ‖gCon i ω‖ ^ 2 ∂μn) * (σ i / √n)) := by
        gcongr with i
        · exact hpartBias i
        · exact hpartVar i
    _ = b₀ + ∑ i : Fin m, (η / (-P.con i x)) * bCon i +
          ∑ i : Fin m, (η / (cLo i * (-P.con i x))) *
            √(∫ ω, ‖gCon i ω‖ ^ 2 ∂μn) * (σ i / √n) := by
        rw [Finset.sum_add_distrib]; ring

/-- **Expectation bias bound for the truncated log-barrier gradient estimator (`appendix:bias`,
L1151–1156, L1499–1516)**: for truncation `0 < a ≤ -P.con i x`, the bias is bounded via
Cauchy–Schwarz in terms of `√(∫ ‖G_n^i‖^2)` and `σ_i / √n`. -/
theorem norm_integral_lbGradEst_sub_le {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : BarrierProgram d m}
    (O : StochasticOracle d m Ω) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictFeasibleSet)
    {η a : ℝ} (hη : 0 < η) (ha_pos : 0 < a) (ha_le : ∀ i, a ≤ -P.con i x)
    {n : ℕ} (hn : 0 < n) {σ : Fin m → ℝ} {b₀ : ℝ} {bCon : Fin m → ℝ}
    (hval_lp : ∀ i, MemLp (O.valCon i x) 2 μ)
    (hval_mean : ∀ i, ∫ ξ, O.valCon i x ξ ∂μ = P.con i x)
    (hσ_nn : ∀ i, 0 ≤ σ i)
    (hval_var : ∀ i, ∫ ξ, (O.valCon i x ξ - P.con i x) ^ 2 ∂μ ≤ σ i ^ 2)
    (hgrad₀_int : Integrable (O.gradObj x) μ)
    (hgrad_lp : ∀ i, MemLp (O.gradCon i x) 2 μ)
    (hbias₀ : ‖(∫ ξ, O.gradObj x ξ ∂μ) - ∇ P.obj x‖ ≤ b₀)
    (hbiasCon : ∀ i, ‖(∫ ξ, O.gradCon i x ξ ∂μ) - ∇ (P.con i) x‖ ≤ bCon i) :
    ‖(∫ ω, truncOracleLBGradEst O η a x n ω ∂(batchMeasure μ n)) - P.logBarrierGrad η x‖ ≤
      b₀ + ∑ i : Fin m, (η / (-P.con i x)) * bCon i +
        ∑ i : Fin m, (η / (a * (-P.con i x))) *
          √(∫ ω, ‖batchAvgVec (O.gradCon i x) n ω‖ ^ 2 ∂(batchMeasure μ n)) *
          (σ i / √n) := by
  let barAlpha : Fin m → (Fin n → Ω) → ℝ :=
    fun i ω ↦ truncSlack a (-batchAvgScalar (O.valCon i x) n ω)
  have hbar_meas : ∀ i, AEStronglyMeasurable (barAlpha i) (batchMeasure μ n) := fun i ↦
    (continuous_const.max continuous_neg).comp_aestronglyMeasurable
      (memLp_batchAvgScalar (hval_lp i) n).aestronglyMeasurable
  have hbar_ge : ∀ i, ∀ᵐ ω ∂(batchMeasure μ n), a ≤ barAlpha i ω := fun i ↦
    ae_of_all _ fun ω ↦ le_truncSlack_left a _
  have hbar_err : ∀ i, ∀ᵐ ω ∂(batchMeasure μ n),
      |barAlpha i ω - (-P.con i x)| ≤ |batchAvgScalar (O.valCon i x) n ω - P.con i x| :=
    fun i ↦ ae_of_all _ fun ω ↦ by
      refine (abs_truncSlack_sub_le (ha_le i)).trans_eq ?_
      rw [show -batchAvgScalar (O.valCon i x) n ω - -P.con i x =
        -(batchAvgScalar (O.valCon i x) n ω - P.con i x) by ring, abs_neg]
  simpa only [truncOracleLBGradEst_apply] using
    norm_integral_lbGradEst_sub_le_of_ae_ge O hx hη hn hbar_meas (fun _ ↦ ha_pos)
      hbar_ge hbar_err hval_lp hval_mean hσ_nn hval_var hgrad₀_int hgrad_lp hbias₀ hbiasCon

/-- **Expectation bias bound under half-slack stability (`appendix:bias`, L289, L1513)**: when
`(-P.con i x) / 2 ≤ truncSlack a (-F_n^i(x, ω))` almost surely and `∫ ‖G^i‖^2 ≤ L_i^2`, the
bias bound matches `L_i` and `(-P.con i x)^2` with sharp constant `2`. -/
theorem norm_integral_lbGradEst_sub_le_of_ae_half {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : BarrierProgram d m}
    (O : StochasticOracle d m Ω) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictFeasibleSet)
    {η a : ℝ} (hη : 0 < η) (ha_le : ∀ i, a ≤ -P.con i x)
    {n : ℕ} (hn : 0 < n) {σ L : Fin m → ℝ} {b₀ : ℝ} {bCon : Fin m → ℝ}
    (hhalf : ∀ i, ∀ᵐ ω ∂(batchMeasure μ n),
      (-P.con i x) / 2 ≤ truncSlack a (-batchAvgScalar (O.valCon i x) n ω))
    (hval_lp : ∀ i, MemLp (O.valCon i x) 2 μ)
    (hval_mean : ∀ i, ∫ ξ, O.valCon i x ξ ∂μ = P.con i x)
    (hσ_nn : ∀ i, 0 ≤ σ i)
    (hval_var : ∀ i, ∫ ξ, (O.valCon i x ξ - P.con i x) ^ 2 ∂μ ≤ σ i ^ 2)
    (hgrad₀_int : Integrable (O.gradObj x) μ)
    (hgrad_lp : ∀ i, MemLp (O.gradCon i x) 2 μ)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hgrad_sq : ∀ i, ∫ ξ, ‖O.gradCon i x ξ‖ ^ 2 ∂μ ≤ L i ^ 2)
    (hbias₀ : ‖(∫ ξ, O.gradObj x ξ ∂μ) - ∇ P.obj x‖ ≤ b₀)
    (hbiasCon : ∀ i, ‖(∫ ξ, O.gradCon i x ξ ∂μ) - ∇ (P.con i) x‖ ≤ bCon i) :
    ‖(∫ ω, truncOracleLBGradEst O η a x n ω ∂(batchMeasure μ n)) - P.logBarrierGrad η x‖ ≤
      b₀ + ∑ i : Fin m, (η / (-P.con i x)) * bCon i +
        ∑ i : Fin m, 2 * η * L i * (σ i / √n) / (-P.con i x) ^ 2 := by
  let barAlpha : Fin m → (Fin n → Ω) → ℝ :=
    fun i ω ↦ truncSlack a (-batchAvgScalar (O.valCon i x) n ω)
  have hbar_meas : ∀ i, AEStronglyMeasurable (barAlpha i) (batchMeasure μ n) := fun i ↦
    (continuous_const.max continuous_neg).comp_aestronglyMeasurable
      (memLp_batchAvgScalar (hval_lp i) n).aestronglyMeasurable
  have hcLo_pos : ∀ i, 0 < (-P.con i x) / 2 := fun i ↦ half_pos (neg_pos.mpr (hx i))
  have hbar_err : ∀ i, ∀ᵐ ω ∂(batchMeasure μ n),
      |barAlpha i ω - (-P.con i x)| ≤ |batchAvgScalar (O.valCon i x) n ω - P.con i x| :=
    fun i ↦ ae_of_all _ fun ω ↦ by
      refine (abs_truncSlack_sub_le (ha_le i)).trans_eq ?_
      rw [show -batchAvgScalar (O.valCon i x) n ω - -P.con i x =
        -(batchAvgScalar (O.valCon i x) n ω - P.con i x) by ring, abs_neg]
  have hbase := norm_integral_lbGradEst_sub_le_of_ae_ge O hx hη hn hbar_meas hcLo_pos
    hhalf hbar_err hval_lp hval_mean hσ_nn hval_var hgrad₀_int hgrad_lp hbias₀ hbiasCon
  simp only [truncOracleLBGradEst_apply]
  refine hbase.trans ?_
  gcongr with i
  have hα : 0 < -P.con i x := neg_pos.mpr (hx i)
  have hnorm_le : √(∫ ω, ‖batchAvgVec (O.gradCon i x) n ω‖ ^ 2 ∂(batchMeasure μ n)) ≤ L i := by
    calc √(∫ ω, ‖batchAvgVec (O.gradCon i x) n ω‖ ^ 2 ∂(batchMeasure μ n))
        ≤ √(∫ ξ, ‖O.gradCon i x ξ‖ ^ 2 ∂μ) :=
          Real.sqrt_le_sqrt (integral_norm_sq_batchAvgVec_le (hgrad_lp i) hn)
      _ ≤ √(L i ^ 2) := Real.sqrt_le_sqrt (hgrad_sq i)
      _ = L i := Real.sqrt_sq (hL_nn i)
  have hstep :
      (η / ((-P.con i x) / 2 * (-P.con i x))) *
          √(∫ ω, ‖batchAvgVec (O.gradCon i x) n ω‖ ^ 2 ∂(batchMeasure μ n)) * (σ i / √n) ≤
        (η / ((-P.con i x) / 2 * (-P.con i x))) * L i * (σ i / √n) := by
    have hcoeff_nn : 0 ≤ η / ((-P.con i x) / 2 * (-P.con i x)) :=
      div_nonneg hη.le (mul_nonneg (half_pos hα).le hα.le)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_le hcoeff_nn)
      (div_nonneg (hσ_nn i) (Real.sqrt_nonneg _))
  refine hstep.trans_eq ?_
  have hα0 : (-P.con i x) ≠ 0 := hα.ne'
  field_simp [hα0]

end EstimatorBounds

/-! ### 4. Concrete Rademacher Stochastic Oracle Witness -/

section Witness

/-- Concrete Rademacher witness on `BarrierProgram 2 1` (`EuclideanSpace ℝ (Fin 2)` over
`Fin 2 → Bool` with `rademacherProductMeasure (Fin 2)`): verifies strict feasibility with
non-vanishing constraint gradient, `1`-sub-Gaussian single-sample value and gradient noise,
`(1 / n)`-sub-Gaussian batch concentration, and `1 / n`, `2 / n` variance scaling. -/
theorem exists_rademacher_stochasticOracle_witness :
    ∃ (P : BarrierProgram 2 1) (O : StochasticOracle 2 1 (Fin 2 → Bool))
      (x : EuclideanSpace ℝ (Fin 2)),
      x ∈ P.strictFeasibleSet ∧ ∇ (P.con 0) x ≠ 0 ∧
      HasSubgaussianMGF (fun ω ↦ O.valCon 0 x ω - P.con 0 x) 1
        (rademacherProductMeasure (Fin 2)) ∧
      IsSubgaussianVec (fun ω ↦ O.gradObj x ω - ∇ P.obj x) 1
        (rademacherProductMeasure (Fin 2)) ∧
      IsSubgaussianVec (fun ω ↦ O.gradCon 0 x ω - ∇ (P.con 0) x) 1
        (rademacherProductMeasure (Fin 2)) ∧
      (∀ {n : ℕ}, 0 < n →
        HasSubgaussianMGF (fun ω ↦ batchAvgScalar (O.valCon 0 x) n ω - P.con 0 x)
          (1 / (n : ℝ≥0)) (batchMeasure (rademacherProductMeasure (Fin 2)) n)) ∧
      (∀ {n : ℕ}, 0 < n →
        IsSubgaussianVec (fun ω ↦ batchAvgVec (O.gradObj x) n ω - ∇ P.obj x)
          (1 / (n : ℝ≥0)) (batchMeasure (rademacherProductMeasure (Fin 2)) n)) ∧
      (∀ {n : ℕ}, 0 < n →
        ∫ ω, (batchAvgScalar (O.valCon 0 x) n ω - P.con 0 x) ^ 2
          ∂(batchMeasure (rademacherProductMeasure (Fin 2)) n) ≤ 1 / (n : ℝ)) ∧
      (∀ {n : ℕ}, 0 < n →
        ∫ ω, ‖batchAvgVec (O.gradObj x) n ω - ∇ P.obj x‖ ^ 2
          ∂(batchMeasure (rademacherProductMeasure (Fin 2)) n) ≤ 2 / (n : ℝ)) := by
  let P : BarrierProgram 2 1 := ⟨fun z ↦ z 0, fun _ z ↦ ‖z‖ ^ 2 - 1⟩
  let O : StochasticOracle 2 1 (Fin 2 → Bool) :=
    { valObj := fun z ω ↦ P.obj z + rademacherEuclideanVec (Fin 2) ω 0
      valCon := fun i z ω ↦ P.con i z + rademacherEuclideanVec (Fin 2) ω 0
      gradObj := fun z ω ↦ ∇ P.obj z + rademacherEuclideanVec (Fin 2) ω
      gradCon := fun i z ω ↦ ∇ (P.con i) z + rademacherEuclideanVec (Fin 2) ω }
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  have hx_mem : x ∈ P.strictFeasibleSet := fun i ↦ by
    fin_cases i
    have hsq : ‖x‖ ^ 2 = (1 / 4 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [x]
    change ‖x‖ ^ 2 - 1 < 0
    linarith
  have hgrad_con : HasGradientAt (P.con 0) ((2 : ℝ) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 - 1)
        ((2 : ℝ) • innerSL ℝ x) x := by
      refine ((hasFDerivAt_id x).norm_sq.sub_const 1).congr_fderiv ?_
      ext v; simp
    refine hfd.congr_fderiv ?_
    ext v; simp
  have hgrad_ne : ∇ (P.con 0) x ≠ 0 := by
    rw [hgrad_con.gradient]
    intro h0
    have hev := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    norm_num [x] at hev
  let μ := rademacherProductMeasure (Fin 2)
  have hrad_subG : IsSubgaussianVec (rademacherEuclideanVec (Fin 2)) 1 μ :=
    isSubgaussianVec_rademacherEuclideanVec (Fin 2)
  have hval_subG : HasSubgaussianMGF (fun ω ↦ O.valCon 0 x ω - P.con 0 x) 1 μ := by
    simpa [O] using hrad_subG.hasSubgaussianMGF_coord_euclideanSpace 0
  have hgrad₀_subG : IsSubgaussianVec (fun ω ↦ O.gradObj x ω - ∇ P.obj x) 1 μ := by
    simpa [O] using hrad_subG
  have hgradCon_subG : IsSubgaussianVec (fun ω ↦ O.gradCon 0 x ω - ∇ (P.con 0) x) 1 μ := by
    simpa [O] using hrad_subG
  have hval_lp : MemLp (fun ω ↦ O.valCon 0 x ω - P.con 0 x) 2 μ := hval_subG.memLp 2
  have hval_lp' : MemLp (O.valCon 0 x) 2 μ := by
    have h : MemLp (fun ω ↦ (O.valCon 0 x ω - P.con 0 x) + P.con 0 x) 2 μ :=
      hval_lp.add (memLp_const (P.con 0 x))
    rwa [show (fun ω ↦ (O.valCon 0 x ω - P.con 0 x) + P.con 0 x) = O.valCon 0 x from
      funext fun ω ↦ sub_add_cancel _ _] at h
  have hval_mean : ∫ ω, O.valCon 0 x ω ∂μ = P.con 0 x := by
    have h0 : ∫ ω, (O.valCon 0 x ω - P.con 0 x) ∂μ = 0 := hval_subG.integral_eq_zero
    rw [integral_sub (hval_lp'.integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul] at h0
    linarith
  have hval_var : ∫ ω, (O.valCon 0 x ω - ∫ ω', O.valCon 0 x ω' ∂μ) ^ 2 ∂μ ≤ 1 ^ 2 := by
    rw [hval_mean]
    simpa using hval_subG.integral_sq_le
  have hgrad_lp : MemLp (rademacherEuclideanVec (Fin 2)) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm
      (Measurable.of_discrete (f := rademacherEuclideanVec (Fin 2))).aestronglyMeasurable).mpr ?_
    have hsq : (fun ω ↦ ‖rademacherEuclideanVec (Fin 2) ω‖ ^ 2) = fun _ ↦ (2 : ℝ) := by
      ext ω
      rw [norm_rademacherEuclideanVec]
      norm_num
    rw [hsq]
    exact integrable_const _
  have hgrad_lp' : MemLp (O.gradObj x) 2 μ := (memLp_const (∇ P.obj x)).add hgrad_lp
  have hgrad_mean : ∫ ω, O.gradObj x ω ∂μ = ∇ P.obj x := by
    have hrad_int : Integrable (rademacherEuclideanVec (Fin 2)) μ := hgrad_lp.integrable one_le_two
    have hrad_zero : ∫ ω, rademacherEuclideanVec (Fin 2) ω ∂μ = 0 :=
      integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hrad_int fun u ↦
        (hrad_subG.hasSubgaussianMGF_inner u).integral_eq_zero
    have heq : O.gradObj x = fun ω ↦ ∇ P.obj x + rademacherEuclideanVec (Fin 2) ω := rfl
    rw [heq, integral_add (integrable_const _) hrad_int, integral_const, probReal_univ, one_smul,
      hrad_zero, add_zero]
  have hgrad_var : ∫ ω, ‖O.gradObj x ω - ∫ ω', O.gradObj x ω' ∂μ‖ ^ 2 ∂μ ≤ (√2) ^ 2 := by
    rw [hgrad_mean, Real.sq_sqrt zero_le_two]
    have hsq : (fun ω ↦ ‖O.gradObj x ω - ∇ P.obj x‖ ^ 2) = fun _ ↦ (2 : ℝ) := by
      ext ω
      simp only [O, add_sub_cancel_left, norm_rademacherEuclideanVec]
      norm_num
    rw [hsq, integral_const, probReal_univ, one_smul]
  refine ⟨P, O, x, hx_mem, hgrad_ne, hval_subG, hgrad₀_subG, hgradCon_subG,
    fun hn ↦ hasSubgaussianMGF_batchAvgScalar_sub hval_subG hn,
    fun hn ↦ isSubgaussianVec_batchAvgVec_sub hgrad₀_subG hn, fun hn ↦ ?_, fun hn ↦ ?_⟩
  · have h := integral_sq_batchAvgScalar_sub_le hval_lp' hn hval_var
    rw [hval_mean, one_pow] at h
    exact h
  · have h := integral_norm_sq_batchAvgVec_sub_le hgrad_lp' hn hgrad_var
    rw [Real.sq_sqrt zero_le_two, hgrad_mean] at h
    exact h

end Witness

end Papers.arxiv_2207_10415
