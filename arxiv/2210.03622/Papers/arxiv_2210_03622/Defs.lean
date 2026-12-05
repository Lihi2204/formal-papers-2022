/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Lambardi di San Miniato,
   "Bias-reduced estimation of mean absolute deviation around the median", arXiv:2210.03622
   (v1), https://arxiv.org/abs/2210.03622, DOI: https://doi.org/10.2139/ssrn.4308385. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import PaperLib.Statistics.Estimation.QuantileRegression.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.IdentDistrib
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Median-Regression MAD Model Definitions and Finite-Sample Properties

This module formalizes the linear median regression model, the empirical mean absolute deviation
(MAD) criterion $\gamma(b)$, the oracle and plug-in MAD estimators $\bar{\gamma}$ and
$\hat{\gamma}$, the exact and empirical bias-reduced MAD estimators $\tilde{\gamma}$ and
$\check{\gamma}$, the stochastic order notation $o_p(n^\alpha)$, and the finite-sample properties
from Section 2 of Michele Lambardi di San Miniato, *"Bias-reduced estimation of mean absolute
deviation around the median"* (`arXiv:2210.03622v1`).

## Main declarations

- `Papers.«arxiv-2210.03622».madCriterion`: empirical MAD criterion $\gamma_n(b)$.
- `Papers.«arxiv-2210.03622».oracleMad`, `Papers.«arxiv-2210.03622».pluginMad`:
  oracle estimator $\bar{\gamma}_n = \gamma_n(\beta)$ and plug-in estimator
  $\hat{\gamma}_n = \gamma_n(\hat{\beta}_n)$.
- `Papers.«arxiv-2210.03622».biasCorrection`, `Papers.«arxiv-2210.03622».biasReducedMad`:
  exact bias factor $c_n = (p / n) / (4 f(0))$ and bias-reduced estimator $\tilde{\gamma}_n$.
- `Papers.«arxiv-2210.03622».empiricalBiasCorrection`,
  `Papers.«arxiv-2210.03622».empiricalBiasReducedMad`:
  feasible empirical bias factor $\hat{c}_n$ and estimator $\check{\gamma}_n$.
- `Papers.«arxiv-2210.03622».madZStat`: standardized statistic $Z = (G/\gamma - 1)/\sqrt{v/n}$.
- `Papers.«arxiv-2210.03622».IsLittleOInProb`, `Papers.«arxiv-2210.03622».IsLittleOReal`,
  `Papers.«arxiv-2210.03622».IsTightInProb`: stochastic and deterministic asymptotic orders.
- `Papers.«arxiv-2210.03622».integral_abs_sub_ge_of_median_zero` and
  `Papers.«arxiv-2210.03622».isMinOn_expected_madCriterion`: optimality of the true regression
  vector $\beta$ for the expected MAD criterion.
- `Papers.«arxiv-2210.03622».integral_oracleMad`,
  `Papers.«arxiv-2210.03622».pluginMad_le_oracleMad`,
  `Papers.«arxiv-2210.03622».integral_pluginMad_le`: unbiasedness of $\bar{\gamma}_n$ and
  downward bias of $\hat{\gamma}_n$.
- `Papers.«arxiv-2210.03622».normal_mad_error_properties` and
  `Papers.«arxiv-2210.03622».laplace_mad_error_properties`: verification of the median, unit MAD,
  density at zero, and variance $v = \mathbb{V}|\epsilon|$ for $\mathcal{N}(0, \pi/2)$
  ($v = \pi/2 - 1$) and $\mathrm{Laplace}(0, 1)$ ($v = 1$).
-/

public section

namespace Papers.arxiv_2210_03622

open scoped Real InnerProductSpace NNReal ENNReal Topology
open Filter MeasureTheory ProbabilityTheory PaperLib

/-! ### Core model definitions -/

/-- Empirical mean absolute deviation (MAD) criterion around the linear predictor
`⟪x i, b⟫_ℝ`:
`γ_n(b) = (1 / n) ∑_{i=0}^{n-1} |Y_i - ⟪x_i, b⟫|`. -/
noncomputable def madCriterion {Ω : Type*} {p : ℕ} (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin p))
    (Y : ℕ → Ω → ℝ) (b : EuclideanSpace ℝ (Fin p)) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |Y i ω - ⟪x i, b⟫_ℝ|

/-- Unfolding theorem for `madCriterion`. -/
theorem madCriterion_def {Ω : Type*} {p : ℕ} (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin p))
    (Y : ℕ → Ω → ℝ) (b : EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    madCriterion n x Y b ω = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |Y i ω - ⟪x i, b⟫_ℝ| := by rfl

/-- Exact bridge between the empirical MAD criterion and `Statistics.checkLoss (1 / 2)`:
for `n ≠ 0`, `(n / 2) * γ_n(b) = ∑_{i < n} checkLoss (1/2) (Y_i - ⟪x_i, b⟫)`. -/
theorem half_mul_madCriterion_eq_sum_checkLoss {Ω : Type*} {p : ℕ} {n : ℕ} (hn : n ≠ 0)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (Y : ℕ → Ω → ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    ((n : ℝ) / 2) * madCriterion n x Y b ω =
      ∑ i ∈ Finset.range n, Statistics.checkLoss (1 / 2) (Y i ω - ⟪x i, b⟫_ℝ) := by
  rw [madCriterion_def]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp_rw [Statistics.checkLoss_one_half, div_eq_mul_inv, ← Finset.sum_mul]
  field_simp [hn']

/-- Nonnegativity of the empirical MAD criterion. -/
theorem madCriterion_nonneg {Ω : Type*} {p : ℕ} (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin p))
    (Y : ℕ → Ω → ℝ) (b : EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    0 ≤ madCriterion n x Y b ω := by
  rw [madCriterion_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Oracle MAD estimator `γ̄_n = γ_n(β)` evaluated at the true parameter vector `β`. -/
noncomputable def oracleMad {Ω : Type*} {p : ℕ} (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin p))
    (Y : ℕ → Ω → ℝ) (β : EuclideanSpace ℝ (Fin p)) (ω : Ω) : ℝ :=
  madCriterion n x Y β ω

/-- Unfolding theorem for `oracleMad`. -/
theorem oracleMad_def {Ω : Type*} {p : ℕ} (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin p))
    (Y : ℕ → Ω → ℝ) (β : EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    oracleMad n x Y β ω = madCriterion n x Y β ω := by rfl

/-- Under the linear model `Y_i = ⟪x_i, β⟫ + γ ε_i` with `0 ≤ γ`, the oracle MAD estimator equals
`(γ / n) ∑_{i < n} |ε_i|`. -/
theorem oracleMad_eq_linearModel {Ω : Type*} {p : ℕ} (n : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p))
    {γ : ℝ} (hγ : 0 ≤ γ) (ε : ℕ → Ω → ℝ) (ω : Ω) :
    oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω =
      γ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |ε i ω|) := by
  rw [oracleMad_def, madCriterion_def]
  have hsum : ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, β⟫_ℝ| =
      γ * ∑ i ∈ Finset.range n, |ε i ω| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hγ]
  rw [hsum]
  ring

/-- Plug-in MAD estimator `γ̂_n = γ_n(β̂)` evaluated at an estimated regression vector `β̂`. -/
noncomputable def pluginMad {Ω : Type*} {p : ℕ} (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin p))
    (Y : ℕ → Ω → ℝ) (βHat : Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) : ℝ :=
  madCriterion n x Y (βHat ω) ω

/-- Unfolding theorem for `pluginMad`. -/
theorem pluginMad_def {Ω : Type*} {p : ℕ} (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin p))
    (Y : ℕ → Ω → ℝ) (βHat : Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    pluginMad n x Y βHat ω = madCriterion n x Y (βHat ω) ω := by rfl

/-- Exact first-order bias factor `c = (p / n) / (4 f(0))`. -/
noncomputable def biasCorrection (p n : ℕ) (f0 : ℝ) : ℝ :=
  ((p : ℝ) / (n : ℝ)) / (4 * f0)

/-- Unfolding theorem for `biasCorrection`. -/
theorem biasCorrection_def (p n : ℕ) (f0 : ℝ) :
    biasCorrection p n f0 = ((p : ℝ) / (n : ℝ)) / (4 * f0) := by rfl

/-- Exact bias-reduced MAD estimator `γ̃ = γ̂ / (1 - c)` when `f(0)` is known. -/
noncomputable def biasReducedMad (p n : ℕ) (f0 γHat : ℝ) : ℝ :=
  γHat / (1 - biasCorrection p n f0)

/-- Unfolding theorem for `biasReducedMad`. -/
theorem biasReducedMad_def (p n : ℕ) (f0 γHat : ℝ) :
    biasReducedMad p n f0 γHat = γHat / (1 - biasCorrection p n f0) := by rfl

/-- Empirical bias factor `ĉ = (p / n) / (4 f̂(0))` using an estimate `f̂(0)` of `f(0)`. -/
noncomputable def empiricalBiasCorrection (p n : ℕ) (fHat0 : ℝ) : ℝ :=
  ((p : ℝ) / (n : ℝ)) / (4 * fHat0)

/-- Unfolding theorem for `empiricalBiasCorrection`. -/
theorem empiricalBiasCorrection_def (p n : ℕ) (fHat0 : ℝ) :
    empiricalBiasCorrection p n fHat0 = ((p : ℝ) / (n : ℝ)) / (4 * fHat0) := by rfl

/-- Empirical bias-reduced MAD estimator `γ̌ = γ̂ / (1 - ĉ)`. -/
noncomputable def empiricalBiasReducedMad (p n : ℕ) (fHat0 γHat : ℝ) : ℝ :=
  γHat / (1 - empiricalBiasCorrection p n fHat0)

/-- Unfolding theorem for `empiricalBiasReducedMad`. -/
theorem empiricalBiasReducedMad_def (p n : ℕ) (fHat0 γHat : ℝ) :
    empiricalBiasReducedMad p n fHat0 γHat =
      γHat / (1 - empiricalBiasCorrection p n fHat0) := by rfl

/-- Standardized statistic `Z = (G / γ - 1) / √(v / n)` from Section 3 (`main.tex:154`). -/
noncomputable def madZStat (n : ℕ) (γ v G : ℝ) : ℝ :=
  (G / γ - 1) / Real.sqrt (v / (n : ℝ))

/-- Unfolding theorem for `madZStat`. -/
theorem madZStat_def (n : ℕ) (γ v G : ℝ) :
    madZStat n γ v G = (G / γ - 1) / Real.sqrt (v / (n : ℝ)) := by rfl

/-! ### Stochastic and deterministic asymptotic order notation (`main.tex:114`) -/

/-- `X_n = o_p(n^α)`: `P(|X_n / n^α| > ε) → 0` as `n → ∞` for every `ε > 0`. -/
def IsLittleOInProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ)
    (X : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ ↦ P.real {ω | ε < |X n ω / (n : ℝ) ^ α|}) atTop (𝓝 0)

/-- Unfolding theorem for `IsLittleOInProb`. -/
theorem isLittleOInProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ)
    (X : ℕ → Ω → ℝ) :
    IsLittleOInProb P α X =
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ ↦ P.real {ω | ε < |X n ω / (n : ℝ) ^ α|}) atTop (𝓝 0) := by rfl

/-- `IsLittleOInProb` rewritten with non-strict inequality `ε ≤ |X_n / n^α|`. -/
theorem isLittleOInProb_iff_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {α : ℝ} {X : ℕ → Ω → ℝ} :
    IsLittleOInProb P α X ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |X n ω / (n : ℝ) ^ α|}) atTop (𝓝 0) := by
  constructor
  · intro h ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_)
      (h (ε / 2) (half_pos hε))
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith
  · intro h ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_) (h ε hε)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact le_of_lt hω

/-- Equivalence between `IsLittleOInProb P α X` and Mathlib's `TendstoInMeasure` to `0`. -/
theorem isLittleOInProb_iff_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {α : ℝ} {X : ℕ → Ω → ℝ} :
    IsLittleOInProb P α X ↔
      TendstoInMeasure P (fun n ω ↦ X n ω / (n : ℝ) ^ α) atTop 0 := by
  rw [isLittleOInProb_iff_ge, tendstoInMeasure_iff_norm]
  constructor
  · intro h ε hε
    have h1 := h ε hε
    have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (P.real {ω | ε ≤ |X n ω / (n : ℝ) ^ α|}))
        atTop (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rw [ENNReal.ofReal_zero] at h2
    refine h2.congr fun n ↦ ?_
    simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, Measure.real]
    exact ENNReal.ofReal_toReal (measure_ne_top P _)
  · intro h ε hε
    have h1 := h ε hε
    have h2 : Tendsto (fun n : ℕ ↦
        (P {ω | ε ≤ ‖X n ω / (n : ℝ) ^ α - (0 : Ω → ℝ) ω‖}).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
    simp only [ENNReal.toReal_zero, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at h2
    exact h2

/-- Deterministic little-o order `x_n = o(n^α)`: `x_n / n^α → 0` as `n → ∞`. -/
def IsLittleOReal (α : ℝ) (x : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ x n / (n : ℝ) ^ α) atTop (𝓝 0)

/-- Unfolding theorem for `IsLittleOReal`. -/
theorem isLittleOReal_def (α : ℝ) (x : ℕ → ℝ) :
    IsLittleOReal α x = Tendsto (fun n : ℕ ↦ x n / (n : ℝ) ^ α) atTop (𝓝 0) := by rfl

/-- Tightness / boundedness in probability `X_n = O_p(1)`. -/
def IsTightInProb {Ω E : Type*} [MeasurableSpace Ω] [Norm E] (P : Measure Ω)
    (X : ℕ → Ω → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P.real {ω | M < ‖X n ω‖} ≤ ε

/-- Unfolding theorem for `IsTightInProb`. -/
theorem isTightInProb_def {Ω E : Type*} [MeasurableSpace Ω] [Norm E] (P : Measure Ω)
    (X : ℕ → Ω → E) :
    IsTightInProb P X =
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P.real {ω | M < ‖X n ω‖} ≤ ε := by rfl

/-- Algebraic characterization of `IsLittleOInProb P (-1) X`:
`X_n = o_p(n⁻¹)` iff `n * X_n = o_p(1)`. -/
theorem isLittleOInProb_neg_one_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} :
    IsLittleOInProb P (-1) X ↔ IsLittleOInProb P 0 (fun n ω ↦ (n : ℝ) * X n ω) := by
  simp only [isLittleOInProb_def]
  refine forall₂_congr fun ε _ ↦ tendsto_congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, Real.rpow_zero, div_one, Real.rpow_neg_one, div_inv_eq_mul,
    mul_comm]

/-- `IsLittleOInProb` is closed under addition. -/
theorem IsLittleOInProb.add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {α : ℝ} {X Y : ℕ → Ω → ℝ}
    (hX : IsLittleOInProb P α X) (hY : IsLittleOInProb P α Y) :
    IsLittleOInProb P α (fun n ω ↦ X n ω + Y n ω) := by
  intro ε hε
  have hsum : Tendsto (fun n : ℕ ↦
      P.real {ω | ε / 2 < |X n ω / (n : ℝ) ^ α|} +
      P.real {ω | ε / 2 < |Y n ω / (n : ℝ) ^ α|}) atTop (𝓝 (0 + 0)) :=
    (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  rw [add_zero] at hsum
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
  calc
    P.real {ω | ε < |(X n ω + Y n ω) / (n : ℝ) ^ α|}
      ≤ P.real ({ω | ε / 2 < |X n ω / (n : ℝ) ^ α|} ∪
          {ω | ε / 2 < |Y n ω / (n : ℝ) ^ α|}) := by
        refine measureReal_mono fun ω hω ↦ ?_
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        by_contra! hle
        have htri : |(X n ω + Y n ω) / (n : ℝ) ^ α| ≤
            |X n ω / (n : ℝ) ^ α| + |Y n ω / (n : ℝ) ^ α| := by
          rw [add_div]; exact abs_add_le _ _
        linarith
    _ ≤ P.real {ω | ε / 2 < |X n ω / (n : ℝ) ^ α|} +
        P.real {ω | ε / 2 < |Y n ω / (n : ℝ) ^ α|} := measureReal_union_le _ _

/-- `IsLittleOInProb` is closed under negation. -/
theorem IsLittleOInProb.neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {X : ℕ → Ω → ℝ} (hX : IsLittleOInProb P α X) :
    IsLittleOInProb P α (fun n ω ↦ -X n ω) := by
  intro ε hε
  refine (hX ε hε).congr fun n ↦ ?_
  congr 1; ext ω
  simp [neg_div, abs_neg]

/-- `IsLittleOInProb` is closed under subtraction. -/
theorem IsLittleOInProb.sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {α : ℝ} {X Y : ℕ → Ω → ℝ}
    (hX : IsLittleOInProb P α X) (hY : IsLittleOInProb P α Y) :
    IsLittleOInProb P α (fun n ω ↦ X n ω - Y n ω) := by
  simpa [sub_eq_add_neg] using hX.add hY.neg

/-- `IsLittleOInProb` is closed under constant scalar multiplication. -/
theorem IsLittleOInProb.const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {X : ℕ → Ω → ℝ} (c : ℝ)
    (hX : IsLittleOInProb P α X) :
    IsLittleOInProb P α (fun n ω ↦ c * X n ω) := by
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, zero_div, abs_zero]
    have hempty : {ω : Ω | ε < (0 : ℝ)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h ↦ not_lt_of_ge le_rfl (hε.trans h)
    rw [hempty, measureReal_empty]
    exact tendsto_const_nhds
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine (hX (ε / |c|) (div_pos hε hc_pos)).congr fun n ↦ ?_
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, mul_div_assoc, abs_mul, div_lt_iff₀' hc_pos]

/-- Product of a tight sequence `O_p(1)` and an `o_p(n^α)` sequence is `o_p(n^α)`. -/
theorem IsTightInProb.mul_isLittleOInProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {α : ℝ} {A X : ℕ → Ω → ℝ}
    (hA : IsTightInProb P A) (hX : IsLittleOInProb P α X) :
    IsLittleOInProb P α (fun n ω ↦ A n ω * X n ω) := by
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨M, hM_pos, hAM⟩ := hA (δ / 2) (half_pos hδ)
  have hXM := Metric.tendsto_atTop.mp (hX (ε / M) (div_pos hε hM_pos)) (δ / 2) (half_pos hδ)
  rw [eventually_atTop] at hAM
  obtain ⟨N₁, hN₁⟩ := hAM
  obtain ⟨N₂, hN₂⟩ := hXM
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have h1 : P.real {ω | M < |A n ω|} ≤ δ / 2 := by
    simpa [Real.norm_eq_abs] using hN₁ n (le_of_max_le_left hn)
  have h2 : P.real {ω | ε / M < |X n ω / (n : ℝ) ^ α|} < δ / 2 := by
    have := hN₂ n (le_of_max_le_right hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at this
  have hsub : {ω | ε < |A n ω * X n ω / (n : ℝ) ^ α|} ⊆
      {ω | M < |A n ω|} ∪ {ω | ε / M < |X n ω / (n : ℝ) ^ α|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hle
    have hmul : |A n ω * X n ω / (n : ℝ) ^ α| = |A n ω| * |X n ω / (n : ℝ) ^ α| := by
      rw [mul_div_assoc, abs_mul]
    rw [hmul] at hω
    have hbound : |A n ω| * |X n ω / (n : ℝ) ^ α| ≤ M * (ε / M) :=
      mul_le_mul hle.1 hle.2 (abs_nonneg _) hM_pos.le
    rw [mul_div_cancel₀ _ hM_pos.ne'] at hbound
    linarith
  calc
    P.real {ω | ε < |A n ω * X n ω / (n : ℝ) ^ α|}
      ≤ P.real ({ω | M < |A n ω|} ∪ {ω | ε / M < |X n ω / (n : ℝ) ^ α|}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | M < |A n ω|} + P.real {ω | ε / M < |X n ω / (n : ℝ) ^ α|} :=
        measureReal_union_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add_of_le_of_lt h1 h2
    _ = δ := add_halves δ

/-! ### Finite-sample optimality, unbiasedness, and downward bias (`main.tex:103-110`) -/

/-- If `ε` is integrable with `P(ε ≤ 0) = 1 / 2`, then `0` minimizes `t ↦ E|ε - t|`.
No continuity assumption on the law of `ε` is required because `P(ε ≤ 0) = 1 / 2` already
implies `P(ε > 0) = 1 / 2`. -/
theorem integral_abs_sub_ge_of_median_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : Ω → ℝ} (hε_meas : Measurable ε) (hε_int : Integrable ε P)
    (hmed : P.real {ω | ε ω ≤ 0} = 1 / 2) (t : ℝ) :
    ∫ ω, |ε ω| ∂P ≤ ∫ ω, |ε ω - t| ∂P := by
  have hs_meas : MeasurableSet {ω | ε ω ≤ 0} := hε_meas measurableSet_Iic
  have hgt_meas : MeasurableSet {ω | 0 < ε ω} := hε_meas measurableSet_Ioi
  have hcompl : {ω | 0 < ε ω} = {ω | ε ω ≤ 0}ᶜ := by ext ω; simp
  have hgt : P.real {ω | 0 < ε ω} = 1 / 2 := by
    rw [hcompl, probReal_compl_eq_one_sub hs_meas, hmed]; ring
  let g₁ : Ω → ℝ := Set.indicator {ω | ε ω ≤ 0} (fun _ ↦ t)
  let g₂ : Ω → ℝ := Set.indicator {ω | 0 < ε ω} (fun _ ↦ t)
  let g : Ω → ℝ := fun ω ↦ g₁ ω - g₂ ω
  have hg₁_int : Integrable g₁ P := (integrable_const t).indicator hs_meas
  have hg₂_int : Integrable g₂ P := (integrable_const t).indicator hgt_meas
  have hg_int : Integrable g P := hg₁_int.sub hg₂_int
  have hg_zero : ∫ ω, g ω ∂P = 0 := by
    change ∫ ω, (g₁ ω - g₂ ω) ∂P = 0
    rw [integral_sub hg₁_int hg₂_int]
    simp only [g₁, g₂, integral_indicator_const _ hs_meas, integral_indicator_const _ hgt_meas,
      smul_eq_mul, hmed, hgt, sub_self]
  have hpt : ∀ ω, g ω ≤ |ε ω - t| - |ε ω| := by
    intro ω
    dsimp only [g, g₁, g₂]
    by_cases h0 : ε ω ≤ 0
    · have hmem : ω ∈ {ω' | ε ω' ≤ 0} := h0
      have hnot : ω ∉ {ω' | 0 < ε ω'} := by simp [Set.mem_ofPred_eq, not_lt.mpr h0]
      rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, sub_zero, abs_of_nonpos h0]
      have h1 : -(ε ω - t) ≤ |ε ω - t| := neg_le_abs _
      linarith
    · push Not at h0
      have hnot : ω ∉ {ω' | ε ω' ≤ 0} := by simp [Set.mem_ofPred_eq, not_le.mpr h0]
      have hmem : ω ∈ {ω' | 0 < ε ω'} := h0
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem, zero_sub, abs_of_pos h0]
      have h1 : ε ω - t ≤ |ε ω - t| := le_abs_self _
      linarith
  have h1_int : Integrable (fun ω ↦ |ε ω - t|) P := (hε_int.sub (integrable_const t)).abs
  have h2_int : Integrable (fun ω ↦ |ε ω|) P := hε_int.abs
  have hle : (0 : ℝ) ≤ ∫ ω, (|ε ω - t| - |ε ω|) ∂P := by
    rw [← hg_zero]
    exact integral_mono hg_int (h1_int.sub h2_int) hpt
  rw [integral_sub h1_int h2_int] at hle
  linarith

/-- Under `Y_i = ⟪x_i, β⟫ + γ ε_i` with `γ > 0` and `E|ε_i| = 1`, we have
`E|Y_i - ⟪x_i, β⟫| = γ` (`main.tex:103`). -/
theorem integral_abs_sub_eq_gamma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    (x : EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p))
    {γ : ℝ} (hγ : 0 ≤ γ) {ε : Ω → ℝ} (habs : ∫ ω, |ε ω| ∂P = 1) :
    ∫ ω, |(⟪x, β⟫_ℝ + γ * ε ω) - ⟪x, β⟫_ℝ| ∂P = γ := by
  have hfun : (fun ω ↦ |(⟪x, β⟫_ℝ + γ * ε ω) - ⟪x, β⟫_ℝ|) = fun ω ↦ γ * |ε ω| := by
    ext ω; rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hγ]
  rw [hfun, integral_const_mul, habs, mul_one]

/-- Unbiasedness of the oracle MAD estimator: `E[γ̄_n] = γ` for every `n ≥ 1`
(`main.tex:106, 110`). -/
theorem integral_oracleMad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {n : ℕ} (hn : n ≠ 0) (x : ℕ → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) {γ : ℝ} (hγ : 0 ≤ γ) {ε : ℕ → Ω → ℝ}
    (hint : ∀ i < n, Integrable (ε i) P)
    (habs : ∀ i < n, ∫ ω, |ε i ω| ∂P = 1) :
    ∫ ω, oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω ∂P = γ := by
  have hfun : (fun ω ↦ oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω) =
      fun ω ↦ γ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |ε i ω|) := by
    ext ω; exact oracleMad_eq_linearModel n x β hγ ε ω
  rw [hfun, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun i hi ↦ (hint i (Finset.mem_range.mp hi)).abs]
  have hsum : ∑ i ∈ Finset.range n, ∫ ω, |ε i ω| ∂P = (n : ℝ) := by
    calc
      ∑ i ∈ Finset.range n, ∫ ω, |ε i ω| ∂P = ∑ _i ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ habs i (Finset.mem_range.mp hi)
      _ = (n : ℝ) := by simp
  rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), mul_one]

/-- Population optimality of the true regression vector `β`:
`E[γ_n(β)] ≤ E[γ_n(b)]` for every `b ∈ ℝ^p` (`main.tex:106`). -/
theorem isMinOn_expected_madCriterion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) {γ : ℝ} (hγ : 0 < γ) {ε : ℕ → Ω → ℝ}
    (hmeas : ∀ i < n, Measurable (ε i)) (hint : ∀ i < n, Integrable (ε i) P)
    (hmed : ∀ i < n, P.real {ω | ε i ω ≤ 0} = 1 / 2)
    (b : EuclideanSpace ℝ (Fin p)) :
    ∫ ω, madCriterion n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω ∂P ≤
      ∫ ω, madCriterion n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') b ω ∂P := by
  simp only [madCriterion_def]
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun i hi ↦ by
      have hi' := Finset.mem_range.mp hi
      exact (((integrable_const _).add ((hint i hi').const_mul γ)).sub (integrable_const _)).abs,
    integral_finsetSum _ fun i hi ↦ by
      have hi' := Finset.mem_range.mp hi
      exact (((integrable_const _).add ((hint i hi').const_mul γ)).sub (integrable_const _)).abs]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hi' := Finset.mem_range.mp hi
  have h1 : (fun ω ↦ |(⟪x i, β⟫_ℝ + γ * ε i ω) - ⟪x i, β⟫_ℝ|) = fun ω ↦ γ * |ε i ω| := by
    ext ω; rw [add_sub_cancel_left, abs_mul, abs_of_pos hγ]
  have h2 : (fun ω ↦ |(⟪x i, β⟫_ℝ + γ * ε i ω) - ⟪x i, b⟫_ℝ|) =
      fun ω ↦ γ * |ε i ω - ⟪x i, b - β⟫_ℝ / γ| := by
    ext ω
    have hlin : (⟪x i, β⟫_ℝ + γ * ε i ω) - ⟪x i, b⟫_ℝ =
        γ * (ε i ω - ⟪x i, b - β⟫_ℝ / γ) := by
      rw [inner_sub_right]; field_simp [hγ.ne']; ring
    rw [hlin, abs_mul, abs_of_pos hγ]
  rw [h1, h2, integral_const_mul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_abs_sub_ge_of_median_zero (hmeas i hi') (hint i hi') (hmed i hi') _) hγ.le

/-- Pointwise downward inequality `γ̂_n ≤ γ̄_n` whenever `β̂` minimizes `γ_n` (`main.tex:110`). -/
theorem pluginMad_le_oracleMad {Ω : Type*} {p : ℕ} (n : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (Y : ℕ → Ω → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (βHat : Ω → EuclideanSpace ℝ (Fin p))
    (hmin : ∀ ω b, madCriterion n x Y (βHat ω) ω ≤ madCriterion n x Y b ω) (ω : Ω) :
    pluginMad n x Y βHat ω ≤ oracleMad n x Y β ω :=
  hmin ω β

/-- Downward bias in expectation: `E[γ̂_n] ≤ γ` (`main.tex:110`). -/
theorem integral_pluginMad_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {n : ℕ} (hn : n ≠ 0) (x : ℕ → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) {γ : ℝ} (hγ : 0 ≤ γ) {ε : ℕ → Ω → ℝ}
    (hint : ∀ i < n, Integrable (ε i) P)
    (habs : ∀ i < n, ∫ ω, |ε i ω| ∂P = 1)
    (βHat : Ω → EuclideanSpace ℝ (Fin p))
    (hmin : ∀ ω b, madCriterion n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') (βHat ω) ω ≤
      madCriterion n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') b ω)
    (hhat_int : Integrable (pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') βHat) P) :
    ∫ ω, pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') βHat ω ∂P ≤ γ := by
  have horacle_int : Integrable
      (oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β) P := by
    have hfun : oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β =
        fun ω ↦ γ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |ε i ω|) := by
      ext ω; exact oracleMad_eq_linearModel n x β hγ ε ω
    rw [hfun]
    exact ((integrable_finsetSum _ fun i hi ↦
      (hint i (Finset.mem_range.mp hi)).abs).const_mul _).const_mul γ
  calc
    ∫ ω, pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') βHat ω ∂P
      ≤ ∫ ω, oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω ∂P :=
        integral_mono hhat_int horacle_int (pluginMad_le_oracleMad n x _ β βHat hmin)
    _ = γ := integral_oracleMad hn x β hγ hint habs

/-! ### Benchmark error distributions: Normal `(0, π/2)` and Laplace `(0, 1)` (`main.tex:110`) -/

/-- Exact standardization parameters for the centered normal error distribution
`ε ~ N(0, π / 2)` (`main.tex:110`):
- `P(ε ≤ 0) = 1 / 2`,
- `E|ε| = 1`,
- `f(0) = 1 / π`,
- `V|ε| = π / 2 - 1`. -/
theorem normal_mad_error_properties :
    let v0 : ℝ≥0 := ⟨Real.pi / 2, by positivity⟩
    let μ : Measure ℝ := gaussianReal 0 v0
    μ.real (Set.Iic 0) = 1 / 2 ∧
    (∫ x, |x| ∂μ = 1) ∧
    gaussianPDFReal 0 v0 0 = 1 / Real.pi ∧
    variance (fun x : ℝ ↦ |x|) μ = Real.pi / 2 - 1 := by
  intro v0 μ
  have hv0_coe : (v0 : ℝ) = Real.pi / 2 := rfl
  have hv0_pos : (0 : ℝ) < (v0 : ℝ) := by rw [hv0_coe]; positivity
  have hv0_ne : v0 ≠ 0 := by exact_mod_cast hv0_pos.ne'
  have hcdf : μ.real (Set.Iic 0) = 1 / 2 := by
    rw [← cdf_eq_real]
    exact TauCeti.Probability.cdf_gaussianReal_self 0 hv0_ne
  have hmap : μ.map (fun x : ℝ ↦ |x|) = TauCeti.Probability.chiMeasure 1 (Real.sqrt v0) :=
    TauCeti.Probability.gaussianReal_map_abs hv0_ne
  have hs_pos : 0 < Real.sqrt (v0 : ℝ) := Real.sqrt_pos.mpr hv0_pos
  have habs_meas : AEMeasurable (fun x : ℝ ↦ |x|) μ := continuous_abs.aemeasurable
  have hmean : ∫ x, |x| ∂μ = 1 := by
    have h1 : ∫ x, |x| ∂μ = ∫ y, y ∂(μ.map (fun x : ℝ ↦ |x|)) :=
      (integral_map habs_meas aestronglyMeasurable_id).symm
    rw [h1, hmap, TauCeti.Probability.integral_id_chiMeasure zero_le_one hs_pos]
    have hG1 : Real.Gamma ((1 + 1 : ℝ) / 2) = 1 := by norm_num
    have hGhalf : Real.Gamma ((1 : ℝ) / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
    rw [hG1, hGhalf, mul_one]
    have hsq : Real.sqrt (v0 : ℝ) * Real.sqrt 2 = Real.sqrt Real.pi := by
      rw [← Real.sqrt_mul hv0_pos.le, hv0_coe]
      congr 1; ring
    rw [hsq, div_self (Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hpdf : gaussianPDFReal 0 v0 0 = 1 / Real.pi := by
    rw [gaussianPDFReal_def]
    simp only [sub_zero, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    have h2v : (2 : ℝ) * Real.pi * (v0 : ℝ) = Real.pi ^ 2 := by rw [hv0_coe]; ring
    rw [h2v, Real.sqrt_sq Real.pi_pos.le, one_div]
  have hvar : variance (fun x : ℝ ↦ |x|) μ = Real.pi / 2 - 1 := by
    have h1 : variance (fun x : ℝ ↦ |x|) μ = variance id (μ.map (fun x : ℝ ↦ |x|)) :=
      (variance_map aemeasurable_id habs_meas).symm
    rw [h1, hmap, TauCeti.Probability.variance_id_chiMeasure zero_le_one hs_pos]
    have hG1 : Real.Gamma ((1 + 1 : ℝ) / 2) = 1 := by norm_num
    have hGhalf : Real.Gamma ((1 : ℝ) / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
    rw [hG1, hGhalf, Real.sq_sqrt hv0_pos.le, div_pow, one_pow,
      Real.sq_sqrt Real.pi_pos.le, hv0_coe]
    field_simp [Real.pi_pos.ne']
  exact ⟨hcdf, hmean, hpdf, hvar⟩

/-- Exact standardization parameters for the standard Laplace error distribution
`ε ~ Laplace(0, 1)` (`main.tex:110`):
- `P(ε ≤ 0) = 1 / 2`,
- `E|ε| = 1`,
- `f(0) = 1 / 2`,
- `V|ε| = 1`. -/
theorem laplace_mad_error_properties :
    let μ : Measure ℝ := TauCeti.Probability.laplaceMeasure 0 1
    μ.real (Set.Iic 0) = 1 / 2 ∧
    (∫ x, |x| ∂μ = 1) ∧
    TauCeti.Probability.laplacePDFReal 0 1 0 = 1 / 2 ∧
    variance (fun x : ℝ ↦ |x|) μ = 1 := by
  intro μ
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  have hmed : μ.real (Set.Iic 0) = 1 / 2 := by
    simpa using TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le
      (μ := 0) (b := 1) (x := 0) one_pos le_rfl
  have hmean : ∫ x, |x| ∂μ = 1 := by
    simpa using TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure one_pos 0 1
  have hpdf : TauCeti.Probability.laplacePDFReal 0 1 0 = 1 / 2 := by
    rw [TauCeti.Probability.laplacePDFReal_of_pos one_pos]
    norm_num
  have hsq : ∫ x, |x| ^ 2 ∂μ = 2 := by
    simpa using TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure one_pos 0 2
  have hmem2 : MemLp (fun x : ℝ ↦ |x|) 2 μ := by
    rw [memLp_two_iff_integrable_sq continuous_abs.aestronglyMeasurable]
    simpa using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := 1) 0 2
  have hvar : variance (fun x : ℝ ↦ |x|) μ = 1 := by
    rw [variance_eq_sub hmem2]
    change (∫ x, |x| ^ 2 ∂μ) - (∫ x, |x| ∂μ) ^ 2 = 1
    rw [hsq, hmean]
    norm_num
  exact ⟨hmed, hmean, hpdf, hvar⟩

end Papers.arxiv_2210_03622
