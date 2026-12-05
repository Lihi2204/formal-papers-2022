module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ibrahim Ekren, Xin Zhang,
   "A smooth variational principle on Wasserstein space", arXiv:2209.15028,
   https://arxiv.org/abs/2209.15028, DOI: https://doi.org/10.1090/proc/16466. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15028.BorweinPreiss
public import Papers.arxiv_2209_15028.FirstDerivativeContinuity
public import Papers.arxiv_2209_15028.SecondDerivative
public import Papers.arxiv_2209_15028.Topology

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Smooth Variational Principle on Wasserstein Space

This module proves the main smooth variational principle on
$[0, T] \times \mathcal{P}_2(\mathbb{R}^k)$ (`prop:main`) by applying the metric Borwein–Preiss
variational principle to the complete product metric space `TimeWassersteinSpace k T (1 / δ)` and
establishing time differentiability, joint $L$-differentiability, spatial Fréchet
differentiability of the Lions derivative, and the $L^2(\mu)$ and $L^1(\mu)$ moment bounds for
the gauge perturbation $\phi_\delta$ (`eq:smooth`).

It also furnishes a concrete non-vacuity witness on $[0, 1] \times \mathcal{P}_2(\mathbb{R}^2)$
and compiling counterexamples documenting the second-moment transfer factor discrepancy in
`main.tex` (lines 487 and 489).

## Main declarations

- `Papers.arxiv_2209_15028.phiGauge`, `Papers.arxiv_2209_15028.timeDerivPhiGauge`,
  `Papers.arxiv_2209_15028.lDerivPhiGauge`, `Papers.arxiv_2209_15028.mixedDerivPhiGauge`:
  the Borwein–Preiss parabolic gauge perturbation $\phi_\delta$ (`eq:smooth`) and its time,
  Lions $L$-, and mixed spatial-measure derivatives.
- `Papers.arxiv_2209_15028.hasDerivAt_phiGauge_time`,
  `Papers.arxiv_2209_15028.abs_timeDerivPhiGauge_le`: time differentiability and $4T$ bound.
- `Papers.arxiv_2209_15028.isLDifferentiable_phiGauge`,
  `Papers.arxiv_2209_15028.integral_norm_sq_lDerivPhiGauge_le`: joint $L$-differentiability and
  $L^2(\mu)$ moment estimate for $D_\mu \phi_\delta$.
- `Papers.arxiv_2209_15028.hasFDerivAt_lDerivPhiGauge`,
  `Papers.arxiv_2209_15028.integral_norm_mixedDerivPhiGauge_le`: spatial differentiability and
  $L^1(\mu)$ operator-norm moment estimate for $D^2_{x\mu} \phi_\delta$.
- `Papers.arxiv_2209_15028.smooth_variational_principle_wasserstein`: smooth variational
  principle on $[0, T] \times \mathcal{P}_2(\mathbb{R}^k)$.
- `Papers.arxiv_2209_15028.exists_smooth_variational_principle_witness`: concrete non-vacuity
  witness on $[0, 1] \times \mathcal{P}_2(\mathbb{R}^2)$.
- `Papers.arxiv_2209_15028.errata_secondMoment_transfer_counterexample`,
  `Papers.arxiv_2209_15028.errata_secondMoment_transfer_gaussianConv_counterexample`:
  counterexamples to the unscaled second-moment transfer inequality in `main.tex` lines 487/489.

## Source correspondence

- `main.tex` (`arXiv:2209.15028`, Section 2, lines 448–495):
  - : `phiGauge`, `phiGauge_coe_eq_tsum_gaugeFunc`.
  - : `smooth_variational_principle_wasserstein`.

## Formalization Notes

- `main.tex` (`arXiv:2209.15028`, Section 2, lines 487 and 489):
  under `eq:wasdist`, $\kappa \int |y|^2 \, \nu(dy) \le \int |x|^2 \, \mu(dx) + SW_2(\mu, \nu)^2$
  fails even for $k = 1$ (disproved by `errata_secondMoment_transfer_counterexample` and
  `errata_secondMoment_transfer_gaussianConv_counterexample`); `BorweinPreiss.lean` establishes the
  corrected inequality with factors `2` and `4` (`sphereConstant_mul_integral_norm_sq_le`), which
  preserves Proposition 2.1 intact.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2209_15028

universe u

/-! ### Section 1: Parabolic Gauge Perturbation and Formal Derivatives -/

/-- Smooth parabolic Borwein–Preiss gauge perturbation
$\phi_\delta(t, \mu) = \sum_{n=0}^\infty 2^{-n} \rho_{1/\delta}((t, \mu), (t_n, \mu_n))$
(`eq:smooth`), extended smoothly in $t \in \mathbb{R}$. -/
def phiGauge {k : ℕ} {T : ℝ} (δ : ℝ) (tSeq : ℕ → Set.Icc (0 : ℝ) T) (muSeq : ℕ → P2 k)
    (t : ℝ) (μ : P2 k) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ n * (|t - (tSeq n : ℝ)| ^ 2 + regSlicedWassersteinSq (1 / δ) μ (muSeq n))

/-- Definitional equation for `phiGauge`. -/
theorem phiGauge_def {k : ℕ} {T : ℝ} (δ : ℝ) (tSeq : ℕ → Set.Icc (0 : ℝ) T) (muSeq : ℕ → P2 k)
    (t : ℝ) (μ : P2 k) :
    phiGauge δ tSeq muSeq t μ =
      ∑' n : ℕ, (1 / 2 : ℝ) ^ n *
        (|t - (tSeq n : ℝ)| ^ 2 + regSlicedWassersteinSq (1 / δ) μ (muSeq n)) := by
  unfold phiGauge; rfl

private lemma regSlicedWassersteinSq_nonneg {k : ℕ} (σ : ℝ) (μ ν : P2 k) :
    0 ≤ regSlicedWassersteinSq σ μ ν := by
  rw [regSlicedWassersteinSq_def]
  exact slicedWassersteinSq_nonneg _ _

/-- `phiGauge` is always nonnegative. -/
theorem phiGauge_nonneg {k : ℕ} {T : ℝ} (δ : ℝ) (tSeq : ℕ → Set.Icc (0 : ℝ) T) (muSeq : ℕ → P2 k)
    (t : ℝ) (μ : P2 k) : 0 ≤ phiGauge δ tSeq muSeq t μ := by
  rw [phiGauge_def]
  exact tsum_nonneg fun n ↦ mul_nonneg (by positivity)
    (add_nonneg (sq_nonneg _) (regSlicedWassersteinSq_nonneg (1 / δ) μ (muSeq n)))

/-- On `Set.Icc (0 : ℝ) T × P2 k`, `phiGauge` agrees termwise with `gaugeFunc (1 / δ)`. -/
theorem phiGauge_coe_eq_tsum_gaugeFunc {k : ℕ} {T : ℝ} (δ : ℝ) (tSeq : ℕ → Set.Icc (0 : ℝ) T)
    (muSeq : ℕ → P2 k) (t : Set.Icc (0 : ℝ) T) (μ : P2 k) :
    phiGauge δ tSeq muSeq (t : ℝ) μ =
      ∑' n : ℕ, (1 / 2 : ℝ) ^ n * gaugeFunc (1 / δ) (t, μ) (tSeq n, muSeq n) := by
  rw [phiGauge_def]
  refine tsum_congr fun n ↦ ?_
  rw [gaugeFunc_def, abs_sub_comm]

/-- Time derivative series
$\partial_t \phi_\delta(t, \mu) = \sum_{n=0}^\infty 2^{-n} \cdot 2 (t - t_n)$. -/
def timeDerivPhiGauge {T : ℝ} (tSeq : ℕ → Set.Icc (0 : ℝ) T) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ n * (2 * (t - (tSeq n : ℝ)))

/-- Definitional equation for `timeDerivPhiGauge`. -/
theorem timeDerivPhiGauge_def {T : ℝ} (tSeq : ℕ → Set.Icc (0 : ℝ) T) (t : ℝ) :
    timeDerivPhiGauge tSeq t = ∑' n : ℕ, (1 / 2 : ℝ) ^ n * (2 * (t - (tSeq n : ℝ))) := by
  unfold timeDerivPhiGauge; rfl

/-- Lions derivative series
$D_\mu \phi_\delta(t, \mu)(x) = \sum_{n=0}^\infty 2^{-n} D_\mu SW_2^{1/\delta}(\mu, \mu_n)^2(x)$. -/
def lDerivPhiGauge {k : ℕ} (δ : ℝ) (muSeq : ℕ → P2 k) (μ : P2 k)
    (x : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ n • lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x

/-- Definitional equation for `lDerivPhiGauge`. -/
theorem lDerivPhiGauge_def {k : ℕ} (δ : ℝ) (muSeq : ℕ → P2 k) (μ : P2 k)
    (x : EuclideanSpace ℝ (Fin k)) :
    lDerivPhiGauge δ muSeq μ x =
      ∑' n : ℕ, (1 / 2 : ℝ) ^ n • lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x := by
  unfold lDerivPhiGauge; rfl

/-- Mixed spatial-measure derivative series
$D^2_{x\mu} \phi_\delta(t, \mu)(x) = \sum_{n=0}^\infty 2^{-n}
D^2_{x\mu} SW_2^{1/\delta}(\mu, \mu_n)^2(x)$. -/
def mixedDerivPhiGauge {k : ℕ} (δ : ℝ) (muSeq : ℕ → P2 k) (μ : P2 k)
    (x : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ n • mixedDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x

/-- Definitional equation for `mixedDerivPhiGauge`. -/
theorem mixedDerivPhiGauge_def {k : ℕ} (δ : ℝ) (muSeq : ℕ → P2 k) (μ : P2 k)
    (x : EuclideanSpace ℝ (Fin k)) :
    mixedDerivPhiGauge δ muSeq μ x =
      ∑' n : ℕ, (1 / 2 : ℝ) ^ n • mixedDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x := by
  unfold mixedDerivPhiGauge; rfl

/-! ### Section 2: Series Helper Lemmas and Uniform Second-Moment Consequences -/

private lemma summable_half_pow_const (c : ℝ) : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * c :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_right c

private lemma tsum_half_pow_const (c : ℝ) : (∑' n : ℕ, (1 / 2 : ℝ) ^ n * c) = 2 * c := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)]
  norm_num

private lemma sphereConstant_eq_inv {k : ℕ} (hk : 0 < k) : sphereConstant k = (k : ℝ)⁻¹ := by
  have : NeZero k := ⟨hk.ne'⟩
  let e : Fin k → EuclideanSpace ℝ (Fin k) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have he_norm (i : Fin k) : ‖e i‖ = 1 := by simp [e, PiLp.norm_single]
  have hint_i (i : Fin k) :
      Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
        projMap (θ : EuclideanSpace ℝ (Fin k)) (e i) ^ 2) (sphereMeasure k) := by
    simp_rw [projMap_def]
    refine Integrable.of_bound
      ((Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtype_val).pow 2
        |>.aestronglyMeasurable) 1 (.of_forall fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hθ : ‖(θ : EuclideanSpace ℝ (Fin k))‖ = 1 := by simp
    have hcs : |⟪e i, (θ : EuclideanSpace ℝ (Fin k))⟫| ≤ 1 := by
      simpa [he_norm i, hθ] using abs_real_inner_le_norm (e i) (θ : EuclideanSpace ℝ (Fin k))
    nlinarith [sq_abs ⟪e i, (θ : EuclideanSpace ℝ (Fin k))⟫,
      abs_nonneg ⟪e i, (θ : EuclideanSpace ℝ (Fin k))⟫]
  have hsum_eq :
      ∑ i : Fin k, ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        projMap (θ : EuclideanSpace ℝ (Fin k)) (e i) ^ 2 ∂sphereMeasure k = 1 := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    have hpt : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        ∑ i : Fin k, projMap (θ : EuclideanSpace ℝ (Fin k)) (e i) ^ 2 = 1 := fun θ ↦ by
      have hθ : ‖(θ : EuclideanSpace ℝ (Fin k))‖ = 1 := by simp
      have hsq : ∑ i : Fin k, (θ : EuclideanSpace ℝ (Fin k)).ofLp i ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, hθ, one_pow]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsq
      simp [projMap_def, e, EuclideanSpace.inner_single_left]
    simp_rw [hpt]
    rw [integral_const, probReal_univ, one_smul]
  have hκ_sum :
      ∑ i : Fin k, ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        projMap (θ : EuclideanSpace ℝ (Fin k)) (e i) ^ 2 ∂sphereMeasure k =
      (k : ℝ) * sphereConstant k := by
    simp_rw [integral_inner_sq_sphereMeasure, he_norm, one_pow, mul_one, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
  have hmul : (k : ℝ) * sphereConstant k = 1 := hκ_sum.symm.trans hsum_eq
  exact eq_inv_of_mul_eq_one_right (mul_comm (k : ℝ) (sphereConstant k) ▸ hmul)

private lemma slicedWassersteinSq_le_sum_secondMoment {k : ℕ} (ρ₁ ρ₂ : P2 k) :
    slicedWassersteinSq ρ₁ ρ₂ ≤
      ∫ x, ‖x‖ ^ 2 ∂toMeasure ρ₁ + ∫ y, ‖y‖ ^ 2 ∂toMeasure ρ₂ := by
  have h1 : slicedWassersteinSq ρ₁ ρ₂ ≤ (1 / 2 : ℝ) * dist ρ₁ ρ₂ ^ 2 := by
    rw [← slicedWassersteinDist_sq]
    have hle := slicedWassersteinDist_le_dist ρ₁ ρ₂
    have hsq := pow_le_pow_left₀ (slicedWassersteinDist_nonneg ρ₁ ρ₂) hle 2
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
    exact hsq
  have hprod := TauCeti.isCoupling_prod (toMeasure ρ₁) (toMeasure ρ₂)
  have h2 : dist ρ₁ ρ₂ ^ 2 ≤
      ∫ z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k),
        ‖z.1 - z.2‖ ^ 2 ∂((toMeasure ρ₁).prod (toMeasure ρ₂)) :=
    TauCeti.WassersteinSpace.dist_sq_le_integral hprod
  have hi1 := (integrable_norm_sq_toMeasure ρ₁).comp_fst (toMeasure ρ₂)
  have hi2 := (integrable_norm_sq_toMeasure ρ₂).comp_snd (toMeasure ρ₁)
  have hdiff : Integrable (fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      ‖z.1 - z.2‖ ^ 2) ((toMeasure ρ₁).prod (toMeasure ρ₂)) := by
    refine ((hi1.add hi2).const_mul 2).mono' (by fun_prop) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    have hsub := norm_sub_le z.1 z.2
    nlinarith [norm_nonneg z.1, norm_nonneg z.2, norm_nonneg (z.1 - z.2),
      sq_nonneg (‖z.1‖ - ‖z.2‖)]
  have h3 : ∫ z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k),
      ‖z.1 - z.2‖ ^ 2 ∂((toMeasure ρ₁).prod (toMeasure ρ₂)) ≤
      2 * (∫ x, ‖x‖ ^ 2 ∂toMeasure ρ₁ + ∫ y, ‖y‖ ^ 2 ∂toMeasure ρ₂) := by
    calc ∫ z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k),
          ‖z.1 - z.2‖ ^ 2 ∂((toMeasure ρ₁).prod (toMeasure ρ₂))
        ≤ ∫ z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k),
            2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂((toMeasure ρ₁).prod (toMeasure ρ₂)) := by
          refine integral_mono hdiff ((hi1.add hi2).const_mul 2) fun z ↦ ?_
          have hsub := norm_sub_le z.1 z.2
          nlinarith [norm_nonneg z.1, norm_nonneg z.2, norm_nonneg (z.1 - z.2),
            sq_nonneg (‖z.1‖ - ‖z.2‖)]
      _ = 2 * (∫ x, ‖x‖ ^ 2 ∂toMeasure ρ₁ + ∫ y, ‖y‖ ^ 2 ∂toMeasure ρ₂) := by
          rw [integral_const_mul, integral_add hi1 hi2, integral_prod _ hi1, integral_prod _ hi2]
          simp [integral_const, probReal_univ]
  linarith

private lemma secondMoment_le_of_dist_lt_one {k : ℕ} {μ μ₀ : P2 k} (h : μ ∈ Metric.ball μ₀ 1) :
    ∫ w, ‖w‖ ^ 2 ∂toMeasure μ ≤ 2 + 2 * ∫ w, ‖w‖ ^ 2 ∂toMeasure μ₀ := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow (toMeasure μ) (toMeasure μ₀) 2
  have hπ' : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) π
      (toMeasure μ) (toMeasure μ₀) := by simpa using hπ
  have _ : IsProbabilityMeasure π := hπ'.1.isProbabilityMeasure
  have hi1 := hπ'.1.integrable_comp_fst (integrable_norm_sq_toMeasure μ)
  have hi2 := hπ'.1.integrable_comp_snd (integrable_norm_sq_toMeasure μ₀)
  have hd_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      ‖z.1 - z.2‖ ^ 2) π := by
    refine ((hi1.add hi2).const_mul 2).mono' (by fun_prop) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    have hsub := norm_sub_le z.1 z.2
    nlinarith [norm_nonneg z.1, norm_nonneg z.2, norm_nonneg (z.1 - z.2),
      sq_nonneg (‖z.1‖ - ‖z.2‖)]
  have hle : ∫ w, ‖w‖ ^ 2 ∂toMeasure μ ≤
      2 * dist μ μ₀ ^ 2 + 2 * ∫ w, ‖w‖ ^ 2 ∂toMeasure μ₀ := by
    calc ∫ w, ‖w‖ ^ 2 ∂toMeasure μ
        = ∫ z, ‖z.1‖ ^ 2 ∂π :=
          (hπ'.1.integral_comp_fst (integrable_norm_sq_toMeasure μ).aestronglyMeasurable).symm
      _ ≤ ∫ z, (2 * ‖z.1 - z.2‖ ^ 2 + 2 * ‖z.2‖ ^ 2) ∂π := by
          refine integral_mono hi1 ((hd_int.const_mul 2).add (hi2.const_mul 2)) fun z ↦ ?_
          have hsub := norm_le_insert' z.1 z.2
          nlinarith [norm_nonneg z.1, norm_nonneg z.2, norm_nonneg (z.1 - z.2),
            sq_nonneg (‖z.1 - z.2‖ - ‖z.2‖)]
      _ = 2 * dist μ μ₀ ^ 2 + 2 * ∫ w, ‖w‖ ^ 2 ∂toMeasure μ₀ := by
          rw [integral_add (hd_int.const_mul 2) (hi2.const_mul 2), integral_const_mul,
            integral_const_mul, TauCeti.WassersteinSpace.dist_sq_eq_integral hπ',
            hπ'.1.integral_comp_snd (integrable_norm_sq_toMeasure μ₀).aestronglyMeasurable]
  rw [Metric.mem_ball] at h
  have hd2 : dist μ μ₀ ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := μ) (y := μ₀)]
  linarith

private lemma integral_norm_sq_Lp_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Lp E 2 P) :
    ∫ ω, ‖Z ω‖ ^ 2 ∂P = ‖Z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

private lemma integrable_tsum_nonneg_of_summable_integral {α : Type*} [MeasurableSpace α]
    {m : Measure α} {F : ℕ → α → ℝ} (hF_int : ∀ n, Integrable (F n) m)
    (hF_nn : ∀ n x, 0 ≤ F n x) (hpt : ∀ x, Summable fun n ↦ F n x)
    (hsum : Summable fun n ↦ ∫ x, F n x ∂m) :
    Integrable (fun x ↦ ∑' n : ℕ, F n x) m := by
  let S : ℕ → α → ℝ := fun N ↦ ∑ n ∈ Finset.range N, F n
  have hS_sm (N : ℕ) : AEStronglyMeasurable (S N) m :=
    Finset.aestronglyMeasurable_sum _ fun n _ ↦ (hF_int n).aestronglyMeasurable
  have h_sm : AEStronglyMeasurable (fun x ↦ ∑' n : ℕ, F n x) m :=
    aestronglyMeasurable_of_tendsto_ae atTop hS_sm (.of_forall fun x ↦
      (hpt x).tendsto_sum_tsum_nat.congr fun N ↦ (Finset.sum_apply x (Finset.range N) F).symm)
  refine ⟨h_sm, ?_⟩
  change ∫⁻ x, ‖∑' n : ℕ, F n x‖ₑ ∂m < ⊤
  have h_enorm : (fun x ↦ ‖∑' n : ℕ, F n x‖ₑ) = fun x ↦ ∑' n : ℕ, ‖F n x‖ₑ := by
    ext x
    have hnn_sum : 0 ≤ ∑' n : ℕ, F n x := tsum_nonneg (fun n ↦ hF_nn n x)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn_sum,
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hF_nn n x) (hpt x)]
    refine tsum_congr fun n ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hF_nn n x)]
  rw [h_enorm, lintegral_tsum fun n ↦ (hF_int n).aestronglyMeasurable.eNorm]
  let g : ℕ → ℝ≥0 := fun n ↦ ⟨∫ x, F n x ∂m, integral_nonneg (hF_nn n)⟩
  have hg : Summable g := NNReal.summable_coe.1 hsum
  have h_term : (fun n ↦ ∫⁻ x, ‖F n x‖ₑ ∂m) = fun n ↦ (g n : ℝ≥0∞) := by
    ext n
    have heq : (fun x ↦ ‖F n x‖ₑ) = fun x ↦ ENNReal.ofReal (F n x) := by
      ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hF_nn n x)]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hF_int n) (.of_forall (hF_nn n))]
    exact ENNReal.ofReal_eq_coe_nnreal (integral_nonneg (hF_nn n))
  rw [h_term]
  exact (ENNReal.tsum_coe_ne_top_iff_summable.2 hg).lt_top

private lemma tsum_half_pow_sq_le {a : ℕ → ℝ}
    (hsum1 : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * a n)
    (hsum2 : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * a n ^ 2) :
    (∑' n : ℕ, (1 / 2 : ℝ) ^ n * a n) ^ 2 ≤ 2 * ∑' n : ℕ, (1 / 2 : ℝ) ^ n * a n ^ 2 := by
  have hN (N : ℕ) : (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n * a n) ^ 2 ≤
      2 * ∑' n : ℕ, (1 / 2 : ℝ) ^ n * a n ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun n ↦ Real.sqrt ((1 / 2 : ℝ) ^ n))
      (fun n ↦ Real.sqrt ((1 / 2 : ℝ) ^ n) * a n)
    have h1 : ∀ n ∈ Finset.range N,
        Real.sqrt ((1 / 2 : ℝ) ^ n) * (Real.sqrt ((1 / 2 : ℝ) ^ n) * a n) =
          (1 / 2 : ℝ) ^ n * a n := fun n _ ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
    have h2 : ∀ n ∈ Finset.range N, Real.sqrt ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 2 : ℝ) ^ n :=
      fun n _ ↦ Real.sq_sqrt (by positivity)
    have h3 : ∀ n ∈ Finset.range N,
        (Real.sqrt ((1 / 2 : ℝ) ^ n) * a n) ^ 2 = (1 / 2 : ℝ) ^ n * a n ^ 2 := fun n _ ↦ by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_congr rfl h3] at hcs
    have hsum_eq : ∑' n : ℕ, (1 / 2 : ℝ) ^ n = 2 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)]
      norm_num
    have hg1 : ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n ≤ 2 := by
      have hs := summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
      exact (hs.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity).trans_eq hsum_eq
    have hg2 : ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n * a n ^ 2 ≤
        ∑' n : ℕ, (1 / 2 : ℝ) ^ n * a n ^ 2 :=
      hsum2.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
    have hnn1 : 0 ≤ ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n * a n ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    exact hcs.trans (mul_le_mul hg1 hg2 hnn1 (by norm_num))
  exact le_of_tendsto (hsum1.tendsto_sum_tsum_nat.pow 2) (eventually_atTop.mpr ⟨0, fun N _ ↦ hN N⟩)

private lemma regSlicedWassersteinSq_of_gauge_le {k : ℕ} {T δ lam : ℝ}
    {tTilde : Set.Icc (0 : ℝ) T} {muTilde : P2 k} {tSeq : ℕ → Set.Icc (0 : ℝ) T}
    {muSeq : ℕ → P2 k}
    (hi : ∀ n : ℕ, gaugeFunc (1 / δ) (tTilde, muTilde) (tSeq n, muSeq n) ≤ lam / (2 ^ n * δ ^ 2))
    (n : ℕ) (hδ : 0 < δ) (hlam : 0 < lam) :
    ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv (1 / δ) (muSeq n)) ≤
      2 * (k : ℝ) * ∫ x, ‖x‖ ^ 2 ∂toMeasure muTilde +
        (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ) * lam) / δ ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hzero : (fun y : EuclideanSpace ℝ (Fin 0) ↦ ‖y‖ ^ 2) = fun _ ↦ 0 := funext fun y ↦ by
      rw [Subsingleton.elim y 0, norm_zero, sq, mul_zero]
    rw [hzero, integral_zero]
    positivity
  · have hσ : 0 < 1 / δ := by positivity
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hsw : regSlicedWassersteinSq (1 / δ) muTilde (muSeq n) ≤ lam / δ ^ 2 := by
      have h1 := hi n
      rw [gaugeFunc_def] at h1
      have hnn : 0 ≤ |(tSeq n : ℝ) - (tTilde : ℝ)| ^ 2 := sq_nonneg _
      have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
      have hdiv : lam / (2 ^ n * δ ^ 2) ≤ lam / δ ^ 2 := by
        gcongr
        nlinarith [sq_pos_of_pos hδ]
      linarith
    have htr := sphereConstant_mul_integral_norm_sq_le
      (gaussianConv (1 / δ) muTilde) (gaussianConv (1 / δ) (muSeq n))
    rw [integral_norm_sq_gaussianConv hσ muTilde, ← regSlicedWassersteinSq_def,
      sphereConstant_eq_inv hk] at htr
    have hmul := mul_le_mul_of_nonneg_left htr hk_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul] at hmul
    calc ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv (1 / δ) (muSeq n))
        ≤ (k : ℝ) * (2 * (∫ x, ‖x‖ ^ 2 ∂toMeasure muTilde + (k : ℝ) * (1 / δ) ^ 2) +
            4 * regSlicedWassersteinSq (1 / δ) muTilde (muSeq n)) := hmul
      _ ≤ (k : ℝ) * (2 * (∫ x, ‖x‖ ^ 2 ∂toMeasure muTilde + (k : ℝ) * (1 / δ) ^ 2) +
            4 * (lam / δ ^ 2)) := by gcongr
      _ = 2 * (k : ℝ) * ∫ x, ‖x‖ ^ 2 ∂toMeasure muTilde +
            (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ) * lam) / δ ^ 2 := by ring

/-! ### Section 3: Summability and Regularity Properties of $\phi_\delta$ -/

/-- Summability of the gauge series defining `phiGauge` whenever the Gaussian-regularized
sequence has uniformly bounded second moments. -/
theorem summable_phiGauge_terms {k : ℕ} {T δ M_ν : ℝ}
    {tSeq : ℕ → Set.Icc (0 : ℝ) T} {muSeq : ℕ → P2 k}
    (hM_ν : ∀ n : ℕ, ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv (1 / δ) (muSeq n)) ≤ M_ν)
    (t : ℝ) (μ : P2 k) :
    Summable fun n : ℕ ↦
      (1 / 2 : ℝ) ^ n * (|t - (tSeq n : ℝ)| ^ 2 + regSlicedWassersteinSq (1 / δ) μ (muSeq n)) := by
  let B : ℝ := (|t| + T) ^ 2 +
    (∫ x, ‖x‖ ^ 2 ∂toMeasure (gaussianConv (1 / δ) μ) + M_ν)
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity)
      (add_nonneg (sq_nonneg _) (regSlicedWassersteinSq_nonneg (1 / δ) μ (muSeq n))))
    (fun n ↦ ?_) (summable_half_pow_const B)
  have ht_le : |t - (tSeq n : ℝ)| ≤ |t| + T := by
    have htn : |(tSeq n : ℝ)| ≤ T :=
      abs_le.mpr ⟨by linarith [(tSeq n).2.1, (tSeq n).2.2], (tSeq n).2.2⟩
    exact (abs_sub t (tSeq n : ℝ)).trans (add_le_add le_rfl htn)
  have hsq_t : |t - (tSeq n : ℝ)| ^ 2 ≤ (|t| + T) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) ht_le 2
  have hsw : regSlicedWassersteinSq (1 / δ) μ (muSeq n) ≤
      ∫ x, ‖x‖ ^ 2 ∂toMeasure (gaussianConv (1 / δ) μ) + M_ν := by
    rw [regSlicedWassersteinSq_def]
    exact (slicedWassersteinSq_le_sum_secondMoment _ _).trans (add_le_add le_rfl (hM_ν n))
  exact mul_le_mul_of_nonneg_left (add_le_add hsq_t hsw) (by positivity)

/-- Time differentiability of `phiGauge` at any $t \in \mathbb{R}$, with derivative
`timeDerivPhiGauge tSeq t`. -/
theorem hasDerivAt_phiGauge_time {k : ℕ} {T δ M_ν : ℝ}
    {tSeq : ℕ → Set.Icc (0 : ℝ) T} {muSeq : ℕ → P2 k}
    (hM_ν : ∀ n : ℕ, ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv (1 / δ) (muSeq n)) ≤ M_ν)
    (t₀ : ℝ) (μ : P2 k) :
    HasDerivAt (fun t : ℝ ↦ phiGauge δ tSeq muSeq t μ) (timeDerivPhiGauge tSeq t₀) t₀ := by
  let f : ℕ → ℝ → ℝ := fun n t ↦
    (1 / 2 : ℝ) ^ n * (|t - (tSeq n : ℝ)| ^ 2 + regSlicedWassersteinSq (1 / δ) μ (muSeq n))
  let f' : ℕ → ℝ → ℝ := fun n t ↦ (1 / 2 : ℝ) ^ n * (2 * (t - (tSeq n : ℝ)))
  let u : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n * (2 * (|t₀| + 1 + T))
  have hf_eq : (fun t : ℝ ↦ phiGauge δ tSeq muSeq t μ) = fun t ↦ ∑' n : ℕ, f n t :=
    funext fun t ↦ phiGauge_def δ tSeq muSeq t μ
  have hf_der : ∀ n : ℕ, ∀ t ∈ Metric.ball t₀ 1, HasDerivAt (f n) (f' n t) t := by
    intro n t _
    have heq : f n = fun s : ℝ ↦
        (1 / 2 : ℝ) ^ n * ((s - (tSeq n : ℝ)) ^ 2 + regSlicedWassersteinSq (1 / δ) μ (muSeq n)) :=
      funext fun s ↦ by simp only [f, sq_abs]
    rw [heq]
    have h1 : HasDerivAt (fun s : ℝ ↦ (s - (tSeq n : ℝ)) ^ 2) (2 * (t - (tSeq n : ℝ))) t := by
      simpa using ((hasDerivAt_id t).sub_const (tSeq n : ℝ)).fun_pow 2
    exact (h1.add_const _).const_mul _
  have hf'_le : ∀ n : ℕ, ∀ t ∈ Metric.ball t₀ 1, ‖f' n t‖ ≤ u n := by
    intro n t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    have htn : |(tSeq n : ℝ)| ≤ T :=
      abs_le.mpr ⟨by linarith [(tSeq n).2.1, (tSeq n).2.2], (tSeq n).2.2⟩
    have hsub : |t - (tSeq n : ℝ)| ≤ |t₀| + 1 + T := by
      have ht_le : |t| ≤ |t₀| + 1 := by
        rw [abs_le]
        constructor <;> linarith [neg_abs_le t₀, le_abs_self t₀]
      exact (abs_sub t (tSeq n : ℝ)).trans (add_le_add ht_le htn)
    dsimp only [f', u]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_mul, abs_of_pos zero_lt_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub zero_le_two) (by positivity)
  rw [hf_eq, timeDerivPhiGauge_def]
  exact hasDerivAt_tsum_of_isPreconnected (summable_half_pow_const _) isOpen_ball
    ((convex_ball t₀ 1).isPreconnected) hf_der hf'_le (Metric.mem_ball_self zero_lt_one)
    (summable_phiGauge_terms hM_ν t₀ μ) (Metric.mem_ball_self zero_lt_one)

/-- Time derivative bound $|\partial_t \phi_\delta(t, \mu)| \le 4T$ for $t \in [0, T]$. -/
theorem abs_timeDerivPhiGauge_le {T : ℝ} (tSeq : ℕ → Set.Icc (0 : ℝ) T) (t : Set.Icc (0 : ℝ) T) :
    |timeDerivPhiGauge tSeq (t : ℝ)| ≤ 4 * T := by
  have hbound : ∀ n : ℕ, ‖(1 / 2 : ℝ) ^ n * (2 * ((t : ℝ) - (tSeq n : ℝ)))‖ ≤
      (1 / 2 : ℝ) ^ n * (2 * T) := fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_mul, abs_of_pos zero_lt_two]
    have habs : |(t : ℝ) - (tSeq n : ℝ)| ≤ T :=
      abs_le.mpr ⟨by linarith [t.2.1, (tSeq n).2.2], by linarith [t.2.2, (tSeq n).2.1]⟩
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs zero_le_two) (by positivity)
  have hsum_norm : Summable fun n : ℕ ↦ ‖(1 / 2 : ℝ) ^ n * (2 * ((t : ℝ) - (tSeq n : ℝ)))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound (summable_half_pow_const (2 * T))
  rw [timeDerivPhiGauge_def, ← Real.norm_eq_abs]
  calc ‖∑' n : ℕ, (1 / 2 : ℝ) ^ n * (2 * ((t : ℝ) - (tSeq n : ℝ)))‖
      ≤ ∑' n : ℕ, ‖(1 / 2 : ℝ) ^ n * (2 * ((t : ℝ) - (tSeq n : ℝ)))‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * (2 * T) :=
        hsum_norm.tsum_le_tsum hbound (summable_half_pow_const (2 * T))
    _ = 4 * T := by rw [tsum_half_pow_const]; ring

/-- Joint continuity of $(\mu, x) \mapsto D_\mu \phi_\delta(t, \mu)(x)$ on
$\mathcal{P}_2(\mathbb{R}^k) \times \mathbb{R}^k$. -/
theorem continuous_uncurry_lDerivPhiGauge {k : ℕ} {δ M_ν : ℝ} (hδ : 0 < δ)
    {muSeq : ℕ → P2 k}
    (hM_ν : ∀ n : ℕ, ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv (1 / δ) (muSeq n)) ≤ M_ν) :
    Continuous (Function.uncurry (lDerivPhiGauge δ muSeq)) := by
  have hσ : 0 < 1 / δ := by positivity
  have hM_ν_nn : 0 ≤ M_ν := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hM_ν 0)
  rw [continuous_iff_continuousAt]
  rintro ⟨μ₀, x₀⟩
  let M_μ : ℝ := 2 + 2 * ∫ w, ‖w‖ ^ 2 ∂toMeasure μ₀
  let B : ℝ := ‖x₀‖ + 1
  have hM_μ_nn : 0 ≤ M_μ := by
    have : 0 ≤ ∫ w, ‖w‖ ^ 2 ∂toMeasure μ₀ := integral_nonneg fun _ ↦ sq_nonneg _
    positivity
  obtain ⟨C, _, hC_bnd⟩ :=
    exists_bound_norm_lDerivRegSlicedWassersteinSq_of_moment_le hσ hM_μ_nn hM_ν_nn
      (by positivity : 0 ≤ B)
  let s : Set (P2 k × EuclideanSpace ℝ (Fin k)) := Metric.ball μ₀ 1 ×ˢ Metric.ball x₀ 1
  have hs_open : IsOpen s := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hs_mem : (μ₀, x₀) ∈ s := ⟨Metric.mem_ball_self zero_lt_one, Metric.mem_ball_self zero_lt_one⟩
  have hcont_on : ContinuousOn (Function.uncurry (lDerivPhiGauge δ muSeq)) s := by
    have heq : Function.uncurry (lDerivPhiGauge δ muSeq) =
        fun p : P2 k × EuclideanSpace ℝ (Fin k) ↦
          ∑' n : ℕ, (1 / 2 : ℝ) ^ n • lDerivRegSlicedWassersteinSq (1 / δ) p.1 (muSeq n) p.2 :=
      funext fun p ↦ lDerivPhiGauge_def δ muSeq p.1 p.2
    rw [heq]
    refine continuousOn_tsum (fun n ↦ ?_) (summable_half_pow_const C) (fun n p hp ↦ ?_)
    · exact ((continuous_uncurry_lDerivRegSlicedWassersteinSq hσ (muSeq n)).const_smul
        ((1 / 2 : ℝ) ^ n)).continuousOn
    · have hp1 := secondMoment_le_of_dist_lt_one hp.1
      have hp2 : ‖p.2‖ ≤ B := by
        have hx := hp.2
        rw [Metric.mem_ball, dist_eq_norm] at hx
        have htri : ‖p.2‖ ≤ ‖p.2 - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (p.2 - x₀) x₀
        dsimp only [B]; linarith
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hC_bnd p.1 (muSeq n) p.2 hp1 (hM_ν n) hp2) (by positivity)
  exact hcont_on.continuousAt (hs_open.mem_nhds hs_mem)

/-- Pointwise summability of the Lions derivative series for `phiGauge`. -/
theorem summable_lDerivPhiGauge_terms {k : ℕ} {δ M_ν : ℝ} (hδ : 0 < δ)
    {muSeq : ℕ → P2 k}
    (hM_ν : ∀ n : ℕ, ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv (1 / δ) (muSeq n)) ≤ M_ν)
    (μ : P2 k) (x : EuclideanSpace ℝ (Fin k)) :
    Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n • lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x := by
  have hσ : 0 < 1 / δ := by positivity
  have hM_ν_nn : 0 ≤ M_ν := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hM_ν 0)
  have hμ_nn : 0 ≤ ∫ u, ‖u‖ ^ 2 ∂toMeasure μ := integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨C, _, hC⟩ := exists_bound_norm_lDerivRegSlicedWassersteinSq_of_moment_le
    hσ hμ_nn hM_ν_nn (norm_nonneg x)
  refine Summable.of_norm_bounded (summable_half_pow_const C) fun n ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hC μ (muSeq n) x le_rfl (hM_ν n) le_rfl) (by positivity)

/-- Fréchet Lions $L$-differentiability of $\mu \mapsto \phi_\delta(t, \mu)$ on any probability
space $(\Omega, P)$ and $X_0 \in L^2(P; \mathbb{R}^k)$. -/
theorem hasLionsDerivAt_phiGauge {k : ℕ} {T δ M_ν : ℝ} (hδ : 0 < δ)
    {tSeq : ℕ → Set.Icc (0 : ℝ) T} {muSeq : ℕ → P2 k}
    (hM_ν : ∀ n : ℕ, ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv (1 / δ) (muSeq n)) ≤ M_ν)
    (t : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X₀ : Lp (EuclideanSpace ℝ (Fin k)) 2 P) :
    HasLionsDerivAt P (fun μ : P2 k ↦ phiGauge δ tSeq muSeq t μ) X₀
      (lDerivPhiGauge δ muSeq (lawToWassersteinSpace X₀)) := by
  have hσ : 0 < 1 / δ := by positivity
  have hM_ν_nn : 0 ≤ M_ν := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hM_ν 0)
  let fn : ℕ → Lp (EuclideanSpace ℝ (Fin k)) 2 P → ℝ := fun n X ↦
    (1 / 2 : ℝ) ^ n * (|t - (tSeq n : ℝ)| ^ 2 +
      regSlicedWassersteinSq (1 / δ) (lawToWassersteinSpace X) (muSeq n))
  have hterm (n : ℕ) (X : Lp (EuclideanSpace ℝ (Fin k)) 2 P) :
      HasLionsDerivAt P
        (fun μ : P2 k ↦ (1 / 2 : ℝ) ^ n * regSlicedWassersteinSq (1 / δ) μ (muSeq n)) X
        (fun y ↦ (1 / 2 : ℝ) ^ n •
          lDerivRegSlicedWassersteinSq (1 / δ) (lawToWassersteinSpace X) (muSeq n) y) :=
    (hasLionsDerivAt_regSlicedWassersteinSq hσ (muSeq n) P X).const_mul ((1 / 2 : ℝ) ^ n)
  let hmem (n : ℕ) (X : Lp (EuclideanSpace ℝ (Fin k)) 2 P) :
      MemLp (fun ω ↦ (1 / 2 : ℝ) ^ n •
        lDerivRegSlicedWassersteinSq (1 / δ) (lawToWassersteinSpace X) (muSeq n) (X ω)) 2 P :=
    ((hasLionsDerivAt_iff).mp (hterm n X)).1
  let gn (n : ℕ) (X : Lp (EuclideanSpace ℝ (Fin k)) 2 P) : Lp (EuclideanSpace ℝ (Fin k)) 2 P :=
    (hmem n X).toLp _
  have hf_der (n : ℕ) (X : Lp (EuclideanSpace ℝ (Fin k)) 2 P) :
      HasFDerivAt (fn n) (innerSL ℝ (gn n X)) X := by
    have h_lions := ((hasLionsDerivAt_iff).mp (hterm n X)).2
    have heq_fn : fn n = fun Y : Lp (EuclideanSpace ℝ (Fin k)) 2 P ↦
        (1 / 2 : ℝ) ^ n * |t - (tSeq n : ℝ)| ^ 2 +
          lionsLift P (fun μ : P2 k ↦ (1 / 2 : ℝ) ^ n * regSlicedWassersteinSq (1 / δ) μ (muSeq n))
            Y := funext fun Y ↦ by simp only [fn, lionsLift_apply]; ring
    rw [heq_fn]
    exact h_lions.const_add _
  have hgn_norm (n : ℕ) (X : Lp (EuclideanSpace ℝ (Fin k)) 2 P) :
      ‖gn n X‖ ≤ (1 / 2 : ℝ) ^ n * Real.sqrt (2 * (‖X‖ ^ 2 + M_ν)) := by
    set μ := lawToWassersteinSpace X
    have hcont : Continuous (lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n)) :=
      (differentiable_lDerivRegSlicedWassersteinSq hσ μ (muSeq n)).continuous
    have hmap_eq :
        ∫ ω, ‖lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) (X ω)‖ ^ 2 ∂P =
          ∫ x, ‖lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖ ^ 2 ∂toMeasure μ := by
      rw [toMeasure_def, coe_lawToWassersteinSpace]
      exact (integral_map (Lp.aestronglyMeasurable X).aemeasurable
        (hcont.norm.pow 2).aestronglyMeasurable).symm
    have hX_sq : ∫ x, ‖x‖ ^ 2 ∂toMeasure μ = ‖X‖ ^ 2 := by
      rw [toMeasure_def, coe_lawToWassersteinSpace,
        integral_map (Lp.aestronglyMeasurable X).aemeasurable
          (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin k) ↦
            ‖x‖ ^ 2).aestronglyMeasurable,
        integral_norm_sq_Lp_eq P X]
    have hsq_le : ‖gn n X‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ n) ^ 2 * (2 * (‖X‖ ^ 2 + M_ν)) := by
      rw [← integral_norm_sq_Lp_eq P (gn n X)]
      have hae : ∫ ω, ‖gn n X ω‖ ^ 2 ∂P =
          ∫ ω, ‖(1 / 2 : ℝ) ^ n •
            lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) (X ω)‖ ^ 2 ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [(hmem n X).coeFn_toLp] with ω hω
        rw [hω]
      rw [hae]
      have hpull : (∫ ω, ‖(1 / 2 : ℝ) ^ n •
            lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) (X ω)‖ ^ 2 ∂P) =
          ((1 / 2 : ℝ) ^ n) ^ 2 *
            ∫ ω, ‖lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) (X ω)‖ ^ 2 ∂P := by
        simp_rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n), mul_pow]
        exact integral_const_mul _ _
      rw [hpull, hmap_eq]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h1 := (integral_norm_sq_lDerivRegSlicedWassersteinSq_le hσ μ (muSeq n)).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hM_ν n)) zero_le_two)
      rwa [hX_sq] at h1
    calc ‖gn n X‖ = Real.sqrt (‖gn n X‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (((1 / 2 : ℝ) ^ n) ^ 2 * (2 * (‖X‖ ^ 2 + M_ν))) := Real.sqrt_le_sqrt hsq_le
      _ = (1 / 2 : ℝ) ^ n * Real.sqrt (2 * (‖X‖ ^ 2 + M_ν)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  let u : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n * Real.sqrt (2 * ((‖X₀‖ + 1) ^ 2 + M_ν))
  have hgn_ball : ∀ n : ℕ, ∀ X ∈ Metric.ball X₀ 1, ‖innerSL ℝ (gn n X)‖ ≤ u n := by
    intro n X hX
    rw [innerSL_apply_norm]
    refine (hgn_norm n X).trans ?_
    have hX_le : ‖X‖ ≤ ‖X₀‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hX
      have htri : ‖X‖ ≤ ‖X - X₀‖ + ‖X₀‖ := by simpa using norm_add_le (X - X₀) X₀
      linarith
    have hsq : ‖X‖ ^ 2 ≤ (‖X₀‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hX_le 2
    dsimp only [u]; gcongr
  have hder_tsum : HasFDerivAt (lionsLift P (fun μ : P2 k ↦ phiGauge δ tSeq muSeq t μ))
      (∑' n : ℕ, innerSL ℝ (gn n X₀)) X₀ := by
    have heq : lionsLift P (fun μ : P2 k ↦ phiGauge δ tSeq muSeq t μ) =
        fun X ↦ ∑' n : ℕ, fn n X := funext fun X ↦ by
      simp only [lionsLift_apply, phiGauge_def, fn]
    rw [heq]
    exact hasFDerivAt_tsum_of_isPreconnected (summable_half_pow_const _) isOpen_ball
      ((convex_ball X₀ 1).isPreconnected) (fun n X _ ↦ hf_der n X) hgn_ball
      (Metric.mem_ball_self zero_lt_one)
      (summable_phiGauge_terms hM_ν t (lawToWassersteinSpace X₀))
      (Metric.mem_ball_self zero_lt_one)
  have hgn_sum : Summable fun n : ℕ ↦ gn n X₀ :=
    Summable.of_norm_bounded (summable_half_pow_const (Real.sqrt (2 * (‖X₀‖ ^ 2 + M_ν))))
      fun n ↦ hgn_norm n X₀
  let H : Lp (EuclideanSpace ℝ (Fin k)) 2 P := ∑' n : ℕ, gn n X₀
  have h_sum_ae : ∀ᵐ ω ∂P, ∀ N : ℕ,
      (∑ n ∈ Finset.range N, gn n X₀) ω =
        ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n •
          lDerivRegSlicedWassersteinSq (1 / δ) (lawToWassersteinSpace X₀) (muSeq n) (X₀ ω) := by
    rw [ae_all_iff]
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hadd := Lp.coeFn_add (∑ n ∈ Finset.range N, gn n X₀) (gn N X₀)
      filter_upwards [ih, hadd, (hmem N X₀).coeFn_toLp] with ω hN hω hgnN
      rw [Finset.sum_range_succ, hω, Pi.add_apply, hN, Finset.sum_range_succ, hgnN]
  have h_tendsto_in_meas : TendstoInMeasure P
      (fun N ω ↦ (∑ n ∈ Finset.range N, gn n X₀) ω) atTop (fun ω ↦ H ω) :=
    tendstoInMeasure_of_tendsto_Lp (p := (2 : ℝ≥0∞)) hgn_sum.tendsto_sum_tsum_nat
  obtain ⟨ns, hns_mono, hns_ae⟩ := h_tendsto_in_meas.exists_seq_tendsto_ae
  have hH_ae : (fun ω ↦ H ω) =ᵐ[P]
      fun ω ↦ lDerivPhiGauge δ muSeq (lawToWassersteinSpace X₀) (X₀ ω) := by
    filter_upwards [h_sum_ae, hns_ae] with ω hω_sum hω_lim
    have hpt := (summable_lDerivPhiGauge_terms hδ hM_ν (lawToWassersteinSpace X₀) (X₀ ω))
      |>.tendsto_sum_tsum_nat.comp hns_mono.tendsto_atTop
    have hlim' : Tendsto (fun i ↦ ∑ n ∈ Finset.range (ns i), (1 / 2 : ℝ) ^ n •
        lDerivRegSlicedWassersteinSq (1 / δ) (lawToWassersteinSpace X₀) (muSeq n) (X₀ ω))
        atTop (𝓝 (H ω)) := hω_lim.congr fun i ↦ hω_sum (ns i)
    rw [lDerivPhiGauge_def]
    exact tendsto_nhds_unique hlim' hpt
  have hmem_all :
      MemLp (fun ω ↦ lDerivPhiGauge δ muSeq (lawToWassersteinSpace X₀) (X₀ ω)) 2 P :=
    (Lp.memLp H).ae_eq hH_ae
  have htoLp_eq :
      hmem_all.toLp (fun ω ↦ lDerivPhiGauge δ muSeq (lawToWassersteinSpace X₀) (X₀ ω)) = H := by
    ext1
    filter_upwards [hmem_all.coeFn_toLp, hH_ae] with ω h1 h2
    exact h1.trans h2.symm
  rw [hasLionsDerivAt_iff]
  refine ⟨hmem_all, ?_⟩
  rw [htoLp_eq]
  have hmap :=
    (innerSL ℝ (E := Lp (EuclideanSpace ℝ (Fin k)) 2 P)).map_tsum hgn_sum
  simpa [H, hmap] using hder_tsum

/-- Joint $L$-differentiability of $\mu \mapsto \phi_\delta(t, \mu)$ on
$\mathcal{P}_2(\mathbb{R}^k)$ with jointly continuous Lions derivative `lDerivPhiGauge δ muSeq`. -/
theorem isLDifferentiable_phiGauge {k : ℕ} {T δ M_ν : ℝ} (hδ : 0 < δ)
    {tSeq : ℕ → Set.Icc (0 : ℝ) T} {muSeq : ℕ → P2 k}
    (hM_ν : ∀ n : ℕ, ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv (1 / δ) (muSeq n)) ≤ M_ν)
    (t : ℝ) :
    IsLDifferentiable.{u} (fun μ : P2 k ↦ phiGauge δ tSeq muSeq t μ)
      (lDerivPhiGauge δ muSeq) := by
  rw [isLDifferentiable_iff]
  refine ⟨continuous_uncurry_lDerivPhiGauge hδ hM_ν, fun μ ↦ ?_⟩
  rw [isLDifferentiableAt_iff]
  intro Ω _ P _ X hX
  rw [← hX]
  exact hasLionsDerivAt_phiGauge hδ hM_ν t P X

/-- $L^2(\mu)$ moment estimate for `lDerivPhiGauge`:
$\int \|D_\mu \phi_\delta(t, \mu)(x)\|^2 \, \mu(dx) \le
8 \left(\int \|x\|^2 \, \mu(dx) + M_\nu\right)$. -/
theorem integral_norm_sq_lDerivPhiGauge_le {k : ℕ} {T δ M_ν : ℝ} (hδ : 0 < δ)
    {tSeq : ℕ → Set.Icc (0 : ℝ) T} {muSeq : ℕ → P2 k}
    (hM_ν : ∀ n : ℕ, ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv (1 / δ) (muSeq n)) ≤ M_ν)
    (μ : P2 k) :
    ∫ x, ‖lDerivPhiGauge δ muSeq μ x‖ ^ 2 ∂toMeasure μ ≤
      8 * (∫ x, ‖x‖ ^ 2 ∂toMeasure μ + M_ν) := by
  have hσ : 0 < 1 / δ := by positivity
  have hM_ν_nn : 0 ≤ M_ν := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hM_ν 0)
  have h_pt_le (x : EuclideanSpace ℝ (Fin k)) :
      ‖lDerivPhiGauge δ muSeq μ x‖ ^ 2 ≤
        2 * ∑' n : ℕ,
          (1 / 2 : ℝ) ^ n * ‖lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖ ^ 2 := by
    have hμ_nn : 0 ≤ ∫ u, ‖u‖ ^ 2 ∂toMeasure μ := integral_nonneg fun _ ↦ sq_nonneg _
    obtain ⟨C, _, hC⟩ := exists_bound_norm_lDerivRegSlicedWassersteinSq_of_moment_le
      hσ hμ_nn hM_ν_nn (norm_nonneg x)
    let a : ℕ → ℝ := fun n ↦ ‖lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖
    have hsum1 : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * a n :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun n ↦ mul_le_mul_of_nonneg_left (hC μ (muSeq n) x le_rfl (hM_ν n) le_rfl)
          (by positivity))
        (summable_half_pow_const C)
    have hsum2 : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * a n ^ 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun n ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hC μ (muSeq n) x le_rfl (hM_ν n) le_rfl) 2)
          (by positivity))
        (summable_half_pow_const (C ^ 2))
    have hnorm_le : ‖lDerivPhiGauge δ muSeq μ x‖ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * a n := by
      rw [lDerivPhiGauge_def]
      refine (norm_tsum_le_tsum_norm (summable_lDerivPhiGauge_terms hδ hM_ν μ x).norm).trans_eq ?_
      refine tsum_congr fun n ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    exact hsq.trans (tsum_half_pow_sq_le hsum1 hsum2)
  have hint_lhs : Integrable (fun x ↦ ‖lDerivPhiGauge δ muSeq μ x‖ ^ 2) (toMeasure μ) := by
    have hid_mem : MemLp (fun x : EuclideanSpace ℝ (Fin k) ↦ x) 2 (toMeasure μ) :=
      memLp_id_of_hasFiniteMoment' μ
    let X_id := hid_mem.toLp id
    have hlaw : lawToWassersteinSpace X_id = μ := by
      apply TauCeti.WassersteinSpace.ext
      apply ProbabilityMeasure.toMeasure_injective
      rw [coe_lawToWassersteinSpace, ← toMeasure_def]
      exact (Measure.map_congr hid_mem.coeFn_toLp).trans Measure.map_id
    have hlions := hasLionsDerivAt_phiGauge hδ hM_ν (tSeq := tSeq) 0 (toMeasure μ) X_id
    rw [hlaw] at hlions
    have hmem : MemLp (fun x ↦ lDerivPhiGauge δ muSeq μ x) 2 (toMeasure μ) :=
      ((hasLionsDerivAt_iff).mp hlions).1.ae_eq (by
        filter_upwards [hid_mem.coeFn_toLp] with x hx
        exact congrArg (lDerivPhiGauge δ muSeq μ) hx)
    simpa [Real.rpow_two] using hmem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hterm_int (n : ℕ) :
      Integrable (fun x ↦ (1 / 2 : ℝ) ^ n *
        ‖lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖ ^ 2) (toMeasure μ) := by
    have hid_mem := memLp_id_of_hasFiniteMoment' μ
    let X_id := hid_mem.toLp id
    have hlaw : lawToWassersteinSpace X_id = μ := by
      apply TauCeti.WassersteinSpace.ext
      apply ProbabilityMeasure.toMeasure_injective
      rw [coe_lawToWassersteinSpace, ← toMeasure_def]
      exact (Measure.map_congr hid_mem.coeFn_toLp).trans Measure.map_id
    have hlions := hasLionsDerivAt_regSlicedWassersteinSq hσ (muSeq n) (toMeasure μ) X_id
    rw [hlaw] at hlions
    have hmem :
        MemLp (fun x ↦ lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x) 2 (toMeasure μ) :=
      ((hasLionsDerivAt_iff).mp hlions).1.ae_eq (by
        filter_upwards [hid_mem.coeFn_toLp] with x hx
        exact congrArg (lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n)) hx)
    have hint_n : Integrable (fun x ↦ ‖lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖ ^ 2)
        (toMeasure μ) := by
      simpa [Real.rpow_two] using hmem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    exact hint_n.const_mul ((1 / 2 : ℝ) ^ n)
  let bound : ℝ := 2 * (∫ x, ‖x‖ ^ 2 ∂toMeasure μ + M_ν)
  have hterm_le (n : ℕ) :
      ∫ x, (1 / 2 : ℝ) ^ n * ‖lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖ ^ 2 ∂toMeasure μ ≤
        (1 / 2 : ℝ) ^ n * bound := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (integral_norm_sq_lDerivRegSlicedWassersteinSq_le hσ μ (muSeq n)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hM_ν n)) zero_le_two)
  have hsum_int : Summable fun n : ℕ ↦
      ∫ x, ‖(1 / 2 : ℝ) ^ n *
        ‖lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖ ^ 2‖ ∂toMeasure μ := by
    have heq : (fun n : ℕ ↦ ∫ x, ‖(1 / 2 : ℝ) ^ n *
          ‖lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖ ^ 2‖ ∂toMeasure μ) =
        fun n ↦ ∫ x, (1 / 2 : ℝ) ^ n *
          ‖lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖ ^ 2 ∂toMeasure μ := by
      ext n; refine integral_congr_ae (.of_forall fun x ↦ Real.norm_of_nonneg (by positivity))
    rw [heq]
    exact Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ by positivity) hterm_le
      (summable_half_pow_const bound)
  have hpt_sum (x : EuclideanSpace ℝ (Fin k)) :
      Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n *
        ‖lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖ ^ 2 := by
    have hμ_nn : 0 ≤ ∫ u, ‖u‖ ^ 2 ∂toMeasure μ := integral_nonneg fun _ ↦ sq_nonneg _
    obtain ⟨C, _, hC⟩ := exists_bound_norm_lDerivRegSlicedWassersteinSq_of_moment_le
      hσ hμ_nn hM_ν_nn (norm_nonneg x)
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hC μ (muSeq n) x le_rfl (hM_ν n) le_rfl) 2)
        (by positivity))
      (summable_half_pow_const (C ^ 2))
  have hint_rhs : Integrable (fun x ↦ ∑' n : ℕ, (1 / 2 : ℝ) ^ n *
      ‖lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖ ^ 2) (toMeasure μ) :=
    integrable_tsum_nonneg_of_summable_integral hterm_int (fun _ _ ↦ by positivity) hpt_sum
      (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ by positivity) hterm_le
        (summable_half_pow_const bound))
  calc ∫ x, ‖lDerivPhiGauge δ muSeq μ x‖ ^ 2 ∂toMeasure μ
      ≤ ∫ x, 2 * ∑' n : ℕ, (1 / 2 : ℝ) ^ n *
          ‖lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖ ^ 2 ∂toMeasure μ :=
        integral_mono hint_lhs (hint_rhs.const_mul 2) h_pt_le
    _ = 2 * ∑' n : ℕ, ∫ x, (1 / 2 : ℝ) ^ n *
          ‖lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖ ^ 2 ∂toMeasure μ := by
        rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hterm_int hsum_int]
    _ ≤ 2 * ∑' n : ℕ, (1 / 2 : ℝ) ^ n * bound := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        exact (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ by positivity) hterm_le
          (summable_half_pow_const bound)).tsum_le_tsum hterm_le (summable_half_pow_const bound)
    _ = 8 * (∫ x, ‖x‖ ^ 2 ∂toMeasure μ + M_ν) := by
        rw [tsum_half_pow_const]; dsimp only [bound]; ring
where
  memLp_id_of_hasFiniteMoment' {k : ℕ} (ρ : P2 k) :
      MemLp (fun x : EuclideanSpace ℝ (Fin k) ↦ x) 2 (toMeasure ρ) := by
    have hfin := ρ.hasFiniteMoment
    rw [TauCeti.hasFiniteMoment_def] at hfin
    obtain ⟨x₀, hx₀⟩ := hfin
    have h0 : MemLp (fun x : EuclideanSpace ℝ (Fin k) ↦ x - x₀) 2 (toMeasure ρ) :=
      (memLp_congr_eNorm (continuous_id.sub continuous_const).aestronglyMeasurable
        (measurable_edist_right.comp_aemeasurable measurable_id.aemeasurable).aestronglyMeasurable
        (.of_forall fun x ↦ by simp [edist_dist, dist_eq_norm', ofReal_norm])).2 hx₀
    exact (h0.add (memLp_const x₀)).ae_eq (.of_forall fun x ↦ by simp)

/-- Spatial Fréchet differentiability of $x \mapsto D_\mu \phi_\delta(t, \mu)(x)$ with derivative
`mixedDerivPhiGauge δ muSeq μ x`. -/
theorem hasFDerivAt_lDerivPhiGauge {k : ℕ} {δ M_ν : ℝ} (hδ : 0 < δ)
    {muSeq : ℕ → P2 k}
    (hM_ν : ∀ n : ℕ, ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv (1 / δ) (muSeq n)) ≤ M_ν)
    (μ : P2 k) (x₀ : EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt (lDerivPhiGauge δ muSeq μ) (mixedDerivPhiGauge δ muSeq μ x₀) x₀ := by
  have hσ : 0 < 1 / δ := by positivity
  have hM_ν_nn : 0 ≤ M_ν := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hM_ν 0)
  have hμ_nn : 0 ≤ ∫ u, ‖u‖ ^ 2 ∂toMeasure μ := integral_nonneg fun _ ↦ sq_nonneg _
  let B : ℝ := ‖x₀‖ + 1
  obtain ⟨C, _, hC⟩ := exists_bound_norm_mixedDerivRegSlicedWassersteinSq_of_moment_le
    hσ hμ_nn hM_ν_nn (by positivity : 0 ≤ B)
  have hfn_der (n : ℕ) (x : EuclideanSpace ℝ (Fin k)) (_ : x ∈ Metric.ball x₀ 1) :
      HasFDerivAt (fun y ↦ (1 / 2 : ℝ) ^ n • lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) y)
        ((1 / 2 : ℝ) ^ n • mixedDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x) x :=
    (hasFDerivAt_lDerivRegSlicedWassersteinSq hσ μ (muSeq n) x).const_smul ((1 / 2 : ℝ) ^ n)
  have hfn'_le (n : ℕ) (x : EuclideanSpace ℝ (Fin k)) (hx : x ∈ Metric.ball x₀ 1) :
      ‖(1 / 2 : ℝ) ^ n • mixedDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖ ≤
        (1 / 2 : ℝ) ^ n * C := by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hx_le : ‖x‖ ≤ B := by
      have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (x - x₀) x₀
      dsimp only [B]; linarith
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hC μ (muSeq n) x le_rfl (hM_ν n) hx_le) (by positivity)
  have heq : lDerivPhiGauge δ muSeq μ =
      fun x ↦ ∑' n : ℕ, (1 / 2 : ℝ) ^ n • lDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x :=
    funext (lDerivPhiGauge_def δ muSeq μ)
  rw [heq, mixedDerivPhiGauge_def]
  exact hasFDerivAt_tsum_of_isPreconnected (summable_half_pow_const C) isOpen_ball
    ((convex_ball x₀ 1).isPreconnected) hfn_der hfn'_le (Metric.mem_ball_self zero_lt_one)
    (summable_lDerivPhiGauge_terms hδ hM_ν μ x₀) (Metric.mem_ball_self zero_lt_one)

/-- $L^1(\mu)$ operator-norm moment estimate for `mixedDerivPhiGauge`:
$\int \|D^2_{x\mu} \phi_\delta(t, \mu)(x)\| \, \mu(dx) \le 2 (1 + \delta \sqrt{M_\nu})$. -/
theorem integral_norm_mixedDerivPhiGauge_le {k : ℕ} {δ M_ν : ℝ} (hδ : 0 < δ)
    {muSeq : ℕ → P2 k}
    (hM_ν : ∀ n : ℕ, ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv (1 / δ) (muSeq n)) ≤ M_ν)
    (μ : P2 k) :
    ∫ x, ‖mixedDerivPhiGauge δ muSeq μ x‖ ∂toMeasure μ ≤
      2 * (1 + δ * Real.sqrt M_ν) := by
  have hσ : 0 < 1 / δ := by positivity
  have hM_ν_nn : 0 ≤ M_ν := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hM_ν 0)
  have hμ_nn : 0 ≤ ∫ u, ‖u‖ ^ 2 ∂toMeasure μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hpt_sum (x : EuclideanSpace ℝ (Fin k)) :
      Summable fun n : ℕ ↦
        (1 / 2 : ℝ) ^ n * ‖mixedDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖ := by
    obtain ⟨C, _, hC⟩ := exists_bound_norm_mixedDerivRegSlicedWassersteinSq_of_moment_le
      hσ hμ_nn hM_ν_nn (norm_nonneg x)
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ mul_le_mul_of_nonneg_left (hC μ (muSeq n) x le_rfl (hM_ν n) le_rfl) (by positivity))
      (summable_half_pow_const C)
  have h_pt_le (x : EuclideanSpace ℝ (Fin k)) :
      ‖mixedDerivPhiGauge δ muSeq μ x‖ ≤
        ∑' n : ℕ, (1 / 2 : ℝ) ^ n * ‖mixedDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖ := by
    rw [mixedDerivPhiGauge_def]
    have hsn : Summable fun n : ℕ ↦
        ‖(1 / 2 : ℝ) ^ n • mixedDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖ :=
      (hpt_sum x).congr fun n ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)]
    refine (norm_tsum_le_tsum_norm hsn).trans_eq ?_
    refine tsum_congr fun n ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hterm_int (n : ℕ) :
      Integrable (fun x ↦ (1 / 2 : ℝ) ^ n *
        ‖mixedDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖) (toMeasure μ) :=
    (integrable_norm_mixedDerivRegSlicedWassersteinSq hσ μ (muSeq n)).const_mul ((1 / 2 : ℝ) ^ n)
  let bound : ℝ := 1 + δ * Real.sqrt M_ν
  have hterm_le (n : ℕ) :
      ∫ x, (1 / 2 : ℝ) ^ n * ‖mixedDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖ ∂toMeasure μ ≤
        (1 / 2 : ℝ) ^ n * bound := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := integral_norm_mixedDerivRegSlicedWassersteinSq_le hσ μ (muSeq n)
    have hdiv : 1 / (1 / δ) = δ := one_div_one_div δ
    rw [hdiv] at h1
    exact h1.trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hM_ν n)) hδ.le) 1)
  have hsum_int : Summable fun n : ℕ ↦
      ∫ x, ‖(1 / 2 : ℝ) ^ n *
        ‖mixedDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖‖ ∂toMeasure μ := by
    have heq : (fun n : ℕ ↦ ∫ x, ‖(1 / 2 : ℝ) ^ n *
          ‖mixedDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖‖ ∂toMeasure μ) =
        fun n ↦ ∫ x, (1 / 2 : ℝ) ^ n *
          ‖mixedDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖ ∂toMeasure μ := by
      ext n; refine integral_congr_ae (.of_forall fun x ↦ Real.norm_of_nonneg (by positivity))
    rw [heq]
    exact Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ by positivity) hterm_le
      (summable_half_pow_const bound)
  have hint_rhs : Integrable (fun x ↦ ∑' n : ℕ, (1 / 2 : ℝ) ^ n *
      ‖mixedDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖) (toMeasure μ) :=
    integrable_tsum_nonneg_of_summable_integral hterm_int (fun _ _ ↦ by positivity) hpt_sum
      (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ by positivity) hterm_le
        (summable_half_pow_const bound))
  have hint_lhs : Integrable (fun x ↦ ‖mixedDerivPhiGauge δ muSeq μ x‖) (toMeasure μ) := by
    have heq_fderiv : mixedDerivPhiGauge δ muSeq μ = fderiv ℝ (lDerivPhiGauge δ muSeq μ) :=
      funext fun x ↦ (hasFDerivAt_lDerivPhiGauge hδ hM_ν μ x).fderiv.symm
    have hsm : AEStronglyMeasurable (fun x ↦ ‖mixedDerivPhiGauge δ muSeq μ x‖) (toMeasure μ) := by
      rw [heq_fderiv]
      exact (measurable_fderiv ℝ (lDerivPhiGauge δ muSeq μ)).norm.aestronglyMeasurable
    refine hint_rhs.mono' hsm (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact h_pt_le x
  calc ∫ x, ‖mixedDerivPhiGauge δ muSeq μ x‖ ∂toMeasure μ
      ≤ ∫ x, ∑' n : ℕ, (1 / 2 : ℝ) ^ n *
          ‖mixedDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖ ∂toMeasure μ :=
        integral_mono hint_lhs hint_rhs h_pt_le
    _ = ∑' n : ℕ, ∫ x, (1 / 2 : ℝ) ^ n *
          ‖mixedDerivRegSlicedWassersteinSq (1 / δ) μ (muSeq n) x‖ ∂toMeasure μ :=
        (integral_tsum_of_summable_integral_norm hterm_int hsum_int).symm
    _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * bound :=
        (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ by positivity) hterm_le
          (summable_half_pow_const bound)).tsum_le_tsum hterm_le (summable_half_pow_const bound)
    _ = 2 * (1 + δ * Real.sqrt M_ν) := tsum_half_pow_const bound

/-! ### Section 4: Smooth Variational Principle -/

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- **Smooth variational principle on Wasserstein space**:
given $\delta > 0$, $\lambda > 0$, an upper semicontinuous bounded-above function
$G : [0, T] \times \mathcal{P}_2(\mathbb{R}^k) \to \mathbb{R}$, and a $\lambda$-approximate
maximizer $(t_0, \mu_0)$, there exist
$(\tilde{t}, \tilde{\mu}) \in [0, T] \times \mathcal{P}_2(\mathbb{R}^k)$,
a sequence $\{(t_n, \mu_n)\}_{n \ge 0}$ starting at $(t_0, \mu_0)$, and a constant $C > 0$ such
that $\phi_\delta$ satisfies the Borwein–Preiss localization bounds (i)–(iii) together with time and
Lions $L$-differentiability (1), the time derivative bound $4T$ (2), the $L^2(\mu)$ measure
derivative bound (3), and the $L^1(\mu)$ mixed spatial-measure derivative bound (4). -/
theorem smooth_variational_principle_wasserstein {k : ℕ} {T δ lam : ℝ}
    (hδ : 0 < δ) (hlam : 0 < lam)
    {G : Set.Icc (0 : ℝ) T × P2 k → ℝ}
    (hG : UpperSemicontinuous G) (hbdd : BddAbove (Set.range G))
    {t₀ : Set.Icc (0 : ℝ) T} {μ₀ : P2 k}
    (ht₀μ₀ : (⨆ p, G p) - lam ≤ G (t₀, μ₀)) :
    ∃ (tTilde : Set.Icc (0 : ℝ) T) (muTilde : P2 k)
      (tSeq : ℕ → Set.Icc (0 : ℝ) T) (muSeq : ℕ → P2 k) (C : ℝ),
      0 < C ∧
      tSeq 0 = t₀ ∧
      muSeq 0 = μ₀ ∧
      (∀ (t : Set.Icc (0 : ℝ) T) (μ : P2 k),
        Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * gaugeFunc (1 / δ) (t, μ) (tSeq n, muSeq n)) ∧
      (∀ (t : Set.Icc (0 : ℝ) T) (μ : P2 k), 0 ≤ phiGauge δ tSeq muSeq (t : ℝ) μ) ∧
      (∀ n : ℕ, gaugeFunc (1 / δ) (tTilde, muTilde) (tSeq n, muSeq n) ≤ lam / (2 ^ n * δ ^ 2)) ∧
      G (t₀, μ₀) ≤ G (tTilde, muTilde) - δ ^ 2 * phiGauge δ tSeq muSeq (tTilde : ℝ) muTilde ∧
      (∀ (t : Set.Icc (0 : ℝ) T) (μ : P2 k), (t, μ) ≠ (tTilde, muTilde) →
        G (t, μ) - δ ^ 2 * phiGauge δ tSeq muSeq (t : ℝ) μ <
          G (tTilde, muTilde) - δ ^ 2 * phiGauge δ tSeq muSeq (tTilde : ℝ) muTilde) ∧
      (∀ (t : ℝ) (μ : P2 k),
        HasDerivAt (fun s : ℝ ↦ phiGauge δ tSeq muSeq s μ) (timeDerivPhiGauge tSeq t) t) ∧
      (∀ t : ℝ, IsLDifferentiable.{u} (fun μ : P2 k ↦ phiGauge δ tSeq muSeq t μ)
        (lDerivPhiGauge δ muSeq)) ∧
      (∀ t : Set.Icc (0 : ℝ) T, |timeDerivPhiGauge tSeq (t : ℝ)| ≤ 4 * T) ∧
      (∀ μ : P2 k,
        ∫ x, ‖lDerivPhiGauge δ muSeq μ x‖ ^ 2 ∂toMeasure μ ≤
          C * (∫ x, ‖x‖ ^ 2 ∂toMeasure μ + ∫ x, ‖x‖ ^ 2 ∂toMeasure muTilde + 1 / δ ^ 2)) ∧
      (∀ (μ : P2 k) (x : EuclideanSpace ℝ (Fin k)),
        HasFDerivAt (lDerivPhiGauge δ muSeq μ) (mixedDerivPhiGauge δ muSeq μ x) x) ∧
      (∀ μ : P2 k,
        ∫ x, ‖mixedDerivPhiGauge δ muSeq μ x‖ ∂toMeasure μ ≤
          C * (1 + δ * Real.sqrt (∫ x, ‖x‖ ^ 2 ∂toMeasure muTilde))) := by
  have hσ_nn : Fact (0 ≤ 1 / δ) := ⟨by positivity⟩
  let hProd := TimeWassersteinSpace.homeomorphProd k T (1 / δ)
  have : Nonempty (Set.Icc (0 : ℝ) T × P2 k) := ⟨(t₀, μ₀)⟩
  have : Nonempty (TimeWassersteinSpace k T (1 / δ)) := ⟨hProd.symm (t₀, μ₀)⟩
  let G' : TimeWassersteinSpace k T (1 / δ) → ℝ := fun p ↦ G (hProd p)
  have hG'_usc : UpperSemicontinuous G' := hG.comp hProd.continuous
  have hbdd' : BddAbove (Set.range G') := by
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨B, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact hB ⟨hProd p, rfl⟩
  have hsup_eq : (⨆ p : TimeWassersteinSpace k T (1 / δ), G' p) =
      ⨆ q : Set.Icc (0 : ℝ) T × P2 k, G q := by
    refine le_antisymm (ciSup_le fun p ↦ le_ciSup hbdd (hProd p)) ?_
    refine ciSup_le fun q ↦ ?_
    simpa [G', hProd.apply_symm_apply] using le_ciSup hbdd' (hProd.symm q)
  let p₀ : TimeWassersteinSpace k T (1 / δ) := hProd.symm (t₀, μ₀)
  have hp₀ : (⨆ p, G' p) - lam ≤ G' p₀ := by
    simpa [G', p₀, hsup_eq, hProd.apply_symm_apply] using ht₀μ₀
  obtain ⟨pBar, pSeq, hpSeq0, hsumm, _, hpBar_dist, hbp_ii, hbp_iii⟩ :=
    exists_borwein_preiss_metric_sq hG'_usc hbdd' hδ hlam hp₀
  let tTilde : Set.Icc (0 : ℝ) T := pBar.time
  let muTilde : P2 k := pBar.measure.toP2
  let tSeq : ℕ → Set.Icc (0 : ℝ) T := fun n ↦ (pSeq n).time
  let muSeq : ℕ → P2 k := fun n ↦ (pSeq n).measure.toP2
  have hp_eq (p : TimeWassersteinSpace k T (1 / δ)) : hProd p = (p.time, p.measure.toP2) :=
    TimeWassersteinSpace.homeomorphProd_apply p
  have hp_zero : (tSeq 0, muSeq 0) = (t₀, μ₀) := by
    change ((pSeq 0).time, (pSeq 0).measure.toP2) = (t₀, μ₀)
    rw [← hp_eq (pSeq 0), hpSeq0]
    exact hProd.apply_symm_apply (t₀, μ₀)
  have htSeq0 : tSeq 0 = t₀ := congrArg Prod.fst hp_zero
  have hmuSeq0 : muSeq 0 = μ₀ := congrArg Prod.snd hp_zero
  have hi_gauge (n : ℕ) :
      gaugeFunc (1 / δ) (tTilde, muTilde) (tSeq n, muSeq n) ≤ lam / (2 ^ n * δ ^ 2) := by
    rw [← TimeWassersteinSpace.dist_sq_eq_gaugeFunc]
    exact hpBar_dist n
  let M_ν : ℝ := 2 * (k : ℝ) * ∫ x, ‖x‖ ^ 2 ∂toMeasure muTilde +
    (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ) * lam) / δ ^ 2
  have hM_ν : ∀ n : ℕ, ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv (1 / δ) (muSeq n)) ≤ M_ν :=
    fun n ↦ regSlicedWassersteinSq_of_gauge_le hi_gauge n hδ hlam
  let C₃ : ℝ := max 8 (max (16 * (k : ℝ)) (16 * (k : ℝ) ^ 2 + 32 * (k : ℝ) * lam))
  let C₄ : ℝ := max (2 + 2 * Real.sqrt (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ) * lam))
    (2 * Real.sqrt (2 * (k : ℝ)))
  let C : ℝ := max C₃ C₄
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) ((le_max_left 8 _).trans (le_max_left C₃ C₄))
  refine ⟨tTilde, muTilde, tSeq, muSeq, C, hC_pos, htSeq0, hmuSeq0, ?_, ?_, hi_gauge, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t μ
    refine (hsumm (hProd.symm (t, μ))).congr fun n ↦ ?_
    rw [TimeWassersteinSpace.dist_sq_eq_gaugeFunc, ← hp_eq (hProd.symm (t, μ)),
      hProd.apply_symm_apply]
  · intro t μ
    exact phiGauge_nonneg δ tSeq muSeq (t : ℝ) μ
  · have heq_t0 : G' p₀ = G (t₀, μ₀) := by simp [G', p₀]
    have heq_bar : G' pBar = G (tTilde, muTilde) := by simp [G', tTilde, muTilde, hp_eq]
    have hphi_bar : ∑' n : ℕ, (1 / 2 : ℝ) ^ n * dist pBar (pSeq n) ^ 2 =
        phiGauge δ tSeq muSeq (tTilde : ℝ) muTilde := by
      rw [phiGauge_coe_eq_tsum_gaugeFunc]
      refine tsum_congr fun n ↦ ?_
      rw [TimeWassersteinSpace.dist_sq_eq_gaugeFunc]
    rw [heq_t0, heq_bar, hphi_bar] at hbp_ii
    exact hbp_ii
  · intro t μ hne
    let p : TimeWassersteinSpace k T (1 / δ) := hProd.symm (t, μ)
    have hp_ne : p ≠ pBar := by
      intro heq
      apply hne
      have := congrArg hProd heq
      simpa [p, hProd.apply_symm_apply, tTilde, muTilde, hp_eq] using this
    have hlt := hbp_iii p hp_ne
    have hGp : G' p = G (t, μ) := by simp [G', p]
    have hGbar : G' pBar = G (tTilde, muTilde) := by simp [G', tTilde, muTilde, hp_eq]
    have hphi_p : ∑' n : ℕ, (1 / 2 : ℝ) ^ n * dist p (pSeq n) ^ 2 =
        phiGauge δ tSeq muSeq (t : ℝ) μ := by
      rw [phiGauge_coe_eq_tsum_gaugeFunc]
      refine tsum_congr fun n ↦ ?_
      rw [TimeWassersteinSpace.dist_sq_eq_gaugeFunc, ← hp_eq p, hProd.apply_symm_apply]
    have hphi_bar : ∑' n : ℕ, (1 / 2 : ℝ) ^ n * dist pBar (pSeq n) ^ 2 =
        phiGauge δ tSeq muSeq (tTilde : ℝ) muTilde := by
      rw [phiGauge_coe_eq_tsum_gaugeFunc]
      refine tsum_congr fun n ↦ ?_
      rw [TimeWassersteinSpace.dist_sq_eq_gaugeFunc]
    rw [hGp, hGbar, hphi_p, hphi_bar] at hlt
    exact hlt
  · intro t μ
    exact hasDerivAt_phiGauge_time hM_ν t μ
  · intro t
    exact isLDifferentiable_phiGauge.{u} hδ hM_ν t
  · intro t
    exact abs_timeDerivPhiGauge_le tSeq t
  · intro μ
    have hμ_nn : 0 ≤ ∫ x, ‖x‖ ^ 2 ∂toMeasure μ := integral_nonneg fun _ ↦ sq_nonneg _
    have htilde_nn : 0 ≤ ∫ x, ‖x‖ ^ 2 ∂toMeasure muTilde := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 := integral_norm_sq_lDerivPhiGauge_le hδ (tSeq := tSeq) hM_ν μ
    have h_expand : 8 * (∫ x, ‖x‖ ^ 2 ∂toMeasure μ + M_ν) =
        8 * ∫ x, ‖x‖ ^ 2 ∂toMeasure μ +
          16 * (k : ℝ) * ∫ x, ‖x‖ ^ 2 ∂toMeasure muTilde +
          (16 * (k : ℝ) ^ 2 + 32 * (k : ℝ) * lam) * (1 / δ ^ 2) := by
      dsimp only [M_ν]; ring
    have hc1 : (8 : ℝ) ≤ C := (le_max_left 8 _).trans (le_max_left C₃ C₄)
    have hc2 : 16 * (k : ℝ) ≤ C :=
      (le_max_left _ _).trans ((le_max_right 8 _).trans (le_max_left C₃ C₄))
    have hc3 : 16 * (k : ℝ) ^ 2 + 32 * (k : ℝ) * lam ≤ C :=
      (le_max_right _ _).trans ((le_max_right 8 _).trans (le_max_left C₃ C₄))
    calc ∫ x, ‖lDerivPhiGauge δ muSeq μ x‖ ^ 2 ∂toMeasure μ
        ≤ 8 * (∫ x, ‖x‖ ^ 2 ∂toMeasure μ + M_ν) := h1
      _ = 8 * ∫ x, ‖x‖ ^ 2 ∂toMeasure μ +
            16 * (k : ℝ) * ∫ x, ‖x‖ ^ 2 ∂toMeasure muTilde +
            (16 * (k : ℝ) ^ 2 + 32 * (k : ℝ) * lam) * (1 / δ ^ 2) := h_expand
      _ ≤ C * ∫ x, ‖x‖ ^ 2 ∂toMeasure μ +
            C * ∫ x, ‖x‖ ^ 2 ∂toMeasure muTilde + C * (1 / δ ^ 2) := by gcongr
      _ = C * (∫ x, ‖x‖ ^ 2 ∂toMeasure μ + ∫ x, ‖x‖ ^ 2 ∂toMeasure muTilde + 1 / δ ^ 2) := by ring
  · intro μ x
    exact hasFDerivAt_lDerivPhiGauge hδ hM_ν μ x
  · intro μ
    have htilde_nn : 0 ≤ ∫ x, ‖x‖ ^ 2 ∂toMeasure muTilde := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 := integral_norm_mixedDerivPhiGauge_le hδ hM_ν μ
    have hA_nn : 0 ≤ 2 * (k : ℝ) * ∫ x, ‖x‖ ^ 2 ∂toMeasure muTilde := by positivity
    have hB_nn : 0 ≤ (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ) * lam) / δ ^ 2 := by positivity
    have hsqrt_le : Real.sqrt M_ν ≤
        Real.sqrt (2 * (k : ℝ) * ∫ x, ‖x‖ ^ 2 ∂toMeasure muTilde) +
          Real.sqrt ((2 * (k : ℝ) ^ 2 + 4 * (k : ℝ) * lam) / δ ^ 2) :=
      sqrt_add_le_sqrt_add_sqrt hA_nn hB_nn
    have hsqrt_A : Real.sqrt (2 * (k : ℝ) * ∫ x, ‖x‖ ^ 2 ∂toMeasure muTilde) =
        Real.sqrt (2 * (k : ℝ)) * Real.sqrt (∫ x, ‖x‖ ^ 2 ∂toMeasure muTilde) :=
      Real.sqrt_mul (by positivity) _
    have hsqrt_B : δ * Real.sqrt ((2 * (k : ℝ) ^ 2 + 4 * (k : ℝ) * lam) / δ ^ 2) =
        Real.sqrt (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ) * lam) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hδ.le]
      field_simp [hδ.ne']
    have h_step : 2 * (1 + δ * Real.sqrt M_ν) ≤
        (2 + 2 * Real.sqrt (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ) * lam)) +
          (2 * Real.sqrt (2 * (k : ℝ))) * (δ * Real.sqrt (∫ x, ‖x‖ ^ 2 ∂toMeasure muTilde)) := by
      have hmul := mul_le_mul_of_nonneg_left hsqrt_le hδ.le
      rw [mul_add, hsqrt_A, hsqrt_B] at hmul
      linarith
    have hc1 : 2 + 2 * Real.sqrt (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ) * lam) ≤ C :=
      (le_max_left _ _).trans (le_max_right C₃ C₄)
    have hc2 : 2 * Real.sqrt (2 * (k : ℝ)) ≤ C :=
      (le_max_right _ _).trans (le_max_right C₃ C₄)
    calc ∫ x, ‖mixedDerivPhiGauge δ muSeq μ x‖ ∂toMeasure μ
        ≤ 2 * (1 + δ * Real.sqrt M_ν) := h1
      _ ≤ (2 + 2 * Real.sqrt (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ) * lam)) +
            (2 * Real.sqrt (2 * (k : ℝ))) *
              (δ * Real.sqrt (∫ x, ‖x‖ ^ 2 ∂toMeasure muTilde)) := h_step
      _ ≤ C * 1 + C * (δ * Real.sqrt (∫ x, ‖x‖ ^ 2 ∂toMeasure muTilde)) := by
          have hnn : 0 ≤ δ * Real.sqrt (∫ x, ‖x‖ ^ 2 ∂toMeasure muTilde) := by positivity
          nlinarith
      _ = C * (1 + δ * Real.sqrt (∫ x, ‖x‖ ^ 2 ∂toMeasure muTilde)) := by ring

/-! ### Section 5: Non-Vacuity Witness and Errata Counterexamples -/

private def diracP2 {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) : P2 k :=
  TauCeti.WassersteinSpace.mk (diracProba x) (by
    rw [diracProba, ProbabilityMeasure.coe_mk, TauCeti.hasFiniteMoment_def]
    exact ⟨x, by simp⟩)

private lemma toMeasure_diracP2 {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    toMeasure (diracP2 x) = Measure.dirac x := by
  rw [toMeasure_def, diracP2, TauCeti.WassersteinSpace.coe_mk, diracProba,
    ProbabilityMeasure.coe_mk]

private lemma dist_diracP2_sq_le {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    dist (diracP2 x) (diracP2 y) ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have hprod := TauCeti.isCoupling_prod (toMeasure (diracP2 x)) (toMeasure (diracP2 y))
  have h1 := TauCeti.WassersteinSpace.dist_sq_le_integral hprod
  rw [toMeasure_diracP2, toMeasure_diracP2, Measure.dirac_prod_dirac,
    integral_dirac (fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦ ‖z.1 - z.2‖ ^ 2)
      (x, y)] at h1
  exact h1

/-- Concrete non-vacuity check for `smooth_variational_principle_wasserstein` on
$[0, 1] \times \mathcal{P}_2(\mathbb{R}^2)$ with $G(t, \mu) = -(t - 1/2)^2 - SW_2^1(\mu, \gamma)^2$,
$\gamma = \mathcal{N}_1$, $\delta = 1$, $\lambda = 1/2$, and initial point $(0, \gamma)$. -/
theorem exists_smooth_variational_principle_witness :
    ∃ (tTilde : Set.Icc (0 : ℝ) 1) (muTilde : P2 2)
      (tSeq : ℕ → Set.Icc (0 : ℝ) 1) (muSeq : ℕ → P2 2) (C : ℝ),
      0 < C ∧
      tSeq 0 = ⟨0, by norm_num⟩ ∧
      muSeq 0 = gaussianLaw 2 1 ∧
      (∀ n : ℕ, gaugeFunc 1 (tTilde, muTilde) (tSeq n, muSeq n) ≤ (1 / 2 : ℝ) / 2 ^ n) ∧
      (-(1 / 4 : ℝ)) ≤
        -((tTilde : ℝ) - 1 / 2) ^ 2 - regSlicedWassersteinSq 1 muTilde (gaussianLaw 2 1) -
          phiGauge 1 tSeq muSeq (tTilde : ℝ) muTilde := by
  let γ : P2 2 := gaussianLaw 2 1
  let G : Set.Icc (0 : ℝ) 1 × P2 2 → ℝ :=
    fun p ↦ -((p.1 : ℝ) - 1 / 2) ^ 2 - regSlicedWassersteinSq 1 p.2 γ
  have hdist_lip : LipschitzWith 1 (fun μ : P2 2 ↦ regSlicedWassersteinDist 1 μ γ) := by
    refine LipschitzWith.of_dist_le_mul fun μ₁ μ₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
    have htri1 : regSlicedWassersteinDist 1 μ₁ γ ≤
        regSlicedWassersteinDist 1 μ₁ μ₂ + regSlicedWassersteinDist 1 μ₂ γ :=
      regSlicedWassersteinDist_triangle 1 μ₁ μ₂ γ
    have htri2 : regSlicedWassersteinDist 1 μ₂ γ ≤
        regSlicedWassersteinDist 1 μ₂ μ₁ + regSlicedWassersteinDist 1 μ₁ γ :=
      regSlicedWassersteinDist_triangle 1 μ₂ μ₁ γ
    rw [regSlicedWassersteinDist_comm 1 μ₂ μ₁] at htri2
    have hle : regSlicedWassersteinDist 1 μ₁ μ₂ ≤ dist μ₁ μ₂ :=
      regSlicedWassersteinDist_le_dist 1 μ₁ μ₂
    constructor <;> linarith
  have hcont_sw : Continuous fun μ : P2 2 ↦ regSlicedWassersteinSq 1 μ γ := by
    have heq : (fun μ : P2 2 ↦ regSlicedWassersteinSq 1 μ γ) =
        fun μ ↦ regSlicedWassersteinDist 1 μ γ ^ 2 :=
      funext fun μ ↦ (regSlicedWassersteinDist_sq 1 μ γ).symm
    rw [heq]
    exact hdist_lip.continuous.pow 2
  have hG_cont : Continuous G :=
    ((continuous_subtype_val.comp continuous_fst).sub continuous_const |>.pow 2 |>.neg).sub
      (hcont_sw.comp continuous_snd)
  have hG_le : ∀ p : Set.Icc (0 : ℝ) 1 × P2 2, G p ≤ 0 := fun p ↦ by
    dsimp only [G]
    have h1 : 0 ≤ ((p.1 : ℝ) - 1 / 2) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ regSlicedWassersteinSq 1 p.2 γ := regSlicedWassersteinSq_nonneg 1 p.2 γ
    linarith
  have hbdd : BddAbove (Set.range G) := ⟨0, by rintro _ ⟨p, rfl⟩; exact hG_le p⟩
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  have : Nonempty (Set.Icc (0 : ℝ) 1 × P2 2) := ⟨(t₀, γ)⟩
  have hsup_le : ⨆ p, G p ≤ 0 := ciSup_le hG_le
  have hGt0 : G (t₀, γ) = -(1 / 4 : ℝ) := by
    have hself : regSlicedWassersteinSq 1 γ γ = 0 := by
      rw [← regSlicedWassersteinDist_sq, regSlicedWassersteinDist_def, slicedWassersteinDist_self,
        sq, mul_zero]
    dsimp only [G, t₀]
    rw [hself]
    norm_num
  have ht0_cond : (⨆ p, G p) - (1 / 2 : ℝ) ≤ G (t₀, γ) := by linarith
  obtain ⟨tTilde, muTilde, tSeq, muSeq, C, hC, htSeq0, hmuSeq0, _, _, hi, hii, _⟩ :=
    smooth_variational_principle_wasserstein.{0} (show (0 : ℝ) < 1 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num) hG_cont.upperSemicontinuous hbdd ht0_cond
  refine ⟨tTilde, muTilde, tSeq, muSeq, C, hC, htSeq0, hmuSeq0, fun n ↦ ?_, ?_⟩
  · simpa using hi n
  · rw [hGt0] at hii
    simpa [G] using hii

/-- Counterexample to the unscaled second-moment transfer inequality in
`main.tex` (line 487):
for $k = 1$, $\mu = \delta_0$, and $\nu = \delta_1$, under `eq:wasdist` one has
$\kappa \int |y|^2 \, \nu(dy) = 1 > \frac{1}{2} \ge \int |x|^2 \, \mu(dx) + SW_2(\mu, \nu)^2$. -/
theorem errata_secondMoment_transfer_counterexample :
    ∃ μ ν : P2 1,
      ∫ x, ‖x‖ ^ 2 ∂toMeasure μ + slicedWassersteinSq μ ν <
        sphereConstant 1 * ∫ y, ‖y‖ ^ 2 ∂toMeasure ν := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  refine ⟨diracP2 0, diracP2 e, ?_⟩
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hm_μ : ∫ x, ‖x‖ ^ 2 ∂toMeasure (diracP2 (0 : EuclideanSpace ℝ (Fin 1))) = 0 := by
    rw [toMeasure_diracP2, integral_dirac (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) 0]
    simp
  have hm_ν : ∫ y, ‖y‖ ^ 2 ∂toMeasure (diracP2 e) = 1 := by
    rw [toMeasure_diracP2, integral_dirac (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2) e, he]
    norm_num
  have hsw : slicedWassersteinSq (diracP2 (0 : EuclideanSpace ℝ (Fin 1))) (diracP2 e) ≤ 1 / 2 := by
    have h1 := slicedWassersteinDist_le_dist (diracP2 (0 : EuclideanSpace ℝ (Fin 1))) (diracP2 e)
    have h2 := pow_le_pow_left₀ (slicedWassersteinDist_nonneg _ _) h1 2
    rw [slicedWassersteinDist_sq, mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h2
    have h3 := dist_diracP2_sq_le (0 : EuclideanSpace ℝ (Fin 1)) e
    rw [zero_sub, norm_neg, he, one_pow] at h3
    linarith
  have hκ : sphereConstant 1 = 1 := by simpa using sphereConstant_eq_inv one_pos
  rw [hm_μ, hm_ν, hκ, mul_one, zero_add]
  linarith

/-- Counterexample showing that the unscaled second-moment transfer inequality in
`main.tex` (lines 487 and 489) also fails for Gaussian-convolved
measures $\tilde{\mu}^\sigma, \mu_n^\sigma$ ($\sigma = 1 > 0$) satisfying condition (i) of
Proposition 2.1 with $\delta = 1$ and $\lambda = 8$:
$\kappa \int |y|^2 \, \mu_n^\sigma(dy) = 17 > 9 = \int |x|^2 \, \tilde{\mu}^\sigma(dx) +
\frac{\lambda}{2^0 \delta^2}$. -/
theorem errata_secondMoment_transfer_gaussianConv_counterexample :
    ∃ muTilde muN : P2 1,
      gaugeFunc (T := 0) 1 (⟨0, by norm_num⟩, muTilde) (⟨0, by norm_num⟩, muN) ≤
        8 / (2 ^ 0 * 1 ^ 2) ∧
      ∫ x, ‖x‖ ^ 2 ∂toMeasure (gaussianConv 1 muTilde) +
        slicedWassersteinSq (gaussianConv 1 muTilde) (gaussianConv 1 muN) <
          sphereConstant 1 * ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv 1 muN) := by
  let x₄ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (4 : ℝ)
  refine ⟨diracP2 0, diracP2 x₄, ?_, ?_⟩
  · have hx₄ : ‖x₄‖ = 4 := by simp [x₄, PiLp.norm_single]
    have hsw_base :
        slicedWassersteinSq (diracP2 (0 : EuclideanSpace ℝ (Fin 1))) (diracP2 x₄) ≤ 8 := by
      have h1 :=
        slicedWassersteinDist_le_dist (diracP2 (0 : EuclideanSpace ℝ (Fin 1))) (diracP2 x₄)
      have h2 := pow_le_pow_left₀ (slicedWassersteinDist_nonneg _ _) h1 2
      rw [slicedWassersteinDist_sq, mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h2
      have h3 := dist_diracP2_sq_le (0 : EuclideanSpace ℝ (Fin 1)) x₄
      rw [zero_sub, norm_neg, hx₄] at h3
      linarith
    have hsw_conv :
        regSlicedWassersteinSq 1 (diracP2 (0 : EuclideanSpace ℝ (Fin 1))) (diracP2 x₄) ≤ 8 :=
      (regSlicedWassersteinSq_le_slicedWassersteinSq 1 _ _).trans hsw_base
    rw [gaugeFunc_def]
    simpa using hsw_conv
  · have hx₄ : ‖x₄‖ = 4 := by simp [x₄, PiLp.norm_single]
    have hsw_base :
        slicedWassersteinSq (diracP2 (0 : EuclideanSpace ℝ (Fin 1))) (diracP2 x₄) ≤ 8 := by
      have h1 :=
        slicedWassersteinDist_le_dist (diracP2 (0 : EuclideanSpace ℝ (Fin 1))) (diracP2 x₄)
      have h2 := pow_le_pow_left₀ (slicedWassersteinDist_nonneg _ _) h1 2
      rw [slicedWassersteinDist_sq, mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h2
      have h3 := dist_diracP2_sq_le (0 : EuclideanSpace ℝ (Fin 1)) x₄
      rw [zero_sub, norm_neg, hx₄] at h3
      linarith
    have hsw_conv :
        regSlicedWassersteinSq 1 (diracP2 (0 : EuclideanSpace ℝ (Fin 1))) (diracP2 x₄) ≤ 8 :=
      (regSlicedWassersteinSq_le_slicedWassersteinSq 1 _ _).trans hsw_base
    have hm_μ : ∫ x, ‖x‖ ^ 2 ∂toMeasure (diracP2 (0 : EuclideanSpace ℝ (Fin 1))) = 0 := by
      rw [toMeasure_diracP2, integral_dirac (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) 0]
      simp
    have hm_ν : ∫ y, ‖y‖ ^ 2 ∂toMeasure (diracP2 x₄) = 16 := by
      rw [toMeasure_diracP2, integral_dirac (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2) x₄, hx₄]
      norm_num
    have hc1 := integral_norm_sq_gaussianConv (show (0 : ℝ) < 1 by norm_num)
      (diracP2 (0 : EuclideanSpace ℝ (Fin 1)))
    have hc2 := integral_norm_sq_gaussianConv (show (0 : ℝ) < 1 by norm_num) (diracP2 x₄)
    rw [hm_μ] at hc1
    rw [hm_ν] at hc2
    have hκ : sphereConstant 1 = 1 := by simpa using sphereConstant_eq_inv one_pos
    rw [← regSlicedWassersteinSq_def, hc1, hc2, hκ]
    norm_num at hsw_conv ⊢
    linarith

end Papers.arxiv_2209_15028
