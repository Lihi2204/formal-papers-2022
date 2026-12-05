module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Killian Wood and Emiliano Dall'Anese, "Online Saddle Point Tracking with Decision-Dependent Data",
arXiv:2212.02693, https://arxiv.org/abs/2212.02693. Original paper copyright (c) 2022 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2212_02693.Basic
public import Papers.arxiv_2212_02693.SubWeibull
public import Papers.arxiv_2212_02693.Tracking

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Online Stochastic Primal-Dual Equilibrium Tracking

Formalization of the online stochastic primal-dual algorithm and its expectation and
high-probability tracking guarantees from *Online Saddle Point Tracking with Decision-Dependent
Data* (`arXiv:2212.02693`), Section 3.2 (`preprint.tex`; no separate
version metadata file is present in `arXiv:2212.02693`):

* **Stochastic gradient estimator and algorithm (`Papers.arxiv_2212_02693.empiricalBatchGrad`,
  `Papers.arxiv_2212_02693.stochasticPrimalDualMap`,
  `Papers.arxiv_2212_02693.stochasticPrimalDualSeq`)**: mini-batch stochastic gradient
  estimators (`\eqref{eqn:gradient_estimator}`) and projected stochastic primal-dual trajectory
  $z_{t+1} = \Pi_{\mathcal{Z}_t}(z_t - \eta H_t(z_t))$ with joint measurability
  (`Papers.arxiv_2212_02693.measurable_stochasticPrimalDualSeq`).
* **Assumption 6 (`Papers.arxiv_2212_02693.IsSubWeibullGradError`)**: uniformly bounded
  sub-Weibull moment-growth error model
  $\|\xi_t\| = \|H_t(z_t) - G_t(z_t)\| \sim \mathrm{subW}(\theta, \nu_t)$ with $\nu_t \le \nu$.
* **Theorem 3.3(1) (`Papers.arxiv_2212_02693.integral_norm_stochasticPrimalDualSeq_sub_le`)**:
  Bochner integrability and first-moment tracking bound
  $\mathbb{E}\|z_t - \bar{z}_t\| \le \alpha^t \|z_0 - \bar{z}_0\| + (1-\alpha)^{-1}\Delta +
  (1-\alpha)^{-1}\eta\nu$.
* **Repaired Theorem 3.3(2)
  (`Papers.arxiv_2212_02693.measureReal_norm_stochasticPrimalDualSeq_sub_le`)**:
  high-probability tracking guarantee for all $\theta > 0$ using the sharp sub-Weibull constant
  `subWeibullConst θ`, together with the restricted specialization
  `Papers.arxiv_2212_02693.measureReal_norm_stochasticPrimalDualSeq_sub_le_of_le` on
  $0 < \theta \le 2e\log 2$ and the counterexample
  `Papers.arxiv_2212_02693.exists_counterexample_thm_stochastic_high_prob` showing the literal
  constant $(2e/\theta)^\theta$ fails for all $\theta > 2e\log 2$ even for an unbiased
  single-sample stochastic gradient oracle on `Bool`.

## Main declarations

* `Papers.arxiv_2212_02693.empiricalBatchGrad`,
  `Papers.arxiv_2212_02693.stochasticPrimalDualMap`,
  `Papers.arxiv_2212_02693.stochasticPrimalDualSeq`,
  `Papers.arxiv_2212_02693.measurable_stochasticPrimalDualSeq`.
* `Papers.arxiv_2212_02693.IsSubWeibullGradError`: Assumption 6.
* `Papers.arxiv_2212_02693.norm_stochasticPrimalDualSeq_sub_le`: pointwise stochastic error
  recursion.
* `Papers.arxiv_2212_02693.integral_norm_stochasticPrimalDualSeq_sub_le`: Theorem 3.3(1).
* `Papers.arxiv_2212_02693.measureReal_norm_stochasticPrimalDualSeq_sub_le`,
  `Papers.arxiv_2212_02693.measureReal_norm_stochasticPrimalDualSeq_sub_le_of_le`,
  `Papers.arxiv_2212_02693.exists_counterexample_thm_stochastic_high_prob`: repaired Theorem
  3.3(2), restricted textbook specialization, and counterexample.

## Source correspondence

* Section 3.2 (`\eqref{eqn:gradient_estimator}`): `Papers.arxiv_2212_02693.empiricalBatchGrad`,
  `Papers.arxiv_2212_02693.stochasticPrimalDualMap`,
  `Papers.arxiv_2212_02693.stochasticPrimalDualSeq`.
* Section 3.2, Assumption 6:
  `Papers.arxiv_2212_02693.IsSubWeibullGradError`.
* Section 3.2, Theorem 3.3:
  `Papers.arxiv_2212_02693.integral_norm_stochasticPrimalDualSeq_sub_le`,
  `Papers.arxiv_2212_02693.measureReal_norm_stochasticPrimalDualSeq_sub_le`,
  `Papers.arxiv_2212_02693.measureReal_norm_stochasticPrimalDualSeq_sub_le_of_le`,
  `Papers.arxiv_2212_02693.exists_counterexample_thm_stochastic_high_prob`.

## Formalization Notes

* Section 3.2, Theorem 3.3(2) (`preprint.tex` lines 438–444): inherits the sub-Weibull tail
  constant $(2e/\theta)^\theta$ from Lemma 3.4, which fails for all $\theta > 2e\log 2$
  (`Papers.arxiv_2212_02693.exists_counterexample_thm_stochastic_high_prob`). It holds verbatim
  for $0 < \theta \le 2e\log 2$
  (`Papers.arxiv_2212_02693.measureReal_norm_stochasticPrimalDualSeq_sub_le_of_le`) and is
  repaired for all $\theta > 0$ using `Papers.arxiv_2212_02693.subWeibullConst θ` in
  `Papers.arxiv_2212_02693.measureReal_norm_stochasticPrimalDualSeq_sub_le`.
-/

@[expose] public section

namespace Papers.arxiv_2212_02693

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

/-! ### Stochastic gradient estimators, algorithm trajectory, and Assumption 6 -/

section EmpiricalBatchGradDefs

variable {E F M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Mini-batch empirical stochastic gradient estimator
$H(z) = \frac{1}{N} \sum_{i=1}^N g(z, w_i)$ from `\eqref{eqn:gradient_estimator}`. -/
noncomputable def empiricalBatchGrad (f : E → F → M → ℝ) (N : ℕ) (w : Fin N → M)
    (z : WithLp 2 (E × F)) : WithLp 2 (E × F) :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, saddleGrad f z (w i)

/-- Definitional unfolding of `Papers.arxiv_2212_02693.empiricalBatchGrad`. -/
theorem empiricalBatchGrad_def (f : E → F → M → ℝ) (N : ℕ) (w : Fin N → M)
    (z : WithLp 2 (E × F)) :
    empiricalBatchGrad f N w z = (N : ℝ)⁻¹ • ∑ i : Fin N, saddleGrad f z (w i) :=
  rfl

/-- Single-sample specialization (`N = 1`) of `Papers.arxiv_2212_02693.empiricalBatchGrad`. -/
@[simp, grind =]
theorem empiricalBatchGrad_one (f : E → F → M → ℝ) (w : Fin 1 → M) (z : WithLp 2 (E × F)) :
    empiricalBatchGrad f 1 w z = saddleGrad f z (w 0) := by
  simp [empiricalBatchGrad]

end EmpiricalBatchGradDefs

section StochasticMapDefs

variable {E F Ω : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Single-step stochastic primal-dual update
$\hat{\mathcal{G}}(z) = \Pi_{\mathcal{Z}}(z - \eta h(z))$. -/
noncomputable def stochasticPrimalDualMap (X : Set E) (Y : Set F)
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) (hY_conv : Convex ℝ Y)
    (η : ℝ) (hOracle : WithLp 2 (E × F) → WithLp 2 (E × F)) (z : WithLp 2 (E × F)) :
    WithLp 2 (E × F) :=
  GameTheory.hilbertProjection (saddleProdSet X Y)
    (saddleProdSet_nonempty_iff.mpr ⟨hX_ne, hY_ne⟩)
    (isComplete_saddleProdSet hX_comp.isComplete hY_comp.isComplete)
    (convex_saddleProdSet hX_conv hY_conv)
    (z - η • hOracle z)

/-- Definitional unfolding of `Papers.arxiv_2212_02693.stochasticPrimalDualMap`. -/
theorem stochasticPrimalDualMap_def (X : Set E) (Y : Set F)
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) (hY_conv : Convex ℝ Y)
    (η : ℝ) (hOracle : WithLp 2 (E × F) → WithLp 2 (E × F)) (z : WithLp 2 (E × F)) :
    stochasticPrimalDualMap X Y hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv η hOracle z =
      GameTheory.hilbertProjection (saddleProdSet X Y)
        (saddleProdSet_nonempty_iff.mpr ⟨hX_ne, hY_ne⟩)
        (isComplete_saddleProdSet hX_comp.isComplete hY_comp.isComplete)
        (convex_saddleProdSet hX_conv hY_conv)
        (z - η • hOracle z) :=
  rfl

/-- Every output of `Papers.arxiv_2212_02693.stochasticPrimalDualMap` belongs to
`saddleProdSet X Y` . -/
theorem stochasticPrimalDualMap_mem (X : Set E) (Y : Set F)
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) (hY_conv : Convex ℝ Y)
    (η : ℝ) (hOracle : WithLp 2 (E × F) → WithLp 2 (E × F)) (z : WithLp 2 (E × F)) :
    stochasticPrimalDualMap X Y hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv η hOracle z ∈
      saddleProdSet X Y :=
  GameTheory.hilbertProjection_mem (saddleProdSet X Y) _ _ _ _

/-- Random trajectory generated by the online stochastic primal-dual iteration
`z_{t+1}(ω) = Π_{𝒵_t}(z_t(ω) - η H_t(ω, z_t(ω)))`. -/
noncomputable def stochasticPrimalDualSeq (X : ℕ → Set E) (Y : ℕ → Set F)
    (H : ℕ → Ω → WithLp 2 (E × F) → WithLp 2 (E × F)) (η : ℝ)
    (hX_ne : ∀ t, (X t).Nonempty) (hX_comp : ∀ t, IsCompact (X t))
    (hX_conv : ∀ t, Convex ℝ (X t)) (hY_ne : ∀ t, (Y t).Nonempty)
    (hY_comp : ∀ t, IsCompact (Y t)) (hY_conv : ∀ t, Convex ℝ (Y t))
    (z₀ : WithLp 2 (E × F)) : ℕ → Ω → WithLp 2 (E × F)
  | 0, _ => z₀
  | t + 1, ω => stochasticPrimalDualMap (X t) (Y t)
      (hX_ne t) (hX_comp t) (hX_conv t) (hY_ne t) (hY_comp t) (hY_conv t)
      η (H t ω)
      (stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ t ω)

/-- Initial iterate of `Papers.arxiv_2212_02693.stochasticPrimalDualSeq`. -/
@[simp, grind =]
theorem stochasticPrimalDualSeq_zero (X : ℕ → Set E) (Y : ℕ → Set F)
    (H : ℕ → Ω → WithLp 2 (E × F) → WithLp 2 (E × F)) (η : ℝ)
    (hX_ne : ∀ t, (X t).Nonempty) (hX_comp : ∀ t, IsCompact (X t))
    (hX_conv : ∀ t, Convex ℝ (X t)) (hY_ne : ∀ t, (Y t).Nonempty)
    (hY_comp : ∀ t, IsCompact (Y t)) (hY_conv : ∀ t, Convex ℝ (Y t))
    (z₀ : WithLp 2 (E × F)) (ω : Ω) :
    stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ 0 ω = z₀ :=
  rfl

/-- Successor recurrence for `Papers.arxiv_2212_02693.stochasticPrimalDualSeq`. -/
@[simp, grind =]
theorem stochasticPrimalDualSeq_succ (X : ℕ → Set E) (Y : ℕ → Set F)
    (H : ℕ → Ω → WithLp 2 (E × F) → WithLp 2 (E × F)) (η : ℝ)
    (hX_ne : ∀ t, (X t).Nonempty) (hX_comp : ∀ t, IsCompact (X t))
    (hX_conv : ∀ t, Convex ℝ (X t)) (hY_ne : ∀ t, (Y t).Nonempty)
    (hY_comp : ∀ t, IsCompact (Y t)) (hY_conv : ∀ t, Convex ℝ (Y t))
    (z₀ : WithLp 2 (E × F)) (t : ℕ) (ω : Ω) :
    stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ (t + 1) ω =
      stochasticPrimalDualMap (X t) (Y t)
        (hX_ne t) (hX_comp t) (hX_conv t) (hY_ne t) (hY_comp t) (hY_conv t)
        η (H t ω)
        (stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ t ω) :=
  rfl

/-- Measurability of `Papers.arxiv_2212_02693.stochasticPrimalDualSeq` when each oracle map
`(ω, z) ↦ H t ω z` is jointly measurable on separable Hilbert spaces. -/
theorem measurable_stochasticPrimalDualSeq
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [MeasurableSpace Ω] {X : ℕ → Set E} {Y : ℕ → Set F}
    {H : ℕ → Ω → WithLp 2 (E × F) → WithLp 2 (E × F)} {η : ℝ}
    (hX_ne : ∀ t, (X t).Nonempty) (hX_comp : ∀ t, IsCompact (X t))
    (hX_conv : ∀ t, Convex ℝ (X t)) (hY_ne : ∀ t, (Y t).Nonempty)
    (hY_comp : ∀ t, IsCompact (Y t)) (hY_conv : ∀ t, Convex ℝ (Y t))
    (hH : ∀ t : ℕ, Measurable (fun p : Ω × WithLp 2 (E × F) ↦ H t p.1 p.2))
    (z₀ : WithLp 2 (E × F)) (t : ℕ) :
    Measurable (fun ω : Ω ↦
      stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ t ω) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
      have hH_t : Measurable (fun ω : Ω ↦
          H t ω (stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ t
            ω)) :=
        (hH t).comp (measurable_id.prodMk ih)
      have hstep : Measurable (fun ω : Ω ↦
          stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ t ω -
            η • H t ω (stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv
              z₀ t ω)) :=
        continuous_sub.measurable.comp
          (ih.prodMk ((continuous_const_smul η).measurable.comp hH_t))
      exact (GameTheory.continuous_hilbertProjection (saddleProdSet (X t) (Y t))
        _ _ _).measurable.comp hstep

end StochasticMapDefs

section StochasticDefs

variable {E F M Ω : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Assumption 6 (Stochastic Framework)**: the gradient error norm sequence
`ω ↦ ‖H t ω (zSeq t ω) - gradMap (f t) (D t) (zSeq t ω)‖` is sub-Weibull with common tail
parameter `θ > 0` and variance proxies `ν_t t ≤ ν` (`ν > 0`). -/
def IsSubWeibullGradError [MeasurableSpace M] [MeasurableSpace Ω]
    (H : ℕ → Ω → WithLp 2 (E × F) → WithLp 2 (E × F))
    (f : ℕ → E → F → M → ℝ) (D : ℕ → WithLp 2 (E × F) → Measure M)
    (zSeq : ℕ → Ω → WithLp 2 (E × F)) (P : Measure Ω) (θ ν : ℝ) (ν_t : ℕ → ℝ) : Prop :=
  0 < θ ∧ 0 < ν ∧
    (∀ t : ℕ, IsSubWeibull
      (fun ω ↦ ‖H t ω (zSeq t ω) - gradMap (f t) (D t) (zSeq t ω)‖) P θ (ν_t t)) ∧
    (∀ t : ℕ, ν_t t ≤ ν)

/-- Definitional unfolding of `Papers.arxiv_2212_02693.IsSubWeibullGradError`. -/
theorem isSubWeibullGradError_def [MeasurableSpace M] [MeasurableSpace Ω]
    (H : ℕ → Ω → WithLp 2 (E × F) → WithLp 2 (E × F))
    (f : ℕ → E → F → M → ℝ) (D : ℕ → WithLp 2 (E × F) → Measure M)
    (zSeq : ℕ → Ω → WithLp 2 (E × F)) (P : Measure Ω) (θ ν : ℝ) (ν_t : ℕ → ℝ) :
    IsSubWeibullGradError H f D zSeq P θ ν ν_t =
      (0 < θ ∧ 0 < ν ∧
        (∀ t : ℕ, IsSubWeibull
          (fun ω ↦ ‖H t ω (zSeq t ω) - gradMap (f t) (D t) (zSeq t ω)‖) P θ (ν_t t)) ∧
        (∀ t : ℕ, ν_t t ≤ ν)) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2212_02693.IsSubWeibullGradError`. -/
@[simp, grind =]
theorem isSubWeibullGradError_iff [MeasurableSpace M] [MeasurableSpace Ω]
    {H : ℕ → Ω → WithLp 2 (E × F) → WithLp 2 (E × F)}
    {f : ℕ → E → F → M → ℝ} {D : ℕ → WithLp 2 (E × F) → Measure M}
    {zSeq : ℕ → Ω → WithLp 2 (E × F)} {P : Measure Ω} {θ ν : ℝ} {ν_t : ℕ → ℝ} :
    IsSubWeibullGradError H f D zSeq P θ ν ν_t ↔
      0 < θ ∧ 0 < ν ∧
        (∀ t : ℕ, IsSubWeibull
          (fun ω ↦ ‖H t ω (zSeq t ω) - gradMap (f t) (D t) (zSeq t ω)‖) P θ (ν_t t)) ∧
        (∀ t : ℕ, ν_t t ≤ ν) :=
  Iff.rfl

/-- Sub-Weibull error condition at step `t` with time-dependent proxy `ν_t t`. -/
theorem IsSubWeibullGradError.subWeibull [MeasurableSpace M] [MeasurableSpace Ω]
    {H : ℕ → Ω → WithLp 2 (E × F) → WithLp 2 (E × F)}
    {f : ℕ → E → F → M → ℝ} {D : ℕ → WithLp 2 (E × F) → Measure M}
    {zSeq : ℕ → Ω → WithLp 2 (E × F)} {P : Measure Ω} {θ ν : ℝ} {ν_t : ℕ → ℝ}
    (h : IsSubWeibullGradError H f D zSeq P θ ν ν_t) (t : ℕ) :
    IsSubWeibull
      (fun ω ↦ ‖H t ω (zSeq t ω) - gradMap (f t) (D t) (zSeq t ω)‖) P θ (ν_t t) :=
  h.2.2.1 t

/-- Uniform proxy bound `ν_t t ≤ ν` from `Papers.arxiv_2212_02693.IsSubWeibullGradError`. -/
theorem IsSubWeibullGradError.proxy_le [MeasurableSpace M] [MeasurableSpace Ω]
    {H : ℕ → Ω → WithLp 2 (E × F) → WithLp 2 (E × F)}
    {f : ℕ → E → F → M → ℝ} {D : ℕ → WithLp 2 (E × F) → Measure M}
    {zSeq : ℕ → Ω → WithLp 2 (E × F)} {P : Measure Ω} {θ ν : ℝ} {ν_t : ℕ → ℝ}
    (h : IsSubWeibullGradError H f D zSeq P θ ν ν_t) (t : ℕ) :
    ν_t t ≤ ν :=
  h.2.2.2 t

/-- Uniform sub-Weibull bound with constant proxy `ν` at every step `t`. -/
theorem IsSubWeibullGradError.gradError_subWeibull [MeasurableSpace M] [MeasurableSpace Ω]
    {H : ℕ → Ω → WithLp 2 (E × F) → WithLp 2 (E × F)}
    {f : ℕ → E → F → M → ℝ} {D : ℕ → WithLp 2 (E × F) → Measure M}
    {zSeq : ℕ → Ω → WithLp 2 (E × F)} {P : Measure Ω} {θ ν : ℝ} {ν_t : ℕ → ℝ}
    (h : IsSubWeibullGradError H f D zSeq P θ ν ν_t) (t : ℕ) :
    IsSubWeibull
      (fun ω ↦ ‖H t ω (zSeq t ω) - gradMap (f t) (D t) (zSeq t ω)‖) P θ ν :=
  (h.subWeibull t).mono le_rfl (h.proxy_le t)

end StochasticDefs

/-! ### Theorem 3.3: Expectation and high-probability tracking bounds -/

section StochasticConvergence

variable {E F M Ω : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]

private lemma geom_sum_le_inv_one_sub {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (t : ℕ) :
    ∑ i ∈ Finset.range t, α ^ i ≤ (1 - α)⁻¹ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hmul : (∑ i ∈ Finset.range t, α ^ i) * (1 - α) = 1 - α ^ t := by
    induction t with
    | zero => simp
    | succ t ih =>
        rw [Finset.sum_range_succ, add_mul, ih]
        ring
  rw [← one_div, le_div_iff₀ h1α, hmul]
  linarith [pow_nonneg hα0 t]

/-- **Pointwise stochastic error recursion**: for every sample `ω : Ω` and time `t : ℕ`,
`‖z_t(ω) - zBar_t‖ ≤ α^t ‖z₀ - zBar_0‖ + Δ ∑_{i<t} α^i + η ∑_{i<t} α^i ‖ξ_{t-1-i}(ω)‖`. -/
theorem norm_stochasticPrimalDualSeq_sub_le {γ L ε η Δ : ℝ} {X : ℕ → Set E} {Y : ℕ → Set F}
    {f : ℕ → E → F → M → ℝ} {D : ℕ → WithLp 2 (E × F) → Measure M}
    {H : ℕ → Ω → WithLp 2 (E × F) → WithLp 2 (E × F)}
    (hX_ne : ∀ t, (X t).Nonempty) (hX_comp : ∀ t, IsCompact (X t))
    (hX_conv : ∀ t, Convex ℝ (X t)) (hY_ne : ∀ t, (Y t).Nonempty)
    (hY_comp : ∀ t, IsCompact (Y t)) (hY_conv : ∀ t, Convex ℝ (Y t))
    (hf₁ : ∀ t, IsStronglyConvexConcave γ (f t)) (hf₂ : ∀ t, IsJointlySmoothSaddleGrad L (f t))
    (hD : ∀ t, Performative.IsEpsilonSensitive (D t) ε)
    (hprob : ∀ t z, IsProbabilityMeasure (D t z))
    (hD_mom : ∀ t z, TauCeti.HasFiniteMoment 1 (D t z))
    (hintf : ∀ (t : ℕ) (z' : WithLp 2 (E × F)) (x : E) (y : F),
      Integrable (fun w ↦ f t x y w) (D t z'))
    {zBar : ℕ → WithLp 2 (E × F)} (hzBar : IsEquilibriumSeq X Y f D zBar)
    (hdrift : BoundedDrift zBar Δ) (hlt : ε * L < γ) (hη_pos : 0 < η)
    (hη_lt : η < min (1 / (γ - ε * L)) ((γ - ε * L) / ((1 + ε) ^ 2 * L ^ 2)))
    (z₀ : WithLp 2 (E × F)) (t : ℕ) (ω : Ω) :
    let zSeq := stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀
    let α := Real.sqrt (1 - η * (γ - ε * L))
    ‖zSeq t ω - zBar t‖ ≤
      α ^ t * ‖z₀ - zBar 0‖ + Δ * (∑ i ∈ Finset.range t, α ^ i) +
        η * ∑ i ∈ Finset.range t,
          α ^ i * ‖H (t - 1 - i) ω (zSeq (t - 1 - i) ω) -
            gradMap (f (t - 1 - i)) (D (t - 1 - i)) (zSeq (t - 1 - i) ω)‖ := by
  set zSeq := stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀
  set α := Real.sqrt (1 - η * (γ - ε * L))
  obtain ⟨_, _, hα_pos, _, _⟩ :=
    contraction_factor_props (hf₂ 0).1 hlt hη_pos hη_lt
  induction t with
  | zero => simp [zSeq]
  | succ t ih =>
      have hstep := norm_hilbertProjection_sub_le_of_step
        (hX_ne t) (hX_comp t) (hX_conv t) (hY_ne t) (hY_comp t) (hY_conv t)
        (hf₁ t) (hf₂ t) (hD t) (hprob t) (hD_mom t) (hintf t) hlt hη_pos hη_lt (hzBar t)
        (zSeq t ω) (H t ω (zSeq t ω))
      have htri : ‖zSeq (t + 1) ω - zBar (t + 1)‖ ≤
          ‖zSeq (t + 1) ω - zBar t‖ + ‖zBar t - zBar (t + 1)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hdrift_t : ‖zBar t - zBar (t + 1)‖ ≤ Δ := by
        rw [norm_sub_rev]
        exact hdrift.norm_sub_le t
      have hrec : ‖zSeq (t + 1) ω - zBar (t + 1)‖ ≤
          α * ‖zSeq t ω - zBar t‖ + Δ + η * ‖H t ω (zSeq t ω) - gradMap (f t) (D t) (zSeq t ω)‖ :=
        by
          calc ‖zSeq (t + 1) ω - zBar (t + 1)‖
              ≤ ‖zSeq (t + 1) ω - zBar t‖ + ‖zBar t - zBar (t + 1)‖ := htri
            _ ≤ (α * ‖zSeq t ω - zBar t‖ +
                  η * ‖H t ω (zSeq t ω) - gradMap (f t) (D t) (zSeq t ω)‖) + Δ :=
                  add_le_add hstep hdrift_t
            _ = α * ‖zSeq t ω - zBar t‖ + Δ +
                  η * ‖H t ω (zSeq t ω) - gradMap (f t) (D t) (zSeq t ω)‖ := by ring
      have hsum_alpha :
          α * ∑ i ∈ Finset.range t, α ^ i + 1 = ∑ i ∈ Finset.range (t + 1), α ^ i := by
        rw [Finset.mul_sum, Finset.sum_range_succ']
        simp only [pow_zero, pow_succ', add_comm]
      have hsum_err :
          α * (∑ i ∈ Finset.range t, α ^ i * ‖H (t - 1 - i) ω (zSeq (t - 1 - i) ω) -
                gradMap (f (t - 1 - i)) (D (t - 1 - i)) (zSeq (t - 1 - i) ω)‖) +
              ‖H t ω (zSeq t ω) - gradMap (f t) (D t) (zSeq t ω)‖ =
            ∑ i ∈ Finset.range (t + 1), α ^ i * ‖H (t - i) ω (zSeq (t - i) ω) -
              gradMap (f (t - i)) (D (t - i)) (zSeq (t - i) ω)‖ := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [pow_zero, one_mul, Nat.sub_zero, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hidx : t + 1 - 1 - (i + 1) = t - 1 - i := by omega
        rw [pow_succ', mul_assoc, show t - (i + 1) = t - 1 - i by omega]
      calc ‖zSeq (t + 1) ω - zBar (t + 1)‖
          ≤ α * ‖zSeq t ω - zBar t‖ + Δ +
              η * ‖H t ω (zSeq t ω) - gradMap (f t) (D t) (zSeq t ω)‖ := hrec
        _ ≤ α * (α ^ t * ‖z₀ - zBar 0‖ + Δ * (∑ i ∈ Finset.range t, α ^ i) +
              η * ∑ i ∈ Finset.range t, α ^ i * ‖H (t - 1 - i) ω (zSeq (t - 1 - i) ω) -
                gradMap (f (t - 1 - i)) (D (t - 1 - i)) (zSeq (t - 1 - i) ω)‖) +
              Δ + η * ‖H t ω (zSeq t ω) - gradMap (f t) (D t) (zSeq t ω)‖ := by
                gcongr
        _ = α ^ (t + 1) * ‖z₀ - zBar 0‖ +
              Δ * (α * ∑ i ∈ Finset.range t, α ^ i + 1) +
              η * (α * (∑ i ∈ Finset.range t, α ^ i * ‖H (t - 1 - i) ω (zSeq (t - 1 - i) ω) -
                gradMap (f (t - 1 - i)) (D (t - 1 - i)) (zSeq (t - 1 - i) ω)‖) +
                  ‖H t ω (zSeq t ω) - gradMap (f t) (D t) (zSeq t ω)‖) := by
                rw [pow_succ']
                ring
        _ = α ^ (t + 1) * ‖z₀ - zBar 0‖ + Δ * (∑ i ∈ Finset.range (t + 1), α ^ i) +
              η * ∑ i ∈ Finset.range (t + 1),
                α ^ i * ‖H (t + 1 - 1 - i) ω (zSeq (t + 1 - 1 - i) ω) -
                  gradMap (f (t + 1 - 1 - i)) (D (t + 1 - 1 - i)) (zSeq (t + 1 - 1 - i) ω)‖ := by
                simp only [Nat.add_sub_cancel]
                rw [hsum_alpha, hsum_err]

/-- **Theorem 3.3(1) (Expectation Tracking)**: under Assumptions 1–6, `ε * L < γ`,
step-size bound `0 < η < min (1 / (γ - ε * L)) ((γ - ε * L) / ((1 + ε) ^ 2 * L ^ 2))`,
and `AEStronglyMeasurable` stochastic iterates, the tracking error norm is Bochner integrable and
satisfies
`∫ ω, ‖z_t(ω) - zBar_t‖ ∂P ≤ α^t ‖z₀ - zBar_0‖ + (1 - α)⁻¹ Δ + (1 - α)⁻¹ (η * ν)`. -/
theorem integral_norm_stochasticPrimalDualSeq_sub_le [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ L ε η Δ θ ν : ℝ} {ν_t : ℕ → ℝ}
    {X : ℕ → Set E} {Y : ℕ → Set F} {f : ℕ → E → F → M → ℝ}
    {D : ℕ → WithLp 2 (E × F) → Measure M}
    {H : ℕ → Ω → WithLp 2 (E × F) → WithLp 2 (E × F)}
    (hX_ne : ∀ t, (X t).Nonempty) (hX_comp : ∀ t, IsCompact (X t))
    (hX_conv : ∀ t, Convex ℝ (X t)) (hY_ne : ∀ t, (Y t).Nonempty)
    (hY_comp : ∀ t, IsCompact (Y t)) (hY_conv : ∀ t, Convex ℝ (Y t))
    (hf₁ : ∀ t, IsStronglyConvexConcave γ (f t)) (hf₂ : ∀ t, IsJointlySmoothSaddleGrad L (f t))
    (hD : ∀ t, Performative.IsEpsilonSensitive (D t) ε)
    (hprob : ∀ t z, IsProbabilityMeasure (D t z))
    (hD_mom : ∀ t z, TauCeti.HasFiniteMoment 1 (D t z))
    (hintf : ∀ (t : ℕ) (z' : WithLp 2 (E × F)) (x : E) (y : F),
      Integrable (fun w ↦ f t x y w) (D t z'))
    {zBar : ℕ → WithLp 2 (E × F)} (hzBar : IsEquilibriumSeq X Y f D zBar)
    (hdrift : BoundedDrift zBar Δ) (hlt : ε * L < γ) (hη_pos : 0 < η)
    (hη_lt : η < min (1 / (γ - ε * L)) ((γ - ε * L) / ((1 + ε) ^ 2 * L ^ 2)))
    (z₀ : WithLp 2 (E × F))
    (hz_meas : ∀ t : ℕ, AEStronglyMeasurable (fun ω ↦
      stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ t ω) P)
    (hsubW : IsSubWeibullGradError H f D
      (stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀)
      P θ ν ν_t)
    (t : ℕ) :
    let zSeq := stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀
    let α := Real.sqrt (1 - η * (γ - ε * L))
    Integrable (fun ω ↦ ‖zSeq t ω - zBar t‖) P ∧
      ∫ ω, ‖zSeq t ω - zBar t‖ ∂P ≤
        α ^ t * ‖z₀ - zBar 0‖ + (1 - α)⁻¹ * Δ + (1 - α)⁻¹ * (η * ν) := by
  set zSeq := stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀
  set α := Real.sqrt (1 - η * (γ - ε * L))
  obtain ⟨_, _, hα_pos, hα_lt, _⟩ :=
    contraction_factor_props (hf₂ 0).1 hlt hη_pos hη_lt
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  induction t with
  | zero =>
      dsimp only [zSeq]
      simp only [stochasticPrimalDualSeq_zero]
      refine ⟨integrable_const _, ?_⟩
      simp only [integral_const, probReal_univ, one_smul, pow_zero, one_mul]
      have hnn : 0 ≤ (1 - α)⁻¹ * Δ + (1 - α)⁻¹ * (η * ν) :=
        add_nonneg (mul_nonneg (inv_nonneg.mpr h1α_pos.le) hdrift.pos.le)
          (mul_nonneg (inv_nonneg.mpr h1α_pos.le) (mul_nonneg hη_pos.le hsubW.2.1.le))
      linarith
  | succ t ih =>
      let ξt : Ω → ℝ := fun ω ↦ ‖H t ω (zSeq t ω) - gradMap (f t) (D t) (zSeq t ω)‖
      have hξ_int : Integrable ξt P := (hsubW.subWeibull t).integrable
      have hξ_bound : ∫ ω, ξt ω ∂P ≤ ν := by
        have habs : ∫ ω, |ξt ω| ∂P ≤ ν_t t := (hsubW.subWeibull t).integral_abs_le
        have heq : (fun ω ↦ |ξt ω|) = ξt := by
          ext ω
          exact abs_of_nonneg (norm_nonneg _)
        rw [heq] at habs
        exact habs.trans (hsubW.proxy_le t)
      have hrec : ∀ ω : Ω, ‖zSeq (t + 1) ω - zBar (t + 1)‖ ≤
          α * ‖zSeq t ω - zBar t‖ + Δ + η * ξt ω := by
        intro ω
        have hstep : ‖zSeq (t + 1) ω - zBar t‖ ≤ α * ‖zSeq t ω - zBar t‖ + η * ξt ω :=
          norm_hilbertProjection_sub_le_of_step
            (hX_ne t) (hX_comp t) (hX_conv t) (hY_ne t) (hY_comp t) (hY_conv t)
            (hf₁ t) (hf₂ t) (hD t) (hprob t) (hD_mom t) (hintf t) hlt hη_pos hη_lt (hzBar t)
            (zSeq t ω) (H t ω (zSeq t ω))
        have htri : ‖zSeq (t + 1) ω - zBar (t + 1)‖ ≤
            ‖zSeq (t + 1) ω - zBar t‖ + ‖zBar t - zBar (t + 1)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        have hdrift_t : ‖zBar t - zBar (t + 1)‖ ≤ Δ := by
          rw [norm_sub_rev]
          exact hdrift.norm_sub_le t
        linarith
      have hdom_int : Integrable (fun ω ↦ α * ‖zSeq t ω - zBar t‖ + Δ + η * ξt ω) P :=
        ((ih.1.const_mul α).add (integrable_const Δ)).add (hξ_int.const_mul η)
      have hmeas_next : AEStronglyMeasurable (fun ω ↦ ‖zSeq (t + 1) ω - zBar (t + 1)‖) P :=
        ((hz_meas (t + 1)).sub aestronglyMeasurable_const).norm
      have hint_next : Integrable (fun ω ↦ ‖zSeq (t + 1) ω - zBar (t + 1)‖) P :=
        hdom_int.mono' hmeas_next (.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hrec ω)
      refine ⟨hint_next, ?_⟩
      have hmono := integral_mono hint_next hdom_int hrec
      have hint_a : Integrable (fun ω ↦ α * ‖zSeq t ω - zBar t‖) P := ih.1.const_mul α
      have hint_ad : Integrable (fun ω ↦ α * ‖zSeq t ω - zBar t‖ + Δ) P :=
        hint_a.add (integrable_const Δ)
      have hint_x : Integrable (fun ω ↦ η * ξt ω) P := hξ_int.const_mul η
      rw [integral_add hint_ad hint_x, integral_add hint_a (integrable_const Δ),
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at hmono
      have hid : α * (α ^ t * ‖z₀ - zBar 0‖ + (1 - α)⁻¹ * Δ + (1 - α)⁻¹ * (η * ν)) + Δ + η * ν =
          α ^ (t + 1) * ‖z₀ - zBar 0‖ + (1 - α)⁻¹ * Δ + (1 - α)⁻¹ * (η * ν) := by
        have hinv : α * (1 - α)⁻¹ + 1 = (1 - α)⁻¹ := by
          field_simp [h1α_pos.ne']
          ring
        calc α * (α ^ t * ‖z₀ - zBar 0‖ + (1 - α)⁻¹ * Δ + (1 - α)⁻¹ * (η * ν)) + Δ + η * ν
            = (α * α ^ t) * ‖z₀ - zBar 0‖ + (α * (1 - α)⁻¹ + 1) * Δ +
                (α * (1 - α)⁻¹ + 1) * (η * ν) := by ring
          _ = α ^ (t + 1) * ‖z₀ - zBar 0‖ + (1 - α)⁻¹ * Δ + (1 - α)⁻¹ * (η * ν) := by
              rw [← pow_succ', hinv]
      have hmul : α * ∫ ω, ‖zSeq t ω - zBar t‖ ∂P + Δ + η * ∫ ω, ξt ω ∂P ≤
          α * (α ^ t * ‖z₀ - zBar 0‖ + (1 - α)⁻¹ * Δ + (1 - α)⁻¹ * (η * ν)) + Δ + η * ν := by
        gcongr
        exact ih.2
      exact hmono.trans (hmul.trans_eq hid)

/-- **Repaired Theorem 3.3(2) (High-Probability Tracking for all `θ > 0`)**:
for any `δ ∈ (0, 1)` and `t : ℕ`, with probability at least `1 - δ`,
`‖z_t - zBar_t‖ ≤ α^t ‖z₀ - zBar_0‖ + Δ / (1 - α) + subWeibullConst θ * (log (2 / δ))^θ *
(η * ν / (1 - α))`. -/
theorem measureReal_norm_stochasticPrimalDualSeq_sub_le [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ L ε η Δ θ ν : ℝ} {ν_t : ℕ → ℝ}
    {X : ℕ → Set E} {Y : ℕ → Set F} {f : ℕ → E → F → M → ℝ}
    {D : ℕ → WithLp 2 (E × F) → Measure M}
    {H : ℕ → Ω → WithLp 2 (E × F) → WithLp 2 (E × F)}
    (hX_ne : ∀ t, (X t).Nonempty) (hX_comp : ∀ t, IsCompact (X t))
    (hX_conv : ∀ t, Convex ℝ (X t)) (hY_ne : ∀ t, (Y t).Nonempty)
    (hY_comp : ∀ t, IsCompact (Y t)) (hY_conv : ∀ t, Convex ℝ (Y t))
    (hf₁ : ∀ t, IsStronglyConvexConcave γ (f t)) (hf₂ : ∀ t, IsJointlySmoothSaddleGrad L (f t))
    (hD : ∀ t, Performative.IsEpsilonSensitive (D t) ε)
    (hprob : ∀ t z, IsProbabilityMeasure (D t z))
    (hD_mom : ∀ t z, TauCeti.HasFiniteMoment 1 (D t z))
    (hintf : ∀ (t : ℕ) (z' : WithLp 2 (E × F)) (x : E) (y : F),
      Integrable (fun w ↦ f t x y w) (D t z'))
    {zBar : ℕ → WithLp 2 (E × F)} (hzBar : IsEquilibriumSeq X Y f D zBar)
    (hdrift : BoundedDrift zBar Δ) (hlt : ε * L < γ) (hη_pos : 0 < η)
    (hη_lt : η < min (1 / (γ - ε * L)) ((γ - ε * L) / ((1 + ε) ^ 2 * L ^ 2)))
    (z₀ : WithLp 2 (E × F))
    (hsubW : IsSubWeibullGradError H f D
      (stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀)
      P θ ν ν_t)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (t : ℕ) :
    let zSeq := stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀
    let α := Real.sqrt (1 - η * (γ - ε * L))
    1 - δ ≤ P.real {ω : Ω |
      ‖zSeq t ω - zBar t‖ ≤
        α ^ t * ‖z₀ - zBar 0‖ + Δ / (1 - α) +
          subWeibullConst θ * (Real.log (2 / δ)) ^ θ * (η * ν / (1 - α))} := by
  set zSeq := stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀
  set α := Real.sqrt (1 - η * (γ - ε * L))
  obtain ⟨_, _, hα_pos, hα_lt, _⟩ :=
    contraction_factor_props (hf₂ 0).1 hlt hη_pos hη_lt
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  have hθ : 0 < θ := hsubW.1
  have hν : 0 < ν := hsubW.2.1
  have hlog_pos : 0 < Real.log (2 / δ) := by
    have hgt1 : 1 < 2 / δ := (one_lt_div hδ0).mpr (by linarith)
    exact Real.log_pos hgt1
  set rad : ℝ :=
    subWeibullConst θ * (Real.log (2 / δ)) ^ θ * (η * ν / (1 - α))
  have hrad_pos : 0 < rad :=
    mul_pos (mul_pos (subWeibullConst_pos θ)
      (Real.rpow_pos_of_pos hlog_pos θ)) (div_pos (mul_pos hη_pos hν) h1α_pos)
  rcases t with _ | t
  · have huniv : {ω : Ω | ‖zSeq 0 ω - zBar 0‖ ≤ α ^ 0 * ‖z₀ - zBar 0‖ + Δ / (1 - α) + rad} =
        Set.univ := by
      ext ω
      simp only [zSeq, stochasticPrimalDualSeq_zero, pow_zero, one_mul, Set.mem_ofPred_eq,
        Set.mem_univ, iff_true]
      linarith [div_nonneg hdrift.pos.le h1α_pos.le, hrad_pos]
    change 1 - δ ≤ P.real {ω : Ω | ‖zSeq 0 ω - zBar 0‖ ≤
      α ^ 0 * ‖z₀ - zBar 0‖ + Δ / (1 - α) + rad}
    rw [huniv, probReal_univ]
    linarith
  · set σ : Ω → ℝ := fun ω ↦
      ∑ i ∈ Finset.range (t + 1), (η * α ^ i) *
        ‖H (t - i) ω (zSeq (t - i) ω) - gradMap (f (t - i)) (D (t - i)) (zSeq (t - i) ω)‖
    have hB_pos : 0 < η * ν / (1 - α) := div_pos (mul_pos hη_pos hν) h1α_pos
    have hσ_subW : IsSubWeibull σ P θ (η * ν / (1 - α)) := by
      refine IsSubWeibull.finset_sum_le (Finset.range (t + 1)) hθ hB_pos
        (fun i _ ↦ mul_nonneg hη_pos.le (pow_nonneg hα_pos.le i))
        (fun i _ ↦ hsubW.subWeibull (t - i)) ?_
      have hsum_nu : ∑ i ∈ Finset.range (t + 1), (η * α ^ i) * ν_t (t - i) ≤
          ∑ i ∈ Finset.range (t + 1), (η * α ^ i) * ν :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hsubW.proxy_le (t - i))
            (mul_nonneg hη_pos.le (pow_nonneg hα_pos.le i))
      have hfactor : ∑ i ∈ Finset.range (t + 1), (η * α ^ i) * ν =
          (η * ν) * ∑ i ∈ Finset.range (t + 1), α ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hgeom := geom_sum_le_inv_one_sub hα_pos.le hα_lt (t + 1)
      calc ∑ i ∈ Finset.range (t + 1), (η * α ^ i) * ν_t (t - i)
          ≤ (η * ν) * ∑ i ∈ Finset.range (t + 1), α ^ i := hsum_nu.trans_eq hfactor
        _ ≤ (η * ν) * (1 - α)⁻¹ := mul_le_mul_of_nonneg_left hgeom (mul_nonneg hη_pos.le hν.le)
        _ = η * ν / (1 - α) := div_eq_mul_inv _ _ |>.symm
    have htail :=
      (isSubWeibullTail_iff_measureReal.mp
        (isSubWeibullTail_of_isSubWeibull hσ_subW)).2.2.2 rad hrad_pos
    have htail_le : P.real {ω | rad ≤ |σ ω|} ≤ δ := by
      have hpow_eq : (rad / (subWeibullConst θ * (η * ν / (1 - α)))) ^ (1 / θ) =
          Real.log (2 / δ) := by
        have hdiv : rad / (subWeibullConst θ * (η * ν / (1 - α))) =
            (Real.log (2 / δ)) ^ θ := by
          dsimp only [rad]
          field_simp [(subWeibullConst_pos θ).ne', hB_pos.ne']
        rw [hdiv, ← Real.rpow_mul hlog_pos.le, mul_one_div_cancel hθ.ne', Real.rpow_one]
      have hexp_eq : 2 * Real.exp
          (-((rad / (subWeibullConst θ * (η * ν / (1 - α)))) ^ (1 / θ))) = δ := by
        rw [hpow_eq, Real.exp_neg, Real.exp_log (div_pos two_pos hδ0), inv_div]
        field_simp [two_ne_zero]
      exact htail.trans_eq hexp_eq
    have hsub_event : {ω : Ω | σ ω ≤ rad} ⊆
        {ω : Ω | ‖zSeq (t + 1) ω - zBar (t + 1)‖ ≤
          α ^ (t + 1) * ‖z₀ - zBar 0‖ + Δ / (1 - α) + rad} := by
      intro ω hω
      have hpt := norm_stochasticPrimalDualSeq_sub_le (H := H) hX_ne hX_comp hX_conv
        hY_ne hY_comp hY_conv hf₁ hf₂ hD hprob hD_mom hintf hzBar hdrift hlt hη_pos hη_lt z₀
        (t + 1) ω
      have hgeom : Δ * (∑ i ∈ Finset.range (t + 1), α ^ i) ≤ Δ / (1 - α) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hα_pos.le hα_lt (t + 1))
          hdrift.pos.le
      have hσ_eq : η * ∑ i ∈ Finset.range (t + 1), α ^ i *
            ‖H (t + 1 - 1 - i) ω (zSeq (t + 1 - 1 - i) ω) -
              gradMap (f (t + 1 - 1 - i)) (D (t + 1 - 1 - i)) (zSeq (t + 1 - 1 - i) ω)‖ =
          σ ω := by
        dsimp only [σ]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Nat.add_sub_cancel]
        ring
      dsimp only at hpt
      rw [hσ_eq] at hpt
      exact hpt.trans (add_le_add (add_le_add le_rfl hgeom) hω)
    have hmeas_le : NullMeasurableSet {ω : Ω | σ ω ≤ rad} P :=
      nullMeasurableSet_le hσ_subW.aemeasurable aemeasurable_const
    have hcompl_sub : {ω : Ω | σ ω ≤ rad}ᶜ ⊆ {ω : Ω | rad ≤ |σ ω|} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
      exact hω.le.trans (le_abs_self _)
    have hprob_le : 1 - δ ≤ P.real {ω : Ω | σ ω ≤ rad} := by
      have hcompl : P.real {ω : Ω | σ ω ≤ rad}ᶜ ≤ δ :=
        (measureReal_mono hcompl_sub).trans htail_le
      rw [measureReal_compl₀ hmeas_le, probReal_univ] at hcompl
      linarith
    exact hprob_le.trans (measureReal_mono hsub_event)

/-- **Theorem 3.3(2) on `0 < θ ≤ 2 * Real.exp 1 * Real.log 2`**: on this parameter range,
`subWeibullConst θ = (2 * Real.exp 1 / θ) ^ θ`, so the paper's literal bound holds. -/
theorem measureReal_norm_stochasticPrimalDualSeq_sub_le_of_le [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ L ε η Δ θ ν : ℝ} {ν_t : ℕ → ℝ}
    {X : ℕ → Set E} {Y : ℕ → Set F} {f : ℕ → E → F → M → ℝ}
    {D : ℕ → WithLp 2 (E × F) → Measure M}
    {H : ℕ → Ω → WithLp 2 (E × F) → WithLp 2 (E × F)}
    (hX_ne : ∀ t, (X t).Nonempty) (hX_comp : ∀ t, IsCompact (X t))
    (hX_conv : ∀ t, Convex ℝ (X t)) (hY_ne : ∀ t, (Y t).Nonempty)
    (hY_comp : ∀ t, IsCompact (Y t)) (hY_conv : ∀ t, Convex ℝ (Y t))
    (hf₁ : ∀ t, IsStronglyConvexConcave γ (f t)) (hf₂ : ∀ t, IsJointlySmoothSaddleGrad L (f t))
    (hD : ∀ t, Performative.IsEpsilonSensitive (D t) ε)
    (hprob : ∀ t z, IsProbabilityMeasure (D t z))
    (hD_mom : ∀ t z, TauCeti.HasFiniteMoment 1 (D t z))
    (hintf : ∀ (t : ℕ) (z' : WithLp 2 (E × F)) (x : E) (y : F),
      Integrable (fun w ↦ f t x y w) (D t z'))
    {zBar : ℕ → WithLp 2 (E × F)} (hzBar : IsEquilibriumSeq X Y f D zBar)
    (hdrift : BoundedDrift zBar Δ) (hlt : ε * L < γ) (hη_pos : 0 < η)
    (hη_lt : η < min (1 / (γ - ε * L)) ((γ - ε * L) / ((1 + ε) ^ 2 * L ^ 2)))
    (z₀ : WithLp 2 (E × F))
    (hsubW : IsSubWeibullGradError H f D
      (stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀)
      P θ ν ν_t)
    (hle : θ ≤ 2 * Real.exp 1 * Real.log 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (t : ℕ) :
    let zSeq := stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀
    let α := Real.sqrt (1 - η * (γ - ε * L))
    1 - δ ≤ P.real {ω : Ω |
      ‖zSeq t ω - zBar t‖ ≤
        α ^ t * ‖z₀ - zBar 0‖ + Δ / (1 - α) +
          (2 * Real.exp 1 / θ) ^ θ * (Real.log (2 / δ)) ^ θ * (η * ν / (1 - α))} := by
  have h := measureReal_norm_stochasticPrimalDualSeq_sub_le hX_ne hX_comp hX_conv
    hY_ne hY_comp hY_conv hf₁ hf₂ hD hprob hD_mom hintf hzBar hdrift hlt hη_pos hη_lt z₀
    hsubW hδ0 hδ1 t
  rwa [subWeibullConst_eq_of_le hsubW.1 hle] at h

/-- **Counterexample to un-repaired Theorem 3.3(2) for every `θ > 2 * Real.exp 1 * Real.log 2`**:
on the fair-coin probability space `Bool` with
`P = (1 / 2) • Measure.dirac true + (1 / 2) • Measure.dirac false`, there exist a time-invariant
strongly convex-concave `C^∞` quadratic problem
`f t x y w = (1 / 2) * x ^ 2 - (1 / 2) * y ^ 2 - x * w` (`γ = 1`, `L = 1`, `ε = 0`) with
zero-mean Rademacher data distribution `D t z = (1 / 2) • Measure.dirac 1 + (1 / 2) •
Measure.dirac (-1)`, bounded drift `Δ > 0`, valid step size `η`, unbiased single-sample stochastic
gradient oracle `H t ω z = saddleGrad (f t) z (if ω then 1 else -1)` matching
`\eqref{eqn:gradient_estimator}` with `AEStronglyMeasurable` iterates and `IsSubWeibullGradError`
parameter `(θ, 1)`, and `δ ∈ (0, 1)` such that the literal bound `(2 * Real.exp 1 / θ) ^ θ` holds
with probability `0 < 1 - δ` at `t = 1`. -/
theorem exists_counterexample_thm_stochastic_high_prob {θ : ℝ}
    (hθ : 2 * Real.exp 1 * Real.log 2 < θ) :
    ∃ (X Y : ℕ → Set ℝ) (f : ℕ → ℝ → ℝ → ℝ → ℝ) (D : ℕ → WithLp 2 (ℝ × ℝ) → Measure ℝ)
      (H : ℕ → Bool → WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ))
      (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (hX_ne : ∀ t, (X t).Nonempty) (hX_comp : ∀ t, IsCompact (X t))
      (hX_conv : ∀ t, Convex ℝ (X t)) (hY_ne : ∀ t, (Y t).Nonempty)
      (hY_comp : ∀ t, IsCompact (Y t)) (hY_conv : ∀ t, Convex ℝ (Y t))
      (zBar : ℕ → WithLp 2 (ℝ × ℝ)) (Δ η ν : ℝ) (ν_t : ℕ → ℝ) (z₀ : WithLp 2 (ℝ × ℝ))
      (δ : ℝ),
      (∀ t, IsStronglyConvexConcave 1 (f t)) ∧
      (∀ t, IsJointlySmoothSaddleGrad 1 (f t)) ∧
      (∀ t, Performative.IsEpsilonSensitive (D t) 0) ∧
      (∀ t z, IsProbabilityMeasure (D t z)) ∧
      (∀ t z, TauCeti.HasFiniteMoment 1 (D t z)) ∧
      (∀ (t : ℕ) (z' : WithLp 2 (ℝ × ℝ)) (x y : ℝ),
        Integrable (fun w ↦ f t x y w) (D t z')) ∧
      IsEquilibriumSeq X Y f D zBar ∧
      BoundedDrift zBar Δ ∧
      (0 : ℝ) * 1 < 1 ∧
      0 < η ∧
      η < min (1 / (1 - (0 : ℝ) * 1)) ((1 - (0 : ℝ) * 1) / ((1 + (0 : ℝ)) ^ 2 * 1 ^ 2)) ∧
      IsSubWeibullGradError H f D
        (stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀)
        P θ ν ν_t ∧
      (∀ t ω z, H t ω z = saddleGrad (f t) z (if ω then (1 : ℝ) else -1)) ∧
      (∀ t z, ∫ ω, H t ω z ∂P = gradMap (f t) (D t) z) ∧
      (∀ t, AEStronglyMeasurable (fun ω ↦
        stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ t ω) P) ∧
      0 < δ ∧ δ < 1 ∧
      let zSeq := stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀
      let α := Real.sqrt (1 - η * (1 - (0 : ℝ) * 1))
      P.real {ω : Bool |
        ‖zSeq 1 ω - zBar 1‖ ≤
          α ^ 1 * ‖z₀ - zBar 0‖ + Δ / (1 - α) +
            (2 * Real.exp 1 / θ) ^ θ * (Real.log (2 / δ)) ^ θ * (η * ν / (1 - α))} < 1 - δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hθ0 : 0 < θ := lt_trans (by positivity) hθ
  set q : ℝ := 2 * Real.exp 1 * Real.log 2 / θ
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := (div_lt_one hθ0).mpr hθ
  have hq_pow_pos : 0 < q ^ θ := Real.rpow_pos_of_pos hq0 θ
  have hq_pow_lt : q ^ θ < 1 := Real.rpow_lt_one hq0.le hq1 hθ0
  set α : ℝ := (1 - q ^ θ) / 2
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_lt_half : α < 1 / 2 := by dsimp only [α]; linarith
  have h1α_pos : 0 < 1 - α := by linarith
  have hq_lt_1α : q ^ θ < 1 - α := by dsimp only [α]; linarith
  set η : ℝ := 1 - α ^ 2
  have hη_pos : 0 < η := by nlinarith
  have hη_lt1 : η < 1 := by nlinarith [sq_pos_of_pos hα_pos]
  let g : ℝ → ℝ := fun u ↦ (2 * Real.exp 1 / θ) ^ θ * (Real.log (2 / u)) ^ θ
  have hg_cont : ContinuousAt g 1 := by
    have hlog_at : ContinuousAt (fun u : ℝ ↦ Real.log (2 / u)) 1 :=
      (continuousAt_const.div continuousAt_id one_ne_zero).log (by norm_num)
    exact continuousAt_const.mul (hlog_at.rpow continuousAt_const (Or.inl (by
      simpa using hlog2.ne')))
  have hg1 : g 1 = q ^ θ := by
    dsimp only [g, q]
    rw [div_one, ← Real.mul_rpow (by positivity) hlog2.le]
    congr 1
    ring
  have hev : ∀ᶠ u in 𝓝[<] (1 : ℝ), g u < 1 - α :=
    (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (hg1 ▸ hq_lt_1α)
  obtain ⟨δ, hgδ, hδ0, hδ1⟩ := (hev.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  set c : ℝ := g δ / (1 - α)
  have hc_nonneg : 0 ≤ c := by
    have hlogδ : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
    dsimp only [c, g]
    positivity
  have hc_lt1 : c < 1 := (div_lt_one h1α_pos).mpr hgδ
  set Δ : ℝ := (1 - α) * η * (1 - c) / 2
  have hΔ_pos : 0 < Δ := by positivity
  let X : ℕ → Set ℝ := fun _ ↦ Set.Icc (-10) 10
  let Y : ℕ → Set ℝ := fun _ ↦ Set.Icc (-10) 10
  let f : ℕ → ℝ → ℝ → ℝ → ℝ := fun _ x y w ↦ (1 / 2) * x ^ 2 - (1 / 2) * y ^ 2 - x * w
  let D : ℕ → WithLp 2 (ℝ × ℝ) → Measure ℝ := fun _ _ ↦
    (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)
  let hX_ne : ∀ t, (X t).Nonempty := fun _ ↦ ⟨0, by norm_num [X]⟩
  let hX_comp : ∀ t, IsCompact (X t) := fun _ ↦ isCompact_Icc
  let hX_conv : ∀ t, Convex ℝ (X t) := fun _ ↦ convex_Icc (-10) 10
  let hY_ne : ∀ t, (Y t).Nonempty := fun _ ↦ ⟨0, by norm_num [Y]⟩
  let hY_comp : ∀ t, IsCompact (Y t) := fun _ ↦ isCompact_Icc
  let hY_conv : ∀ t, Convex ℝ (Y t) := fun _ ↦ convex_Icc (-10) 10
  have hsaddle_eq : ∀ t z w, saddleGrad (f t) z w = z - WithLp.toLp 2 (w, 0) := by
    intro t z w
    have hgx : gradient (fun x : ℝ ↦ (1 / 2) * x ^ 2 - (1 / 2) * z.snd ^ 2 - x * w) z.fst =
        z.fst - w := by
      have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2) * x ^ 2 - (1 / 2) * z.snd ^ 2 - x * w)
          (z.fst - w) z.fst := by
        have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 - (1 / 2) * z.snd ^ 2)
            ((1 / 2 : ℝ) * (2 * z.fst ^ 1)) z.fst :=
          ((hasDerivAt_pow 2 z.fst).const_mul (1 / 2 : ℝ)).sub_const ((1 / 2 : ℝ) * z.snd ^ 2)
        have h2 : HasDerivAt (fun x : ℝ ↦ x * w) (1 * w) z.fst :=
          (hasDerivAt_id z.fst).mul_const w
        convert h1.sub h2 using 1
        ring
      exact hd.hasGradientAt.gradient
    have hgy : gradient (fun y : ℝ ↦ (1 / 2) * z.fst ^ 2 - (1 / 2) * y ^ 2 - z.fst * w) z.snd =
        -z.snd := by
      have hd : HasDerivAt (fun y : ℝ ↦ (1 / 2) * z.fst ^ 2 - (1 / 2) * y ^ 2 - z.fst * w)
          (-z.snd) z.snd := by
        convert (((hasDerivAt_pow 2 z.snd).const_mul (1 / 2 : ℝ)).const_sub
          ((1 / 2 : ℝ) * z.fst ^ 2)).sub_const (z.fst * w) using 1
        ring
      exact hd.hasGradientAt.gradient
    rw [saddleGrad_def]
    apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    ext
    · exact hgx
    · change -gradient (fun y ↦ f t z.fst y w) z.snd = z.snd - 0
      dsimp only [f]
      rw [hgy, neg_neg, sub_zero]
  have hgradMap_eq : ∀ t z, gradMap (f t) (D t) z = z := by
    intro t z
    rw [gradMap_def, decoupledGrad_def]
    simp_rw [hsaddle_eq]
    have hint1 : Integrable (fun w : ℝ ↦ z - WithLp.toLp 2 (w, 0))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac eNorm_lt_top).smul_measure (c := 1 / 2) (by norm_num)
    have hint2 : Integrable (fun w : ℝ ↦ z - WithLp.toLp 2 (w, 0))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
      (integrable_dirac eNorm_lt_top).smul_measure (c := 1 / 2) (by norm_num)
    dsimp only [D]
    rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    ext <;> simp <;> ring
  let H : ℕ → Bool → WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) :=
    fun t ω z ↦ saddleGrad (f t) z (if ω then (1 : ℝ) else -1)
  let P : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one]
    norm_num [ENNReal.inv_two_add_inv_two]
  let zBar : ℕ → WithLp 2 (ℝ × ℝ) := fun _ ↦ 0
  let z₀ : WithLp 2 (ℝ × ℝ) := 0
  have hf₁ : ∀ t, IsStronglyConvexConcave 1 (f t) := fun _ ↦ by
    refine ⟨fun w ↦ ?_, fun y _ ↦ ⟨convex_univ, fun x₁ _ x₂ _ a b _ _ hab ↦ ?_⟩,
      fun x _ ↦ ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩⟩
    · have hfn : (fun z : WithLp 2 (ℝ × ℝ) ↦ f 0 z.fst z.snd w) =
          fun z ↦ (1 / 2 : ℝ) * (WithLp.fstL 2 ℝ ℝ ℝ z) ^ 2 -
            (1 / 2 : ℝ) * (WithLp.sndL 2 ℝ ℝ ℝ z) ^ 2 -
            (WithLp.fstL 2 ℝ ℝ ℝ z) * w := rfl
      simpa only [f, hfn] using
        (((contDiff_const.mul ((WithLp.fstL 2 ℝ ℝ ℝ).contDiff.pow 2)).sub
          (contDiff_const.mul ((WithLp.sndL 2 ℝ ℝ ℝ).contDiff.pow 2))).sub
          ((WithLp.fstL 2 ℝ ℝ ℝ).contDiff.mul contDiff_const))
    · simp only [f, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      rw [show b = 1 - a by linarith]
      apply le_of_eq
      ring
    · simp only [f, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      rw [show b = 1 - a by linarith]
      apply le_of_eq
      ring
  have hf₂ : ∀ t, IsJointlySmoothSaddleGrad 1 (f t) := fun t ↦ by
    refine ⟨zero_le_one, fun z z' w ↦ ?_, fun z w w' ↦ ?_⟩
    · rw [hsaddle_eq t, hsaddle_eq t, sub_sub_sub_cancel_right, one_mul]
    · rw [hsaddle_eq t, hsaddle_eq t, sub_sub_sub_cancel_left]
      have hsub : WithLp.toLp 2 (w', (0 : ℝ)) - WithLp.toLp 2 (w, (0 : ℝ)) =
          WithLp.toLp 2 (w' - w, (0 : ℝ)) := by
        apply (WithLp.equiv 2 (ℝ × ℝ)).injective
        ext <;> simp
      rw [hsub, WithLp.norm_toLp_fst, Real.norm_eq_abs, ← Real.dist_eq, dist_comm, one_mul]
  have hD : ∀ t, Performative.IsEpsilonSensitive (D t) 0 :=
    fun _ ↦ Performative.isEpsilonSensitive_const _
  have hprob : ∀ t z, IsProbabilityMeasure (D t z) := fun _ _ ↦ by
    refine ⟨?_⟩
    simp only [D, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one]
    norm_num [ENNReal.inv_two_add_inv_two]
  have hD_mom : ∀ t z, TauCeti.HasFiniteMoment 1 (D t z) := fun t z ↦ by
    have := hprob t z
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero
      ENNReal.one_ne_top (0 : ℝ)]
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, D, lintegral_add_measure,
      lintegral_smul_measure, lintegral_dirac, smul_eq_mul, edist_dist, dist_zero_left,
      norm_neg, norm_one]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top⟩
  have hintf : ∀ (t : ℕ) (z' : WithLp 2 (ℝ × ℝ)) (x y : ℝ),
      Integrable (fun w ↦ f t x y w) (D t z') := fun _ _ _ _ ↦ by
    refine Integrable.add_measure ?_ ?_
    · exact (integrable_dirac eNorm_lt_top).smul_measure (c := 1 / 2) (by norm_num)
    · exact (integrable_dirac eNorm_lt_top).smul_measure (c := 1 / 2) (by norm_num)
  have hzBar : IsEquilibriumSeq X Y f D zBar := fun t ↦ by
    rw [isEquilibriumPoint_iff_isVariationalInequalitySol (hX_ne t) (hX_comp t) (hX_conv t)
      (hY_ne t) (hY_comp t) (hY_conv t) (hf₁ t) (hf₂ t) zero_le_one (hprob t) (hD_mom t)
      (hintf t)]
    refine ⟨⟨by norm_num [X, zBar], by norm_num [Y, zBar]⟩, fun u _ ↦ ?_⟩
    simp [zBar, hgradMap_eq]
  have hdrift : BoundedDrift zBar Δ := ⟨hΔ_pos, fun _ ↦ by simp [zBar, hΔ_pos.le]⟩
  have hH_unbiased : ∀ t z, ∫ ω, H t ω z ∂P = gradMap (f t) (D t) z := by
    intro t z
    rw [hgradMap_eq t z]
    have hint1 : Integrable (fun ω : Bool ↦ H t ω z)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      (integrable_dirac eNorm_lt_top).smul_measure (c := 1 / 2) (by norm_num)
    have hint2 : Integrable (fun ω : Bool ↦ H t ω z)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      (integrable_dirac eNorm_lt_top).smul_measure (c := 1 / 2) (by norm_num)
    dsimp only [P]
    rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [H, hsaddle_eq, ↓reduceIte, Bool.false_eq_true, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat]
    apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    ext <;> simp <;> ring
  have hz_meas : ∀ t, AEStronglyMeasurable (fun ω ↦
      stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ t ω) P := by
    intro t
    refine (measurable_stochasticPrimalDualSeq hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv
      (fun k ↦ measurable_from_prod_countable_right fun ω ↦ ?_) z₀ t).aestronglyMeasurable
    have heq : (fun z : WithLp 2 (ℝ × ℝ) ↦ H k ω z) =
        fun z ↦ z - WithLp.toLp 2 (if ω then (1 : ℝ) else -1, 0) := by
      ext z
      exact hsaddle_eq k z _
    rw [heq]
    exact (continuous_id.sub continuous_const).measurable
  have hsubW : IsSubWeibullGradError H f D
      (stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀)
      P θ 1 (fun _ ↦ 1) := by
    refine ⟨hθ0, one_pos, fun t ↦ ?_, fun _ ↦ le_rfl⟩
    have hfn : (fun ω : Bool ↦
        ‖H t ω (stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv
            hY_ne hY_comp hY_conv z₀ t ω) -
          gradMap (f t) (D t) (stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv
            hY_ne hY_comp hY_conv z₀ t ω)‖) = fun _ ↦ (1 : ℝ) := by
      ext ω
      dsimp only [H]
      rw [hsaddle_eq t, hgradMap_eq t, sub_sub_cancel_left, norm_neg]
      cases ω <;> simp [WithLp.norm_toLp_fst]
    rw [hfn]
    refine ⟨aemeasurable_const, hθ0, one_pos, fun p hp ↦ ?_⟩
    have hp0 : 0 < p := by linarith
    have hpow : (1 : ℝ) ≤ (1 * p ^ θ) ^ p := by
      rw [one_mul]
      exact Real.one_le_rpow (Real.one_le_rpow hp hθ0.le) hp0.le
    have hlint : ∫⁻ _ : Bool, ENNReal.ofReal (|(1 : ℝ)| ^ p) ∂P = 1 := by
      rw [lintegral_const, hP.measure_univ, mul_one]
      simp
    rw [hlint, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hpow
  refine ⟨X, Y, f, D, H, P, hP, hX_ne, hX_comp, hX_conv, hY_ne, hY_comp, hY_conv,
    zBar, Δ, η, 1, fun _ ↦ 1, z₀, δ, hf₁, hf₂, hD, hprob, hD_mom, hintf, hzBar, hdrift,
    by norm_num, hη_pos, by simpa using hη_lt1, hsubW, fun _ _ _ ↦ rfl, hH_unbiased, hz_meas,
    hδ0, hδ1, ?_⟩
  have hsqrt : Real.sqrt (1 - η * (1 - (0 : ℝ) * 1)) = α := by
    rw [zero_mul, sub_zero, mul_one, show 1 - η = α ^ 2 by dsimp only [η]; ring,
      Real.sqrt_sq hα_pos.le]
  have hz1 : ∀ ω : Bool,
      stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ 1 ω =
        WithLp.toLp 2 (if ω then η else -η, 0) := by
    intro ω
    rw [stochasticPrimalDualSeq_succ, stochasticPrimalDualSeq_zero, stochasticPrimalDualMap_def]
    have harg : z₀ - η • H 0 ω z₀ = WithLp.toLp 2 (if ω then η else -η, 0) := by
      apply (WithLp.equiv 2 (ℝ × ℝ)).injective
      cases ω <;> ext <;> simp [z₀, H, hsaddle_eq]
    rw [harg]
    refine GameTheory.hilbertProjection_eq_self _ _ _ ⟨?_, ?_⟩
    · cases ω <;> simp only [WithLp.toLp_fst, Set.mem_Icc, X, ↓reduceIte, Bool.false_eq_true] <;>
        constructor <;> linarith
    · simp only [WithLp.toLp_snd, Set.mem_Icc, Y]
      norm_num
  have hnorm_z1 : ∀ ω : Bool,
      ‖stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ 1 ω -
          zBar 1‖ = η := by
    intro ω
    rw [hz1 ω, show zBar 1 = 0 from rfl, sub_zero]
    cases ω <;> simp [WithLp.norm_toLp_fst, Real.norm_of_nonneg hη_pos.le]
  have hrhs_lt : α ^ 1 * ‖z₀ - zBar 0‖ + Δ / (1 - α) +
      (2 * Real.exp 1 / θ) ^ θ * (Real.log (2 / δ)) ^ θ * (η * 1 / (1 - α)) < η := by
    have h0 : ‖z₀ - zBar 0‖ = 0 := by simp [z₀, zBar]
    have hc_eq : (2 * Real.exp 1 / θ) ^ θ * (Real.log (2 / δ)) ^ θ * (η * 1 / (1 - α)) = c * η := by
      dsimp only [c, g]
      ring
    have hΔ_eq : Δ / (1 - α) = η * (1 - c) / 2 := by
      dsimp only [Δ]
      field_simp [h1α_pos.ne']
    rw [h0, mul_zero, zero_add, hc_eq, hΔ_eq]
    nlinarith
  have hempty : {ω : Bool |
      ‖stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ 1 ω -
          zBar 1‖ ≤
        Real.sqrt (1 - η * (1 - (0 : ℝ) * 1)) ^ 1 * ‖z₀ - zBar 0‖ +
          Δ / (1 - Real.sqrt (1 - η * (1 - (0 : ℝ) * 1))) +
          (2 * Real.exp 1 / θ) ^ θ * (Real.log (2 / δ)) ^ θ *
            (η * 1 / (1 - Real.sqrt (1 - η * (1 - (0 : ℝ) * 1))))} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hnorm_z1, hsqrt]
    exact hrhs_lt
  change P.real {ω : Bool |
    ‖stochasticPrimalDualSeq X Y H η hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv z₀ 1 ω -
        zBar 1‖ ≤
      Real.sqrt (1 - η * (1 - (0 : ℝ) * 1)) ^ 1 * ‖z₀ - zBar 0‖ +
        Δ / (1 - Real.sqrt (1 - η * (1 - (0 : ℝ) * 1))) +
        (2 * Real.exp 1 / θ) ^ θ * (Real.log (2 / δ)) ^ θ *
          (η * 1 / (1 - Real.sqrt (1 - η * (1 - (0 : ℝ) * 1))))} < 1 - δ
  rw [hempty, measureReal_empty]
  linarith

end StochasticConvergence

end Papers.arxiv_2212_02693
