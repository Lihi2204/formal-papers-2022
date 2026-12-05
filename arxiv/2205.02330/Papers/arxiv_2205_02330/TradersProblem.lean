module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Angiuli, Nils Detering, Jean-Pierre
   Fouque, Mathieu Laurière, Jimin Lin, "Reinforcement Learning Algorithm for Mixed Mean Field
   Control Games", arXiv:2205.02330 (v1), https://arxiv.org/abs/2205.02330. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoProcess
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2205_02330.TradersRiccati
public import TauCeti.MeasureTheory.Measure.NNReal

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.StochasticFubini
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Linear-Quadratic Trader's Mixed Mean Field Control Game: FBSDE and Pontryagin Optimality

This module formalizes the stochastic optimal control solution and global Pontryagin optimality
verification for the finite-horizon continuous-time Trader's Problem from Section 5.2 and
Appendix B.2 of Angiuli, Detering, Fouque, Laurière, and Lin (`arXiv:2205.02330v1`), building on
`Papers.arxiv_2205_02330.TradersRiccati` (see `Papers.arxiv_2205_02330.TradersWealth` for the
finite-player self-financing portfolio wealth identity):

1. **Trader's LQ MFCG cost functional**: `traderMFCGCost` (Section 5.2 eq. (571)).
2. **Genuine Brownian FBSDE solution**: explicit optimal state, adjoint, martingale, and
   trading-rate control processes (`traderOptimalX`, `traderOptimalY`, `traderOptimalZ`,
   `traderOptimalControl`) constructed via `IsFilteredPreBrownianReal.itoIntegral` on a general
   filtered probability space, proving:
   - the forward SDE and `IsBrownianItoProcess` realization with horizon-clamped coefficients,
   - the backward SDE and terminal condition `Y_T = c_g X_T` a.s.,
   - the exact mean identities `E[X_t] = traderMeanX p x₀ t`, `E[Y_t] = traderMeanY p x₀ t`, and
     `E[α̂_t] = -(1 / c_α) traderMeanY p x₀ t`,
   - the exact variance formula for `Var[X_t; P]` under `ℱ 0`-measurable `L²` initial inventory
     `X₀`,
   - the global Pontryagin optimality verification `traderOptimalControl_isLeast_cost` over all
     admissible `L²` Brownian-integrable controls, and the non-degenerate intended-domain witness
     `traderProblem_nondegenerate_witness`.

## Main declarations

* `Papers.arxiv_2205_02330.traderMFCGCost`,
  `Papers.arxiv_2205_02330.traderMFCGCost_def`,
  `Papers.arxiv_2205_02330.traderMFCGCost_apply`
* `Papers.arxiv_2205_02330.traderClampTime`,
  `Papers.arxiv_2205_02330.traderPhiClamped`,
  `Papers.arxiv_2205_02330.traderNoiseIntegrand`,
  `Papers.arxiv_2205_02330.traderOptimalX`,
  `Papers.arxiv_2205_02330.traderOptimalY`,
  `Papers.arxiv_2205_02330.traderOptimalZ`,
  `Papers.arxiv_2205_02330.traderOptimalControl`,
  `Papers.arxiv_2205_02330.isBrownianItoProcess_traderOptimalX`,
  `Papers.arxiv_2205_02330.traderOptimalX_forward_ae_eq`,
  `Papers.arxiv_2205_02330.traderOptimalY_backward_ae_eq`,
  `Papers.arxiv_2205_02330.traderOptimalY_terminal_ae_eq`,
  `Papers.arxiv_2205_02330.integral_traderOptimalX`,
  `Papers.arxiv_2205_02330.integral_traderOptimalY`,
  `Papers.arxiv_2205_02330.integral_traderOptimalControl`,
  `Papers.arxiv_2205_02330.variance_traderOptimalX`,
  `Papers.arxiv_2205_02330.traderOptimalControl_isLeast_cost`,
  `Papers.arxiv_2205_02330.traderProblem_nondegenerate_witness`

## Source correspondence

* `main.tex` (`arXiv:2205.02330v1`):
  *  (Section 5.2, eq. (571)): LQ MFCG cost functional (`traderMFCGCost`).
  *  (Appendix B.2): FBSDE solution `(traderOptimalX,
    traderOptimalY, traderOptimalZ, traderOptimalControl)`, expectation formulas, variance
    formula (`variance_traderOptimalX`), and Pontryagin optimality verification
    (`traderOptimalControl_isLeast_cost`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_02330

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-- Trader's linear-quadratic mean-field control game cost functional on `[0, T]` for a fixed
deterministic mean-control flow `αBar`, trading-rate control `α`, and inventory state `X`:
$$J(\alpha; \bar{\alpha}) = \mathbb{E}\left[\int_0^T \left\{\frac{c_\alpha}{2} \alpha_t^2 -
c_h X_t \bar{\alpha}_t + \frac{c_X}{2} (\mathbb{E}[X_t])^2\right\} dt +
\frac{c_g}{2} X_T^2\right].$$ -/
def traderMFCGCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : TraderLQParams)
    (αBar : ℝ≥0 → ℝ) (α X : ℝ≥0 → Ω → ℝ) : ℝ :=
  (∫ q, (1 / 2) * p.cAlpha * (α q.1 q.2) ^ 2 - p.cH * X q.1 q.2 * αBar q.1
    ∂((timeMeasure p.T.toNNReal).prod P)) +
    (∫ t, (1 / 2) * p.cX * (∫ ω, X t ω ∂P) ^ 2 ∂(timeMeasure p.T.toNNReal)) +
    ∫ ω, (1 / 2) * p.cG * (X p.T.toNNReal ω) ^ 2 ∂P

/-- Definitional unfolding of `traderMFCGCost`. -/
theorem traderMFCGCost_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : TraderLQParams)
    (αBar : ℝ≥0 → ℝ) (α X : ℝ≥0 → Ω → ℝ) :
    traderMFCGCost P p αBar α X =
      (∫ q, (1 / 2) * p.cAlpha * (α q.1 q.2) ^ 2 - p.cH * X q.1 q.2 * αBar q.1
        ∂((timeMeasure p.T.toNNReal).prod P)) +
        (∫ t, (1 / 2) * p.cX * (∫ ω, X t ω ∂P) ^ 2 ∂(timeMeasure p.T.toNNReal)) +
        ∫ ω, (1 / 2) * p.cG * (X p.T.toNNReal ω) ^ 2 ∂P := rfl

/-- Pointwise evaluation of `traderMFCGCost`. -/
@[simp, grind =]
theorem traderMFCGCost_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : TraderLQParams)
    (αBar : ℝ≥0 → ℝ) (α X : ℝ≥0 → Ω → ℝ) :
    traderMFCGCost P p αBar α X =
      (∫ q, (1 / 2) * p.cAlpha * (α q.1 q.2) ^ 2 - p.cH * X q.1 q.2 * αBar q.1
        ∂((timeMeasure p.T.toNNReal).prod P)) +
        (∫ t, (1 / 2) * p.cX * (∫ ω, X t ω ∂P) ^ 2 ∂(timeMeasure p.T.toNNReal)) +
        ∫ ω, (1 / 2) * p.cG * (X p.T.toNNReal ω) ^ 2 ∂P := rfl

/-! ### 1. Genuine Brownian FBSDE Realization, Mean Identities, and Exact Variance Formula -/

section BrownianFBSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- Horizon-clamped time coordinate `min (t : ℝ) p.T` ensuring smooth boundedness on `ℝ≥0`. -/
def traderClampTime (p : TraderLQParams) (t : ℝ≥0) : ℝ := min (t : ℝ) p.T
theorem traderClampTime_def (p : TraderLQParams) (t : ℝ≥0) :
    traderClampTime p t = min (t : ℝ) p.T := rfl

@[simp, grind =]
theorem traderClampTime_of_le {p : TraderLQParams} {t : ℝ≥0} (ht : (t : ℝ) ≤ p.T) :
    traderClampTime p t = t := min_eq_left ht

/-- Horizon-clamped integrating factor `Φ_T(t) = Φ(min (t : ℝ) p.T)`. -/
def traderPhiClamped (p : TraderLQParams) (t : ℝ≥0) : ℝ := traderPhi p (traderClampTime p t)
theorem traderPhiClamped_def (p : TraderLQParams) (t : ℝ≥0) :
    traderPhiClamped p t = traderPhi p (traderClampTime p t) := rfl

/-- Horizon-clamped inverse-factor integrand `1_{t ≤ T} Φ(t)⁻¹` for the Itô stochastic integral
entering the variation-of-constants representation of `traderOptimalX`. -/
def traderNoiseIntegrand (p : TraderLQParams) (t : ℝ≥0) (_ : Ω) : ℝ :=
  if (t : ℝ) ≤ p.T then (traderPhi p (t : ℝ))⁻¹ else 0
theorem traderNoiseIntegrand_def (p : TraderLQParams) :
    traderNoiseIntegrand (Ω := Ω) p =
      fun (t : ℝ≥0) (_ : Ω) ↦ if (t : ℝ) ≤ p.T then (traderPhi p (t : ℝ))⁻¹ else 0 := rfl
@[simp, grind =]
theorem traderNoiseIntegrand_apply (p : TraderLQParams) (t : ℝ≥0) (ω : Ω) :
    traderNoiseIntegrand p t ω = if (t : ℝ) ≤ p.T then (traderPhi p (t : ℝ))⁻¹ else 0 := rfl

/-- Explicit optimal inventory state process `X_t` constructed on `ℝ≥0` via the integrating factor
`Φ_T(t)` and the genuine Brownian Itô integral `hW.itoIntegral (traderNoiseIntegrand p)`. -/
def traderOptimalX (hW : IsFilteredPreBrownianReal ℱ W P) (p : TraderLQParams) (x₀ : ℝ)
    (X₀ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  traderPhiClamped p t * X₀ ω -
    traderPhiClamped p t *
      (∫ s in (0 : ℝ)..(traderClampTime p t), traderPsi p x₀ s / (p.cAlpha * traderPhi p s)) +
    p.σ * traderPhiClamped p t * hW.itoIntegral (traderNoiseIntegrand p) t ω

theorem traderOptimalX_def (hW : IsFilteredPreBrownianReal ℱ W P) (p : TraderLQParams) (x₀ : ℝ)
    (X₀ : Ω → ℝ) :
    traderOptimalX hW p x₀ X₀ = fun t ω ↦
      traderPhiClamped p t * X₀ ω -
        traderPhiClamped p t *
          (∫ s in (0 : ℝ)..(traderClampTime p t), traderPsi p x₀ s / (p.cAlpha * traderPhi p s)) +
        p.σ * traderPhiClamped p t * hW.itoIntegral (traderNoiseIntegrand p) t ω := rfl

@[simp, grind =]
theorem traderOptimalX_apply (hW : IsFilteredPreBrownianReal ℱ W P) (p : TraderLQParams) (x₀ : ℝ)
    (X₀ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    traderOptimalX hW p x₀ X₀ t ω =
      traderPhiClamped p t * X₀ ω -
        traderPhiClamped p t *
          (∫ s in (0 : ℝ)..(traderClampTime p t), traderPsi p x₀ s / (p.cAlpha * traderPhi p s)) +
        p.σ * traderPhiClamped p t * hW.itoIntegral (traderNoiseIntegrand p) t ω := rfl

/-- Optimal adjoint process `Y_t = η(min (t, T)) X_t + ψ(min (t, T))`. -/
def traderOptimalY (hW : IsFilteredPreBrownianReal ℱ W P) (p : TraderLQParams) (x₀ : ℝ)
    (X₀ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  traderEta p (traderClampTime p t) * traderOptimalX hW p x₀ X₀ t ω +
    traderPsi p x₀ (traderClampTime p t)

theorem traderOptimalY_def (hW : IsFilteredPreBrownianReal ℱ W P) (p : TraderLQParams) (x₀ : ℝ)
    (X₀ : Ω → ℝ) :
    traderOptimalY hW p x₀ X₀ = fun t ω ↦
      traderEta p (traderClampTime p t) * traderOptimalX hW p x₀ X₀ t ω +
        traderPsi p x₀ (traderClampTime p t) := rfl

@[simp, grind =]
theorem traderOptimalY_apply (hW : IsFilteredPreBrownianReal ℱ W P) (p : TraderLQParams) (x₀ : ℝ)
    (X₀ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    traderOptimalY hW p x₀ X₀ t ω =
      traderEta p (traderClampTime p t) * traderOptimalX hW p x₀ X₀ t ω +
        traderPsi p x₀ (traderClampTime p t) := rfl

/-- Optimal martingale integrand `Z_t = σ η(min (t, T))` in the backward SDE. -/
def traderOptimalZ (p : TraderLQParams) (t : ℝ≥0) (_ : Ω) : ℝ :=
  if (t : ℝ) ≤ p.T then p.σ * traderEta p (t : ℝ) else 0
theorem traderOptimalZ_def (p : TraderLQParams) :
    traderOptimalZ (Ω := Ω) p =
      fun (t : ℝ≥0) (_ : Ω) ↦ if (t : ℝ) ≤ p.T then p.σ * traderEta p (t : ℝ) else 0 := rfl
@[simp, grind =]
theorem traderOptimalZ_apply (p : TraderLQParams) (t : ℝ≥0) (ω : Ω) :
    traderOptimalZ p t ω = if (t : ℝ) ≤ p.T then p.σ * traderEta p (t : ℝ) else 0 := rfl

/-- Optimal trading-rate control `α̂_t = -(1 / c_α) Y_t`. -/
def traderOptimalControl (hW : IsFilteredPreBrownianReal ℱ W P) (p : TraderLQParams) (x₀ : ℝ)
    (X₀ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  -(1 / p.cAlpha) * traderOptimalY hW p x₀ X₀ t ω
theorem traderOptimalControl_def (hW : IsFilteredPreBrownianReal ℱ W P) (p : TraderLQParams)
    (x₀ : ℝ) (X₀ : Ω → ℝ) :
    traderOptimalControl hW p x₀ X₀ =
      fun t ω ↦ -(1 / p.cAlpha) * traderOptimalY hW p x₀ X₀ t ω := rfl
@[simp, grind =]
theorem traderOptimalControl_apply (hW : IsFilteredPreBrownianReal ℱ W P) (p : TraderLQParams)
    (x₀ : ℝ) (X₀ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    traderOptimalControl hW p x₀ X₀ t ω =
      -(1 / p.cAlpha) * traderOptimalY hW p x₀ X₀ t ω := rfl

/-- Horizon-clamped optimal forward drift `1_{t ≤ T} (-(1 / c_α) Y_t)`. -/
def traderOptimalDrift (hW : IsFilteredPreBrownianReal ℱ W P) (p : TraderLQParams) (x₀ : ℝ)
    (X₀ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if (t : ℝ) ≤ p.T then traderOptimalControl hW p x₀ X₀ t ω else 0
theorem traderOptimalDrift_def (hW : IsFilteredPreBrownianReal ℱ W P) (p : TraderLQParams)
    (x₀ : ℝ) (X₀ : Ω → ℝ) :
    traderOptimalDrift hW p x₀ X₀ =
      fun (t : ℝ≥0) ω ↦ if (t : ℝ) ≤ p.T then traderOptimalControl hW p x₀ X₀ t ω else 0 := rfl
@[simp, grind =]
theorem traderOptimalDrift_apply (hW : IsFilteredPreBrownianReal ℱ W P) (p : TraderLQParams)
    (x₀ : ℝ) (X₀ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    traderOptimalDrift hW p x₀ X₀ t ω =
      if (t : ℝ) ≤ p.T then traderOptimalControl hW p x₀ X₀ t ω else 0 := rfl

/-- Horizon-clamped constant diffusion `1_{t ≤ T} σ`. -/
def traderOptimalDiffusion (p : TraderLQParams) (t : ℝ≥0) (_ : Ω) : ℝ :=
  if (t : ℝ) ≤ p.T then p.σ else 0
theorem traderOptimalDiffusion_def (p : TraderLQParams) :
    traderOptimalDiffusion (Ω := Ω) p =
      fun (t : ℝ≥0) (_ : Ω) ↦ if (t : ℝ) ≤ p.T then p.σ else 0 := rfl
@[simp, grind =]
theorem traderOptimalDiffusion_apply (p : TraderLQParams) (t : ℝ≥0) (ω : Ω) :
    traderOptimalDiffusion p t ω = if (t : ℝ) ≤ p.T then p.σ else 0 := rfl

private lemma brownianIntegrable_det_ite_le {f : ℝ → ℝ} {T : ℝ}
    [IsFiniteMeasure P] (hf : ContinuousOn f (Set.Iic T)) :
    BrownianIntegrable ℱ P (fun t (_ : Ω) ↦ if (t : ℝ) ≤ T then f (t : ℝ) else 0) := by
  have hcl_cont : Continuous (fun t : ℝ≥0 ↦ f (min (t : ℝ) T)) :=
    hf.comp_continuous (NNReal.continuous_coe.min continuous_const) fun t ↦ min_le_right _ _
  have hcl_pred : IsStronglyPredictable ℱ (fun t (_ : Ω) ↦ f (min (t : ℝ) T)) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hcl_cont)
  have hmeas_set : MeasurableSet {t : ℝ≥0 | (t : ℝ) ≤ T} :=
    measurableSet_le NNReal.continuous_coe.measurable measurable_const
  have hpred : IsStronglyPredictable ℱ
      (fun (t : ℝ≥0) (_ : Ω) ↦ if (t : ℝ) ≤ T then f (t : ℝ) else 0) := by
    have h1 := hcl_pred.measurable.isStronglyPredictable_ite_zero hmeas_set
    convert h1 using 1
    ext t ω
    by_cases ht : (t : ℝ) ≤ T <;> simp [ht]
  refine ⟨hpred, fun S ↦ ?_⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ≥0) S)
    hcl_cont.continuousOn
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have hmeas_prod : AEStronglyMeasurable
      (Function.uncurry fun (t : ℝ≥0) (_ : Ω) ↦ if (t : ℝ) ≤ T then f (t : ℝ) else 0)
      ((timeMeasure S).prod P) := (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine MemLp.of_bound hmeas_prod (max M 0) ?_
  have hae_le : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure S).prod P), p.1 ≤ S :=
    Measure.quasiMeasurePreserving_fst.ae (μa := (timeMeasure S).prod P)
      (by rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.2)
  filter_upwards [hae_le] with ⟨t, ω⟩ htS
  change ‖if (t : ℝ) ≤ T then f (t : ℝ) else 0‖ ≤ max M 0
  by_cases htT : (t : ℝ) ≤ T
  · rw [ite_eq_left htT]
    have hle := hM t ⟨bot_le, htS⟩
    rw [min_eq_left htT] at hle
    exact hle.trans (le_max_left M 0)
  · rw [ite_eq_right (fun h ↦ absurd h htT), norm_zero]
    exact le_max_right M 0

/-- `traderNoiseIntegrand p` is `BrownianIntegrable ℱ P` whenever `c_α > 0`, `c_g ≥ 0`, `0 ≤ T`. -/
theorem brownianIntegrable_traderNoiseIntegrand [IsFiniteMeasure P] {p : TraderLQParams}
    (hα : 0 < p.cAlpha) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T) :
    BrownianIntegrable ℱ P (traderNoiseIntegrand p) :=
  brownianIntegrable_det_ite_le fun _ hs ↦
    (hasDerivAt_traderPhi hα hg hT hs).continuousAt.continuousWithinAt.inv₀
      (traderPhi_pos hα hg hT hs).ne'

/-- `traderOptimalZ p` is `BrownianIntegrable ℱ P` whenever `c_α > 0` and `c_g ≥ 0`. -/
theorem brownianIntegrable_traderOptimalZ [IsFiniteMeasure P] {p : TraderLQParams}
    (hα : 0 < p.cAlpha) (hg : 0 ≤ p.cG) : BrownianIntegrable ℱ P (traderOptimalZ p) :=
  brownianIntegrable_det_ite_le fun _ hs ↦
    continuousWithinAt_const.mul (hasDerivAt_traderEta hα hg hs).continuousAt.continuousWithinAt

/-- `traderOptimalDiffusion p` is `BrownianIntegrable ℱ P`. -/
theorem brownianIntegrable_traderOptimalDiffusion [IsFiniteMeasure P] (p : TraderLQParams) :
    BrownianIntegrable ℱ P (traderOptimalDiffusion p) :=
  brownianIntegrable_det_ite_le (f := fun _ ↦ p.σ) continuousOn_const

private lemma continuous_traderPhiClamped {p : TraderLQParams} (hα : 0 < p.cAlpha)
    (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T) : Continuous (traderPhiClamped p) :=
  ContinuousOn.comp_continuous (g := traderPhi p) (s := Set.Iic p.T)
    (fun _ hs ↦ (hasDerivAt_traderPhi hα hg hT hs).continuousAt.continuousWithinAt)
    (NNReal.continuous_coe.min continuous_const) fun _ ↦ min_le_right _ _

private lemma continuousOn_traderPsi_div_phi {p : TraderLQParams} (hα : 0 < p.cAlpha)
    (hX : 0 < p.cX) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T) (x₀ : ℝ) :
    ContinuousOn (fun s : ℝ ↦ traderPsi p x₀ s / (p.cAlpha * traderPhi p s)) (Set.Icc 0 p.T) :=
  fun _ hs ↦ ((hasDerivAt_traderPsi hα hX hg hT x₀ hs.2).continuousAt.continuousWithinAt).div
    (continuousWithinAt_const.mul
      (hasDerivAt_traderPhi hα hg hT hs.2).continuousAt.continuousWithinAt)
    (mul_ne_zero hα.ne' (traderPhi_pos hα hg hT hs.2).ne')

private lemma continuousOn_primitive_Icc {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Set.Icc 0 T)) :
    ContinuousOn (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, f s) (Set.Icc 0 T) := by
  have hint : IntegrableOn f (Set.uIcc 0 T) volume := by
    rw [Set.uIcc_of_le hT]; exact hf.integrableOn_Icc
  have hcont := intervalIntegral.continuousOn_primitive_interval hint
  rwa [Set.uIcc_of_le hT] at hcont

private lemma ae_continuous_traderOptimalX (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {p : TraderLQParams}
    (hα : 0 < p.cAlpha) (hX : 0 < p.cX) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T)
    (x₀ : ℝ) (X₀ : Ω → ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ traderOptimalX hW p x₀ X₀ t ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi := brownianIntegrable_traderNoiseIntegrand (ℱ := ℱ) (P := P) hα hg hT
  have hphi_c := continuous_traderPhiClamped hα hg hT
  have hint_c : Continuous (fun t : ℝ≥0 ↦
      ∫ s in (0 : ℝ)..(traderClampTime p t), traderPsi p x₀ s / (p.cAlpha * traderPhi p s)) :=
    (continuousOn_primitive_Icc hT (continuousOn_traderPsi_div_phi hα hX hg hT x₀)).comp_continuous
      (NNReal.continuous_coe.min continuous_const) fun t ↦
      ⟨le_min t.coe_nonneg hT, min_le_right _ _⟩
  filter_upwards [hW.ae_continuous_itoIntegral hc hbi] with ω hIω
  exact ((hphi_c.mul continuous_const).sub (hphi_c.mul hint_c)).add
    ((continuous_const.mul hphi_c).mul hIω)

private lemma stronglyAdapted_traderOptimalX (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {p : TraderLQParams}
    (hα : 0 < p.cAlpha) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T)
    (x₀ : ℝ) {X₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀) :
    StronglyAdapted ℱ (traderOptimalX hW p x₀ X₀) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi := brownianIntegrable_traderNoiseIntegrand (ℱ := ℱ) (P := P) hα hg hT
  intro t
  exact (((stronglyMeasurable_const.mul (hX₀.mono (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t)))).sub
    stronglyMeasurable_const).add
    (stronglyMeasurable_const.mul
      ((hW.isStronglyPredictable_itoIntegral hc hbi).stronglyAdapted t)))

private lemma memLp_traderOptimalX (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {p : TraderLQParams}
    (hα : 0 < p.cAlpha) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T)
    (x₀ : ℝ) {X₀ : Ω → ℝ} (hX₀₂ : MemLp X₀ 2 P) (t : ℝ≥0) :
    MemLp (traderOptimalX hW p x₀ X₀ t) 2 P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi := brownianIntegrable_traderNoiseIntegrand (ℱ := ℱ) (P := P) hα hg hT
  exact (((hX₀₂.const_mul (traderPhiClamped p t)).sub (memLp_const _)).add
    ((hW.memLp_itoIntegral hc hbi t).const_mul (p.σ * traderPhiClamped p t)))

private lemma traderOptimalX_eq_mean_add_centered {hW : IsFilteredPreBrownianReal ℱ W P}
    {p : TraderLQParams} (hα : 0 < p.cAlpha) (hX : 0 < p.cX) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T)
    (x₀ : ℝ) (X₀ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    traderOptimalX hW p x₀ X₀ t ω =
      traderMeanX p x₀ (traderClampTime p t) +
        traderPhiClamped p t * (X₀ ω - x₀) +
        p.σ * traderPhiClamped p t * hW.itoIntegral (traderNoiseIntegrand p) t ω := by
  have hvoc := traderMeanX_eq_variation_of_constants hα hX hg hT x₀
    (le_min t.coe_nonneg hT) (min_le_right _ _)
  rw [traderOptimalX_apply, traderPhiClamped_def, traderClampTime_def] at *
  linarith

/-- Exact expectation identity for `traderOptimalX`: when `E[X₀] = x₀`,
`E[X_t] = traderMeanX p x₀ t` for all `t ∈ [0, T]`. -/
theorem integral_traderOptimalX (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {p : TraderLQParams}
    (hα : 0 < p.cAlpha) (hX : 0 < p.cX) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T)
    {x₀ : ℝ} {X₀ : Ω → ℝ} (hX₀₂ : MemLp X₀ 2 P) (hX₀_mean : ∫ ω, X₀ ω ∂P = x₀)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ p.T) :
    ∫ ω, traderOptimalX hW p x₀ X₀ t ω ∂P = traderMeanX p x₀ (t : ℝ) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi := brownianIntegrable_traderNoiseIntegrand (ℱ := ℱ) (P := P) hα hg hT
  have h1 : Integrable (fun _ : Ω ↦ traderMeanX p x₀ (traderClampTime p t)) P := integrable_const _
  have h2 : Integrable (fun ω ↦ traderPhiClamped p t * (X₀ ω - x₀)) P :=
    ((hX₀₂.integrable one_le_two).sub (integrable_const x₀)).const_mul _
  have h3 : Integrable (fun ω ↦ p.σ * traderPhiClamped p t *
      hW.itoIntegral (traderNoiseIntegrand p) t ω) P :=
    ((hW.memLp_itoIntegral hc hbi t).integrable one_le_two).const_mul _
  have heq : (fun ω ↦ traderOptimalX hW p x₀ X₀ t ω) =
      fun ω ↦ (traderMeanX p x₀ (traderClampTime p t) +
        traderPhiClamped p t * (X₀ ω - x₀)) +
        p.σ * traderPhiClamped p t * hW.itoIntegral (traderNoiseIntegrand p) t ω :=
    funext fun ω ↦ traderOptimalX_eq_mean_add_centered hα hX hg hT x₀ X₀ t ω
  rw [heq, integral_add (f := fun ω ↦ traderMeanX p x₀ (traderClampTime p t) +
      traderPhiClamped p t * (X₀ ω - x₀)) (h1.add h2) h3,
    integral_add h1 h2, integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    integral_sub (hX₀₂.integrable one_le_two) (integrable_const x₀), integral_const, probReal_univ,
    smul_eq_mul, one_mul, hX₀_mean, sub_self, mul_zero, add_zero, integral_const_mul,
    hW.integral_itoIntegral_eq_zero hc hbi t, mul_zero, add_zero, traderClampTime_of_le ht]

/-- Exact expectation identity for `traderOptimalY`: when `E[X₀] = x₀`,
`E[Y_t] = traderMeanY p x₀ t` for all `t ∈ [0, T]`. -/
theorem integral_traderOptimalY (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {p : TraderLQParams}
    (hα : 0 < p.cAlpha) (hX : 0 < p.cX) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T)
    {x₀ : ℝ} {X₀ : Ω → ℝ} (hX₀₂ : MemLp X₀ 2 P) (hX₀_mean : ∫ ω, X₀ ω ∂P = x₀)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ p.T) :
    ∫ ω, traderOptimalY hW p x₀ X₀ t ω ∂P = traderMeanY p x₀ (t : ℝ) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hX_int := (memLp_traderOptimalX hW hc hα hg hT x₀ hX₀₂ t).integrable one_le_two
  simp_rw [traderOptimalY_apply, traderClampTime_of_le ht]
  rw [integral_add (hX_int.const_mul _) (integrable_const _), integral_const_mul,
    integral_traderOptimalX hW hc hα hX hg hT hX₀₂ hX₀_mean ht, integral_const, probReal_univ,
    smul_eq_mul, one_mul, traderPsi_def, traderMeanY_def]
  ring

private lemma itoIntegral_traderNoise_const_after_T (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {p : TraderLQParams}
    (hα : 0 < p.cAlpha) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T) (t : ℝ≥0) :
    hW.itoIntegral (traderNoiseIntegrand p) t =ᵐ[P]
      hW.itoIntegral (traderNoiseIntegrand p) (min t p.T.toNNReal) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi := brownianIntegrable_traderNoiseIntegrand (ℱ := ℱ) (P := P) hα hg hT
  have heq : traderNoiseIntegrand (Ω := Ω) p =
      fun s ω ↦ if s ≤ p.T.toNNReal then traderNoiseIntegrand p s ω else 0 := by
    ext s ω
    simp only [traderNoiseIntegrand_apply]
    have hiff : s ≤ p.T.toNNReal ↔ (s : ℝ) ≤ p.T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal p.T hT]
    by_cases hs : (s : ℝ) ≤ p.T
    · rw [ite_eq_left (hiff.mpr hs), ite_eq_left hs]
    · rw [ite_eq_right (mt hiff.mp hs), ite_eq_right hs]
  have hstop := (hW.itoIntegral_indicator_Iic_indist hc hbi p.T.toNNReal).ae_eq_eval t
  rwa [← heq] at hstop

private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral_of_continuousOn
    {f : ℝ → ℝ} {a b : ℝ≥0} (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc (0 : ℝ) (b : ℝ))) :
    ∫ s in Set.Ioc a b, f (s : ℝ) ∂nnvolume = ∫ s in (a : ℝ)..(b : ℝ), f s := by
  have h0_eq (c : ℝ≥0) :
      ∫ s in Set.Ioc (0 : ℝ≥0) c, f (s : ℝ) ∂nnvolume = ∫ s in (0 : ℝ)..(c : ℝ), f s := by
    rw [nnvolume_def, ← timeMeasure_def, integral_timeMeasure_eq_setIntegral,
      ← intervalIntegral.integral_of_le c.coe_nonneg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [Set.uIoc_of_le c.coe_nonneg] at hs
    rw [Real.coe_toNNReal s hs.1.le]
  have hfi : IntegrableOn f (Set.Ioc (0 : ℝ) (b : ℝ)) volume :=
    (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hfb : IntegrableOn (fun s : ℝ≥0 ↦ f (s : ℝ)) (Set.Ioc 0 b) nnvolume := by
    change Integrable (fun s : ℝ≥0 ↦ f (s : ℝ)) (nnvolume.restrict (Set.Ioc 0 b))
    rw [nnvolume_def, ← timeMeasure_def]
    have hcoe : (fun s : ℝ≥0 ↦ f (s : ℝ)) = f ∘ ((↑) : ℝ≥0 → ℝ) := rfl
    rw [hcoe, ← NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff,
      map_coe_timeMeasure b]
    exact hfi
  have hunion := setIntegral_union
    (disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioc 0 a) (h2 : _ ∈ Set.Ioc a b) ↦ h1.2.not_gt h2.1)
    measurableSet_Ioc (hfb.mono_set (Set.Ioc_subset_Ioc_right hab))
    (hfb.mono_set (Set.Ioc_subset_Ioc zero_le le_rfl))
  rw [Set.Ioc_union_Ioc_eq_Ioc zero_le hab, h0_eq b, h0_eq a] at hunion
  have hreal_union := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := (a : ℝ)) (c := (b : ℝ))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le a.coe_nonneg).mpr
      (hfi.mono_set (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hab))))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.mpr hab)).mpr
      (hfi.mono_set (Set.Ioc_subset_Ioc_left a.coe_nonneg)))
  linarith

private lemma integral_Ioc_eta_phi_itoIntegral_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {p : TraderLQParams}
    (hα : 0 < p.cAlpha) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T) {u : ℝ≥0} (hu : (u : ℝ) ≤ p.T) :
    (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) u,
        (-(traderEta p (s : ℝ) / p.cAlpha) * traderPhi p (s : ℝ)) *
          hW.itoIntegral (traderNoiseIntegrand p) s ω ∂nnvolume) =ᵐ[P]
      fun ω ↦ traderPhi p (u : ℝ) * hW.itoIntegral (traderNoiseIntegrand p) u ω - W u ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi := brownianIntegrable_traderNoiseIntegrand (ℱ := ℱ) (P := P) hα hg hT
  let w : ℝ≥0 → ℝ := fun s ↦ -(traderEta p (s : ℝ) / p.cAlpha) * traderPhi p (s : ℝ)
  have hw_cont : ContinuousOn w (Set.Icc (0 : ℝ≥0) u) := by
    intro s hs
    have hsT := (NNReal.coe_le_coe.mpr hs.2).trans hu
    have h1 :=
      (hasDerivAt_traderEta hα hg hsT).continuousAt.comp NNReal.continuous_coe.continuousAt
    have h2 :=
      (hasDerivAt_traderPhi hα hg hT hsT).continuousAt.comp NNReal.continuous_coe.continuousAt
    exact (((h1.div_const p.cAlpha).neg).mul h2).continuousWithinAt
  have hw_meas : AEStronglyMeasurable w (nnvolume.restrict (Set.Ioc 0 u)) :=
    (hw_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hw_bdd : ∃ C, ∀ s ∈ Set.Ioc (0 : ℝ≥0) u, |w s| ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
    exact ⟨C, fun s hs ↦ by simpa [Real.norm_eq_abs] using hC s (Set.Ioc_subset_Icc_self hs)⟩
  have hfub := hW.weighted_stochastic_fubini_Ioc_ae_eq hc hbi (zero_le : (0 : ℝ≥0) ≤ u)
    hw_meas hw_bdd
  have htail (r : ℝ≥0) (hr : r ∈ Set.Ioc (0 : ℝ≥0) u) :
      ∫ s in Set.Ioc r u, w s ∂nnvolume = traderPhi p (u : ℝ) - traderPhi p (r : ℝ) := by
    have hru := NNReal.coe_le_coe.mpr hr.2
    have hcont_real_Icc : ContinuousOn (fun s ↦ -(traderEta p s / p.cAlpha) * traderPhi p s)
        (Set.Icc (0 : ℝ) (u : ℝ)) := by
      intro s hs
      have hsT := hs.2.trans hu
      exact (((hasDerivAt_traderEta hα hg hsT).continuousAt.div_const p.cAlpha).neg.mul
        (hasDerivAt_traderPhi hα hg hT hsT).continuousAt).continuousWithinAt
    rw [show ∫ s in Set.Ioc r u, w s ∂nnvolume =
        ∫ s in (r : ℝ)..(u : ℝ), -(traderEta p s / p.cAlpha) * traderPhi p s from
      setIntegral_Ioc_nnvolume_eq_intervalIntegral_of_continuousOn hr.2 hcont_real_Icc]
    have hderiv : ∀ s ∈ Set.uIcc (r : ℝ) (u : ℝ),
        HasDerivAt (traderPhi p) (-(traderEta p s / p.cAlpha) * traderPhi p s) s := by
      intro s hs; rw [Set.uIcc_of_le hru] at hs
      exact hasDerivAt_traderPhi hα hg hT (hs.2.trans hu)
    have hint_ru : IntervalIntegrable (fun s ↦ -(traderEta p s / p.cAlpha) * traderPhi p s)
        volume (r : ℝ) (u : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hru]
      exact hcont_real_Icc.mono (Set.Icc_subset_Icc_left r.coe_nonneg)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ru).trans rfl
  let tailFn : ℝ≥0 → ℝ := fun r ↦ if r ∈ Set.Ioc (0 : ℝ≥0) u then
    ∫ s in Set.Ioc r u, w s ∂nnvolume else 0
  let K : ℝ≥0 → Ω → ℝ := fun r ω ↦ tailFn r * traderNoiseIntegrand p r ω
  let K' : ℝ≥0 → Ω → ℝ := fun r ω ↦
    if r ≤ u then traderPhi p (u : ℝ) * traderNoiseIntegrand p r ω - 1 else 0
  have hK_pred : IsStronglyPredictable ℱ K := by
    have h1 : IsStronglyPredictable ℱ
        (fun r (_ : Ω) ↦ if r ∈ Set.Ioc (0 : ℝ≥0) u then
          traderPhi p (u : ℝ) - traderPhi p (min (r : ℝ) p.T) else 0) :=
      (StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ continuous_const.sub (continuous_traderPhiClamped hα hg hT))).measurable
          |>.isStronglyPredictable_ite_zero measurableSet_Ioc
    have h2 : (fun r (_ : Ω) ↦ tailFn r) =
        fun r (_ : Ω) ↦ if r ∈ Set.Ioc (0 : ℝ≥0) u then
          traderPhi p (u : ℝ) - traderPhi p (min (r : ℝ) p.T) else 0 := by
      ext r ω; dsimp only [tailFn]
      by_cases hr : r ∈ Set.Ioc (0 : ℝ≥0) u
      · rw [ite_eq_left hr, ite_eq_left hr, htail r hr,
          min_eq_left ((NNReal.coe_le_coe.mpr hr.2).trans hu)]
      · simp [hr]
    have hK_eq : K = fun r ω ↦ (fun r' (_ : Ω) ↦ tailFn r') r ω * traderNoiseIntegrand p r ω := rfl
    rw [hK_eq, h2]
    exact h1.mul hbi.isStronglyPredictable
  have h1_bi : BrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hK'_bi : BrownianIntegrable ℱ P K' :=
    TauCeti.BrownianIntegrable.ite_le_const
      (TauCeti.BrownianIntegrable.sub (hbi.const_mul (traderPhi p (u : ℝ))) h1_bi) u
  have hK_eq_K' : ∀ S : ℝ≥0,
      Function.uncurry K' =ᵐ[(timeMeasure S).prod P] Function.uncurry K := by
    intro S
    have hae_S : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure S).prod P), p.1 ∈ Set.Ioc 0 S :=
      Measure.quasiMeasurePreserving_fst.ae (μa := (timeMeasure S).prod P)
        (by rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae_S] with ⟨r, ω⟩ hr
    by_cases hru : r ≤ u
    · have hrIoc : r ∈ Set.Ioc (0 : ℝ≥0) u := ⟨hr.1, hru⟩
      have hrT : (r : ℝ) ≤ p.T := (NNReal.coe_le_coe.mpr hru).trans hu
      have hphi_ne := (traderPhi_pos hα hg hT hrT).ne'
      change K' r _ = K r _
      simp only [K', K, tailFn, ite_eq_left hru, ite_eq_left hrIoc, htail r hrIoc,
        traderNoiseIntegrand_apply, ite_eq_left hrT]
      field_simp [hphi_ne]
    · have hrNot : r ∉ Set.Ioc (0 : ℝ≥0) u := fun h ↦ hru h.2
      change K' r _ = K r _
      simp [K', K, tailFn, hru]
  have hIK_indist := hW.itoIntegral_congr_indist hc hK'_bi hK_pred hK_eq_K'
  have hK'_eval : hW.itoIntegral K' u =ᵐ[P]
      fun ω ↦ traderPhi p (u : ℝ) * hW.itoIntegral (traderNoiseIntegrand p) u ω - W u ω := by
    have hstop := (hW.itoIntegral_indicator_Iic_indist hc
      (TauCeti.BrownianIntegrable.sub (hbi.const_mul (traderPhi p (u : ℝ))) h1_bi) u).ae_eq_eval u
    rw [min_self] at hstop
    have hsub := (hW.itoIntegral_sub_indist hc (hbi.const_mul (traderPhi p (u : ℝ)))
      h1_bi).ae_eq_eval u
    have hcm := (hW.itoIntegral_const_mul_indist hc hbi (traderPhi p (u : ℝ))).ae_eq_eval u
    have hc1 := (hW.itoIntegral_const_indist hc stronglyMeasurable_const
      (memLp_const 1)).ae_eq_eval u
    filter_upwards [hstop, hsub, hcm, hc1, hW.eval_zero_ae_eq_zero] with ω h1 h2 h3 h4 hW0
    have h1' : hW.itoIntegral K' u ω =
        hW.itoIntegral (traderPhi p (u : ℝ) • traderNoiseIntegrand p - 1) u ω := h1
    have h2' : hW.itoIntegral (traderPhi p (u : ℝ) • traderNoiseIntegrand p - 1) u ω =
        hW.itoIntegral (traderPhi p (u : ℝ) • traderNoiseIntegrand p) u ω -
          hW.itoIntegral 1 u ω := h2
    have h3' : hW.itoIntegral (traderPhi p (u : ℝ) • traderNoiseIntegrand p) u ω =
        traderPhi p (u : ℝ) * hW.itoIntegral (traderNoiseIntegrand p) u ω := h3
    have h4' : hW.itoIntegral 1 u ω = 1 * (W u ω - W 0 ω) := h4
    rw [h1', h2', h3', h4', hW0, sub_zero, one_mul]
  filter_upwards [hfub, hIK_indist.ae_eq_eval u, hK'_eval,
    hW.itoIntegral_zero_ae_eq hc hbi] with ω hfubω hKω hK'ω hI0
  have hKω' : hW.itoIntegral K' u ω = hW.itoIntegral K u ω := hKω
  have hI0' : hW.itoIntegral (traderNoiseIntegrand p) 0 ω = 0 := hI0
  have hstep := hfubω.trans (hKω'.symm.trans hK'ω)
  simpa only [w, hI0', sub_zero] using hstep

/-- **Forward SDE identity on `[0, T]`**: for every `t : ℝ≥0` with `t ≤ T`,
`X_t = X₀ - ∫₀ᵗ (1 / c_α) Y_s ds + σ W_t` almost surely. -/
theorem traderOptimalX_forward_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {p : TraderLQParams}
    (hα : 0 < p.cAlpha) (hX : 0 < p.cX) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T)
    (x₀ : ℝ) (X₀ : Ω → ℝ) {t : ℝ≥0} (ht : (t : ℝ) ≤ p.T) :
    traderOptimalX hW p x₀ X₀ t =ᵐ[P] fun ω ↦
      X₀ ω + (∫ s in Set.Ioc (0 : ℝ≥0) t,
        (-(1 / p.cAlpha) * traderOptimalY hW p x₀ X₀ s ω) ∂nnvolume) + p.σ * W t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi := brownianIntegrable_traderNoiseIntegrand (ℱ := ℱ) (P := P) hα hg hT
  have hmx_int : ∫ s in (0 : ℝ)..(t : ℝ), -(1 / p.cAlpha) * traderMeanY p x₀ s =
      traderMeanX p x₀ (t : ℝ) - x₀ := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) (t : ℝ),
        HasDerivAt (traderMeanX p x₀) (-(1 / p.cAlpha) * traderMeanY p x₀ s) s := by
      intro s hs; rw [Set.uIcc_of_le t.coe_nonneg] at hs
      exact hasDerivAt_traderMeanX hα hX hg hT x₀ (hs.2.trans ht)
    have hcont : ContinuousOn (fun s ↦ -(1 / p.cAlpha) * traderMeanY p x₀ s)
        (Set.uIcc (0 : ℝ) (t : ℝ)) := by
      rw [Set.uIcc_of_le t.coe_nonneg]
      intro s hs
      exact continuousWithinAt_const.mul
        (hasDerivAt_traderMeanY hα hX hg hT x₀ (hs.2.trans ht)).continuousAt.continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable,
      traderMeanX_zero]
  have hphi_int : ∫ s in (0 : ℝ)..(t : ℝ), -(traderEta p s / p.cAlpha) * traderPhi p s =
      traderPhi p (t : ℝ) - 1 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) (t : ℝ),
        HasDerivAt (traderPhi p) (-(traderEta p s / p.cAlpha) * traderPhi p s) s := by
      intro s hs; rw [Set.uIcc_of_le t.coe_nonneg] at hs
      exact hasDerivAt_traderPhi hα hg hT (hs.2.trans ht)
    have hcont : ContinuousOn (fun s ↦ -(traderEta p s / p.cAlpha) * traderPhi p s)
        (Set.uIcc (0 : ℝ) (t : ℝ)) := by
      rw [Set.uIcc_of_le t.coe_nonneg]
      intro s hs
      have hsT := hs.2.trans ht
      exact (((hasDerivAt_traderEta hα hg hsT).continuousAt.div_const p.cAlpha).neg.mul
        (hasDerivAt_traderPhi hα hg hT hsT).continuousAt).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable,
      traderPhi_zero hα hg hT]
  have hnn_eq (f : ℝ → ℝ) :
      ∫ s in Set.Ioc (0 : ℝ≥0) t, f (s : ℝ) ∂nnvolume = ∫ s in (0 : ℝ)..(t : ℝ), f s := by
    rw [nnvolume_def, ← timeMeasure_def, integral_timeMeasure_eq_setIntegral,
      ← intervalIntegral.integral_of_le t.coe_nonneg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [Set.uIoc_of_le t.coe_nonneg] at hs
    rw [Real.coe_toNNReal s hs.1.le]
  have hcont_mx : ContinuousOn (fun s : ℝ≥0 ↦ -(1 / p.cAlpha) * traderMeanY p x₀ (s : ℝ))
      (Set.Icc 0 t) := by
    intro s hs
    exact continuousWithinAt_const.mul
      ((hasDerivAt_traderMeanY hα hX hg hT x₀
        ((NNReal.coe_le_coe.mpr hs.2).trans ht)).continuousAt.comp
        NNReal.continuous_coe.continuousAt).continuousWithinAt
  have hcont_phi : ContinuousOn
      (fun s : ℝ≥0 ↦ -(traderEta p (s : ℝ) / p.cAlpha) * traderPhi p (s : ℝ)) (Set.Icc 0 t) := by
    intro s hs
    have hsT := (NNReal.coe_le_coe.mpr hs.2).trans ht
    exact (((hasDerivAt_traderEta hα hg hsT).continuousAt.comp
        NNReal.continuous_coe.continuousAt).div_const p.cAlpha).neg.mul
      ((hasDerivAt_traderPhi hα hg hT hsT).continuousAt.comp
        NNReal.continuous_coe.continuousAt) |>.continuousWithinAt
  filter_upwards [integral_Ioc_eta_phi_itoIntegral_ae_eq hW hc hα hg hT ht,
    hW.ae_continuous_itoIntegral hc hbi] with ω hfubω hcIω
  have hI_int1 :=
    (hcont_mx.integrableOn_compact isCompact_Icc (μ := nnvolume)).mono_set Set.Ioc_subset_Icc_self
  have hI_int2 : IntegrableOn (fun s : ℝ≥0 ↦
      (-(traderEta p (s : ℝ) / p.cAlpha) * traderPhi p (s : ℝ)) * (X₀ ω - x₀))
      (Set.Ioc 0 t) nnvolume :=
    ((hcont_phi.mul (continuousOn_const (c := X₀ ω - x₀))).integrableOn_compact isCompact_Icc
      (μ := nnvolume)).mono_set Set.Ioc_subset_Icc_self
  have hI_int3 : IntegrableOn (fun s : ℝ≥0 ↦
      p.σ * ((-(traderEta p (s : ℝ) / p.cAlpha) * traderPhi p (s : ℝ)) *
        hW.itoIntegral (traderNoiseIntegrand p) s ω))
      (Set.Ioc 0 t) nnvolume :=
    (((continuousOn_const (c := p.σ)).mul (hcont_phi.mul hcIω.continuousOn)).integrableOn_compact
      isCompact_Icc (μ := nnvolume)).mono_set Set.Ioc_subset_Icc_self
  have hsplit : ∀ s ∈ Set.Ioc (0 : ℝ≥0) t,
      -(1 / p.cAlpha) * traderOptimalY hW p x₀ X₀ s ω =
        (-(1 / p.cAlpha) * traderMeanY p x₀ (s : ℝ) +
          (-(traderEta p (s : ℝ) / p.cAlpha) * traderPhi p (s : ℝ)) * (X₀ ω - x₀)) +
        p.σ * ((-(traderEta p (s : ℝ) / p.cAlpha) * traderPhi p (s : ℝ)) *
          hW.itoIntegral (traderNoiseIntegrand p) s ω) := fun s hs ↦ by
    have hsT := (NNReal.coe_le_coe.mpr hs.2).trans ht
    rw [traderOptimalY_apply, traderOptimalX_eq_mean_add_centered hα hX hg hT x₀ X₀ s ω,
      traderClampTime_of_le hsT, traderPhiClamped_def, traderClampTime_of_le hsT,
      traderPsi_def, traderMeanY_def]; ring
  have hI_int12 : IntegrableOn (fun s : ℝ≥0 ↦
      -(1 / p.cAlpha) * traderMeanY p x₀ (s : ℝ) +
        -(traderEta p (s : ℝ) / p.cAlpha) * traderPhi p (s : ℝ) * (X₀ ω - x₀))
      (Set.Ioc 0 t) nnvolume := hI_int1.add hI_int2
  change traderOptimalX hW p x₀ X₀ t ω =
    X₀ ω + (∫ s in Set.Ioc (0 : ℝ≥0) t,
      (-(1 / p.cAlpha) * traderOptimalY hW p x₀ X₀ s ω) ∂nnvolume) + p.σ * W t ω
  rw [setIntegral_congr_fun measurableSet_Ioc hsplit,
    integral_add hI_int12 hI_int3, integral_add hI_int1 hI_int2,
    hnn_eq (fun s ↦ -(1 / p.cAlpha) * traderMeanY p x₀ s), hmx_int,
    integral_mul_const, integral_const_mul,
    hnn_eq (fun s ↦ -(traderEta p s / p.cAlpha) * traderPhi p s), hphi_int,
    hfubω, traderOptimalX_eq_mean_add_centered hα hX hg hT x₀ X₀ t ω,
    traderClampTime_of_le ht, traderPhiClamped_def, traderClampTime_of_le ht]; ring

private lemma brownianIntegrable_traderOptimalDrift (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {p : TraderLQParams}
    (hα : 0 < p.cAlpha) (hX : 0 < p.cX) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T)
    (x₀ : ℝ) {X₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀₂ : MemLp X₀ 2 P) :
    BrownianIntegrable ℱ P (traderOptimalDrift hW p x₀ X₀) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi := brownianIntegrable_traderNoiseIntegrand (ℱ := ℱ) (P := P) hα hg hT
  have hX_pred : IsStronglyPredictable ℱ (traderOptimalX hW p x₀ X₀) := by
    have hphi_pred : IsStronglyPredictable ℱ (fun t (_ : Ω) ↦ traderPhiClamped p t) :=
      StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_traderPhiClamped hα hg hT)
    have hX0_pred : IsStronglyPredictable ℱ (fun (_ : ℝ≥0) ω ↦ X₀ ω) :=
      ((locallyBrownianIntegrable_const_iff (P := P)).mpr hX₀).isStronglyPredictable
    have hdet_cont : Continuous (fun t : ℝ≥0 ↦ traderPhiClamped p t *
        ∫ s in (0 : ℝ)..(traderClampTime p t), traderPsi p x₀ s / (p.cAlpha * traderPhi p s)) :=
      (continuous_traderPhiClamped hα hg hT).mul
        ((continuousOn_primitive_Icc hT
          (continuousOn_traderPsi_div_phi hα hX hg hT x₀)).comp_continuous
          (NNReal.continuous_coe.min continuous_const)
          fun t ↦ ⟨le_min t.coe_nonneg hT, min_le_right _ _⟩)
    exact ((hphi_pred.mul hX0_pred).sub (StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hdet_cont))).add
      ((hphi_pred.const_mul p.σ).mul (hW.isStronglyPredictable_itoIntegral hc hbi))
  have heta_cont : Continuous (fun t : ℝ≥0 ↦ traderEta p (traderClampTime p t)) :=
    ContinuousOn.comp_continuous (g := traderEta p) (s := Set.Iic p.T)
      (fun _ hs ↦ (hasDerivAt_traderEta hα hg hs).continuousAt.continuousWithinAt)
      (NNReal.continuous_coe.min continuous_const) fun _ ↦ min_le_right _ _
  have hpsi_cont : Continuous (fun t : ℝ≥0 ↦ traderPsi p x₀ (traderClampTime p t)) :=
    ContinuousOn.comp_continuous (g := traderPsi p x₀) (s := Set.Icc 0 p.T)
      (fun _ hs ↦ (hasDerivAt_traderPsi hα hX hg hT x₀ hs.2).continuousAt.continuousWithinAt)
      (NNReal.continuous_coe.min continuous_const) fun t ↦
        ⟨le_min t.coe_nonneg hT, min_le_right _ _⟩
  have hY_pred : IsStronglyPredictable ℱ (traderOptimalY hW p x₀ X₀) :=
    ((StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ heta_cont)).mul hX_pred).add
      (StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hpsi_cont))
  have hdrift_pred : IsStronglyPredictable ℱ (traderOptimalDrift hW p x₀ X₀) :=
    (hY_pred.const_mul (-(1 / p.cAlpha))).measurable.isStronglyPredictable_ite_zero
      (measurableSet_le NNReal.continuous_coe.measurable measurable_const)
  refine ⟨hdrift_pred, fun S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have hSM_lp := hW.memLp_sSup_abs_itoIntegral hc hbi S
  obtain ⟨Cφ, hCφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_traderPhiClamped hα hg hT).continuousOn (s := Set.Icc (0 : ℝ≥0) S)
  obtain ⟨Cη, hCη⟩ := isCompact_Icc.exists_bound_of_continuousOn
    heta_cont.continuousOn (s := Set.Icc (0 : ℝ≥0) S)
  obtain ⟨Cψ, hCψ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hpsi_cont.continuousOn (s := Set.Icc (0 : ℝ≥0) S)
  have hmx_cont : Continuous (fun t : ℝ≥0 ↦ traderMeanX p x₀ (traderClampTime p t)) :=
    ContinuousOn.comp_continuous (g := traderMeanX p x₀) (s := Set.Icc 0 p.T)
      (fun _ hs ↦ (hasDerivAt_traderMeanX hα hX hg hT x₀ hs.2).continuousAt.continuousWithinAt)
      (NNReal.continuous_coe.min continuous_const) fun t ↦
        ⟨le_min t.coe_nonneg hT, min_le_right _ _⟩
  obtain ⟨Cm, hCm⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hmx_cont.continuousOn (s := Set.Icc (0 : ℝ≥0) S)
  let Bφ := max Cφ 0; let Bη := max Cη 0; let Bψ := max Cψ 0; let Bm := max Cm 0
  let env : Ω → ℝ := fun ω ↦ |1 / p.cAlpha| * (Bη * (Bm + Bφ * (|X₀ ω| + |x₀|) +
    |p.σ| * Bφ * sSup ((fun s ↦
      |hW.itoIntegral (traderNoiseIntegrand p) s ω|) '' Set.Icc 0 S)) + Bψ)
  have henv_lp : MemLp env 2 P := by
    have hX0_abs : MemLp (fun ω ↦ |X₀ ω|) 2 P := by simpa only [Real.norm_eq_abs] using hX₀₂.norm
    exact (((((memLp_const Bm).add ((hX0_abs.add (memLp_const |x₀|)).const_mul Bφ)).add
      (hSM_lp.const_mul (|p.σ| * Bφ))).const_mul Bη).add (memLp_const Bψ)).const_mul |1 / p.cAlpha|
  refine (henv_lp.comp_snd (timeMeasure S)).mono
    (hdrift_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
  have hae_le : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure S).prod P), p.1 ≤ S :=
    Measure.quasiMeasurePreserving_fst.ae (μa := (timeMeasure S).prod P)
      (by rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.2)
  filter_upwards [hae_le, Measure.quasiMeasurePreserving_snd.ae
      (hW.ae_continuous_itoIntegral hc hbi)] with ⟨s, ω⟩ hsS hcIω
  have henv_nn : 0 ≤ env ω := by
    have hSnn : 0 ≤ sSup ((fun r ↦
        |hW.itoIntegral (traderNoiseIntegrand p) r ω|) '' Set.Icc 0 S) :=
      (abs_nonneg _).trans (le_csSup (isCompact_Icc.image hcIω.abs).bddAbove
        ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    have hBφ : 0 ≤ Bφ := le_max_right _ _; have hBη : 0 ≤ Bη := le_max_right _ _
    have hBψ : 0 ≤ Bψ := le_max_right _ _; have hBm : 0 ≤ Bm := le_max_right _ _
    dsimp only [env]; positivity
  change ‖traderOptimalDrift hW p x₀ X₀ s ω‖ ≤ ‖env ω‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg henv_nn, traderOptimalDrift_apply]
  by_cases hsT : (s : ℝ) ≤ p.T
  · rw [ite_eq_left hsT, traderOptimalControl_apply, abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [traderOptimalY_apply]
    have hηs : |traderEta p (traderClampTime p s)| ≤ Bη :=
      (by simpa [Real.norm_eq_abs] using hCη s ⟨zero_le, hsS⟩ : _ ≤ Cη).trans (le_max_left _ _)
    have hψs : |traderPsi p x₀ (traderClampTime p s)| ≤ Bψ :=
      (by simpa [Real.norm_eq_abs] using hCψ s ⟨zero_le, hsS⟩ : _ ≤ Cψ).trans (le_max_left _ _)
    have hφs : |traderPhiClamped p s| ≤ Bφ :=
      (by simpa [Real.norm_eq_abs] using hCφ s ⟨zero_le, hsS⟩ : _ ≤ Cφ).trans (le_max_left _ _)
    have hms : |traderMeanX p x₀ (traderClampTime p s)| ≤ Bm :=
      (by simpa [Real.norm_eq_abs] using hCm s ⟨zero_le, hsS⟩ : _ ≤ Cm).trans (le_max_left _ _)
    have hIs : |hW.itoIntegral (traderNoiseIntegrand p) s ω| ≤
        sSup ((fun r ↦ |hW.itoIntegral (traderNoiseIntegrand p) r ω|) '' Set.Icc 0 S) :=
      le_csSup (isCompact_Icc.image hcIω.abs).bddAbove ⟨s, ⟨zero_le, hsS⟩, rfl⟩
    have hXs : |traderOptimalX hW p x₀ X₀ s ω| ≤ Bm + Bφ * (|X₀ ω| + |x₀|) + |p.σ| * Bφ *
        sSup ((fun r ↦ |hW.itoIntegral (traderNoiseIntegrand p) r ω|) '' Set.Icc 0 S) := by
      rw [traderOptimalX_eq_mean_add_centered hα hX hg hT x₀ X₀ s ω]
      have htri1 := abs_add_le
        (traderMeanX p x₀ (traderClampTime p s) + traderPhiClamped p s * (X₀ ω - x₀))
        (p.σ * traderPhiClamped p s * hW.itoIntegral (traderNoiseIntegrand p) s ω)
      have htri2 := abs_add_le
        (traderMeanX p x₀ (traderClampTime p s)) (traderPhiClamped p s * (X₀ ω - x₀))
      have h1 : |traderPhiClamped p s * (X₀ ω - x₀)| ≤ Bφ * (|X₀ ω| + |x₀|) := by
        rw [abs_mul]; exact mul_le_mul hφs (abs_sub (X₀ ω) x₀) (abs_nonneg _) (le_max_right _ _)
      have h2 : |p.σ * traderPhiClamped p s * hW.itoIntegral (traderNoiseIntegrand p) s ω| ≤
          |p.σ| * Bφ *
            sSup ((fun r ↦ |hW.itoIntegral (traderNoiseIntegrand p) r ω|) '' Set.Icc 0 S) := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hφs (abs_nonneg _)) hIs (abs_nonneg _)
          (mul_nonneg (abs_nonneg _) (le_max_right _ _))
      linarith
    have h1 := abs_add_le (traderEta p (traderClampTime p s) * traderOptimalX hW p x₀ X₀ s ω)
      (traderPsi p x₀ (traderClampTime p s))
    have h2 : |traderEta p (traderClampTime p s) * traderOptimalX hW p x₀ X₀ s ω| ≤
        Bη * (Bm + Bφ * (|X₀ ω| + |x₀|) + |p.σ| * Bφ *
          sSup ((fun r ↦ |hW.itoIntegral (traderNoiseIntegrand p) r ω|) '' Set.Icc 0 S)) := by
      rw [abs_mul]; exact mul_le_mul hηs hXs (abs_nonneg _) (le_max_right _ _)
    linarith
  · rw [ite_eq_right (fun h ↦ absurd h hsT), abs_zero]; exact henv_nn

/-- **Genuine `IsBrownianItoProcess` realization** of the optimal state process `traderOptimalX`
with horizon-clamped drift `traderOptimalDrift` and horizon-clamped diffusion
`traderOptimalDiffusion`. -/
theorem isBrownianItoProcess_traderOptimalX (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {p : TraderLQParams}
    (hα : 0 < p.cAlpha) (hX : 0 < p.cX) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T)
    (x₀ : ℝ) {X₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀₂ : MemLp X₀ 2 P) :
    IsBrownianItoProcess hW X₀ (traderOptimalDrift hW p x₀ X₀) (traderOptimalDiffusion p)
      (traderOptimalX hW p x₀ X₀) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [isBrownianItoProcess_iff]
  refine ⟨hX₀, hX₀₂, brownianIntegrable_traderOptimalDrift hW hc hα hX hg hT x₀ hX₀ hX₀₂,
    brownianIntegrable_traderOptimalDiffusion (ℱ := ℱ) (P := P) p,
    stronglyAdapted_traderOptimalX hW hc hα hg hT x₀ hX₀,
    ae_continuous_traderOptimalX hW hc hα hX hg hT x₀ X₀, fun t ↦ ?_⟩
  let u : ℝ≥0 := min t p.T.toNNReal
  have huT : (u : ℝ) ≤ p.T := (NNReal.coe_le_coe.mpr (min_le_right _ _)).trans_eq
    (Real.coe_toNNReal p.T hT)
  have hclamp_eq : traderClampTime p t = (u : ℝ) := by
    rw [traderClampTime_def]; simp only [u, NNReal.coe_min, Real.coe_toNNReal p.T hT]
  have hXt_eq_Xu : traderOptimalX hW p x₀ X₀ t =ᵐ[P] traderOptimalX hW p x₀ X₀ u := by
    filter_upwards [itoIntegral_traderNoise_const_after_T hW hc hα hg hT t] with ω hIω
    rw [traderOptimalX_apply, traderOptimalX_apply, traderPhiClamped_def, traderPhiClamped_def,
      hclamp_eq, traderClampTime_of_le huT, hIω]
  have hdrift_eq (ω : Ω) : ∫ s, traderOptimalDrift hW p x₀ X₀ s ω ∂(timeMeasure t) =
      ∫ s in Set.Ioc (0 : ℝ≥0) u, (-(1 / p.cAlpha) * traderOptimalY hW p x₀ X₀ s ω) ∂nnvolume := by
    rw [timeMeasure_def, ← nnvolume_def,
      show (fun s : ℝ≥0 ↦ traderOptimalDrift hW p x₀ X₀ s ω) = (Set.Iic p.T.toNNReal).indicator
        (fun s ↦ -(1 / p.cAlpha) * traderOptimalY hW p x₀ X₀ s ω) by
        ext s; rw [traderOptimalDrift_apply, traderOptimalControl_apply]
        have hiff : s ≤ p.T.toNNReal ↔ (s : ℝ) ≤ p.T := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal p.T hT]
        by_cases hs : (s : ℝ) ≤ p.T <;> simp [hiff, hs],
      setIntegral_indicator measurableSet_Iic]
    congr 2; ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, u, le_min_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h1.2, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
  have hdiff_eq : hW.itoIntegral (traderOptimalDiffusion p) t =ᵐ[P] fun ω ↦ p.σ * W u ω := by
    have h1_bi : BrownianIntegrable ℱ P (fun _ (_ : Ω) ↦ p.σ) :=
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const p.σ⟩
    have heq_fn : traderOptimalDiffusion (Ω := Ω) p =
        fun s ω ↦ if s ≤ p.T.toNNReal then p.σ else 0 := by
      ext s ω; rw [traderOptimalDiffusion_apply]
      have hiff : s ≤ p.T.toNNReal ↔ (s : ℝ) ≤ p.T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal p.T hT]
      by_cases hs : (s : ℝ) ≤ p.T
      · rw [ite_eq_left hs, ite_eq_left (hiff.mpr hs)]
      · rw [ite_eq_right hs, ite_eq_right (mt hiff.mp hs)]
    rw [heq_fn]
    filter_upwards [(hW.itoIntegral_indicator_Iic_indist hc h1_bi p.T.toNNReal).ae_eq_eval t,
      (hW.itoIntegral_const_indist hc stronglyMeasurable_const (memLp_const p.σ)).ae_eq_eval u,
      hW.eval_zero_ae_eq_zero] with ω h1 h2 hW0
    have h1' : hW.itoIntegral (fun s _ ↦ if s ≤ p.T.toNNReal then p.σ else 0) t ω =
        hW.itoIntegral (fun _ _ ↦ p.σ) u ω := h1
    have h2' : hW.itoIntegral (fun _ _ ↦ p.σ) u ω = p.σ * (W u ω - W 0 ω) := h2
    rw [h1', h2', hW0, sub_zero]
  filter_upwards [hXt_eq_Xu, traderOptimalX_forward_ae_eq hW hc hα hX hg hT x₀ X₀ huT, hdiff_eq]
    with ω hXu hfwd hdiff
  rw [hXu, hfwd, hdrift_eq ω, hdiff]

/-- **Backward SDE terminal condition**: `Y_T = c_g X_T` identically (and hence a.s.). -/
theorem traderOptimalY_terminal_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    {p : TraderLQParams} (hα : 0 < p.cAlpha) (hX : 0 < p.cX) (hT : 0 ≤ p.T)
    (x₀ : ℝ) (X₀ : Ω → ℝ) :
    traderOptimalY hW p x₀ X₀ p.T.toNNReal =ᵐ[P]
      fun ω ↦ p.cG * traderOptimalX hW p x₀ X₀ p.T.toNNReal ω := by
  refine .of_forall fun ω ↦ ?_
  have hcl : traderClampTime p p.T.toNNReal = p.T := by
    rw [traderClampTime_def, Real.coe_toNNReal p.T hT, min_self]
  rw [traderOptimalY_apply, hcl, traderEta_terminal hα, traderPsi_terminal hα hX x₀, add_zero]

private lemma traderEta_mul_traderPhi_const {p : TraderLQParams} (hα : 0 < p.cAlpha)
    (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T) {t : ℝ} (ht : t ≤ p.T) :
    traderEta p t * traderPhi p t = (p.cAlpha * p.cG) / (p.cAlpha + p.cG * p.T) := by
  rw [traderEta_def, traderPhi_def]
  have hden_ne := (traderEta_denom_pos hα hg ht).ne'
  have hden0_ne : p.cAlpha + p.cG * p.T ≠ 0 := by
    simpa only [sub_zero] using (traderEta_denom_pos hα hg hT).ne'
  field_simp [hden_ne, hden0_ne]

/-- **Backward SDE identity on `[0, T]`**: for every `t : ℝ≥0` with `t ≤ T`,
`Y_t = Y_0 - ∫₀ᵗ ((c_h / c_α) E[Y_s] + c_X E[X_s]) ds + ∫₀ᵗ (σ η(s)) dW_s` almost surely. -/
theorem traderOptimalY_backward_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {p : TraderLQParams}
    (hα : 0 < p.cAlpha) (hX : 0 < p.cX) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T)
    (x₀ : ℝ) (X₀ : Ω → ℝ) {t : ℝ≥0} (ht : (t : ℝ) ≤ p.T) :
    traderOptimalY hW p x₀ X₀ t =ᵐ[P] fun ω ↦
      traderOptimalY hW p x₀ X₀ 0 ω -
        (∫ s in (0 : ℝ)..(t : ℝ),
          ((p.cH / p.cAlpha) * traderMeanY p x₀ s + p.cX * traderMeanX p x₀ s)) +
        hW.itoIntegral (traderOptimalZ p) t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi := brownianIntegrable_traderNoiseIntegrand (ℱ := ℱ) (P := P) hα hg hT
  let c : ℝ := (p.cAlpha * p.cG) / (p.cAlpha + p.cG * p.T)
  have hZ_eq : traderOptimalZ (Ω := Ω) p = fun s ω ↦ (p.σ * c) * traderNoiseIntegrand p s ω := by
    ext s ω; rw [traderOptimalZ_apply, traderNoiseIntegrand_apply]
    by_cases hs : (s : ℝ) ≤ p.T
    · rw [ite_eq_left hs, ite_eq_left hs]
      have hconst := traderEta_mul_traderPhi_const hα hg hT hs
      have hphi_ne := (traderPhi_pos hα hg hT hs).ne'
      have hη : traderEta p (s : ℝ) = c * (traderPhi p (s : ℝ))⁻¹ := by
        dsimp only [c]; rw [← hconst, mul_inv_cancel_right₀ hphi_ne]
      rw [hη]; ring
    · rw [ite_eq_right hs, ite_eq_right hs, mul_zero]
  have hIZ_eq : hW.itoIntegral (traderOptimalZ p) t =ᵐ[P]
      fun ω ↦ (p.σ * c) * hW.itoIntegral (traderNoiseIntegrand p) t ω := by
    rw [hZ_eq]; exact (hW.itoIntegral_const_mul_indist hc hbi (p.σ * c)).ae_eq_eval t
  have hmy_int : ∫ s in (0 : ℝ)..(t : ℝ),
      ((p.cH / p.cAlpha) * traderMeanY p x₀ s + p.cX * traderMeanX p x₀ s) =
      traderMeanY p x₀ 0 - traderMeanY p x₀ (t : ℝ) := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) (t : ℝ),
        HasDerivAt (fun r ↦ -traderMeanY p x₀ r)
          ((p.cH / p.cAlpha) * traderMeanY p x₀ s + p.cX * traderMeanX p x₀ s) s := by
      intro s hs; rw [Set.uIcc_of_le t.coe_nonneg] at hs
      exact (hasDerivAt_traderMeanY hα hX hg hT x₀ (hs.2.trans ht)).neg.congr_deriv (by ring)
    have hcont : ContinuousOn (fun s ↦
        (p.cH / p.cAlpha) * traderMeanY p x₀ s + p.cX * traderMeanX p x₀ s)
        (Set.uIcc (0 : ℝ) (t : ℝ)) := by
      rw [Set.uIcc_of_le t.coe_nonneg]
      intro s hs
      have hsT := hs.2.trans ht
      exact (continuousWithinAt_const.mul
        (hasDerivAt_traderMeanY hα hX hg hT x₀ hsT).continuousAt.continuousWithinAt).add
        (continuousWithinAt_const.mul
          (hasDerivAt_traderMeanX hα hX hg hT x₀ hsT).continuousAt.continuousWithinAt)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
    linarith
  filter_upwards [hIZ_eq, hW.itoIntegral_zero_ae_eq hc hbi] with ω hIZω hI0
  have hI0' : hW.itoIntegral (traderNoiseIntegrand p) 0 ω = 0 := hI0
  have hcl0 : traderClampTime p 0 = 0 := by
    rw [traderClampTime_def, NNReal.coe_zero, min_eq_left hT]
  have hY0 : traderOptimalY hW p x₀ X₀ 0 ω = traderMeanY p x₀ 0 + c * (X₀ ω - x₀) := by
    rw [traderOptimalY_apply, traderOptimalX_eq_mean_add_centered hα hX hg hT x₀ X₀ 0 ω,
      hcl0, traderPhiClamped_def, hcl0, traderPhi_zero hα hg hT, hI0', mul_zero, add_zero,
      traderPsi_def, traderMeanY_def, show traderEta p 0 = c by simp [traderEta_def, c]]
    ring
  have hYt : traderOptimalY hW p x₀ X₀ t ω =
      traderMeanY p x₀ (t : ℝ) + c * (X₀ ω - x₀) +
        (p.σ * c) * hW.itoIntegral (traderNoiseIntegrand p) t ω := by
    rw [traderOptimalY_apply, traderOptimalX_eq_mean_add_centered hα hX hg hT x₀ X₀ t ω,
      traderClampTime_of_le ht, traderPhiClamped_def, traderClampTime_of_le ht,
      traderPsi_def, traderMeanY_def]
    have hηφ := traderEta_mul_traderPhi_const hα hg hT ht
    calc traderEta p (t : ℝ) *
            (traderMeanX p x₀ (t : ℝ) + traderPhi p (t : ℝ) * (X₀ ω - x₀) +
              p.σ * traderPhi p (t : ℝ) * hW.itoIntegral (traderNoiseIntegrand p) t ω) +
          (traderEtaBar p (t : ℝ) - traderEta p (t : ℝ)) * traderMeanX p x₀ (t : ℝ)
        = traderEtaBar p (t : ℝ) * traderMeanX p x₀ (t : ℝ) +
            (traderEta p (t : ℝ) * traderPhi p (t : ℝ)) * (X₀ ω - x₀) +
            p.σ * (traderEta p (t : ℝ) * traderPhi p (t : ℝ)) *
              hW.itoIntegral (traderNoiseIntegrand p) t ω := by ring
      _ = traderEtaBar p (t : ℝ) * traderMeanX p x₀ (t : ℝ) + c * (X₀ ω - x₀) +
            (p.σ * c) * hW.itoIntegral (traderNoiseIntegrand p) t ω := by rw [hηφ]
  rw [hYt, hY0, hmy_int, hIZω]; ring

/-- **Exact variance formula** for the optimal inventory state `traderOptimalX`:
if `X₀` is `ℱ 0`-measurable and in `L²(P)` with mean `x₀` and variance `σ₀²`, then for every
`t : ℝ≥0` with `t ≤ T`,
`Var[X_t; P] = σ₀² exp(-(2 / c_α) ∫₀ᵗ η(s) ds) + σ² ∫₀ᵗ exp(-(2 / c_α) ∫_sᵗ η(u) du) ds`. -/
theorem variance_traderOptimalX (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {p : TraderLQParams}
    (hα : 0 < p.cAlpha) (hX : 0 < p.cX) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T)
    {x₀ σ₀Sq : ℝ} {X₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀₂ : MemLp X₀ 2 P)
    (hX₀_mean : ∫ ω, X₀ ω ∂P = x₀) (hX₀_var : variance X₀ P = σ₀Sq)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ p.T) :
    variance (traderOptimalX hW p x₀ X₀ t) P =
      σ₀Sq * Real.exp (-(2 / p.cAlpha) * ∫ s in (0 : ℝ)..(t : ℝ), traderEta p s) +
        p.σ ^ 2 * ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (-(2 / p.cAlpha) * ∫ u in s..(t : ℝ), traderEta p u) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi := brownianIntegrable_traderNoiseIntegrand (ℱ := ℱ) (P := P) hα hg hT
  have hXt_lp := memLp_traderOptimalX hW hc hα hg hT x₀ hX₀₂ t
  have hmean := integral_traderOptimalX hW hc hα hX hg hT hX₀₂ hX₀_mean ht
  rw [variance_eq_integral hXt_lp.aemeasurable, hmean]
  let A : Ω → ℝ := fun ω ↦ traderPhi p (t : ℝ) * (X₀ ω - x₀)
  let B : Ω → ℝ := fun ω ↦ p.σ * traderPhi p (t : ℝ) *
    hW.itoIntegral (traderNoiseIntegrand p) t ω
  have hA_lp : MemLp A 2 P := (hX₀₂.sub (memLp_const x₀)).const_mul _
  have hB_lp : MemLp B 2 P := (hW.memLp_itoIntegral hc hbi t).const_mul _
  have hcentered (ω : Ω) :
      traderOptimalX hW p x₀ X₀ t ω - traderMeanX p x₀ (t : ℝ) = A ω + B ω := by
    rw [traderOptimalX_eq_mean_add_centered hα hX hg hT x₀ X₀ t ω, traderClampTime_of_le ht,
      traderPhiClamped_def, traderClampTime_of_le ht]
    dsimp only [A, B]; ring
  simp_rw [hcentered]
  have hsq_expand : (fun ω ↦ (A ω + B ω) ^ 2) =
      fun ω ↦ (A ω ^ 2 + 2 * (A ω * B ω)) + B ω ^ 2 := by ext ω; ring
  rw [hsq_expand,
    integral_add (f := fun ω ↦ A ω ^ 2 + 2 * (A ω * B ω)) (g := fun ω ↦ B ω ^ 2)
      (hA_lp.integrable_sq.add ((hA_lp.integrable_mul hB_lp).const_mul 2))
      hB_lp.integrable_sq,
    integral_add (f := fun ω ↦ A ω ^ 2) (g := fun ω ↦ 2 * (A ω * B ω))
      hA_lp.integrable_sq ((hA_lp.integrable_mul hB_lp).const_mul 2),
    integral_const_mul]
  have hcross : ∫ ω, A ω * B ω ∂P = 0 := by
    have hM := hW.martingale_itoIntegral hc hbi
    let ξ : Ω → ℝ := fun ω ↦ X₀ ω - x₀
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ 0)
      (show StronglyMeasurable[ℱ 0] ξ from hX₀.sub stronglyMeasurable_const)
      ((hX₀₂.sub (memLp_const x₀)).integrable_mul (hW.memLp_itoIntegral hc hbi t))
      (hM.integrable t)
    have horth : ∫ ω, ξ ω * hW.itoIntegral (traderNoiseIntegrand p) t ω ∂P = 0 := by
      refine ((integral_condExp (ℱ.le 0)).symm.trans (integral_congr_ae ?_)).trans
        (integral_zero _ _)
      filter_upwards [hpull, (hM.condExp_ae_eq (zero_le : (0 : ℝ≥0) ≤ t)).trans
        (hW.itoIntegral_zero_ae_eq hc hbi)] with ω hp hz
      change P[ξ * hW.itoIntegral (traderNoiseIntegrand p) t | ℱ 0] ω = 0
      rw [hp, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]
    have hAB : (fun ω ↦ A ω * B ω) =
        fun ω ↦ (p.σ * (traderPhi p (t : ℝ)) ^ 2) *
          (ξ ω * hW.itoIntegral (traderNoiseIntegrand p) t ω) := by
      ext ω; dsimp only [A, B, ξ]; ring
    rw [hAB, integral_const_mul, horth, mul_zero]
  have hterm1 : ∫ ω, A ω ^ 2 ∂P =
      σ₀Sq * Real.exp (-(2 / p.cAlpha) * ∫ s in (0 : ℝ)..(t : ℝ), traderEta p s) := by
    have hA2 : (fun ω ↦ A ω ^ 2) = fun ω ↦ (traderPhi p (t : ℝ)) ^ 2 * (X₀ ω - x₀) ^ 2 := by
      ext ω; dsimp only [A]; ring
    rw [hA2, integral_const_mul,
      show ∫ ω, (X₀ ω - x₀) ^ 2 ∂P = σ₀Sq by
        rw [← hX₀_var, variance_eq_integral hX₀₂.aemeasurable, hX₀_mean]]
    have hphi_exp : traderPhi p (t : ℝ) =
        Real.exp (-(1 / p.cAlpha) * ∫ u in (0 : ℝ)..(t : ℝ), traderEta p u) := by
      have h1 := traderPhi_div_eq_exp_neg_integral hα hg hT t.coe_nonneg ht
      rwa [traderPhi_zero hα hg hT, div_one] at h1
    rw [hphi_exp, ← Real.exp_nat_mul, Nat.cast_ofNat,
      show 2 * (-(1 / p.cAlpha) * ∫ u in (0 : ℝ)..(t : ℝ), traderEta p u) =
        -(2 / p.cAlpha) * ∫ u in (0 : ℝ)..(t : ℝ), traderEta p u by ring, mul_comm]
  have hterm2 : ∫ ω, B ω ^ 2 ∂P =
      p.σ ^ 2 * ∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (-(2 / p.cAlpha) * ∫ u in s..(t : ℝ), traderEta p u) := by
    have hB2 : (fun ω ↦ B ω ^ 2) =
        fun ω ↦ (p.σ ^ 2 * (traderPhi p (t : ℝ)) ^ 2) *
          (hW.itoIntegral (traderNoiseIntegrand p) t ω) ^ 2 := by
      ext ω; dsimp only [B]; ring
    rw [hB2, integral_const_mul, hW.integral_sq_itoIntegral hc hbi t]
    have hprod_eq : ∫ q, (traderNoiseIntegrand (Ω := Ω) p q.1 q.2) ^ 2 ∂((timeMeasure t).prod P) =
        ∫ s in (0 : ℝ)..(t : ℝ), ((traderPhi p s)⁻¹) ^ 2 := by
      have hdet : (fun q : ℝ≥0 × Ω ↦ (traderNoiseIntegrand (Ω := Ω) p q.1 q.2) ^ 2) =
          fun q ↦ (if (q.1 : ℝ) ≤ p.T then (traderPhi p (q.1 : ℝ))⁻¹ else 0) ^ 2 * (1 : ℝ) := by
        ext ⟨s, ω⟩; simp [traderNoiseIntegrand_apply]
      rw [hdet, integral_prod_mul (f := fun s : ℝ≥0 ↦
            (if (s : ℝ) ≤ p.T then (traderPhi p (s : ℝ))⁻¹ else 0) ^ 2)
          (g := fun _ : Ω ↦ (1 : ℝ)),
        integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one,
        integral_timeMeasure_eq_setIntegral, ← intervalIntegral.integral_of_le t.coe_nonneg]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [Set.uIoc_of_le t.coe_nonneg] at hs
      rw [Real.coe_toNNReal s hs.1.le, ite_eq_left (hs.2.trans ht)]
    rw [hprod_eq, mul_assoc, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [Set.uIoc_of_le t.coe_nonneg] at hs
    have hratio := traderPhi_div_eq_exp_neg_integral hα hg hT hs.2 ht
    rw [show (traderPhi p (t : ℝ)) ^ 2 * ((traderPhi p s)⁻¹) ^ 2 =
        (traderPhi p (t : ℝ) / traderPhi p s) ^ 2 by ring,
      hratio, ← Real.exp_nat_mul, Nat.cast_ofNat]
    congr 1; ring
  rw [hcross, mul_zero, add_zero, hterm1, hterm2]

/-- Exact expectation identity for `traderOptimalControl`: when `E[X₀] = x₀`,
`E[α̂_t] = -(1 / c_α) traderMeanY p x₀ t` for all `t ∈ [0, T]`. -/
theorem integral_traderOptimalControl (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {p : TraderLQParams}
    (hα : 0 < p.cAlpha) (hX : 0 < p.cX) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T)
    {x₀ : ℝ} {X₀ : Ω → ℝ} (hX₀₂ : MemLp X₀ 2 P) (hX₀_mean : ∫ ω, X₀ ω ∂P = x₀)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ p.T) :
    ∫ ω, traderOptimalControl hW p x₀ X₀ t ω ∂P = -(1 / p.cAlpha) * traderMeanY p x₀ (t : ℝ) := by
  simp_rw [traderOptimalControl_apply]
  rw [integral_const_mul, integral_traderOptimalY hW hc hα hX hg hT hX₀₂ hX₀_mean ht]

private lemma memLp_uncurry_timeMeasure_of_ito
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {b σ X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianItoProcess hW X₀ b σ X) (t : ℝ≥0) :
    MemLp (Function.uncurry X) 2 ((timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨Xpred, hXpred, hind⟩ :=
    hX.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      (hX.ae_continuous.mono fun _ hω ↦ hω.isLeftContinuous)
  have hae_prod : Function.uncurry Xpred =ᵐ[(timeMeasure t).prod P] Function.uncurry X :=
    (Measure.quasiMeasurePreserving_snd.ae hind).mono fun ⟨u, _⟩ h ↦ h u
  have hae_le : ∀ᵐ u ∂(timeMeasure t), u ≤ t := by
    rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.2
  refine ((hX.memLp_sSup_abs_Icc hc t).comp_snd (timeMeasure t)).mono
    ((hXpred.mono ℱ.predictable_le_prod).aestronglyMeasurable.congr hae_prod) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_le,
    Measure.quasiMeasurePreserving_snd.ae hX.ae_continuous] with ⟨u, ω⟩ hut hcω
  have hle : |X u ω| ≤ sSup ((fun r ↦ |X r ω|) '' Set.Icc 0 t) :=
    le_csSup (isCompact_Icc.image hcω.abs).bddAbove ⟨u, ⟨zero_le, hut⟩, rfl⟩
  change ‖X u ω‖ ≤ ‖sSup ((fun r ↦ |X r ω|) '' Set.Icc 0 t)‖
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hle)]

private lemma memLp_integral_omega_timeMeasure [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hZ : MemLp (Function.uncurry Z) 2 ((timeMeasure T).prod P)) :
    MemLp (fun t ↦ ∫ ω, Z t ω ∂P) 2 (timeMeasure T) := by
  have hint_m : AEStronglyMeasurable (fun t ↦ ∫ ω, Z t ω ∂P) (timeMeasure T) :=
    (hZ.integrable one_le_two).integral_prod_left.aestronglyMeasurable
  have hsq_le : ∀ᵐ t ∂(timeMeasure T), (∫ ω, Z t ω ∂P) ^ 2 ≤ ∫ ω, (Z t ω) ^ 2 ∂P := by
    refine hZ.ae_memLp_prod_right.mono fun t ht ↦ ?_
    have h1 := ht.integrable one_le_two
    have h2 := ht.integrable_sq
    set m := ∫ ω, Z t ω ∂P
    have hnonneg_sq : 0 ≤ ∫ ω, (Z t ω - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ ω, (Z t ω - m) ^ 2 ∂P = (∫ ω, (Z t ω) ^ 2 ∂P) - m ^ 2 := by
      have heq : (fun ω ↦ (Z t ω - m) ^ 2) = fun ω ↦ (Z t ω) ^ 2 - (2 * m * Z t ω - m ^ 2) := by
        ext ω; ring
      rw [heq,
        integral_sub (f := fun ω ↦ Z t ω ^ 2) (g := fun ω ↦ 2 * m * Z t ω - m ^ 2)
          h2 ((h1.const_mul (2 * m)).sub (integrable_const (m ^ 2))),
        integral_sub (f := fun ω ↦ 2 * m * Z t ω) (g := fun _ ↦ m ^ 2)
          (h1.const_mul (2 * m)) (integrable_const (m ^ 2)),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
      ring
    linarith
  exact (memLp_two_iff_integrable_sq hint_m).mpr
    (hZ.integrable_sq.integral_prod_left.mono' (hint_m.pow 2)
      (hsq_le.mono fun t ht ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)]))

private lemma isBrownianItoProcess_traderOptimalY (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {p : TraderLQParams}
    (hα : 0 < p.cAlpha) (hX : 0 < p.cX) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T)
    (x₀ : ℝ) {X₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀₂ : MemLp X₀ 2 P) :
    IsBrownianItoProcess hW (fun ω ↦ traderOptimalY hW p x₀ X₀ 0 ω)
      (fun t (_ : Ω) ↦ if (t : ℝ) ≤ p.T then
        -((p.cH / p.cAlpha) * traderMeanY p x₀ (t : ℝ) + p.cX * traderMeanX p x₀ (t : ℝ)) else 0)
      (traderOptimalZ p) (traderOptimalY hW p x₀ X₀) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hiff : ∀ s : ℝ≥0, s ≤ p.T.toNNReal ↔ (s : ℝ) ≤ p.T := fun s ↦ by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal p.T hT]
  have hIcc : ContinuousOn
      (fun s ↦ -((p.cH / p.cAlpha) * traderMeanY p x₀ s + p.cX * traderMeanX p x₀ s))
      (Set.Icc 0 p.T) := fun s hs ↦
    ((continuousWithinAt_const.mul
      (hasDerivAt_traderMeanY hα hX hg hT x₀ hs.2).continuousAt.continuousWithinAt).add
      (continuousWithinAt_const.mul
        (hasDerivAt_traderMeanX hα hX hg hT x₀ hs.2).continuousAt.continuousWithinAt)).neg
  let fCont : ℝ → ℝ := fun s ↦
    -((p.cH / p.cAlpha) * traderMeanY p x₀ (max 0 s) + p.cX * traderMeanX p x₀ (max 0 s))
  have hfCont : ContinuousOn fCont (Set.Iic p.T) :=
    hIcc.comp ((continuous_const (y := (0 : ℝ))).max continuous_id).continuousOn
      fun s hs ↦ ⟨le_max_left _ _, max_le hT hs⟩
  have hb_bi : BrownianIntegrable ℱ P (fun t (_ : Ω) ↦ if (t : ℝ) ≤ p.T then
      -((p.cH / p.cAlpha) * traderMeanY p x₀ (t : ℝ) +
        p.cX * traderMeanX p x₀ (t : ℝ)) else 0) := by
    convert brownianIntegrable_det_ite_le (ℱ := ℱ) (P := P) hfCont using 2 with t ω
    by_cases ht : (t : ℝ) ≤ p.T <;> simp [ht, fCont]
  have heta_c : Continuous (fun t : ℝ≥0 ↦ traderEta p (traderClampTime p t)) :=
    ContinuousOn.comp_continuous (g := traderEta p) (s := Set.Iic p.T)
      (fun _ hs ↦ (hasDerivAt_traderEta hα hg hs).continuousAt.continuousWithinAt)
      (NNReal.continuous_coe.min continuous_const) fun _ ↦ min_le_right _ _
  have hpsi_c : Continuous (fun t : ℝ≥0 ↦ traderPsi p x₀ (traderClampTime p t)) :=
    ContinuousOn.comp_continuous (g := traderPsi p x₀) (s := Set.Icc 0 p.T)
      (fun _ hs ↦ (hasDerivAt_traderPsi hα hX hg hT x₀ hs.2).continuousAt.continuousWithinAt)
      (NNReal.continuous_coe.min continuous_const) fun t ↦
        ⟨le_min t.coe_nonneg hT, min_le_right _ _⟩
  rw [isBrownianItoProcess_iff]
  refine ⟨(stronglyMeasurable_const.mul
      (stronglyAdapted_traderOptimalX hW hc hα hg hT x₀ hX₀ 0)).add stronglyMeasurable_const,
    ((memLp_traderOptimalX hW hc hα hg hT x₀ hX₀₂ 0).const_mul _).add (memLp_const _),
    hb_bi, brownianIntegrable_traderOptimalZ hα hg,
    fun t ↦ (stronglyMeasurable_const.mul
      (stronglyAdapted_traderOptimalX hW hc hα hg hT x₀ hX₀ t)).add stronglyMeasurable_const,
    (ae_continuous_traderOptimalX hW hc hα hX hg hT x₀ X₀).mono fun _ hXω ↦
      (heta_c.mul hXω).add hpsi_c,
    fun t ↦ ?_⟩
  let u : ℝ≥0 := min t p.T.toNNReal
  have huT : (u : ℝ) ≤ p.T := (NNReal.coe_le_coe.mpr (min_le_right _ _)).trans_eq
    (Real.coe_toNNReal p.T hT)
  have hclamp_eq : traderClampTime p t = (u : ℝ) := by
    rw [traderClampTime_def]; simp only [u, NNReal.coe_min, Real.coe_toNNReal p.T hT]
  have hYt_eq_Yu : traderOptimalY hW p x₀ X₀ t =ᵐ[P] traderOptimalY hW p x₀ X₀ u := by
    filter_upwards [itoIntegral_traderNoise_const_after_T hW hc hα hg hT t] with ω hIω
    simp only [traderOptimalY_apply, traderOptimalX_apply, traderPhiClamped_def,
      hclamp_eq, traderClampTime_of_le huT, hIω]; rfl
  have hdrift_eq : (∫ s, (if (s : ℝ) ≤ p.T then
      -((p.cH / p.cAlpha) * traderMeanY p x₀ (s : ℝ) + p.cX * traderMeanX p x₀ (s : ℝ))
      else 0) ∂(timeMeasure t)) =
      -(∫ s in (0 : ℝ)..(u : ℝ),
        ((p.cH / p.cAlpha) * traderMeanY p x₀ s + p.cX * traderMeanX p x₀ s)) := by
    rw [timeMeasure_def, ← nnvolume_def,
      show (fun s : ℝ≥0 ↦ if (s : ℝ) ≤ p.T then
          -((p.cH / p.cAlpha) * traderMeanY p x₀ (s : ℝ) + p.cX * traderMeanX p x₀ (s : ℝ))
        else 0) = (Set.Iic p.T.toNNReal).indicator (fun s : ℝ≥0 ↦
          -((p.cH / p.cAlpha) * traderMeanY p x₀ (s : ℝ) + p.cX * traderMeanX p x₀ (s : ℝ))) by
        ext s; by_cases hs : (s : ℝ) ≤ p.T <;> simp [hiff s, hs],
      setIntegral_indicator measurableSet_Iic,
      show Set.Ioc (0 : ℝ≥0) t ∩ Set.Iic p.T.toNNReal = Set.Ioc 0 u by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, u, le_min_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h1.2, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩,
      setIntegral_Ioc_nnvolume_eq_intervalIntegral_of_continuousOn
        (f := fun s ↦ -((p.cH / p.cAlpha) * traderMeanY p x₀ s + p.cX * traderMeanX p x₀ s))
        zero_le (hIcc.mono (Set.Icc_subset_Icc_right huT)),
      NNReal.coe_zero,
      intervalIntegral.integral_neg]
  have hZ_stop : hW.itoIntegral (traderOptimalZ p) t =ᵐ[P]
      hW.itoIntegral (traderOptimalZ p) u := by
    have heq : traderOptimalZ (Ω := Ω) p =
        fun s ω ↦ if s ≤ p.T.toNNReal then traderOptimalZ p s ω else 0 := by
      ext s ω; simp only [traderOptimalZ_apply]
      by_cases hs : (s : ℝ) ≤ p.T
      · rw [ite_eq_left ((hiff s).mpr hs), ite_eq_left hs]
      · rw [ite_eq_right (mt (hiff s).mp hs), ite_eq_right hs]
    have hstop := (hW.itoIntegral_indicator_Iic_indist hc
      (brownianIntegrable_traderOptimalZ hα hg) p.T.toNNReal).ae_eq_eval t
    rwa [← heq] at hstop
  filter_upwards [hYt_eq_Yu, traderOptimalY_backward_ae_eq hW hc hα hX hg hT x₀ X₀ huT,
    hZ_stop] with ω hYu hbwd hZω
  rw [hYu, hbwd, hdrift_eq, hZω]; ring

/-- **Global Pontryagin optimality verification for the Trader's LQ MFCG**:
for parameters `p` with `0 < c_α`, `0 < c_X`, `0 ≤ c_g`, `0 ≤ T`, initial inventory `X₀ ∈ L²(ℱ₀, P)`
with `E[X₀] = x₀`, and any admissible `L²` Brownian-integrable control `α` with state process
`IsBrownianItoProcess hW X₀ α (fun _ _ ↦ p.σ) X`, the optimal trading strategy `α̂` achieves at most
the cost of `(α, X)` against the equilibrium mean-control flow `ᾱ_t = -(1 / c_α) E[Y*_t]`. -/
theorem traderOptimalControl_isLeast_cost
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {p : TraderLQParams} (hα : 0 < p.cAlpha) (hX : 0 < p.cX) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T)
    {x₀ : ℝ} {X₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀₂ : MemLp X₀ 2 P)
    (hX₀_mean : ∫ ω, X₀ ω ∂P = x₀)
    {α X : ℝ≥0 → Ω → ℝ}
    (hX_adm : IsBrownianItoProcess hW X₀ α (fun _ _ ↦ p.σ) X) :
    traderMFCGCost P p (fun t ↦ -(1 / p.cAlpha) * traderMeanY p x₀ (t : ℝ))
      (traderOptimalControl hW p x₀ X₀) (traderOptimalX hW p x₀ X₀) ≤
    traderMFCGCost P p (fun t ↦ -(1 / p.cAlpha) * traderMeanY p x₀ (t : ℝ)) α X := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Tnn : ℝ≥0 := p.T.toNNReal
  have hTnn : (Tnn : ℝ) = p.T := Real.coe_toNNReal p.T hT
  let Xstar := traderOptimalX hW p x₀ X₀
  let Ystar := traderOptimalY hW p x₀ X₀
  let αstar := traderOptimalControl hW p x₀ X₀
  let αBar : ℝ≥0 → ℝ := fun t ↦ -(1 / p.cAlpha) * traderMeanY p x₀ (t : ℝ)
  have hX_fwd := isBrownianItoProcess_traderOptimalX hW hc hα hX hg hT x₀ hX₀ hX₀₂
  have hY_bwd := isBrownianItoProcess_traderOptimalY hW hc hα hX hg hT x₀ hX₀ hX₀₂
  have hIBP := hY_bwd.integral_mul_eq hc (hX_adm.sub hc hX_fwd) Tnn
  have h_le_Tnn : ∀ᵐ t ∂(timeMeasure Tnn), t ≤ Tnn := by
    rw [timeMeasure_def]
    exact (ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc 0 Tnn))).mono fun _ hu ↦
      hu.2
  have h_le_T : ∀ᵐ q ∂((timeMeasure Tnn).prod P), (q.1 : ℝ) ≤ p.T :=
    (Measure.quasiMeasurePreserving_fst.ae h_le_Tnn).mono fun _ ht ↦
      (NNReal.coe_le_coe.mpr ht).trans_eq hTnn
  have hX_lp := memLp_uncurry_timeMeasure_of_ito hW hc hX_adm Tnn
  have hXstar_lp := memLp_uncurry_timeMeasure_of_ito hW hc hX_fwd Tnn
  have hYstar_lp := memLp_uncurry_timeMeasure_of_ito hW hc hY_bwd Tnn
  have hα_lp := hX_adm.brownianIntegrable_drift.memLp_timeMeasure Tnn
  have hαstar_lp : MemLp (Function.uncurry αstar) 2 ((timeMeasure Tnn).prod P) :=
    hYstar_lp.const_mul (-(1 / p.cAlpha))
  have hαBar_lp : MemLp (fun q : ℝ≥0 × Ω ↦ αBar q.1) 2 ((timeMeasure Tnn).prod P) := by
    have hcont : ContinuousOn αBar (Set.Icc 0 Tnn) := fun s hs ↦
      continuousWithinAt_const.mul ((hasDerivAt_traderMeanY hα hX hg hT x₀
        ((NNReal.coe_le_coe.mpr hs.2).trans_eq hTnn)).continuousAt.comp
        NNReal.continuous_coe.continuousAt).continuousWithinAt
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hmeas_tm : AEStronglyMeasurable αBar (timeMeasure Tnn) := by
      rw [timeMeasure_def, ← nnvolume_def]
      exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    refine MemLp.of_bound hmeas_tm.comp_fst (max C 0) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h_le_Tnn] with ⟨t, _⟩ ht
    rw [Real.norm_eq_abs]
    exact (by simpa [Real.norm_eq_abs] using hC t ⟨zero_le, ht⟩ : |αBar t| ≤ C).trans
      (le_max_left _ _)
  have hLHS : ∫ ω, Ystar Tnn ω * (X - Xstar) Tnn ω ∂P =
      ∫ ω, p.cG * Xstar Tnn ω * (X Tnn ω - Xstar Tnn ω) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [traderOptimalY_terminal_ae_eq hW hα hX hT x₀ X₀] with ω hYT
    change Ystar Tnn ω * (X Tnn ω - Xstar Tnn ω) = _
    rw [show Ystar Tnn ω = p.cG * Xstar Tnn ω from hYT]
  have hInit : ∫ ω, Ystar 0 ω * (X₀ - X₀) ω ∂P = 0 := by simp
  rw [hLHS, hInit, zero_add] at hIBP
  have hIBP_prod : ∫ q, (p.cAlpha * αstar q.1 q.2 * (α q.1 q.2 - αstar q.1 q.2) -
      p.cH * (X q.1 q.2 - Xstar q.1 q.2) * αBar q.1 +
      p.cX * (∫ ω', Xstar q.1 ω' ∂P) * (X q.1 q.2 - Xstar q.1 q.2))
      ∂((timeMeasure Tnn).prod P) =
      -(∫ ω, p.cG * Xstar Tnn ω * (X Tnn ω - Xstar Tnn ω) ∂P) := by
    have hae : (fun q : ℝ≥0 × Ω ↦ p.cAlpha * αstar q.1 q.2 * (α q.1 q.2 - αstar q.1 q.2) -
        p.cH * (X q.1 q.2 - Xstar q.1 q.2) * αBar q.1 +
        p.cX * (∫ ω', Xstar q.1 ω' ∂P) * (X q.1 q.2 - Xstar q.1 q.2)) =ᵐ[(timeMeasure Tnn).prod P]
        fun q ↦ -(Ystar q.1 q.2 * (α - traderOptimalDrift hW p x₀ X₀) q.1 q.2 +
          (if (q.1 : ℝ) ≤ p.T then
            -((p.cH / p.cAlpha) * traderMeanY p x₀ (q.1 : ℝ) + p.cX * traderMeanX p x₀ (q.1 : ℝ))
          else 0) * (X - Xstar) q.1 q.2 +
          traderOptimalZ p q.1 q.2 *
            (((fun (_ : ℝ≥0) (_ : Ω) ↦ p.σ) - traderOptimalDiffusion p : ℝ≥0 → Ω →
              ℝ) q.1 q.2)) := by
      filter_upwards [h_le_T] with ⟨t, ω⟩ ht
      have hdiff :
          (((fun (_ : ℝ≥0) (_ : Ω) ↦ p.σ) - traderOptimalDiffusion p : ℝ≥0 → Ω → ℝ) t ω) = 0 := by
        simp only [Pi.sub_apply, traderOptimalDiffusion_apply,
          ite_eq_left (show (t : ℝ) ≤ p.T from ht), sub_self]
      rw [hdiff, mul_zero, add_zero]
      simp only [Pi.sub_apply, ite_eq_left (show (t : ℝ) ≤ p.T from ht), traderOptimalDrift_apply]
      have hY : Ystar t ω = -p.cAlpha * αstar t ω := by
        simp only [αstar, Ystar, traderOptimalControl_apply]; field_simp [hα.ne']
      have hmx := integral_traderOptimalX hW hc hα hX hg hT hX₀₂ hX₀_mean ht
      dsimp only [αBar, Xstar] at hmx ⊢
      rw [hY, ← hmx]; field_simp [hα.ne']; ring
    rw [integral_congr_ae hae, integral_neg, hIBP]
  have hmX := memLp_integral_omega_timeMeasure hX_lp
  have hmXs := memLp_integral_omega_timeMeasure hXstar_lp
  have hmd := memLp_integral_omega_timeMeasure
    (show MemLp (Function.uncurry (X - Xstar)) 2 ((timeMeasure Tnn).prod P) from
      hX_lp.sub hXstar_lp)
  have hl_prod : Integrable (fun q : ℝ≥0 × Ω ↦
      p.cAlpha * αstar q.1 q.2 * (α q.1 q.2 - αstar q.1 q.2) -
        p.cH * (X q.1 q.2 - Xstar q.1 q.2) * αBar q.1) ((timeMeasure Tnn).prod P) :=
    ((hαstar_lp.const_mul p.cAlpha).integrable_mul (hα_lp.sub hαstar_lp)).sub
      (((hX_lp.sub hXstar_lp).const_mul p.cH).integrable_mul hαBar_lp)
  have hquad_prod :
      (∫ q, (1 / 2) * p.cAlpha * (α q.1 q.2) ^ 2 - p.cH * X q.1 q.2 * αBar q.1
        ∂((timeMeasure Tnn).prod P)) -
      (∫ q, (1 / 2) * p.cAlpha * (αstar q.1 q.2) ^ 2 - p.cH * Xstar q.1 q.2 * αBar q.1
        ∂((timeMeasure Tnn).prod P)) =
      (∫ q, (1 / 2) * p.cAlpha * (α q.1 q.2 - αstar q.1 q.2) ^ 2 ∂((timeMeasure Tnn).prod P)) +
        ∫ q, (p.cAlpha * αstar q.1 q.2 * (α q.1 q.2 - αstar q.1 q.2) -
          p.cH * (X q.1 q.2 - Xstar q.1 q.2) * αBar q.1) ∂((timeMeasure Tnn).prod P) := by
    have hsub := integral_sub
      ((hα_lp.integrable_sq.const_mul ((1 / 2) * p.cAlpha)).sub
        ((hX_lp.const_mul p.cH).integrable_mul hαBar_lp))
      ((hαstar_lp.integrable_sq.const_mul ((1 / 2) * p.cAlpha)).sub
        ((hXstar_lp.const_mul p.cH).integrable_mul hαBar_lp))
    have hadd := integral_add
      ((hα_lp.sub hαstar_lp).integrable_sq.const_mul ((1 / 2) * p.cAlpha)) hl_prod
    refine hsub.symm.trans ((integral_congr_ae (.of_forall fun _ ↦ ?_)).trans hadd)
    dsimp only [Function.uncurry_def, Xstar]
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  have hquad_cX :
      (∫ t, (1 / 2) * p.cX * (∫ ω, X t ω ∂P) ^ 2 ∂(timeMeasure Tnn)) -
      (∫ t, (1 / 2) * p.cX * (∫ ω, Xstar t ω ∂P) ^ 2 ∂(timeMeasure Tnn)) =
      (∫ t, (1 / 2) * p.cX * (∫ ω, (X t ω - Xstar t ω) ∂P) ^ 2 ∂(timeMeasure Tnn)) +
        ∫ q, p.cX * (∫ ω', Xstar q.1 ω' ∂P) * (X q.1 q.2 - Xstar q.1 q.2)
          ∂((timeMeasure Tnn).prod P) := by
    have hsub := integral_sub
      (hmX.integrable_sq.const_mul ((1 / 2) * p.cX))
      (hmXs.integrable_sq.const_mul ((1 / 2) * p.cX))
    have hadd := integral_add
      (hmd.integrable_sq.const_mul ((1 / 2) * p.cX)) ((hmXs.const_mul p.cX).integrable_mul hmd)
    have hcongr : (fun t ↦ (1 / 2) * p.cX * (∫ ω, X t ω ∂P) ^ 2 -
        (1 / 2) * p.cX * (∫ ω, Xstar t ω ∂P) ^ 2) =ᵐ[timeMeasure Tnn]
        fun t ↦ (1 / 2) * p.cX * (∫ ω, (X t ω - Xstar t ω) ∂P) ^ 2 +
          p.cX * (∫ ω, Xstar t ω ∂P) * (∫ ω, (X t ω - Xstar t ω) ∂P) := by
      filter_upwards [hX_lp.ae_memLp_prod_right, hXstar_lp.ae_memLp_prod_right] with t hXt hXst
      have hXt' : Integrable (X t) P := hXt.integrable one_le_two
      have hXst' : Integrable (Xstar t) P := hXst.integrable one_le_two
      rw [integral_sub hXt' hXst']; ring
    have hprod :
        (∫ q, (p.cX * ∫ ω', Xstar q.1 ω' ∂P) * (X q.1 q.2 - Xstar q.1 q.2)
          ∂((timeMeasure Tnn).prod P)) =
        ∫ t, (p.cX * ∫ ω', Xstar t ω' ∂P) * (∫ ω, (X t ω - Xstar t ω) ∂P)
          ∂(timeMeasure Tnn) := by
      have hp := integral_prod _
        ((hmXs.comp_fst P |>.const_mul p.cX).integrable_mul (hX_lp.sub hXstar_lp))
      simp only [Pi.mul_apply, Pi.sub_apply, Function.uncurry_apply_pair,
        ← integral_const_mul] at hp
      simp_rw [integral_const_mul] at hp
      exact hp
    exact hsub.symm.trans ((integral_congr_ae hcongr).trans
      (hadd.trans (congrArg _ hprod.symm)))
  have hXT := hX_adm.memLp hc Tnn
  have hXTs := hX_fwd.memLp hc Tnn
  have hquad_cG :
      (∫ ω, (1 / 2) * p.cG * (X Tnn ω) ^ 2 ∂P) -
      (∫ ω, (1 / 2) * p.cG * (Xstar Tnn ω) ^ 2 ∂P) =
      (∫ ω, (1 / 2) * p.cG * (X Tnn ω - Xstar Tnn ω) ^ 2 ∂P) +
        ∫ ω, p.cG * Xstar Tnn ω * (X Tnn ω - Xstar Tnn ω) ∂P := by
    have hsub := integral_sub
      (hXT.integrable_sq.const_mul ((1 / 2) * p.cG))
      (hXTs.integrable_sq.const_mul ((1 / 2) * p.cG))
    have hadd := integral_add
      ((hXT.sub hXTs).integrable_sq.const_mul ((1 / 2) * p.cG))
      ((hXTs.const_mul p.cG).integrable_mul (hXT.sub hXTs))
    refine hsub.symm.trans ((integral_congr_ae (.of_forall fun _ ↦ ?_)).trans hadd)
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  have hsum_lin :
      (∫ q, (p.cAlpha * αstar q.1 q.2 * (α q.1 q.2 - αstar q.1 q.2) -
        p.cH * (X q.1 q.2 - Xstar q.1 q.2) * αBar q.1) ∂((timeMeasure Tnn).prod P)) +
      (∫ q, p.cX * (∫ ω', Xstar q.1 ω' ∂P) * (X q.1 q.2 - Xstar q.1 q.2)
        ∂((timeMeasure Tnn).prod P)) =
      -(∫ ω, p.cG * Xstar Tnn ω * (X Tnn ω - Xstar Tnn ω) ∂P) := by
    rw [← hIBP_prod]
    exact (integral_add hl_prod
      ((hmXs.comp_fst P |>.const_mul p.cX).integrable_mul (hX_lp.sub hXstar_lp))).symm
  have hnonneg : 0 ≤
      (∫ q, (1 / 2) * p.cAlpha * (α q.1 q.2 - αstar q.1 q.2) ^ 2 ∂((timeMeasure Tnn).prod P)) +
        (∫ t, (1 / 2) * p.cX * (∫ ω, (X t ω - Xstar t ω) ∂P) ^ 2 ∂(timeMeasure Tnn)) +
        ∫ ω, (1 / 2) * p.cG * (X Tnn ω - Xstar Tnn ω) ^ 2 ∂P :=
    add_nonneg
      (add_nonneg
        (integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (by norm_num) hα.le) (sq_nonneg _))
        (integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (by norm_num) hX.le) (sq_nonneg _)))
      (integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (by norm_num) hg) (sq_nonneg _))
  simp only [traderMFCGCost_apply]; linarith

end BrownianFBSDE

/-- **Non-degenerate intended-domain witness** for the Trader's LQ MFCG problem: on a nontrivial
filtered probability space carrying a pre-Brownian motion `(ℱ, W, P)`,
`p = benchmarkTraderLQParams`, `x₀ = 1`, and `X₀ = fun _ ↦ 1`, all standing hypotheses of
`isBrownianItoProcess_traderOptimalX`, `traderOptimalY_backward_ae_eq`,
`traderOptimalY_terminal_ae_eq`, `variance_traderOptimalX`, and `traderOptimalControl_isLeast_cost`
hold simultaneously alongside an explicit admissible control pair verifying non-vacuity of the
variational class. -/
theorem traderProblem_nondegenerate_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P)
      (X₀ : Ω → ℝ) (α X : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧
      0 < benchmarkTraderLQParams.cAlpha ∧
      0 < benchmarkTraderLQParams.cX ∧
      0 ≤ benchmarkTraderLQParams.cG ∧
      0 ≤ benchmarkTraderLQParams.T ∧
      StronglyMeasurable[ℱ 0] X₀ ∧
      MemLp X₀ 2 P ∧
      (∫ ω, X₀ ω ∂P = (1 : ℝ)) ∧
      variance X₀ P = 0 ∧
      IsBrownianItoProcess hW X₀ α (fun _ _ ↦ benchmarkTraderLQParams.σ) X ∧
      traderMFCGCost P benchmarkTraderLQParams
          (fun t ↦ -(1 / benchmarkTraderLQParams.cAlpha) *
            traderMeanY benchmarkTraderLQParams 1 (t : ℝ))
          (traderOptimalControl hW benchmarkTraderLQParams 1 X₀)
          (traderOptimalX hW benchmarkTraderLQParams 1 X₀) ≤
        traderMFCGCost P benchmarkTraderLQParams
          (fun t ↦ -(1 / benchmarkTraderLQParams.cAlpha) *
            traderMeanY benchmarkTraderLQParams 1 (t : ℝ)) α X := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hW, _, hnt, hcW, _, _⟩ := exists_nontrivial_isBrownianItoProcess
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hcW
  obtain ⟨hα, hX, hg, hT, -, -, -⟩ := benchmarkTraderLQParams_pos
  have hmean : ∫ ω, (1 : ℝ) ∂P = 1 := by simp
  have hvar : variance (fun _ : Ω ↦ (1 : ℝ)) P = 0 := by
    rw [variance_eq_integral aemeasurable_const]; simp
  have hX_adm : IsBrownianItoProcess hW (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ (0 : ℝ))
      (fun _ _ ↦ benchmarkTraderLQParams.σ)
      (fun t ω ↦ (1 : ℝ) + benchmarkTraderLQParams.σ * W t ω) := by
    rw [isBrownianItoProcess_iff]
    refine ⟨stronglyMeasurable_const, memLp_const 1,
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩,
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const _⟩,
      fun t ↦ stronglyMeasurable_const.add ((hW.adapted t).stronglyMeasurable.const_mul _),
      hc.mono fun _ hω ↦ continuous_const.add (continuous_const.mul hω), fun t ↦ ?_⟩
    filter_upwards [(hW.itoIntegral_zero_indist hc).ae_eq_eval t,
      (hW.itoIntegral_const_indist hc stronglyMeasurable_const (memLp_const _)).ae_eq_eval t,
      hW.eval_zero_ae_eq_zero] with ω h0 hσ hW0
    change (1 : ℝ) + benchmarkTraderLQParams.σ * W t ω =
      (1 : ℝ) + (∫ _, (0 : ℝ) ∂(timeMeasure t)) +
        hW.itoIntegral (fun _ _ ↦ benchmarkTraderLQParams.σ) t ω
    have h0' : hW.itoIntegral 0 t ω = 0 := h0
    have hσ' : hW.itoIntegral (fun _ _ ↦ benchmarkTraderLQParams.σ) t ω =
        benchmarkTraderLQParams.σ * (W t ω - W 0 ω) := hσ
    rw [hσ', hW0, sub_zero, integral_zero, add_zero]
  exact ⟨Ω, mΩ, P, hP, ℱ, W, hW,
    fun _ ↦ 1, fun _ _ ↦ 0, fun t ω ↦ 1 + benchmarkTraderLQParams.σ * W t ω,
    hnt, hc, hα, hX, hg, hT, stronglyMeasurable_const, memLp_const 1,
    hmean, hvar, hX_adm,
    traderOptimalControl_isLeast_cost hW hc hα hX hg hT
      stronglyMeasurable_const (memLp_const 1) hmean hX_adm⟩

end Papers.arxiv_2205_02330

end
end
