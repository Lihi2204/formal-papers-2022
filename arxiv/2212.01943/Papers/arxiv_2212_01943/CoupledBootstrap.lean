module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia L. Oliveira, Jing Lei, Ryan J.
   Tibshirani, "Unbiased Test Error Estimation in the Poisson Means Problem via Coupled
   Bootstrap Techniques", arXiv:2212.01943 (v3), https://arxiv.org/abs/2212.01943. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Papers.arxiv_2212_01943.Basic
public import Papers.arxiv_2212_01943.HudsonAndUnbiased

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Coupled Bootstrap Test Error Estimator in the Poisson Means Problem

This module formalizes Section 2.1–2.2 and Appendix A.1–A.2 of `arXiv:2212.01943v3`:

- The three-point Bregman expectation identity (`prop:three_point`, `eq:three_point1`,
  `eq:three_point2`) and its single-draw unbiasedness corollary (`eq:cb_idea`).
- Poisson–Binomial thinning (`lem:pois_binom`, `app:pois_binom`): conditioning a binomial
  count `ω | Y ~ Binom(Y, p)` on `Y ~ Pois(μ)` yields independent Poisson marginals
  `Y* = Y - ω ~ Pois((1 - p) μ)` and `ω ~ Pois(p μ)`, matching expectations for `Y*` and
  `Y† = ((1 - p) / p) ω`.
- The coupled bootstrap estimator `CB_p(g)` (`eq:cb_noise`, `eq:cb_bregman`), its specializations
  to squared Euclidean loss (`eq:cb_sqr`) and Poisson deviance (`eq:cb_dev`, plus positive-output
  padding), and unbiasedness for the mean-shrunken test error `Err_p(g)` (`cor:cb_bregman`,
  `eq:test_error_p`).
- Comparison of deviance singularity probabilities in UE versus CB (`app:diverging_dev`).

## Main declarations

- `Papers.arxiv_2212_01943.three_point_expectation`: three-point Bregman expectation identity.
- `Papers.arxiv_2212_01943.three_point_single_draw_identity`: single-draw unbiasedness identity.
- `Papers.arxiv_2212_01943.binomVecLaw`, `Papers.arxiv_2212_01943.binomVecKernel`,
  `Papers.arxiv_2212_01943.poissonBinomJoint`: vector binomial thinning kernel and joint law.
- `Papers.arxiv_2212_01943.poisson_binomial_thinning_1d`,
  `Papers.arxiv_2212_01943.poisson_binomial_thinning_map_eq`: Poisson–Binomial thinning laws.
- `Papers.arxiv_2212_01943.thinTrainCount`, `Papers.arxiv_2212_01943.thinTestEuclid`:
  synthetic training and test vectors from a single binomial split.
- `Papers.arxiv_2212_01943.poisson_binomial_thinning_indep`,
  `Papers.arxiv_2212_01943.poisson_binomial_thinning_mean_eq`,
  `Papers.arxiv_2212_01943.poisson_binomial_thinning_hasLaw_train`,
  `Papers.arxiv_2212_01943.poisson_binomial_thinning_hasLaw_noise`:
  all parts of `lem:pois_binom`.
- `Papers.arxiv_2212_01943.cbNoiseKernel`, `Papers.arxiv_2212_01943.cbJointMeasure`,
  `Papers.arxiv_2212_01943.cbTrainCount`, `Papers.arxiv_2212_01943.cbTestEuclid`,
  `Papers.arxiv_2212_01943.cbSingleScore`, `Papers.arxiv_2212_01943.cbEstimator`:
  coupled bootstrap sampling law and estimator.
- `Papers.arxiv_2212_01943.cbEstimator_sqPotential`,
  `Papers.arxiv_2212_01943.cbEstimator_negEntropyPotential`,
  `Papers.arxiv_2212_01943.cbEstimator_negEntropyPotential_padded`: specializations to squared
  loss and Poisson deviance.
- `Papers.arxiv_2212_01943.shrunkTestError`, `Papers.arxiv_2212_01943.integral_cbEstimator`:
  mean-shrunken test error target and unbiasedness of `cbEstimator`.
- `Papers.arxiv_2212_01943.ue_diverging_deviance_prob`,
  `Papers.arxiv_2212_01943.cb_diverging_deviance_prob`: deviance singularity probability
  comparison.

## Source correspondence

- `paper.tex`, Section 2.1–2.2:
  - `prop:three_point`, `eq:three_point1`, `eq:three_point2`, `eq:cb_idea`:
    `three_point_expectation`, `three_point_single_draw_identity`.
  - `lem:pois_binom`, `app:pois_binom`: `poisson_binomial_thinning_1d`,
    `poisson_binomial_thinning_map_eq`, `poisson_binomial_thinning_indep`,
    `poisson_binomial_thinning_mean_eq`, `poisson_binomial_thinning_hasLaw_train`,
    `poisson_binomial_thinning_hasLaw_noise`.
  - `eq:cb_noise`, `eq:cb_bregman`, `eq:cb_sqr`, `eq:cb_dev`, `cor:cb_bregman`,
    `eq:test_error_p`: `cbNoiseKernel`, `cbJointMeasure`, `cbEstimator`,
    `cbEstimator_sqPotential`, `cbEstimator_negEntropyPotential`, `shrunkTestError`,
    `integral_cbEstimator`.
- `paper.tex`, Appendix A.1–A.2: `poisson_binomial_thinning_1d`, `ue_diverging_deviance_prob`,
  `cb_diverging_deviance_prob`.

## Formalization Notes

1. In `prop:three_point` (`eq:three_point1`, `paper.tex:494–496`), the inner product gradient is
   evaluated at `g(U)` rather than `U`, i.e., `⟨E[∇ φ(g(U))], E[W] - E[V]⟩`. Evaluating at `U`
   fails unless `g` is the identity or `φ` is quadratic/affine. `three_point_expectation` states
   and proves the repaired identity with `partialDeriv φ i (g (U ω))` (counterexample in
   `ErrataCounterexamples.lean`).
2. In `eq:cb_dev` (`paper.tex:591–593`), expanding
   `D_φ(Y^{†,b}, g(Y^{*,b})) + φ(Y^{*,b}) - φ(Y^{†,b})` for `φ = negEntropyPotential` cancels
   `-Y^{†,b}_i` and leaves `-Y^{*,b}_i` from `φ(Y^{*,b}) = 2 ∑_i Y^{*,b}_i (log Y^{*,b}_i - 1)`,
   giving `(2/B) ∑_b ∑_i (Y^{*,b}_i (log Y^{*,b}_i - 1) - Y^{†,b}_i log g_i(Y^{*,b}) +
   g_i(Y^{*,b}))` rather than `Y^{*,b}_i log Y^{*,b}_i - Y^{†,b}_i log g_i(Y^{*,b}) +
   g_i(Y^{*,b}) - Y^{†,b}_i` (`cbEstimator_negEntropyPotential`). Under `0 < p` and `E[Y*] =
   E[Y†]`, the two expressions have the same expectation, though they differ pointwise.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat

namespace Papers.arxiv_2212_01943

/-! ### Three-point Bregman expectation identities -/

/-- Coordinatewise `L¹` integrability for a `EuclideanSpace ℝ (Fin n)`-valued random vector. -/
private lemma integrable_coord_of_integrable_euclid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : Integrable X P)
    (i : Fin n) : Integrable (fun ω ↦ X ω i) P :=
  (integrable_piLp_iff.mp hX) i

/-- Coordinatewise measurability of `partialDeriv phi i`. -/
private lemma measurable_partialDeriv {n : ℕ} (phi : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n) :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ partialDeriv phi i x) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ partialDeriv phi i x) =
      fun x ↦ fderiv ℝ phi x (EuclideanSpace.single i (1 : ℝ)) := by
    ext x
    exact partialDeriv_def phi i x
  rw [heq]
  exact measurable_fderiv_apply_const ℝ phi (EuclideanSpace.single i (1 : ℝ))

private lemma integrable_mul_of_indep {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {n : ℕ} {U : Ω → α} {V : Ω → EuclideanSpace ℝ (Fin n)}
    (hUV : IndepFun U V P) {phi : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : α → EuclideanSpace ℝ (Fin n)} (hg : Measurable g)
    (hgrad : ∀ i : Fin n, Integrable (fun ω ↦ partialDeriv phi i (g (U ω))) P)
    (hVi : Integrable V P) (i : Fin n) :
    Integrable (fun ω ↦ partialDeriv phi i (g (U ω)) * (V ω) i) P := by
  have hind := hUV.comp ((measurable_partialDeriv phi i).comp hg)
    (PiLp.continuous_apply 2 _ i).measurable
  exact hind.integrable_mul (hgrad i) (integrable_coord_of_integrable_euclid hVi i)

private lemma integral_mul_of_indep {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {n : ℕ} {U : Ω → α} {V : Ω → EuclideanSpace ℝ (Fin n)}
    (hUV : IndepFun U V P) {phi : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : α → EuclideanSpace ℝ (Fin n)} (hg : Measurable g)
    (hgrad : ∀ i : Fin n, Integrable (fun ω ↦ partialDeriv phi i (g (U ω))) P)
    (hVi : Integrable V P) (i : Fin n) :
    ∫ ω, partialDeriv phi i (g (U ω)) * (V ω) i ∂P =
      (∫ ω, partialDeriv phi i (g (U ω)) ∂P) * (∫ ω, (V ω) i ∂P) := by
  have hind := hUV.comp ((measurable_partialDeriv phi i).comp hg)
    (PiLp.continuous_apply 2 _ i).measurable
  exact hind.integral_fun_mul_eq_mul_integral (hgrad i).aestronglyMeasurable
    (integrable_coord_of_integrable_euclid hVi i).aestronglyMeasurable

private lemma integral_bregman_of_indep {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {n : ℕ} {U : Ω → α} {V : Ω → EuclideanSpace ℝ (Fin n)}
    (hUV : IndepFun U V P) {phi : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : α → EuclideanSpace ℝ (Fin n)} (hg : Measurable g)
    (hphiV : Integrable (fun ω ↦ phi (V ω)) P)
    (hphig : Integrable (fun ω ↦ phi (g (U ω))) P)
    (hgg : Integrable (fun ω ↦ ∑ i : Fin n, partialDeriv phi i (g (U ω)) * (g (U ω)) i) P)
    (hgrad : ∀ i : Fin n, Integrable (fun ω ↦ partialDeriv phi i (g (U ω))) P)
    (hVi : Integrable V P) :
    ∫ ω, bregmanDivergence phi (V ω) (g (U ω)) ∂P =
      (∫ ω, phi (V ω) ∂P) - (∫ ω, phi (g (U ω)) ∂P) -
        (∑ i : Fin n, (∫ ω, partialDeriv phi i (g (U ω)) ∂P) * (∫ ω, (V ω) i ∂P)) +
        ∫ ω, ∑ i : Fin n, partialDeriv phi i (g (U ω)) * (g (U ω)) i ∂P := by
  have hprod : ∀ i : Fin n, Integrable (fun ω ↦ partialDeriv phi i (g (U ω)) * (V ω) i) P :=
    integrable_mul_of_indep hUV hg hgrad hVi
  let f1 : Ω → ℝ := fun ω ↦ phi (V ω)
  let f2 : Ω → ℝ := fun ω ↦ phi (g (U ω))
  let f3 : Ω → ℝ := fun ω ↦ ∑ i : Fin n, partialDeriv phi i (g (U ω)) * (V ω) i
  let f4 : Ω → ℝ := fun ω ↦ ∑ i : Fin n, partialDeriv phi i (g (U ω)) * (g (U ω)) i
  have hf3 : Integrable f3 P := integrable_finsetSum Finset.univ fun i _ ↦ hprod i
  have heq : (fun ω ↦ bregmanDivergence phi (V ω) (g (U ω))) = f1 - f2 - f3 + f4 := by
    ext ω
    simp only [f1, f2, f3, f4, Pi.add_apply, Pi.sub_apply, bregmanDivergence_eq_sum]
    simp [mul_sub, Finset.sum_sub_distrib]
    ring
  erw [heq, integral_add ((hphiV.sub hphig).sub hf3) hgg, integral_sub (hphiV.sub hphig) hf3,
    integral_sub hphiV hphig]
  change (∫ ω, f1 ω ∂P) - (∫ ω, f2 ω ∂P) - (∫ ω, f3 ω ∂P) + (∫ ω, f4 ω ∂P) = _
  rw [integral_finsetSum Finset.univ fun i _ ↦ hprod i]
  simp_rw [integral_mul_of_indep hUV hg hgrad hVi]
  rfl

/-- **Three-point Bregman expectation identity** (repaired `eq:three_point1` of
`prop:three_point`): for any probability space `(Ω, P)`, random elements `U : Ω → α`,
`V W : Ω → EuclideanSpace ℝ (Fin n)` with `IndepFun U V P` and `IndepFun U W P`, any
`g : α → EuclideanSpace ℝ (Fin n)`, and any potential `phi : EuclideanSpace ℝ (Fin n) → ℝ`
with finite expectations as indicated,
`E[D_φ(V, g(U))] - E[D_φ(W, g(U))] = E[φ(V)] - E[φ(W)] + ⟨E[∇ φ(g(U))], E[W] - E[V]⟩`. -/
theorem three_point_expectation {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {n : ℕ} {U : Ω → α} {V W : Ω → EuclideanSpace ℝ (Fin n)}
    (hUV : IndepFun U V P) (hUW : IndepFun U W P)
    {phi : EuclideanSpace ℝ (Fin n) → ℝ} {g : α → EuclideanSpace ℝ (Fin n)}
    (hg : Measurable g)
    (hphiV : Integrable (fun ω ↦ phi (V ω)) P)
    (hphiW : Integrable (fun ω ↦ phi (W ω)) P)
    (hphig : Integrable (fun ω ↦ phi (g (U ω))) P)
    (hgg : Integrable (fun ω ↦ ∑ i : Fin n, partialDeriv phi i (g (U ω)) * (g (U ω)) i) P)
    (hgrad : ∀ i : Fin n, Integrable (fun ω ↦ partialDeriv phi i (g (U ω))) P)
    (hVi : Integrable V P) (hWi : Integrable W P) :
    (∫ ω, bregmanDivergence phi (V ω) (g (U ω)) ∂P) -
        (∫ ω, bregmanDivergence phi (W ω) (g (U ω)) ∂P) =
      (∫ ω, phi (V ω) ∂P) - (∫ ω, phi (W ω) ∂P) +
        ∑ i : Fin n, (∫ ω, partialDeriv phi i (g (U ω)) ∂P) *
          ((∫ ω, (W ω) i ∂P) - (∫ ω, (V ω) i ∂P)) := by
  have hD_V := integral_bregman_of_indep hUV hg hphiV hphig hgg hgrad hVi
  have hD_W := integral_bregman_of_indep hUW hg hphiW hphig hgg hgrad hWi
  have hsum_eq : (∑ i : Fin n, (∫ ω, partialDeriv phi i (g (U ω)) ∂P) * (∫ ω, (W ω) i ∂P)) -
      (∑ i : Fin n, (∫ ω, partialDeriv phi i (g (U ω)) ∂P) * (∫ ω, (V ω) i ∂P)) =
      ∑ i : Fin n, (∫ ω, partialDeriv phi i (g (U ω)) ∂P) *
        ((∫ ω, (W ω) i ∂P) - (∫ ω, (V ω) i ∂P)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hD_V, hD_W]
  linarith

/-- **Single-draw unbiasedness identity** (`eq:three_point2` / `eq:cb_idea` of
`prop:three_point`): when `V` has the same marginal distribution as `e(U)` and `W` has the same
coordinate means as `V`, `D_φ(W, g(U)) + φ(e(U)) - φ(W)` has the same expectation as
`D_φ(V, g(U))`. -/
theorem three_point_single_draw_identity {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {n : ℕ} {U : Ω → α} {V W : Ω → EuclideanSpace ℝ (Fin n)}
    (hUV : IndepFun U V P) (hUW : IndepFun U W P)
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {phi : EuclideanSpace ℝ (Fin n) → ℝ} {e : α → EuclideanSpace ℝ (Fin n)}
    {g : α → EuclideanSpace ℝ (Fin n)}
    (hphi : AEStronglyMeasurable phi (P.map V)) (he : Measurable e) (hg : Measurable g)
    (hlaw : P.map (e ∘ U) = P.map V)
    (hmean : ∀ i : Fin n, ∫ ω, (V ω) i ∂P = ∫ ω, (W ω) i ∂P)
    (hphiU : Integrable (fun ω ↦ phi (e (U ω))) P)
    (hphiV : Integrable (fun ω ↦ phi (V ω)) P)
    (hphiW : Integrable (fun ω ↦ phi (W ω)) P)
    (hphig : Integrable (fun ω ↦ phi (g (U ω))) P)
    (hgg : Integrable (fun ω ↦ ∑ i : Fin n, partialDeriv phi i (g (U ω)) * (g (U ω)) i) P)
    (hgrad : ∀ i : Fin n, Integrable (fun ω ↦ partialDeriv phi i (g (U ω))) P)
    (hVi : Integrable V P) (hWi : Integrable W P)
    (hDW : Integrable (fun ω ↦ bregmanDivergence phi (W ω) (g (U ω))) P) :
    ∫ ω, (bregmanDivergence phi (W ω) (g (U ω)) + phi (e (U ω)) - phi (W ω)) ∂P =
      ∫ ω, bregmanDivergence phi (V ω) (g (U ω)) ∂P := by
  have h3 := three_point_expectation hUV hUW hg hphiV hphiW hphig hgg hgrad hVi hWi
  have hzero : ∑ i : Fin n, (∫ ω, partialDeriv phi i (g (U ω)) ∂P) *
      ((∫ ω, (W ω) i ∂P) - (∫ ω, (V ω) i ∂P)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hmean i, sub_self, mul_zero]
  have hphi_eq : ∫ ω, phi (e (U ω)) ∂P = ∫ ω, phi (V ω) ∂P := by
    have h1 : ∫ ω, phi (e (U ω)) ∂P = ∫ x, phi x ∂(P.map (e ∘ U)) := by
      rw [integral_map (he.aemeasurable.comp_aemeasurable hU) (hlaw ▸ hphi)]
      rfl
    have h2 : ∫ ω, phi (V ω) ∂P = ∫ x, phi x ∂(P.map V) := (integral_map hV hphi).symm
    rw [h1, h2, hlaw]
  erw [integral_sub (hDW.add hphiU) hphiW, integral_add hDW hphiU]
  linarith

/-! ### Poisson–Binomial thinning (`lem:pois_binom`, `app:pois_binom`) -/

/-- Coercion of `p : unitInterval` to `ℝ≥0`. -/
def unitIntervalToNNReal (p : unitInterval) : ℝ≥0 :=
  ⟨(p : ℝ), unitInterval.nonneg p⟩

/-- Definitional unfolding of `unitIntervalToNNReal`. -/
theorem unitIntervalToNNReal_def (p : unitInterval) :
    unitIntervalToNNReal p = ⟨(p : ℝ), unitInterval.nonneg p⟩ :=
  rfl

/-- Real coercion of `unitIntervalToNNReal p`. -/
@[simp]
theorem coe_unitIntervalToNNReal (p : unitInterval) :
    ((unitIntervalToNNReal p : ℝ≥0) : ℝ) = (p : ℝ) :=
  rfl

/-- Independent coordinatewise binomial distribution `Binom(y, p)` on `Fin n → ℕ`. -/
def binomVecLaw {n : ℕ} (y : Fin n → ℕ) (p : unitInterval) : Measure (Fin n → ℕ) :=
  Measure.pi fun i ↦ binomial (y i) p

/-- Definitional unfolding of `binomVecLaw`. -/
theorem binomVecLaw_def {n : ℕ} (y : Fin n → ℕ) (p : unitInterval) :
    binomVecLaw y p = Measure.pi fun i ↦ binomial (y i) p :=
  rfl

instance instIsProbabilityMeasureBinomVecLaw {n : ℕ} (y : Fin n → ℕ) (p : unitInterval) :
    IsProbabilityMeasure (binomVecLaw y p) := by
  rw [binomVecLaw_def]
  infer_instance

/-- Markov kernel sending `y : Fin n → ℕ` to `binomVecLaw y p`. -/
def binomVecKernel {n : ℕ} (p : unitInterval) : Kernel (Fin n → ℕ) (Fin n → ℕ) :=
  Kernel.ofFunOfCountable (fun y ↦ binomVecLaw y p)

/-- Definitional unfolding of `binomVecKernel`. -/
theorem binomVecKernel_def {n : ℕ} (p : unitInterval) :
    binomVecKernel (n := n) p = Kernel.ofFunOfCountable (fun y ↦ binomVecLaw y p) :=
  rfl

/-- Evaluation of `binomVecKernel`. -/
@[simp]
theorem binomVecKernel_apply {n : ℕ} (p : unitInterval) (y : Fin n → ℕ) :
    binomVecKernel p y = binomVecLaw y p :=
  rfl

instance instIsMarkovKernelBinomVecKernel {n : ℕ} (p : unitInterval) :
    IsMarkovKernel (binomVecKernel (n := n) p) :=
  ⟨fun y ↦ by rw [binomVecKernel_apply]; infer_instance⟩

/-- Joint measure `(Y, ω)` where `Y ~ Pois(μ)` and `ω | Y ~ Binom(Y, p)`. -/
def poissonBinomJoint {n : ℕ} (μ : Fin n → ℝ≥0) (p : unitInterval) :
    Measure ((Fin n → ℕ) × (Fin n → ℕ)) :=
  (poissonVecMeasure μ).compProd (binomVecKernel p)

/-- Definitional unfolding of `poissonBinomJoint`. -/
theorem poissonBinomJoint_def {n : ℕ} (μ : Fin n → ℝ≥0) (p : unitInterval) :
    poissonBinomJoint μ p = (poissonVecMeasure μ).compProd (binomVecKernel p) :=
  rfl

instance instIsProbabilityMeasurePoissonBinomJoint {n : ℕ} (μ : Fin n → ℝ≥0) (p : unitInterval) :
    IsProbabilityMeasure (poissonBinomJoint μ p) := by
  rw [poissonBinomJoint_def]
  infer_instance

private lemma compProd_map_sub_singleton_discrete {α : Type*} [MeasurableSpace α] [Countable α]
    [DiscreteMeasurableSpace α] [AddCommMonoid α] [Sub α] (P : Measure α)
    (κ : Kernel α α) [IsMarkovKernel κ]
    (hae : ∀ᵐ q ∂(P.compProd κ), q ∈ {q : α × α | ∃ u, q = (u + q.2, q.2)})
    (huniq : ∀ q : α × α, ∀ u v : α, (∃ w, q = (w + q.2, q.2)) →
      ((q.1 - q.2, q.2) = (u, v) ↔ q = (u + v, v))) (u v : α) :
    ((P.compProd κ).map (fun q : α × α ↦ (q.1 - q.2, q.2))) {(u, v)} =
      κ (u + v) {v} * P {u + v} := by
  classical
  rw [Measure.map_apply .of_discrete (measurableSet_singleton _)]
  have hpre : {q : α × α | ∃ w, q = (w + q.2, q.2)} ∩
      (fun q : α × α ↦ (q.1 - q.2, q.2)) ⁻¹' {(u, v)} = {(u + v, v)} := by
    ext q
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hw, hq⟩
      exact (huniq q u v hw).mp hq
    · rintro rfl
      refine ⟨⟨u, rfl⟩, (huniq (u + v, v) u v ⟨u, rfl⟩).mpr rfl⟩
  rw [← Measure.measure_inter_eq_of_ae hae, hpre,
    Measure.compProd_apply (measurableSet_singleton _)]
  have hind : ∀ y : α, κ y (Prod.mk y ⁻¹' {(u + v, v)}) =
      if y = u + v then κ (u + v) {v} else 0 := fun y ↦ by
    split_ifs with hy
    · subst hy
      have hset : Prod.mk (u + v) ⁻¹' {(u + v, v)} = ({v} : Set α) := by ext k; simp
      rw [hset]
    · have hset : Prod.mk y ⁻¹' {(u + v, v)} = (∅ : Set α) := by ext k; simp [hy]
      rw [hset, measure_empty]
  simp_rw [hind]
  rw [lintegral_countable', tsum_eq_single (u + v)]
  · simp
  · intro y hy
    simp [hy]

private lemma compProd_thinning_1d_singleton (r : ℝ≥0) (p : unitInterval) (u v : ℕ) :
    (((poissonMeasure r).compProd (Kernel.ofFunOfCountable (fun y ↦ binomial y p))).map
      (fun q : ℕ × ℕ ↦ (q.1 - q.2, q.2))) {(u, v)} =
      binomial (u + v) p {v} * poissonMeasure r {u + v} := by
  let κ : Kernel ℕ ℕ := Kernel.ofFunOfCountable (fun y ↦ binomial y p)
  have hmark : IsMarkovKernel κ := ⟨fun y ↦ inferInstanceAs (IsProbabilityMeasure (binomial y p))⟩
  have hae : ∀ᵐ q ∂((poissonMeasure r).compProd κ),
      q ∈ {q : ℕ × ℕ | ∃ w, q = (w + q.2, q.2)} := by
    refine Measure.ae_compProd_of_ae_ae MeasurableSet.of_discrete ?_
    filter_upwards with y
    filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := binomial y p))] with k hk
    exact ⟨y - k, Prod.ext (Nat.sub_add_cancel hk).symm rfl⟩
  refine compProd_map_sub_singleton_discrete (poissonMeasure r) κ hae ?_ u v
  rintro q u' v' ⟨w, hw⟩
  rw [hw]
  simp only [Prod.mk.injEq]
  omega

/-- One-dimensional Poisson–Binomial thinning (`app:pois_binom`):
for `r : ℝ≥0` and `p : unitInterval`, pushing forward `Pois(r) ⊗ₘ Binom(·, p)` along
`q ↦ (q.1 - q.2, q.2)` produces `Pois((1 - p) * r).prod (Pois(p * r))`. -/
theorem poisson_binomial_thinning_1d (r : ℝ≥0) (p : unitInterval) :
    ((poissonMeasure r).compProd (Kernel.ofFunOfCountable (fun y ↦ binomial y p))).map
        (fun q : ℕ × ℕ ↦ (q.1 - q.2, q.2)) =
      (poissonMeasure (unitIntervalToNNReal (unitInterval.symm p) * r)).prod
        (poissonMeasure (unitIntervalToNNReal p * r)) := by
  refine Measure.ext_of_singleton fun ⟨u, v⟩ ↦ ?_
  rw [compProd_thinning_1d_singleton r p u v, ← Set.singleton_prod_singleton, Measure.prod_prod,
    poissonMeasure_singleton, poissonMeasure_singleton, poissonMeasure_singleton,
    binomial_singleton]
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hp1 : 0 ≤ 1 - (p : ℝ) := unitInterval.one_sub_nonneg p
  have hnn1 : 0 ≤ ((u + v).choose v : ℝ) * (p : ℝ) ^ v * (1 - (p : ℝ)) ^ (u + v - v) := by
    positivity
  rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hchoose : (((u + v).choose v : ℝ) * ((u ! : ℝ) * (v ! : ℝ))) = ((u + v)! : ℝ) := by
    exact_mod_cast (by
      calc (u + v).choose v * (u ! * v !)
          = (v + u).choose v * v ! * u ! := by rw [add_comm u v]; ring
        _ = (v + u).choose u * v ! * u ! := by rw [Nat.choose_symm_add]
        _ = (v + u)! := Nat.add_choose_mul_factorial_mul_factorial v u
        _ = (u + v)! := by rw [add_comm v u] :
      (u + v).choose v * (u ! * v !) = (u + v)!)
  have hexp : Real.exp (-(r : ℝ)) =
      Real.exp (-((unitIntervalToNNReal (unitInterval.symm p) * r : ℝ≥0) : ℝ)) *
        Real.exp (-((unitIntervalToNNReal p * r : ℝ≥0) : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    simp only [NNReal.coe_mul, coe_unitIntervalToNNReal, unitInterval.coe_symm_eq]
    ring
  have hfac_uv : ((u + v)! : ℝ) ≠ 0 := by positivity
  have hfac_u : (u ! : ℝ) ≠ 0 := by positivity
  have hfac_v : (v ! : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel, NNReal.coe_mul, coe_unitIntervalToNNReal,
    unitInterval.coe_symm_eq] at hexp ⊢
  rw [hexp, pow_add, mul_pow, mul_pow]
  field_simp
  calc
    (((u + v).choose v : ℝ) * (p : ℝ) ^ v * (1 - (p : ℝ)) ^ u * (r : ℝ) ^ u * (r : ℝ) ^ v *
        (u ! : ℝ) * (v ! : ℝ))
        = (p : ℝ) ^ v * (1 - (p : ℝ)) ^ u * (r : ℝ) ^ u * (r : ℝ) ^ v *
            (((u + v).choose v : ℝ) * ((u ! : ℝ) * (v ! : ℝ))) := by ring
    _ = (p : ℝ) ^ v * (1 - (p : ℝ)) ^ u * (r : ℝ) ^ u * (r : ℝ) ^ v * ((u + v)! : ℝ) := by
      rw [hchoose]

/-- Coordinatewise vector Poisson–Binomial thinning (`lem:pois_binom`):
for `μ : Fin n → ℝ≥0` and `p : unitInterval`, pushing forward `poissonBinomJoint μ p` along
`q ↦ (q.1 - q.2, q.2)` equals
`(poissonVecMeasure ((1 - p) • μ)).prod (poissonVecMeasure (p • μ))`. -/
theorem poisson_binomial_thinning_map_eq {n : ℕ} (μ : Fin n → ℝ≥0) (p : unitInterval) :
    (poissonBinomJoint μ p).map
        (fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦ (q.1 - q.2, q.2)) =
      (poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i)).prod
        (poissonVecMeasure (fun i ↦ unitIntervalToNNReal p * μ i)) := by
  refine Measure.ext_of_singleton fun ⟨u, v⟩ ↦ ?_
  have hae : ∀ᵐ q ∂poissonBinomJoint μ p,
      q ∈ {q : (Fin n → ℕ) × (Fin n → ℕ) | ∃ w, q = (w + q.2, q.2)} := by
    rw [poissonBinomJoint_def]
    refine Measure.ae_compProd_of_ae_ae MeasurableSet.of_discrete ?_
    filter_upwards with y
    have hcoord : ∀ i : Fin n, ∀ᵐ ω ∂binomVecLaw y p, ω i ≤ y i := fun i ↦ by
      have hmp : MeasurePreserving (fun ω : Fin n → ℕ ↦ ω i) (binomVecLaw y p)
          (binomial (y i) p) := by
        rw [binomVecLaw_def]
        exact measurePreserving_eval (fun j ↦ binomial (y j) p) i
      exact ae_le_of_hasLaw_binomial hmp.hasLaw
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    exact ⟨y - ω, Prod.ext (funext fun i ↦ (Nat.sub_add_cancel (hω i)).symm) rfl⟩
  have huniq : ∀ q : (Fin n → ℕ) × (Fin n → ℕ), ∀ u' v' : Fin n → ℕ,
      (∃ w, q = (w + q.2, q.2)) → ((q.1 - q.2, q.2) = (u', v') ↔ q = (u' + v', v')) := by
    rintro q u' v' ⟨w, hw⟩
    rw [hw]
    have hsub : w + q.2 - q.2 = w := funext fun i ↦ Nat.add_sub_cancel (w i) (q.2 i)
    rw [hsub]
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, rfl⟩; exact ⟨add_right_cancel h1, rfl⟩
  rw [poissonBinomJoint_def]
  rw [compProd_map_sub_singleton_discrete (poissonVecMeasure μ) (binomVecKernel p) hae huniq u v,
    binomVecKernel_apply, ← Set.singleton_prod_singleton, Measure.prod_prod, binomVecLaw_def,
    poissonVecMeasure_def, poissonVecMeasure_def, poissonVecMeasure_def,
    Measure.pi_singleton, Measure.pi_singleton, Measure.pi_singleton, Measure.pi_singleton,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h1d := congrArg (fun m : Measure (ℕ × ℕ) ↦ m {(u i, v i)})
    (poisson_binomial_thinning_1d (μ i) p)
  rw [compProd_thinning_1d_singleton (μ i) p (u i) (v i),
    ← Set.singleton_prod_singleton, Measure.prod_prod] at h1d
  simpa using h1d

/-- Synthetic training count `Y* = Y - ω` from a thinned pair `(Y, ω)`. -/
def thinTrainCount {n : ℕ} (q : (Fin n → ℕ) × (Fin n → ℕ)) : Fin n → ℕ :=
  q.1 - q.2

/-- Definitional unfolding of `thinTrainCount`. -/
theorem thinTrainCount_def {n : ℕ} (q : (Fin n → ℕ) × (Fin n → ℕ)) :
    thinTrainCount q = q.1 - q.2 :=
  rfl

/-- Evaluation of `thinTrainCount`. -/
@[simp]
theorem thinTrainCount_apply {n : ℕ} (q : (Fin n → ℕ) × (Fin n → ℕ)) (i : Fin n) :
    thinTrainCount q i = q.1 i - q.2 i :=
  rfl

/-- Synthetic test vector `Y† = ((1 - p) / p) ω` embedded in `EuclideanSpace ℝ (Fin n)`. -/
def thinTestEuclid {n : ℕ} (p : unitInterval) (q : (Fin n → ℕ) × (Fin n → ℕ)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ ((1 - (p : ℝ)) / (p : ℝ)) * (q.2 i : ℝ))

/-- Definitional unfolding of `thinTestEuclid`. -/
theorem thinTestEuclid_def {n : ℕ} (p : unitInterval) (q : (Fin n → ℕ) × (Fin n → ℕ)) :
    thinTestEuclid p q = WithLp.toLp 2 (fun i ↦ ((1 - (p : ℝ)) / (p : ℝ)) * (q.2 i : ℝ)) :=
  rfl

/-- Coordinate evaluation of `thinTestEuclid`. -/
@[simp]
theorem thinTestEuclid_apply {n : ℕ} (p : unitInterval) (q : (Fin n → ℕ) × (Fin n → ℕ))
    (i : Fin n) :
    thinTestEuclid p q i = ((1 - (p : ℝ)) / (p : ℝ)) * (q.2 i : ℝ) :=
  rfl

/-- **Poisson–Binomial thinning, part (i)** (`lem:pois_binom`):
`Y* = Y - ω` and `Y† = ((1 - p) / p) ω` are independent under `poissonBinomJoint μ p`. -/
theorem poisson_binomial_thinning_indep {n : ℕ} (μ : Fin n → ℝ≥0) (p : unitInterval) :
    IndepFun (thinTrainCount (n := n)) (thinTestEuclid p) (poissonBinomJoint μ p) := by
  let P1 := poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i)
  let P2 := poissonVecMeasure (fun i ↦ unitIntervalToNNReal p * μ i)
  let g2 : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) :=
    fun v ↦ WithLp.toLp 2 (fun i ↦ ((1 - (p : ℝ)) / (p : ℝ)) * (v i : ℝ))
  have hind_prod : (fun u : (Fin n → ℕ) × (Fin n → ℕ) ↦ u.1) ⟂ᵢ[P1.prod P2]
      (fun u : (Fin n → ℕ) × (Fin n → ℕ) ↦ g2 u.2) :=
    indepFun_prod measurable_id Measurable.of_discrete
  have hind_comp :=
    (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp hind_prod
  refine (indepFun_iff_map_prod_eq_prod_map_map .of_discrete .of_discrete).mpr ?_
  have heq_pair : (fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦
      (thinTrainCount q, thinTestEuclid p q)) =
      (fun u : (Fin n → ℕ) × (Fin n → ℕ) ↦ (u.1, g2 u.2)) ∘
        (fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦ (q.1 - q.2, q.2)) := rfl
  have heq_fst : (thinTrainCount (n := n)) =
      Prod.fst ∘ (fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦ (q.1 - q.2, q.2)) := rfl
  have heq_snd : (thinTestEuclid (n := n) p) =
      (fun u : (Fin n → ℕ) × (Fin n → ℕ) ↦ g2 u.2) ∘
        (fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦ (q.1 - q.2, q.2)) := rfl
  rw [heq_pair, heq_fst, heq_snd, ← Measure.map_map .of_discrete .of_discrete,
    ← Measure.map_map .of_discrete .of_discrete, ← Measure.map_map .of_discrete .of_discrete,
    poisson_binomial_thinning_map_eq μ p]
  exact hind_comp

/-- **Poisson–Binomial thinning, part (iii), training law** (`lem:pois_binom`):
`Y* = Y - ω` has distribution `poissonVecMeasure ((1 - p) • μ)`. -/
theorem poisson_binomial_thinning_hasLaw_train {n : ℕ} (μ : Fin n → ℝ≥0) (p : unitInterval) :
    HasLaw (thinTrainCount (n := n))
      (poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i))
      (poissonBinomJoint μ p) := by
  refine ⟨.of_discrete, ?_⟩
  have heq : (thinTrainCount (n := n)) =
      Prod.fst ∘ (fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦ (q.1 - q.2, q.2)) := rfl
  rw [heq, ← Measure.map_map .of_discrete .of_discrete, poisson_binomial_thinning_map_eq,
    Measure.map_fst_prod, measure_univ, one_smul]

/-- **Poisson–Binomial thinning, part (iii), noise law**:
`ω` has distribution `poissonVecMeasure (p • μ)`. -/
theorem poisson_binomial_thinning_hasLaw_noise {n : ℕ} (μ : Fin n → ℝ≥0) (p : unitInterval) :
    HasLaw (Prod.snd : (Fin n → ℕ) × (Fin n → ℕ) → Fin n → ℕ)
      (poissonVecMeasure (fun i ↦ unitIntervalToNNReal p * μ i))
      (poissonBinomJoint μ p) := by
  refine ⟨.of_discrete, ?_⟩
  have heq : (Prod.snd : (Fin n → ℕ) × (Fin n → ℕ) → Fin n → ℕ) =
      Prod.snd ∘ (fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦ (q.1 - q.2, q.2)) := rfl
  rw [heq, ← Measure.map_map .of_discrete .of_discrete, poisson_binomial_thinning_map_eq,
    Measure.map_snd_prod, measure_univ, one_smul]

/-- Integrability of `natVecToEuclid ∘ thinTrainCount` under `poissonBinomJoint μ p`. -/
theorem integrable_natVecToEuclid_thinTrainCount {n : ℕ} (μ : Fin n → ℝ≥0) (p : unitInterval) :
    Integrable (fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦ natVecToEuclid (thinTrainCount q))
      (poissonBinomJoint μ p) := by
  rw [integrable_piLp_iff]
  intro i
  have hlaw := poisson_binomial_thinning_hasLaw_train μ p
  have hint := integrable_coord_poissonVecMeasure
    (fun j ↦ unitIntervalToNNReal (unitInterval.symm p) * μ j) i
  simpa [Function.comp_def] using hlaw.integrable_comp hint

/-- Integrability of `thinTestEuclid p` under `poissonBinomJoint μ p`. -/
theorem integrable_thinTestEuclid {n : ℕ} (μ : Fin n → ℝ≥0) (p : unitInterval) :
    Integrable (thinTestEuclid (n := n) p) (poissonBinomJoint μ p) := by
  rw [integrable_piLp_iff]
  intro i
  have hlaw := poisson_binomial_thinning_hasLaw_noise μ p
  have hint : Integrable (fun y : Fin n → ℕ ↦ ((1 - (p : ℝ)) / (p : ℝ)) * (y i : ℝ))
      (poissonVecMeasure (fun j ↦ unitIntervalToNNReal p * μ j)) :=
    (integrable_coord_poissonVecMeasure (fun j ↦ unitIntervalToNNReal p * μ j) i).const_mul _
  simpa [Function.comp_def, thinTestEuclid_apply] using hlaw.integrable_comp hint

/-- Coordinatewise expectation identity for `lem:pois_binom` part (ii). -/
theorem poisson_binomial_thinning_coord_mean_eq {n : ℕ} (μ : Fin n → ℝ≥0) {p : unitInterval}
    (hp : 0 < (p : ℝ)) (i : Fin n) :
    ∫ q, (thinTrainCount q i : ℝ) ∂poissonBinomJoint μ p =
      ∫ q, thinTestEuclid p q i ∂poissonBinomJoint μ p := by
  have hlaw_tr := poisson_binomial_thinning_hasLaw_train μ p
  have hlaw_no := poisson_binomial_thinning_hasLaw_noise μ p
  have h1 : ∫ q, (thinTrainCount q i : ℝ) ∂poissonBinomJoint μ p =
      ((1 - (p : ℝ)) * (μ i : ℝ)) := by
    have hcomp := hlaw_tr.integral_comp (f := fun y : Fin n → ℕ ↦ (y i : ℝ))
      Measurable.of_discrete.aestronglyMeasurable
    simp only [Function.comp_def] at hcomp
    rw [hcomp, integral_coord_poissonVecMeasure]
    simp [unitInterval.coe_symm_eq]
  have h2 : ∫ q, thinTestEuclid p q i ∂poissonBinomJoint μ p =
      ((1 - (p : ℝ)) * (μ i : ℝ)) := by
    have hcomp := hlaw_no.integral_comp
      (f := fun y : Fin n → ℕ ↦ ((1 - (p : ℝ)) / (p : ℝ)) * (y i : ℝ))
      Measurable.of_discrete.aestronglyMeasurable
    simp only [Function.comp_def] at hcomp
    have heqf : (fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦ thinTestEuclid p q i) =
        fun q ↦ ((1 - (p : ℝ)) / (p : ℝ)) * (q.2 i : ℝ) :=
      funext fun q ↦ thinTestEuclid_apply p q i
    rw [heqf, hcomp, integral_const_mul, integral_coord_poissonVecMeasure]
    simp only [NNReal.coe_mul, coe_unitIntervalToNNReal]
    have hp0 : (p : ℝ) ≠ 0 := hp.ne'
    field_simp
  rw [h1, h2]

/-- **Poisson–Binomial thinning, part (ii)** (`lem:pois_binom`):
for `0 < (p : ℝ)`, `E[Y*] = E[Y†]`. -/
theorem poisson_binomial_thinning_mean_eq {n : ℕ} (μ : Fin n → ℝ≥0) {p : unitInterval}
    (hp : 0 < (p : ℝ)) :
    ∫ q, natVecToEuclid (thinTrainCount q) ∂poissonBinomJoint μ p =
      ∫ q, thinTestEuclid p q ∂poissonBinomJoint μ p := by
  have htr : ∀ i, Integrable (fun q ↦ natVecToEuclid (thinTrainCount q) i)
      (poissonBinomJoint μ p) := fun i ↦
    (integrable_piLp_iff.mp (integrable_natVecToEuclid_thinTrainCount μ p)) i
  have hte : ∀ i, Integrable (fun q ↦ thinTestEuclid p q i)
      (poissonBinomJoint μ p) := fun i ↦
    (integrable_piLp_iff.mp (integrable_thinTestEuclid μ p)) i
  ext i
  rw [eval_integral_piLp htr i, eval_integral_piLp hte i]
  simpa using poisson_binomial_thinning_coord_mean_eq μ hp i

/-! ### Coupled bootstrap estimator and unbiasedness (`eq:cb_noise`, `cor:cb_bregman`) -/

/-- Markov kernel generating `B` i.i.d. binomial thinning vectors `ω^b | Y ~ Binom(Y, p)`
(`eq:cb_noise`). -/
def cbNoiseKernel {n : ℕ} (B : ℕ) (p : unitInterval) :
    Kernel (Fin n → ℕ) (Fin B → Fin n → ℕ) :=
  Kernel.ofFunOfCountable (fun y ↦ Measure.pi fun _ : Fin B ↦ binomVecLaw y p)

/-- Definitional unfolding of `cbNoiseKernel`. -/
theorem cbNoiseKernel_def {n : ℕ} (B : ℕ) (p : unitInterval) :
    cbNoiseKernel (n := n) B p =
      Kernel.ofFunOfCountable (fun y ↦ Measure.pi fun _ : Fin B ↦ binomVecLaw y p) :=
  rfl

/-- Evaluation of `cbNoiseKernel`. -/
@[simp]
theorem cbNoiseKernel_apply {n : ℕ} (B : ℕ) (p : unitInterval) (y : Fin n → ℕ) :
    cbNoiseKernel B p y = Measure.pi fun _ : Fin B ↦ binomVecLaw y p :=
  rfl

instance instIsMarkovKernelCbNoiseKernel {n : ℕ} (B : ℕ) (p : unitInterval) :
    IsMarkovKernel (cbNoiseKernel (n := n) B p) :=
  ⟨fun y ↦ by rw [cbNoiseKernel_apply]; infer_instance⟩

/-- Joint measure `(Y, ω^1, ..., ω^B)` under `Y ~ Pois(μ)` and i.i.d. `ω^b | Y ~ Binom(Y, p)`. -/
def cbJointMeasure {n B : ℕ} (μ : Fin n → ℝ≥0) (p : unitInterval) :
    Measure ((Fin n → ℕ) × (Fin B → Fin n → ℕ)) :=
  (poissonVecMeasure μ).compProd (cbNoiseKernel B p)

/-- Definitional unfolding of `cbJointMeasure`. -/
theorem cbJointMeasure_def {n B : ℕ} (μ : Fin n → ℝ≥0) (p : unitInterval) :
    cbJointMeasure μ p = (poissonVecMeasure μ).compProd (cbNoiseKernel B p) :=
  rfl

instance instIsProbabilityMeasureCbJointMeasure {n B : ℕ} (μ : Fin n → ℝ≥0) (p : unitInterval) :
    IsProbabilityMeasure (cbJointMeasure (n := n) (B := B) μ p) := by
  rw [cbJointMeasure_def]
  infer_instance

/-- Marginal law of `(Y, ω^b)` under `cbJointMeasure μ p` equals `poissonBinomJoint μ p`. -/
theorem map_cbJointMeasure_coord {n B : ℕ} (μ : Fin n → ℝ≥0) (p : unitInterval) (b : Fin B) :
    (cbJointMeasure μ p).map (fun z : (Fin n → ℕ) × (Fin B → Fin n → ℕ) ↦ (z.1, z.2 b)) =
      poissonBinomJoint μ p := by
  rw [cbJointMeasure_def, poissonBinomJoint_def]
  have heq : (fun z : (Fin n → ℕ) × (Fin B → Fin n → ℕ) ↦ (z.1, z.2 b)) =
      Prod.map id (Function.eval b) := rfl
  rw [heq, ← Measure.compProd_map (measurable_pi_apply b)]
  congr 1
  ext1 y
  rw [Kernel.map_apply _ (measurable_pi_apply b), cbNoiseKernel_apply, binomVecKernel_apply]
  exact (measurePreserving_eval (fun _ : Fin B ↦ binomVecLaw y p) b).map_eq

/-- Synthetic training count `Y^{*,b} = Y - ω^b` (`eq:cb_noise`). -/
def cbTrainCount {n B : ℕ} (b : Fin B) (z : (Fin n → ℕ) × (Fin B → Fin n → ℕ)) : Fin n → ℕ :=
  z.1 - z.2 b

/-- Definitional unfolding of `cbTrainCount`. -/
theorem cbTrainCount_def {n B : ℕ} (b : Fin B) (z : (Fin n → ℕ) × (Fin B → Fin n → ℕ)) :
    cbTrainCount b z = z.1 - z.2 b :=
  rfl

/-- Evaluation of `cbTrainCount`. -/
@[simp]
theorem cbTrainCount_apply {n B : ℕ} (b : Fin B) (z : (Fin n → ℕ) × (Fin B → Fin n → ℕ))
    (i : Fin n) :
    cbTrainCount b z i = z.1 i - z.2 b i :=
  rfl

/-- Synthetic test vector `Y^{\dagger,b} = ((1 - p) / p) ω^b` in `EuclideanSpace ℝ (Fin n)`
(`eq:cb_noise`). -/
def cbTestEuclid {n B : ℕ} (p : unitInterval) (b : Fin B)
    (z : (Fin n → ℕ) × (Fin B → Fin n → ℕ)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ ((1 - (p : ℝ)) / (p : ℝ)) * (z.2 b i : ℝ))

/-- Definitional unfolding of `cbTestEuclid`. -/
theorem cbTestEuclid_def {n B : ℕ} (p : unitInterval) (b : Fin B)
    (z : (Fin n → ℕ) × (Fin B → Fin n → ℕ)) :
    cbTestEuclid p b z = WithLp.toLp 2 (fun i ↦ ((1 - (p : ℝ)) / (p : ℝ)) * (z.2 b i : ℝ)) :=
  rfl

/-- Coordinate evaluation of `cbTestEuclid`. -/
@[simp]
theorem cbTestEuclid_apply {n B : ℕ} (p : unitInterval) (b : Fin B)
    (z : (Fin n → ℕ) × (Fin B → Fin n → ℕ)) (i : Fin n) :
    cbTestEuclid p b z i = ((1 - (p : ℝ)) / (p : ℝ)) * (z.2 b i : ℝ) :=
  rfl

/-- Single-draw coupled bootstrap summand
`D_φ(Y†, g(Y*)) + φ(Y*) - φ(Y†)` on `(Fin n → ℕ) × (Fin n → ℕ)`. -/
def cbSingleScore {n : ℕ} (phi : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (p : unitInterval)
    (q : (Fin n → ℕ) × (Fin n → ℕ)) : ℝ :=
  bregmanDivergence phi (thinTestEuclid p q) (g (thinTrainCount q)) +
    phi (natVecToEuclid (thinTrainCount q)) - phi (thinTestEuclid p q)

/-- Definitional unfolding of `cbSingleScore`. -/
theorem cbSingleScore_def {n : ℕ} (phi : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (p : unitInterval)
    (q : (Fin n → ℕ) × (Fin n → ℕ)) :
    cbSingleScore phi g p q =
      bregmanDivergence phi (thinTestEuclid p q) (g (thinTrainCount q)) +
        phi (natVecToEuclid (thinTrainCount q)) - phi (thinTestEuclid p q) :=
  rfl

/-- Coupled bootstrap estimator `CB_p(g)` (`eq:cb_bregman`):
`B⁻¹ ∑ b, (D_φ(Y^{\dagger,b}, g(Y^{*,b})) + φ(Y^{*,b}) - φ(Y^{\dagger,b}))`. -/
def cbEstimator {n : ℕ} (B : ℕ) (phi : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (p : unitInterval)
    (z : (Fin n → ℕ) × (Fin B → Fin n → ℕ)) : ℝ :=
  (B : ℝ)⁻¹ * ∑ b : Fin B,
    (bregmanDivergence phi (cbTestEuclid p b z) (g (cbTrainCount b z)) +
      phi (natVecToEuclid (cbTrainCount b z)) - phi (cbTestEuclid p b z))

/-- Definitional unfolding of `cbEstimator`. -/
theorem cbEstimator_def {n : ℕ} (B : ℕ) (phi : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (p : unitInterval)
    (z : (Fin n → ℕ) × (Fin B → Fin n → ℕ)) :
    cbEstimator B phi g p z =
      (B : ℝ)⁻¹ * ∑ b : Fin B,
        (bregmanDivergence phi (cbTestEuclid p b z) (g (cbTrainCount b z)) +
          phi (natVecToEuclid (cbTrainCount b z)) - phi (cbTestEuclid p b z)) :=
  rfl

/-- Expressing `cbEstimator` as the average of `cbSingleScore` over `b : Fin B`. -/
theorem cbEstimator_eq_avg_singleScore {n : ℕ} (B : ℕ) (phi : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (p : unitInterval)
    (z : (Fin n → ℕ) × (Fin B → Fin n → ℕ)) :
    cbEstimator B phi g p z =
      (B : ℝ)⁻¹ * ∑ b : Fin B, cbSingleScore phi g p (z.1, z.2 b) :=
  rfl

/-- Specialization of `cbEstimator` to squared Euclidean loss (`eq:cb_sqr`). -/
theorem cbEstimator_sqPotential {n : ℕ} (B : ℕ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (p : unitInterval)
    (z : (Fin n → ℕ) × (Fin B → Fin n → ℕ)) :
    cbEstimator B sqPotential g p z =
      (B : ℝ)⁻¹ * ∑ b : Fin B,
        (‖cbTestEuclid p b z - g (cbTrainCount b z)‖ ^ 2 +
          ‖natVecToEuclid (cbTrainCount b z)‖ ^ 2 - ‖cbTestEuclid p b z‖ ^ 2) := by
  simp [cbEstimator_def, bregmanDivergence_sqPotential, sqPotential_def]

/-- Specialization of `cbEstimator` to Poisson deviance (repaired `eq:cb_dev`) when `g` outputs
strictly positive coordinates. -/
theorem cbEstimator_negEntropyPotential {n : ℕ} (B : ℕ)
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)} (hg_pos : ∀ y i, 0 < (g y) i)
    (p : unitInterval) (z : (Fin n → ℕ) × (Fin B → Fin n → ℕ)) :
    cbEstimator B negEntropyPotential g p z =
      (2 : ℝ) * (B : ℝ)⁻¹ * ∑ b : Fin B, ∑ i : Fin n,
        ((cbTrainCount b z i : ℝ) * (Real.log (cbTrainCount b z i : ℝ) - 1) -
          cbTestEuclid p b z i * Real.log ((g (cbTrainCount b z)) i) +
          (g (cbTrainCount b z)) i) := by
  rw [cbEstimator_def]
  have hterm : ∀ b : Fin B,
      bregmanDivergence negEntropyPotential (cbTestEuclid p b z) (g (cbTrainCount b z)) +
        negEntropyPotential (natVecToEuclid (cbTrainCount b z)) -
        negEntropyPotential (cbTestEuclid p b z) =
      2 * ∑ i : Fin n,
        ((cbTrainCount b z i : ℝ) * (Real.log (cbTrainCount b z i : ℝ) - 1) -
          cbTestEuclid p b z i * Real.log ((g (cbTrainCount b z)) i) +
          (g (cbTrainCount b z)) i) := by
    intro b
    have htest_nn : ∀ i : Fin n, 0 ≤ cbTestEuclid p b z i := fun i ↦ by
      rw [cbTestEuclid_apply]
      have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
      have hp1 : 0 ≤ 1 - (p : ℝ) := unitInterval.one_sub_nonneg p
      positivity
    rw [bregmanDivergence_negEntropyPotential htest_nn (hg_pos (cbTrainCount b z)),
      poissonDeviance_def, negEntropyPotential_def, negEntropyPotential_def]
    have hsub :
        (2 * ∑ i : Fin n,
            (cbTestEuclid p b z i * Real.log (cbTestEuclid p b z i / (g (cbTrainCount b z)) i) +
              (g (cbTrainCount b z)) i - cbTestEuclid p b z i)) +
          (2 * ∑ i : Fin n,
            (natVecToEuclid (cbTrainCount b z) i *
              (Real.log (natVecToEuclid (cbTrainCount b z) i) - 1))) -
          (2 * ∑ i : Fin n,
            (cbTestEuclid p b z i * (Real.log (cbTestEuclid p b z i) - 1))) =
        2 * ∑ i : Fin n,
          ((cbTestEuclid p b z i * Real.log (cbTestEuclid p b z i / (g (cbTrainCount b z)) i) +
            (g (cbTrainCount b z)) i - cbTestEuclid p b z i) +
            (natVecToEuclid (cbTrainCount b z) i *
              (Real.log (natVecToEuclid (cbTrainCount b z) i) - 1)) -
            (cbTestEuclid p b z i * (Real.log (cbTestEuclid p b z i) - 1))) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hsub]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgi : (g (cbTrainCount b z)) i ≠ 0 := (hg_pos (cbTrainCount b z) i).ne'
    rcases eq_or_lt_of_le (htest_nn i) with h0 | hpos
    · rw [← h0, natVecToEuclid_apply]
      simp only [zero_div, Real.log_zero, zero_mul, sub_zero, zero_add]
      ring
    · rw [Real.log_div hpos.ne' hgi, natVecToEuclid_apply]
      ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Deviance CB estimator applied to a padded nonnegative algorithm `paddedEstimator g c`
(`paper.tex:608–610`). -/
theorem cbEstimator_negEntropyPotential_padded {n : ℕ} (B : ℕ)
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hc : 0 < c) (hg : ∀ y i, 0 ≤ (g y) i)
    (p : unitInterval) (z : (Fin n → ℕ) × (Fin B → Fin n → ℕ)) :
    cbEstimator B negEntropyPotential (paddedEstimator g c) p z =
      (2 : ℝ) * (B : ℝ)⁻¹ * ∑ b : Fin B, ∑ i : Fin n,
        ((cbTrainCount b z i : ℝ) * (Real.log (cbTrainCount b z i : ℝ) - 1) -
          cbTestEuclid p b z i * Real.log ((paddedEstimator g c (cbTrainCount b z)) i) +
          (paddedEstimator g c (cbTrainCount b z)) i) :=
  cbEstimator_negEntropyPotential B (paddedEstimator_pos hc hg) p z

/-- Mean-shrunken population test error `Err_p(g)` (`eq:test_error_p`) under Poisson rate
`(1 - p) • μ`. -/
def shrunkTestError {n : ℕ} (phi : EuclideanSpace ℝ (Fin n) → ℝ) (μ : Fin n → ℝ≥0)
    (p : unitInterval) (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  testError phi (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i) g

/-- Definitional unfolding of `shrunkTestError`. -/
theorem shrunkTestError_def {n : ℕ} (phi : EuclideanSpace ℝ (Fin n) → ℝ) (μ : Fin n → ℝ≥0)
    (p : unitInterval) (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) :
    shrunkTestError phi μ p g =
      testError phi (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i) g :=
  rfl

/-- At `p = 0`, `shrunkTestError` reduces to `testError`. -/
@[simp]
theorem shrunkTestError_zero {n : ℕ} (phi : EuclideanSpace ℝ (Fin n) → ℝ) (μ : Fin n → ℝ≥0)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) :
    shrunkTestError phi μ 0 g = testError phi μ g := by
  have heq : (fun i : Fin n ↦ unitIntervalToNNReal (unitInterval.symm (0 : unitInterval)) * μ i) =
      μ := by
    ext1 i
    apply NNReal.coe_injective
    simp
  rw [shrunkTestError_def, heq]

/-- **Unbiasedness of a single coupled bootstrap draw** (`eq:cb_idea` + `lem:pois_binom`):
for `0 < (p : ℝ)` and finite expectations, `E[cbSingleScore φ g p] = shrunkTestError φ μ p g`. -/
theorem integral_cbSingleScore {n : ℕ} {phi : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Fin n → ℝ≥0} {p : unitInterval} (hp : 0 < (p : ℝ))
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)}
    (hphiY : Integrable (fun y : Fin n → ℕ ↦ phi (natVecToEuclid y))
      (poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i)))
    (hphiW : Integrable (fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦ phi (thinTestEuclid p q))
      (poissonBinomJoint μ p))
    (hphig : Integrable (fun y : Fin n → ℕ ↦ phi (g y))
      (poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i)))
    (hgg : Integrable (fun y : Fin n → ℕ ↦ ∑ i : Fin n, partialDeriv phi i (g y) * (g y) i)
      (poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i)))
    (hgrad : ∀ i : Fin n, Integrable (fun y : Fin n → ℕ ↦ partialDeriv phi i (g y))
      (poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i)))
    (hDW : Integrable (fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦
      bregmanDivergence phi (thinTestEuclid p q) (g (thinTrainCount q)))
      (poissonBinomJoint μ p)) :
    ∫ q, cbSingleScore phi g p q ∂poissonBinomJoint μ p = shrunkTestError phi μ p g := by
  let μp : Fin n → ℝ≥0 := fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i
  let Q : Measure (((Fin n → ℕ) × (Fin n → ℕ)) × (Fin n → ℕ)) :=
    (poissonBinomJoint μ p).prod (poissonVecMeasure μp)
  let U : ((Fin n → ℕ) × (Fin n → ℕ)) × (Fin n → ℕ) → Fin n → ℕ := fun x ↦ thinTrainCount x.1
  let V : ((Fin n → ℕ) × (Fin n → ℕ)) × (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ natVecToEuclid x.2
  let W : ((Fin n → ℕ) × (Fin n → ℕ)) × (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ thinTestEuclid p x.1
  have hUV : IndepFun U V Q := indepFun_prod .of_discrete .of_discrete
  have hUW : IndepFun U W Q := by
    have hind := poisson_binomial_thinning_indep μ p
    have hmp_fst : MeasurePreserving Prod.fst Q (poissonBinomJoint μ p) := measurePreserving_fst
    have heq_map : Q.map (fun x ↦ (U x, W x)) =
        (poissonBinomJoint μ p).map (fun q ↦ (thinTrainCount q, thinTestEuclid p q)) := by
      rw [show (fun x : ((Fin n → ℕ) × (Fin n → ℕ)) × (Fin n → ℕ) ↦ (U x, W x)) =
          (fun q ↦ (thinTrainCount q, thinTestEuclid p q)) ∘ Prod.fst from rfl,
        ← Measure.map_map .of_discrete measurable_fst, hmp_fst.map_eq]
    have heq_U : Q.map U = (poissonBinomJoint μ p).map thinTrainCount := by
      rw [show U = thinTrainCount ∘ Prod.fst from rfl,
        ← Measure.map_map .of_discrete measurable_fst, hmp_fst.map_eq]
    have heq_W : Q.map W = (poissonBinomJoint μ p).map (thinTestEuclid p) := by
      rw [show W = thinTestEuclid p ∘ Prod.fst from rfl,
        ← Measure.map_map .of_discrete measurable_fst, hmp_fst.map_eq]
    refine (indepFun_iff_map_prod_eq_prod_map_map .of_discrete .of_discrete).mpr ?_
    rw [heq_map, heq_U, heq_W]
    exact hind.map_prod_eq_prod_map_map .of_discrete .of_discrete
  have hlaw_tr := poisson_binomial_thinning_hasLaw_train μ p
  have hlaw_U : HasLaw U (poissonVecMeasure μp) Q := by
    refine ⟨.of_discrete, ?_⟩
    rw [show U = thinTrainCount ∘ Prod.fst from rfl,
      ← Measure.map_map .of_discrete measurable_fst, measurePreserving_fst.map_eq, hlaw_tr.map_eq]
  have hlaw_V : HasLaw (fun x : ((Fin n → ℕ) × (Fin n → ℕ)) × (Fin n → ℕ) ↦ x.2)
      (poissonVecMeasure μp) Q := measurePreserving_snd.hasLaw
  have hmean : ∀ i : Fin n, ∫ x, (V x) i ∂Q = ∫ x, (W x) i ∂Q := fun i ↦ by
    have hVi : ∫ x, (V x) i ∂Q = ∫ y, (y i : ℝ) ∂poissonVecMeasure μp := by
      have hmp := measurePreserving_snd (μ := poissonBinomJoint μ p) (ν := poissonVecMeasure μp)
      rw [show (fun x ↦ (V x) i) = (fun y : Fin n → ℕ ↦ (y i : ℝ)) ∘ Prod.snd from rfl,
        ← hmp.map_eq, integral_map hmp.measurable.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
      rfl
    have hWi : ∫ x, (W x) i ∂Q = ∫ q, thinTestEuclid p q i ∂poissonBinomJoint μ p := by
      have hmp := measurePreserving_fst (μ := poissonBinomJoint μ p) (ν := poissonVecMeasure μp)
      rw [show (fun x ↦ (W x) i) = (fun q ↦ thinTestEuclid p q i) ∘ Prod.fst from rfl,
        ← hmp.map_eq, integral_map hmp.measurable.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
      rfl
    have htr_i : ∫ q, (thinTrainCount q i : ℝ) ∂poissonBinomJoint μ p =
        ∫ y, (y i : ℝ) ∂poissonVecMeasure μp := by
      rw [show (fun q ↦ (thinTrainCount q i : ℝ)) =
          (fun y : Fin n → ℕ ↦ (y i : ℝ)) ∘ thinTrainCount from rfl,
        hlaw_tr.integral_comp Measurable.of_discrete.aestronglyMeasurable]
    rw [hVi, hWi, ← htr_i]
    exact poisson_binomial_thinning_coord_mean_eq μ hp i
  have hphiU_Q : Integrable (fun x ↦ phi (natVecToEuclid (U x))) Q := by
    simpa [Function.comp_def] using hlaw_U.integrable_comp hphiY
  have hphiV_Q : Integrable (fun x ↦ phi (V x)) Q := by
    simpa [Function.comp_def, V] using hlaw_V.integrable_comp hphiY
  have hphiW_Q : Integrable (fun x ↦ phi (W x)) Q := by
    simpa [Function.comp_def, W] using measurePreserving_fst.hasLaw.integrable_comp hphiW
  have hphig_Q : Integrable (fun x ↦ phi (g (U x))) Q := by
    simpa [Function.comp_def] using hlaw_U.integrable_comp hphig
  have hgg_Q :
      Integrable (fun x ↦ ∑ i : Fin n, partialDeriv phi i (g (U x)) * (g (U x)) i) Q := by
    simpa [Function.comp_def] using hlaw_U.integrable_comp hgg
  have hgrad_Q : ∀ i : Fin n, Integrable (fun x ↦ partialDeriv phi i (g (U x))) Q := fun i ↦ by
    simpa [Function.comp_def] using hlaw_U.integrable_comp (hgrad i)
  have hVi_Q : Integrable V Q := by
    rw [integrable_piLp_iff]
    intro i
    rw [show (fun x ↦ V x i) = (fun y : Fin n → ℕ ↦ (y i : ℝ)) ∘ Prod.snd from rfl]
    exact hlaw_V.integrable_comp (integrable_coord_poissonVecMeasure μp i)
  have hWi_Q : Integrable W Q := by
    simpa [Function.comp_def, W] using
      measurePreserving_fst.hasLaw.integrable_comp (integrable_thinTestEuclid μ p)
  have hDW_Q : Integrable (fun x ↦ bregmanDivergence phi (W x) (g (U x))) Q := by
    simpa [Function.comp_def, U, W] using measurePreserving_fst.hasLaw.integrable_comp hDW
  have h3 := three_point_expectation hUV hUW .of_discrete hphiV_Q hphiW_Q hphig_Q hgg_Q hgrad_Q
    hVi_Q hWi_Q
  have hzero : ∑ i : Fin n, (∫ x, partialDeriv phi i (g (U x)) ∂Q) *
      ((∫ x, (W x) i ∂Q) - (∫ x, (V x) i ∂Q)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hmean i, sub_self, mul_zero]
  have hphi_eq : ∫ x, phi (natVecToEuclid (U x)) ∂Q = ∫ x, phi (V x) ∂Q := by
    have h1 : ∫ x, phi (natVecToEuclid (U x)) ∂Q =
        ∫ y : Fin n → ℕ, phi (natVecToEuclid y) ∂poissonVecMeasure μp := by
      rw [show (fun x ↦ phi (natVecToEuclid (U x))) =
          (fun y : Fin n → ℕ ↦ phi (natVecToEuclid y)) ∘ U from rfl,
        hlaw_U.integral_comp Measurable.of_discrete.aestronglyMeasurable]
    have h2 : ∫ x, phi (V x) ∂Q =
        ∫ y : Fin n → ℕ, phi (natVecToEuclid y) ∂poissonVecMeasure μp := by
      rw [show (fun x ↦ phi (V x)) =
          (fun y : Fin n → ℕ ↦ phi (natVecToEuclid y)) ∘ Prod.snd from rfl,
        hlaw_V.integral_comp Measurable.of_discrete.aestronglyMeasurable]
    rw [h1, h2]
  have hL : ∫ x, (bregmanDivergence phi (W x) (g (U x)) + phi (natVecToEuclid (U x)) -
      phi (W x)) ∂Q = ∫ q, cbSingleScore phi g p q ∂poissonBinomJoint μ p := by
    have hmp := measurePreserving_fst (μ := poissonBinomJoint μ p) (ν := poissonVecMeasure μp)
    rw [show (fun x ↦ bregmanDivergence phi (W x) (g (U x)) + phi (natVecToEuclid (U x)) -
        phi (W x)) = cbSingleScore phi g p ∘ Prod.fst from rfl,
      ← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
    rfl
  have hR : ∫ x, bregmanDivergence phi (V x) (g (U x)) ∂Q = shrunkTestError phi μ p g := by
    have hpair_law :
        HasLaw (fun x : ((Fin n → ℕ) × (Fin n → ℕ)) × (Fin n → ℕ) ↦ (U x, x.2))
          ((poissonVecMeasure μp).prod (poissonVecMeasure μp)) Q := by
      refine ⟨.of_discrete, ?_⟩
      have hind_UV : U ⟂ᵢ[Q] (fun x : ((Fin n → ℕ) × (Fin n → ℕ)) × (Fin n → ℕ) ↦ x.2) :=
        indepFun_prod (Measurable.of_discrete : Measurable thinTrainCount) measurable_id
      rw [hind_UV.map_prod_eq_prod_map_map .of_discrete .of_discrete, hlaw_U.map_eq,
        hlaw_V.map_eq]
    have hmap := hpair_law.integral_comp
      (f := fun r : (Fin n → ℕ) × (Fin n → ℕ) ↦
        bregmanDivergence phi (natVecToEuclid r.2) (g r.1))
      Measurable.of_discrete.aestronglyMeasurable
    have hrhs : ∫ r : (Fin n → ℕ) × (Fin n → ℕ),
        bregmanDivergence phi (natVecToEuclid r.2) (g r.1)
          ∂((poissonVecMeasure μp).prod (poissonVecMeasure μp)) = shrunkTestError phi μ p g := by
      rw [shrunkTestError_def, testError_def]
    rw [← hrhs, ← hmap]
    rfl
  rw [← hL, ← hR]
  erw [integral_sub (hDW_Q.add hphiU_Q) hphiW_Q, integral_add hDW_Q hphiU_Q]
  linarith

/-- **Unbiasedness of the coupled bootstrap estimator** (`cor:cb_bregman`, `eq:test_error_p`):
for any `0 < B`, `0 < (p : ℝ)`, and integrability of the summand on `poissonBinomJoint μ p`,
`E[CB_p(g)] = Err_p(g)`. -/
theorem integral_cbEstimator {n B : ℕ} (hB : 0 < B)
    {phi : EuclideanSpace ℝ (Fin n) → ℝ} {μ : Fin n → ℝ≥0} {p : unitInterval} (hp : 0 < (p : ℝ))
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)}
    (hphiY : Integrable (fun y : Fin n → ℕ ↦ phi (natVecToEuclid y))
      (poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i)))
    (hphiW : Integrable (fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦ phi (thinTestEuclid p q))
      (poissonBinomJoint μ p))
    (hphig : Integrable (fun y : Fin n → ℕ ↦ phi (g y))
      (poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i)))
    (hgg : Integrable (fun y : Fin n → ℕ ↦ ∑ i : Fin n, partialDeriv phi i (g y) * (g y) i)
      (poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i)))
    (hgrad : ∀ i : Fin n, Integrable (fun y : Fin n → ℕ ↦ partialDeriv phi i (g y))
      (poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i)))
    (hDW : Integrable (fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦
      bregmanDivergence phi (thinTestEuclid p q) (g (thinTrainCount q)))
      (poissonBinomJoint μ p)) :
    ∫ z, cbEstimator B phi g p z ∂cbJointMeasure μ p = shrunkTestError phi μ p g := by
  have hsingle_int : Integrable (cbSingleScore phi g p) (poissonBinomJoint μ p) := by
    have hphi_tr : Integrable (fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦
        phi (natVecToEuclid (thinTrainCount q))) (poissonBinomJoint μ p) := by
      simpa [Function.comp_def] using
        (poisson_binomial_thinning_hasLaw_train μ p).integrable_comp hphiY
    exact (hDW.add hphi_tr).sub hphiW
  have hlaw_b : ∀ b : Fin B,
      HasLaw (fun z : (Fin n → ℕ) × (Fin B → Fin n → ℕ) ↦ (z.1, z.2 b))
        (poissonBinomJoint μ p) (cbJointMeasure μ p) := fun b ↦
    ⟨.of_discrete, map_cbJointMeasure_coord μ p b⟩
  have hterm_int : ∀ b : Fin B,
      Integrable (fun z : (Fin n → ℕ) × (Fin B → Fin n → ℕ) ↦
        cbSingleScore phi g p (z.1, z.2 b)) (cbJointMeasure μ p) := fun b ↦ by
    simpa [Function.comp_def] using (hlaw_b b).integrable_comp hsingle_int
  have hterm_eq : ∀ b : Fin B,
      ∫ z : (Fin n → ℕ) × (Fin B → Fin n → ℕ), cbSingleScore phi g p (z.1, z.2 b)
          ∂cbJointMeasure μ p =
        shrunkTestError phi μ p g := fun b ↦ by
    have hcomp := (hlaw_b b).integral_comp (f := cbSingleScore phi g p)
      Measurable.of_discrete.aestronglyMeasurable
    simp only [Function.comp_def] at hcomp
    rw [hcomp]
    exact integral_cbSingleScore hp hphiY hphiW hphig hgg hgrad hDW
  have havg : (fun z : (Fin n → ℕ) × (Fin B → Fin n → ℕ) ↦ cbEstimator B phi g p z) =
      fun z ↦ (B : ℝ)⁻¹ * ∑ b : Fin B, cbSingleScore phi g p (z.1, z.2 b) :=
    funext (cbEstimator_eq_avg_singleScore B phi g p)
  rw [havg, integral_const_mul, integral_finsetSum Finset.univ fun b _ ↦ hterm_int b]
  simp_rw [hterm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  field_simp

/-! ### Deviance singularity probability comparison (`app:diverging_dev`) -/

/-- For the unbiased deviance estimator (`eq:ue_dev`) with `n = 1`, `g(0) = 0`, and `g(z) ≠ 0` for
`z ≠ 0`, the divergence event `{y | y 0 ≠ 0 ∧ g(y - e_0)_0 = 0}` under `poissonVecMeasure μ` has
probability `e^{-μ_0} μ_0` (`app:diverging_dev`). -/
theorem ue_diverging_deviance_prob (μ : Fin 1 → ℝ≥0)
    {g : (Fin 1 → ℕ) → EuclideanSpace ℝ (Fin 1)}
    (hg0 : (g 0) 0 = 0) (hgpos : ∀ z : Fin 1 → ℕ, z 0 ≠ 0 → (g z) 0 ≠ 0) :
    poissonVecMeasure μ {y : Fin 1 → ℕ | y 0 ≠ 0 ∧ (g (shiftDownCount y 0)) 0 = 0} =
      ENNReal.ofReal (Real.exp (-(μ 0 : ℝ)) * (μ 0 : ℝ)) := by
  have hev : {y : Fin 1 → ℕ | y 0 ≠ 0 ∧ (g (shiftDownCount y 0)) 0 = 0} =
      ({fun _ : Fin 1 ↦ 1} : Set (Fin 1 → ℕ)) := by
    ext y
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hy0, hgz⟩
      have hshift0 : shiftDownCount y 0 = 0 := by
        ext i
        fin_cases i
        by_contra hnz
        exact hgpos (shiftDownCount y 0) hnz hgz
      have hy1 : y 0 - 1 = 0 := by simpa [shiftDownCount_apply_self] using congrArg (· 0) hshift0
      have hy_eq : y 0 = 1 := by omega
      ext i
      fin_cases i
      exact hy_eq
    · rintro rfl
      refine ⟨one_ne_zero, ?_⟩
      have hshift0 : shiftDownCount (fun _ : Fin 1 ↦ 1) 0 = 0 := by
        ext i
        fin_cases i
        simp [shiftDownCount_apply_self]
      rw [hshift0, hg0]
  rw [hev, poissonVecMeasure_def, Measure.pi_singleton, Fin.prod_univ_one, poissonMeasure_singleton]
  simp

/-- Real-valued probability version of `ue_diverging_deviance_prob` (`app:diverging_dev`). -/
theorem ue_diverging_deviance_prob_real (μ : Fin 1 → ℝ≥0)
    {g : (Fin 1 → ℕ) → EuclideanSpace ℝ (Fin 1)}
    (hg0 : (g 0) 0 = 0) (hgpos : ∀ z : Fin 1 → ℕ, z 0 ≠ 0 → (g z) 0 ≠ 0) :
    (poissonVecMeasure μ).real {y : Fin 1 → ℕ | y 0 ≠ 0 ∧ (g (shiftDownCount y 0)) 0 = 0} =
      Real.exp (-(μ 0 : ℝ)) * (μ 0 : ℝ) := by
  rw [measureReal_def, ue_diverging_deviance_prob μ hg0 hgpos,
    ENNReal.toReal_ofReal (by positivity)]

/-- For the coupled bootstrap deviance estimator (`eq:cb_dev`) with `n = 1`, `g(0) = 0`, `g(z) ≠ 0`
for `z ≠ 0`, and `0 < p < 1`, the single-draw divergence event
`{q | Y†_0 ≠ 0 ∧ g(Y*)_0 = 0}` under `poissonBinomJoint μ p` has probability
`e^{-μ_0} (e^{p μ_0} - 1)` (`app:diverging_dev`). -/
theorem cb_diverging_deviance_prob (μ : Fin 1 → ℝ≥0)
    {g : (Fin 1 → ℕ) → EuclideanSpace ℝ (Fin 1)}
    (hg0 : (g 0) 0 = 0) (hgpos : ∀ z : Fin 1 → ℕ, z 0 ≠ 0 → (g z) 0 ≠ 0)
    {p : unitInterval} (hp : (p : ℝ) ∈ Ioo 0 1) :
    poissonBinomJoint μ p
        {q : (Fin 1 → ℕ) × (Fin 1 → ℕ) |
          thinTestEuclid p q 0 ≠ 0 ∧ (g (thinTrainCount q)) 0 = 0} =
      ENNReal.ofReal (Real.exp (-(μ 0 : ℝ)) * (Real.exp ((p : ℝ) * (μ 0 : ℝ)) - 1)) := by
  let S₀ : Set (Fin 1 → ℕ) := {0}
  let S₁ : Set (Fin 1 → ℕ) := ({0} : Set (Fin 1 → ℕ))ᶜ
  have hcoeff_pos : 0 < (1 - (p : ℝ)) / (p : ℝ) :=
    div_pos (sub_pos.mpr hp.2) hp.1
  have hpre : {q : (Fin 1 → ℕ) × (Fin 1 → ℕ) |
        thinTestEuclid p q 0 ≠ 0 ∧ (g (thinTrainCount q)) 0 = 0} =
      (fun q : (Fin 1 → ℕ) × (Fin 1 → ℕ) ↦ (q.1 - q.2, q.2)) ⁻¹' (S₀ ×ˢ S₁) := by
    ext q
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_singleton_iff, mem_compl_iff, S₀, S₁]
    have htest_iff : thinTestEuclid p q 0 ≠ 0 ↔ q.2 ≠ 0 := by
      rw [thinTestEuclid_apply, mul_ne_zero_iff, and_iff_right hcoeff_pos.ne', Nat.cast_ne_zero]
      exact ⟨fun h h0 ↦ h (by simp [h0]), fun h h0 ↦ h (funext fun i ↦ by fin_cases i; exact h0)⟩
    have hg_iff : (g (thinTrainCount q)) 0 = 0 ↔ q.1 - q.2 = 0 := by
      constructor
      · intro hgz
        ext i
        fin_cases i
        by_contra hnz
        exact hgpos (thinTrainCount q) hnz hgz
      · intro hsub
        rw [show thinTrainCount q = 0 from hsub, hg0]
    rw [htest_iff, hg_iff, and_comm]
  rw [hpre, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    poisson_binomial_thinning_map_eq μ p, Measure.prod_prod]
  let r₁ : ℝ≥0 := unitIntervalToNNReal (unitInterval.symm p) * μ 0
  let r₂ : ℝ≥0 := unitIntervalToNNReal p * μ 0
  have hp1 : poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i) S₀ =
      ENNReal.ofReal (Real.exp (-(r₁ : ℝ))) := by
    rw [show S₀ = {0} from rfl, poissonVecMeasure_def, Measure.pi_singleton, Fin.prod_univ_one]
    simpa [r₁] using poissonMeasure_singleton r₁ 0
  have hp2 : poissonVecMeasure (fun i ↦ unitIntervalToNNReal p * μ i) S₁ =
      ENNReal.ofReal (1 - Real.exp (-(r₂ : ℝ))) := by
    have h0 : poissonVecMeasure (fun i ↦ unitIntervalToNNReal p * μ i) ({0} : Set (Fin 1 → ℕ)) =
        ENNReal.ofReal (Real.exp (-(r₂ : ℝ))) := by
      rw [poissonVecMeasure_def, Measure.pi_singleton, Fin.prod_univ_one]
      simpa [r₂] using poissonMeasure_singleton r₂ 0
    have hexp_le : Real.exp (-(r₂ : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [r₂.coe_nonneg])
    rw [show S₁ = ({0} : Set (Fin 1 → ℕ))ᶜ from rfl,
      prob_compl_eq_one_sub (measurableSet_singleton 0), h0, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  rw [hp1, hp2, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  have hr₁ : (r₁ : ℝ) = (1 - (p : ℝ)) * (μ 0 : ℝ) := by
    simp [r₁, unitInterval.coe_symm_eq]
  have hr₂ : (r₂ : ℝ) = (p : ℝ) * (μ 0 : ℝ) := by
    simp [r₂]
  have he : Real.exp (-((1 - (p : ℝ)) * (μ 0 : ℝ))) *
      (1 - Real.exp (-((p : ℝ) * (μ 0 : ℝ)))) =
      Real.exp (-(μ 0 : ℝ)) * (Real.exp ((p : ℝ) * (μ 0 : ℝ)) - 1) := by
    have h1 : Real.exp (-((1 - (p : ℝ)) * (μ 0 : ℝ))) =
        Real.exp (-(μ 0 : ℝ)) * Real.exp ((p : ℝ) * (μ 0 : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp ((p : ℝ) * (μ 0 : ℝ)) * Real.exp (-((p : ℝ) * (μ 0 : ℝ))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [h1, mul_sub, mul_one, mul_assoc, h2, mul_one, mul_sub, mul_one]
  rw [hr₁, hr₂]
  exact he

/-- Real-valued probability version of `cb_diverging_deviance_prob` (`app:diverging_dev`). -/
theorem cb_diverging_deviance_prob_real (μ : Fin 1 → ℝ≥0)
    {g : (Fin 1 → ℕ) → EuclideanSpace ℝ (Fin 1)}
    (hg0 : (g 0) 0 = 0) (hgpos : ∀ z : Fin 1 → ℕ, z 0 ≠ 0 → (g z) 0 ≠ 0)
    {p : unitInterval} (hp : (p : ℝ) ∈ Ioo 0 1) :
    (poissonBinomJoint μ p).real
        {q : (Fin 1 → ℕ) × (Fin 1 → ℕ) |
          thinTestEuclid p q 0 ≠ 0 ∧ (g (thinTrainCount q)) 0 = 0} =
      Real.exp (-(μ 0 : ℝ)) * (Real.exp ((p : ℝ) * (μ 0 : ℝ)) - 1) := by
  have hnn : 0 ≤ Real.exp (-(μ 0 : ℝ)) * (Real.exp ((p : ℝ) * (μ 0 : ℝ)) - 1) := by
    refine mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ?_)
    exact Real.one_le_exp (mul_nonneg hp.1.le (μ 0).coe_nonneg)
  rw [measureReal_def, cb_diverging_deviance_prob μ hg0 hgpos hp, ENNReal.toReal_ofReal hnn]

end Papers.arxiv_2212_01943
