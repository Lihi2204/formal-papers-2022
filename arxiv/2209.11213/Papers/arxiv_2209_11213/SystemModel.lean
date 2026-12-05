module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Karim Banawan, Ahmed Arafa, and Karim G. Seddik, "Timely Multi-Process Estimation with Erasures",
arXiv:2209.11213 (v1), https://arxiv.org/abs/2209.11213. Original paper copyright (c) 2022 Karim
Banawan, Ahmed Arafa, and Karim G. Seddik, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# System Model for Multi-Process Ornstein-Uhlenbeck Remote Estimation

This module formalizes Section II (System Model) of Banawan, Arafa, and Seddik,
*"Timely Multi-Process Estimation with Erasures"* (`arXiv:2209.11213v1`), covering:

1. **Ornstein-Uhlenbeck (OU) process evolution and stationary Gaussian law**:
   The state evolution mapping
   $$X_t^{[k]} = X_s^{[k]} e^{-\theta_k (t - s)} +
     \frac{\sigma_k}{\sqrt{2\theta_k}} e^{-\theta_k (t - s)} W_{e^{2\theta_k (t - s)} - 1},$$
   the Markov transition kernel `ouTransitionKernel` constructed directly on Mathlib's
   `ProbabilityTheory.Kernel` and `ProbabilityTheory.gaussianReal` (with zero-step identity and
   Chapman-Kolmogorov semigroup laws `ouTransitionKernel_zero`, `ouTransitionKernel_add`),
   conditional Gaussian transition law `ouTransitionLaw`, stationary law `ouStationaryLaw`,
   pushforward representation, kernel invariance, and convolution invariance of the stationary
   variance $\sigma_k^2 / (2\theta_k)$.
2. **Sampling frequency constraints, delivery times, AoI, and MAF scheduling**:
   Telescoping inter-sampling sums, `Filter.liminf` total and per-process sampling frequency
   constraints (`MeetsTotalSamplingConstraint`, `MeetsMAFSamplingConstraint`) together with their
   stochastic expectation counterparts (`MeetsStochasticTotalSamplingConstraint`,
   `MeetsStochasticMAFSamplingConstraint`), delivery times, age of information (`aoi`), and
   Maximum-Age-First (`IsMAFChoice`) scheduling properties.
3. **Minimum mean square error (MMSE) estimation and age-penalty MSE**:
   The conditional expectation `mmseEstimate`, instantaneous estimation error `instMSE`,
   measure-theoretic derivation of the conditional mean, conditional MSE, and MMSE optimality
   against `ouTransitionLaw`, analytic properties of `agePenaltyMSE`, and the `Filter.limsup`
   long-term time-average MSE `longTermAvgMSE`.

## Main declarations

* `Papers.arxiv_2209_11213.ouStationaryVar`: stationary variance $\sigma_k^2 / (2\theta_k)$.
* `Papers.arxiv_2209_11213.ouInnovationVar`: Wiener innovation variance
  $e^{2\theta_k (t - s)} - 1$.
* `Papers.arxiv_2209_11213.ouEvolution`: OU sample-path state update from time $s$ to time $t$.
* `Papers.arxiv_2209_11213.ouTransitionKernel`: OU Markov transition kernel on Mathlib's
  `ProbabilityTheory.Kernel` and `ProbabilityTheory.gaussianReal`.
* `Papers.arxiv_2209_11213.ouTransitionLaw`: conditional OU Gaussian transition measure via
  `ouTransitionKernel`.
* `Papers.arxiv_2209_11213.ouStationaryLaw`: stationary OU Gaussian measure via
  `ProbabilityTheory.gaussianReal`.
* `Papers.arxiv_2209_11213.map_ouEvolution_gaussianReal_eq_ouTransitionLaw`: pushforward of the
  Wiener innovation law under `ouEvolution` equals `ouTransitionLaw`.
* `Papers.arxiv_2209_11213.invariant_ouTransitionLaw`: invariance of `ouStationaryLaw` under
  `ouTransitionKernel`.
* `Papers.arxiv_2209_11213.MeetsTotalSamplingConstraint`,
  `Papers.arxiv_2209_11213.MeetsMAFSamplingConstraint`: total and MAF sampling constraints.
* `Papers.arxiv_2209_11213.aoi`, `Papers.arxiv_2209_11213.IsMAFChoice`: AoI and MAF scheduling.
* `Papers.arxiv_2209_11213.mmseEstimate`, `Papers.arxiv_2209_11213.instMSE`,
  `Papers.arxiv_2209_11213.agePenaltyMSE`: MMSE estimator and age-penalty MSE.
* `Papers.arxiv_2209_11213.instMSE_le_integral_sq_sub_ouTransitionLaw`: MMSE optimality.
* `Papers.arxiv_2209_11213.longTermAvgMSE`, `Papers.arxiv_2209_11213.sumMSEPenalty`:
  long-term average MSE and sum-MSE penalty.

## Source correspondence

* Section II, Eq. (1) (, lines 75–80): `ouStationaryVar`, `ouInnovationVar`,
  `ouEvolution`, `ouEvolution_variance_preservation`, `ouTransitionKernel`,
  `ouTransitionKernel_zero`, `ouTransitionKernel_add`, `ouTransitionLaw`, `ouStationaryLaw`,
  `map_ouEvolution_gaussianReal_eq_ouTransitionLaw`, `invariant_ouTransitionLaw`,
  `ouStationaryLaw_conv_innovation_eq`.
* Section II, Eq. (2) (, lines 83–86): `interSamplingSum`,
  `avgInterSamplingLiminf`, `MeetsTotalSamplingConstraint`,
  `MeetsStochasticTotalSamplingConstraint`.
* Section II, Eq. (3) (lines 89–93): `IsMAFChoice`, `isMAFChoice_iff_le`,
  `isMAFChoice_time_invariant`, `exists_isMAFChoice`.
* Section II, Eq. (4) (, lines 93–96): `MeetsMAFSamplingConstraint`,
  `MeetsStochasticMAFSamplingConstraint`, `perProcessSamplingPeriod_eq`,
  `meetsMAFSamplingConstraint_of_periodic`, `meetsMAFSamplingConstraint_of_equalShare`.
* Section II, Eqs. (5)–(6) (, lines 98–105): `deliveryTime`, `aoi`,
  `aoi_deliveryTime`, `aoi_deliveryTime_add`, `aoi_nonneg_of_deliveryTime_le`.
* Section II, Eqs. (7)–(9) (, lines 107–116): `mmseEstimate`, `instMSE`,
  `agePenaltyMSE`, `integral_ouTransitionLaw_eq_mmseEstimate`,
  `integral_sq_sub_mmseEstimate_ouTransitionLaw`,
  `integral_sq_sub_ouTransitionLaw_eq_instMSE_add_sq`,
  `instMSE_le_integral_sq_sub_ouTransitionLaw`, `strictMono_agePenaltyMSE`,
  `tendsto_agePenaltyMSE_atTop`.
* Section II, Eqs. (10)–(11) (, , lines 117–127):
  `longTermAvgMSE`, `longTermAvgMSE_stationary`, `sumMSEPenalty`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_11213

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

/-! ### 1. Ornstein-Uhlenbeck Process Evolution and Stationary Gaussian Law -/

/-- Stationary variance $\sigma_k^2 / (2\theta_k)$ of an Ornstein-Uhlenbeck process with mean
reversion rate $\theta_k$ and volatility parameter $\sigma_k$. -/
def ouStationaryVar (θ_k σ_k : ℝ) : ℝ :=
  σ_k ^ 2 / (2 * θ_k)

/-- Unfolding lemma for `ouStationaryVar`. -/
theorem ouStationaryVar_def (θ_k σ_k : ℝ) :
    ouStationaryVar θ_k σ_k = σ_k ^ 2 / (2 * θ_k) := by rfl

/-- The stationary variance of an Ornstein-Uhlenbeck process is strictly positive when
$\theta_k > 0$ and $\sigma_k > 0$. -/
theorem ouStationaryVar_pos {θ_k σ_k : ℝ} (hθ : 0 < θ_k) (hσ : 0 < σ_k) :
    0 < ouStationaryVar θ_k σ_k := by
  rw [ouStationaryVar_def]
  positivity

/-- The stationary variance of an Ornstein-Uhlenbeck process is nonnegative when
$\theta_k \ge 0$. -/
theorem ouStationaryVar_nonneg {θ_k : ℝ} (hθ : 0 ≤ θ_k) (σ_k : ℝ) :
    0 ≤ ouStationaryVar θ_k σ_k := by
  rw [ouStationaryVar_def]
  positivity

/-- Variance $e^{2\theta_k(t - s)} - 1$ of the time-changed Wiener innovation
$W_{e^{2\theta_k(t - s)} - 1}$ in the Ornstein-Uhlenbeck evolution over $[s, t]$. -/
def ouInnovationVar (θ_k s t : ℝ) : ℝ :=
  Real.exp (2 * θ_k * (t - s)) - 1

/-- Unfolding lemma for `ouInnovationVar`. -/
theorem ouInnovationVar_def (θ_k s t : ℝ) :
    ouInnovationVar θ_k s t = Real.exp (2 * θ_k * (t - s)) - 1 := by rfl

/-- The Wiener innovation variance over a zero-length interval vanishes. -/
@[simp, grind =]
theorem ouInnovationVar_self (θ_k t : ℝ) :
    ouInnovationVar θ_k t t = 0 := by
  simp [ouInnovationVar_def]

/-- The Wiener innovation variance over $[s, t]$ is nonnegative for $\theta_k \ge 0$ and
$s \le t$. -/
theorem ouInnovationVar_nonneg {θ_k s t : ℝ} (hθ : 0 ≤ θ_k) (hst : s ≤ t) :
    0 ≤ ouInnovationVar θ_k s t := by
  rw [ouInnovationVar_def, sub_nonneg, Real.one_le_exp_iff]
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  positivity

/-- The Wiener innovation variance over $[s, t]$ is strictly positive for $\theta_k > 0$ and
$s < t$. -/
theorem ouInnovationVar_pos {θ_k s t : ℝ} (hθ : 0 < θ_k) (hst : s < t) :
    0 < ouInnovationVar θ_k s t := by
  rw [ouInnovationVar_def, sub_pos, Real.one_lt_exp_iff]
  have hts : 0 < t - s := sub_pos.mpr hst
  positivity

/-- Ornstein-Uhlenbeck state evolution map from time $s$ to time $t \ge s$, mapping initial value
$x_s$ and Wiener innovation sample $w$ to
$x_s e^{-\theta_k(t - s)} + \frac{\sigma_k}{\sqrt{2\theta_k}} e^{-\theta_k(t - s)} w$. -/
def ouEvolution (θ_k σ_k s t x_s w : ℝ) : ℝ :=
  x_s * Real.exp (-θ_k * (t - s)) +
    (σ_k / Real.sqrt (2 * θ_k)) * Real.exp (-θ_k * (t - s)) * w

/-- Unfolding lemma for `ouEvolution`. -/
theorem ouEvolution_def (θ_k σ_k s t x_s w : ℝ) :
    ouEvolution θ_k σ_k s t x_s w =
      x_s * Real.exp (-θ_k * (t - s)) +
        (σ_k / Real.sqrt (2 * θ_k)) * Real.exp (-θ_k * (t - s)) * w := by rfl

/-- Over a zero-length interval with zero innovation, `ouEvolution` fixes $x_s$. -/
@[simp, grind =]
theorem ouEvolution_self (θ_k σ_k t x_s : ℝ) :
    ouEvolution θ_k σ_k t t x_s 0 = x_s := by
  simp [ouEvolution_def]

private lemma sq_exp_neg_mul_ouInnovationVar {θ_k : ℝ} (hθ : 0 < θ_k) (σ_k s t : ℝ) :
    ((σ_k / Real.sqrt (2 * θ_k)) * Real.exp (-θ_k * (t - s))) ^ 2 *
      ouInnovationVar θ_k s t =
      (σ_k ^ 2 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * (t - s))) := by
  rw [ouInnovationVar_def]
  have h2θ : 0 ≤ 2 * θ_k := by positivity
  have hsq : (σ_k / Real.sqrt (2 * θ_k)) ^ 2 = σ_k ^ 2 / (2 * θ_k) := by
    rw [div_pow, Real.sq_sqrt h2θ]
  have hexp_sq : (Real.exp (-θ_k * (t - s))) ^ 2 = Real.exp (-2 * θ_k * (t - s)) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hexp_cancel :
      Real.exp (-2 * θ_k * (t - s)) * Real.exp (2 * θ_k * (t - s)) = 1 := by
    rw [← Real.exp_add]
    have hzero : -2 * θ_k * (t - s) + 2 * θ_k * (t - s) = 0 := by ring
    rw [hzero, Real.exp_zero]
  calc
    (σ_k / Real.sqrt (2 * θ_k) * Real.exp (-θ_k * (t - s))) ^ 2 *
        (Real.exp (2 * θ_k * (t - s)) - 1)
      = (σ_k / Real.sqrt (2 * θ_k)) ^ 2 *
          ((Real.exp (-θ_k * (t - s))) ^ 2 * Real.exp (2 * θ_k * (t - s)) -
            (Real.exp (-θ_k * (t - s))) ^ 2) := by ring
    _ = (σ_k ^ 2 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * (t - s))) := by
        rw [hsq, hexp_sq, hexp_cancel]

/-- Stationary variance preservation identity for the Ornstein-Uhlenbeck evolution. -/
theorem ouEvolution_variance_preservation {θ_k : ℝ} (hθ : 0 < θ_k) (σ_k s t : ℝ) :
    ouStationaryVar θ_k σ_k * (Real.exp (-θ_k * (t - s))) ^ 2 +
      ((σ_k / Real.sqrt (2 * θ_k)) * Real.exp (-θ_k * (t - s))) ^ 2 *
        ouInnovationVar θ_k s t =
      ouStationaryVar θ_k σ_k := by
  rw [sq_exp_neg_mul_ouInnovationVar hθ, ouStationaryVar_def]
  have hexp_sq : (Real.exp (-θ_k * (t - s))) ^ 2 = Real.exp (-2 * θ_k * (t - s)) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [hexp_sq]
  ring

/-- Ornstein-Uhlenbeck Markov transition kernel over time step `Δ`, constructed directly on
Mathlib's `ProbabilityTheory.Kernel` and `ProbabilityTheory.gaussianReal` by pushing forward
`Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 1)` along the affine Gaussian transition map. -/
def ouTransitionKernel (θ_k σ_k Δ : ℝ) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 1)).map
    (fun p : ℝ × ℝ ↦
      p.1 * Real.exp (-θ_k * Δ) +
        Real.sqrt ((σ_k ^ 2 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * Δ))) * p.2)

/-- Unfolding lemma for `ouTransitionKernel`. -/
theorem ouTransitionKernel_def (θ_k σ_k Δ : ℝ) :
    ouTransitionKernel θ_k σ_k Δ =
      (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦
          p.1 * Real.exp (-θ_k * Δ) +
            Real.sqrt ((σ_k ^ 2 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * Δ))) * p.2) := by
  rfl

/-- `ouTransitionKernel θ_k σ_k Δ` is a Markov kernel for all parameters. -/
instance instIsMarkovKernelOuTransitionKernel (θ_k σ_k Δ : ℝ) :
    IsMarkovKernel (ouTransitionKernel θ_k σ_k Δ) := by
  rw [ouTransitionKernel_def]
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

private lemma nnreal_sq_sqrt_eq_toNNReal (r : ℝ) :
    NNReal.mk (Real.sqrt r ^ 2) (sq_nonneg _) = r.toNNReal := by
  apply NNReal.coe_injective
  rw [NNReal.coe_mk]
  rcases le_total r 0 with hr | hr
  · rw [Real.sqrt_eq_zero_of_nonpos hr, sq, mul_zero, Real.coe_toNNReal']
    exact (max_eq_right hr).symm
  · rw [Real.sq_sqrt hr, Real.coe_toNNReal _ hr]

/-- Evaluation of `ouTransitionKernel θ_k σ_k Δ` at initial state `x_s` yields the explicit
Gaussian transition measure. -/
@[simp]
theorem ouTransitionKernel_apply (θ_k σ_k Δ x_s : ℝ) :
    ouTransitionKernel θ_k σ_k Δ x_s =
      gaussianReal (x_s * Real.exp (-θ_k * Δ))
        (((σ_k ^ 2 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * Δ))).toNNReal) := by
  let v : ℝ := (σ_k ^ 2 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * Δ))
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 * Real.exp (-θ_k * Δ) + Real.sqrt v * p.2
  have hf : Measurable f := by fun_prop
  rw [ouTransitionKernel_def, Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hf (by fun_prop)]
  have hcomp :
      f ∘ Prod.mk x_s =
        (fun y : ℝ ↦ x_s * Real.exp (-θ_k * Δ) + y) ∘ (fun z : ℝ ↦ Real.sqrt v * z) := by
    ext z
    simp [f]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add, mul_zero, zero_add, mul_one, nnreal_sq_sqrt_eq_toNNReal]

/-- Over zero elapsed time, `ouTransitionKernel` equals the identity kernel `Kernel.id`. -/
@[simp]
theorem ouTransitionKernel_zero (θ_k σ_k : ℝ) :
    ouTransitionKernel θ_k σ_k 0 = Kernel.id := by
  rw [Kernel.ext_iff]
  intro x
  simp [ouTransitionKernel_apply, gaussianReal_zero_var, Kernel.id_apply]

private lemma bind_ouTransitionKernel (μ : Measure ℝ) [SFinite μ] (θ_k σ_k Δ : ℝ) :
    μ.bind (ouTransitionKernel θ_k σ_k Δ) =
      (μ.map (fun x : ℝ ↦ x * Real.exp (-θ_k * Δ))) ∗
        gaussianReal 0 (((σ_k ^ 2 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * Δ))).toNNReal) := by
  let v : ℝ := (σ_k ^ 2 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * Δ))
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 * Real.exp (-θ_k * Δ) + Real.sqrt v * p.2
  have hf : Measurable f := by fun_prop
  have hcomp :
      f = (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘
        Prod.map (fun x : ℝ ↦ x * Real.exp (-θ_k * Δ)) (fun z : ℝ ↦ Real.sqrt v * z) := by
    ext p
    rfl
  change (ouTransitionKernel θ_k σ_k Δ) ∘ₘ μ = _
  rw [ouTransitionKernel_def, ← Measure.map_comp μ _ hf, ← Measure.compProd_eq_comp_prod,
    Measure.compProd_const, hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map μ (gaussianReal 0 1) (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, mul_zero, mul_one, nnreal_sq_sqrt_eq_toNNReal]
  rfl

private lemma ouKernelVar_nonneg (θ_k σ_k : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    0 ≤ (σ_k ^ 2 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * Δ)) := by
  rcases le_total 0 θ_k with hθ | hθ
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
  · exact mul_nonneg_of_nonpos_of_nonpos
      (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith))
      (sub_nonpos.mpr (Real.one_le_exp (by nlinarith)))

/-- Chapman-Kolmogorov semigroup identity for `ouTransitionKernel` over nonnegative time steps
`0 ≤ Δ₁` and `0 ≤ Δ₂`. -/
theorem ouTransitionKernel_add (θ_k σ_k : ℝ) {Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 ≤ Δ₁) (hΔ₂ : 0 ≤ Δ₂) :
    (ouTransitionKernel θ_k σ_k Δ₂) ∘ₖ (ouTransitionKernel θ_k σ_k Δ₁) =
      ouTransitionKernel θ_k σ_k (Δ₁ + Δ₂) := by
  rw [Kernel.ext_iff]
  intro x
  rw [Kernel.comp_apply, ouTransitionKernel_apply, bind_ouTransitionKernel,
    gaussianReal_map_mul_const, gaussianReal_conv_gaussianReal, add_zero,
    ouTransitionKernel_apply]
  have hmean :
      Real.exp (-θ_k * Δ₂) * (x * Real.exp (-θ_k * Δ₁)) = x * Real.exp (-θ_k * (Δ₁ + Δ₂)) := by
    calc
      Real.exp (-θ_k * Δ₂) * (x * Real.exp (-θ_k * Δ₁))
        = x * (Real.exp (-θ_k * Δ₁) * Real.exp (-θ_k * Δ₂)) := by ring
      _ = x * Real.exp (-θ_k * (Δ₁ + Δ₂)) := by
        rw [← Real.exp_add]
        congr 2
        ring
  rw [hmean]
  congr 1
  ext
  have hv₁ : 0 ≤ (σ_k ^ 2 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * Δ₁)) :=
    ouKernelVar_nonneg θ_k σ_k hΔ₁
  have hv₂ : 0 ≤ (σ_k ^ 2 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * Δ₂)) :=
    ouKernelVar_nonneg θ_k σ_k hΔ₂
  have hv₁₂ : 0 ≤ (σ_k ^ 2 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * (Δ₁ + Δ₂))) :=
    ouKernelVar_nonneg θ_k σ_k (add_nonneg hΔ₁ hΔ₂)
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hv₁,
    Real.coe_toNNReal _ hv₂, Real.coe_toNNReal _ hv₁₂]
  have hexp_sq : (Real.exp (-θ_k * Δ₂)) ^ 2 = Real.exp (-2 * θ_k * Δ₂) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hexp_mul :
      Real.exp (-2 * θ_k * Δ₂) * Real.exp (-2 * θ_k * Δ₁) = Real.exp (-2 * θ_k * (Δ₁ + Δ₂)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (Real.exp (-θ_k * Δ₂)) ^ 2 * ((σ_k ^ 2 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * Δ₁))) +
        (σ_k ^ 2 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * Δ₂))
      = (σ_k ^ 2 / (2 * θ_k)) *
          (Real.exp (-2 * θ_k * Δ₂) - Real.exp (-2 * θ_k * Δ₂) * Real.exp (-2 * θ_k * Δ₁) +
            (1 - Real.exp (-2 * θ_k * Δ₂))) := by
        rw [hexp_sq]
        ring
    _ = (σ_k ^ 2 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * (Δ₁ + Δ₂))) := by
        rw [hexp_mul]
        ring

/-- Conditional Gaussian transition distribution of the zero-mean Ornstein-Uhlenbeck process
$X_t^{[k]}$ given $X_s^{[k]} = x_s$, defined via `ouTransitionKernel`. -/
def ouTransitionLaw (θ_k σ_k s t x_s : ℝ) : Measure ℝ :=
  ouTransitionKernel θ_k σ_k (t - s) x_s

/-- Unfolding lemma for `ouTransitionLaw`. -/
theorem ouTransitionLaw_def (θ_k σ_k s t x_s : ℝ) :
    ouTransitionLaw θ_k σ_k s t x_s =
      ouTransitionKernel θ_k σ_k (t - s) x_s := by rfl

/-- Explicit `gaussianReal` representation of `ouTransitionLaw`. -/
theorem ouTransitionLaw_eq_gaussianReal (θ_k σ_k s t x_s : ℝ) :
    ouTransitionLaw θ_k σ_k s t x_s =
      gaussianReal (x_s * Real.exp (-θ_k * (t - s)))
        (((σ_k ^ 2 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * (t - s)))).toNNReal) := by
  rw [ouTransitionLaw_def, ouTransitionKernel_apply]

/-- `ouTransitionLaw θ_k σ_k s t x_s` is a probability measure for all parameters. -/
instance instIsProbabilityMeasureOuTransitionLaw (θ_k σ_k s t x_s : ℝ) :
    IsProbabilityMeasure (ouTransitionLaw θ_k σ_k s t x_s) := by
  rw [ouTransitionLaw_def]
  infer_instance

/-- Stationary Gaussian distribution $\mathcal{N}(0, \sigma_k^2 / (2\theta_k))$ of the $k$th
Ornstein-Uhlenbeck process, defined via `ProbabilityTheory.gaussianReal`. -/
def ouStationaryLaw (θ_k σ_k : ℝ) : Measure ℝ :=
  gaussianReal 0 (ouStationaryVar θ_k σ_k).toNNReal

/-- Unfolding lemma for `ouStationaryLaw`. -/
theorem ouStationaryLaw_def (θ_k σ_k : ℝ) :
    ouStationaryLaw θ_k σ_k = gaussianReal 0 (ouStationaryVar θ_k σ_k).toNNReal := by rfl

/-- Explicit `gaussianReal` representation of `ouStationaryLaw`. -/
theorem ouStationaryLaw_eq_gaussianReal (θ_k σ_k : ℝ) :
    ouStationaryLaw θ_k σ_k = gaussianReal 0 (ouStationaryVar θ_k σ_k).toNNReal := by
  rw [ouStationaryLaw_def]

/-- `ouStationaryLaw θ_k σ_k` is a probability measure for all parameters. -/
instance instIsProbabilityMeasureOuStationaryLaw (θ_k σ_k : ℝ) :
    IsProbabilityMeasure (ouStationaryLaw θ_k σ_k) := by
  rw [ouStationaryLaw_def]
  infer_instance

private lemma map_ouInnovation_gaussianReal {θ_k s t : ℝ} (hθ : 0 < θ_k) (hst : s ≤ t)
    (σ_k : ℝ) :
    (gaussianReal 0 (ouInnovationVar θ_k s t).toNNReal).map
        (fun w ↦ (σ_k / Real.sqrt (2 * θ_k)) * Real.exp (-θ_k * (t - s)) * w) =
      gaussianReal 0
        (((σ_k ^ 2 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * (t - s)))).toNNReal) := by
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  have h_inn_nonneg : 0 ≤ ouInnovationVar θ_k s t := ouInnovationVar_nonneg hθ.le hst
  have h_var_eq :
      ((σ_k / Real.sqrt (2 * θ_k)) * Real.exp (-θ_k * (t - s))) ^ 2 *
        ouInnovationVar θ_k s t =
        (σ_k ^ 2 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * (t - s))) :=
    sq_exp_neg_mul_ouInnovationVar hθ σ_k s t
  have h_rhs_nonneg : 0 ≤ (σ_k ^ 2 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * (t - s))) := by
    rw [← h_var_eq]
    exact mul_nonneg (sq_nonneg _) h_inn_nonneg
  rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ h_inn_nonneg,
    Real.coe_toNNReal _ h_rhs_nonneg, h_var_eq]

/-- Pushing forward the zero-mean Gaussian distribution of the Wiener innovation
$W_{e^{2\theta_k(t - s)} - 1} \sim \mathcal{N}(0, e^{2\theta_k(t - s)} - 1)$ along `ouEvolution`
yields the canonical transition law `ouTransitionLaw`. -/
theorem map_ouEvolution_gaussianReal_eq_ouTransitionLaw {θ_k s t : ℝ} (hθ : 0 < θ_k)
    (hst : s ≤ t) (σ_k x_s : ℝ) :
    (gaussianReal 0 (ouInnovationVar θ_k s t).toNNReal).map
      (fun w ↦ ouEvolution θ_k σ_k s t x_s w) =
      ouTransitionLaw θ_k σ_k s t x_s := by
  let m : ℝ := x_s * Real.exp (-θ_k * (t - s))
  let c : ℝ := (σ_k / Real.sqrt (2 * θ_k)) * Real.exp (-θ_k * (t - s))
  have hcomp :
      (fun w ↦ ouEvolution θ_k σ_k s t x_s w) = (fun y ↦ m + y) ∘ (fun w ↦ c * w) := by
    ext w
    simp [ouEvolution_def, m, c]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_ouInnovation_gaussianReal hθ hst σ_k, gaussianReal_map_const_add, zero_add,
    ouTransitionLaw_eq_gaussianReal]

/-- Convolution invariance of `ouStationaryLaw`: evolving a stationary initial state with an
independent Wiener innovation preserves `ouStationaryLaw`. -/
theorem ouStationaryLaw_conv_innovation_eq {θ_k s t : ℝ} (hθ : 0 < θ_k)
    (hst : s ≤ t) (σ_k : ℝ) :
    ((ouStationaryLaw θ_k σ_k).map (fun x ↦ x * Real.exp (-θ_k * (t - s)))) ∗
      ((gaussianReal 0 (ouInnovationVar θ_k s t).toNNReal).map
        (fun w ↦ (σ_k / Real.sqrt (2 * θ_k)) * Real.exp (-θ_k * (t - s)) * w)) =
      ouStationaryLaw θ_k σ_k := by
  rw [ouStationaryLaw_eq_gaussianReal, gaussianReal_map_mul_const, gaussianReal_map_const_mul,
    mul_zero, mul_zero, gaussianReal_conv_gaussianReal, add_zero]
  congr 1
  ext
  have h_stat_nonneg : 0 ≤ ouStationaryVar θ_k σ_k := ouStationaryVar_nonneg hθ.le σ_k
  have h_inn_nonneg : 0 ≤ ouInnovationVar θ_k s t := ouInnovationVar_nonneg hθ.le hst
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk,
    Real.coe_toNNReal _ h_stat_nonneg, Real.coe_toNNReal _ h_inn_nonneg]
  rw [mul_comm ((Real.exp (-θ_k * (t - s))) ^ 2) (ouStationaryVar θ_k σ_k)]
  exact ouEvolution_variance_preservation hθ σ_k s t

/-- Invariance of `ouStationaryLaw θ_k σ_k` under the Ornstein-Uhlenbeck Markov kernel
`ouTransitionKernel θ_k σ_k (t - s)` for all $t \ge s$ and $\theta_k > 0$. -/
theorem invariant_ouTransitionLaw {θ_k s t : ℝ} (hθ : 0 < θ_k) (hst : s ≤ t) (σ_k : ℝ) :
    (ouTransitionKernel θ_k σ_k (t - s)).Invariant (ouStationaryLaw θ_k σ_k) := by
  rw [Kernel.Invariant, bind_ouTransitionKernel, ← map_ouInnovation_gaussianReal hθ hst σ_k]
  exact ouStationaryLaw_conv_innovation_eq hθ hst σ_k

/-! ### 2. Sampling Frequency Constraints, Delivery Times, AoI, and MAF Scheduling -/

/-- Telescoping sum $\sum_{i=0}^{n-1} (S_{i+1} - S_i)$ of the first $n$ inter-sampling intervals of
a sampling sequence $S : \mathbb{N} \to \mathbb{R}$. -/
def interSamplingSum (S : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (S (i + 1) - S i)

/-- Unfolding lemma for `interSamplingSum`. -/
theorem interSamplingSum_def (S : ℕ → ℝ) (n : ℕ) :
    interSamplingSum S n = ∑ i ∈ range n, (S (i + 1) - S i) := by rfl

/-- At `n = 0`, the telescoping inter-sampling sum vanishes. -/
theorem interSamplingSum_zero (S : ℕ → ℝ) :
    interSamplingSum S 0 = 0 := by
  simp [interSamplingSum_def]

/-- Telescoping identity $\sum_{i=0}^{n-1} (S_{i+1} - S_i) = S_n - S_0$. -/
@[simp, grind =]
theorem interSamplingSum_eq_sub (S : ℕ → ℝ) (n : ℕ) :
    interSamplingSum S n = S n - S 0 := by
  rw [interSamplingSum_def, sum_range_sub]

/-- Asymptotic average inter-sampling interval
$\liminf_{n \to \infty} \frac{1}{n} \sum_{i=0}^{n-1} (S_{i+1} - S_i)$ valued in `EReal`. -/
def avgInterSamplingLiminf (S : ℕ → ℝ) : EReal :=
  liminf (fun n : ℕ ↦ ((interSamplingSum S n / (n : ℝ) : ℝ) : EReal)) atTop

/-- Unfolding lemma for `avgInterSamplingLiminf`. -/
theorem avgInterSamplingLiminf_def (S : ℕ → ℝ) :
    avgInterSamplingLiminf S =
      liminf (fun n : ℕ ↦ ((interSamplingSum S n / (n : ℝ) : ℝ) : EReal)) atTop := by rfl

/-- By telescoping, `avgInterSamplingLiminf S = liminf (S n - S 0) / n`. -/
theorem avgInterSamplingLiminf_eq_sub (S : ℕ → ℝ) :
    avgInterSamplingLiminf S =
      liminf (fun n : ℕ ↦ (((S n - S 0) / (n : ℝ) : ℝ) : EReal)) atTop := by
  simp [avgInterSamplingLiminf_def]

/-- For a periodic sampling sequence $S_n = s_0 + n \Delta$, the asymptotic average inter-sampling
interval equals $\Delta$. -/
theorem avgInterSamplingLiminf_periodic (s₀ Δ : ℝ) :
    avgInterSamplingLiminf (fun n : ℕ ↦ s₀ + (n : ℝ) * Δ) = (Δ : EReal) := by
  rw [avgInterSamplingLiminf_eq_sub]
  have h_ev :
      (fun n : ℕ ↦ ((((s₀ + (n : ℝ) * Δ) - (s₀ + ((0 : ℕ) : ℝ) * Δ)) / (n : ℝ) : ℝ) : EReal))
        =ᶠ[atTop] fun _ : ℕ ↦ (Δ : EReal) := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp [hn']
  rw [liminf_congr h_ev, liminf_const]

/-- Total sampling frequency constraint across all $K$ processes on expected timestamps:
$\liminf_{n \to \infty} \frac{1}{n} \sum_{i=0}^{n-1} (\ell_{i+1} - \ell_i) \ge 1 / f_{\max}$. -/
def MeetsTotalSamplingConstraint (fmax : ℝ) (ell : ℕ → ℝ) : Prop :=
  ((1 / fmax : ℝ) : EReal) ≤ avgInterSamplingLiminf ell

/-- Unfolding lemma for `MeetsTotalSamplingConstraint`. -/
theorem meetsTotalSamplingConstraint_def (fmax : ℝ) (ell : ℕ → ℝ) :
    MeetsTotalSamplingConstraint fmax ell =
      (((1 / fmax : ℝ) : EReal) ≤ avgInterSamplingLiminf ell) := by rfl

/-- Characterization lemma for `MeetsTotalSamplingConstraint`. -/
@[simp]
theorem meetsTotalSamplingConstraint_iff (fmax : ℝ) (ell : ℕ → ℝ) :
    MeetsTotalSamplingConstraint fmax ell ↔
      ((1 / fmax : ℝ) : EReal) ≤ avgInterSamplingLiminf ell := by
  rw [meetsTotalSamplingConstraint_def]

/-- Stochastic total sampling frequency constraint Eq. (2) directly on random sampling instants
$\ell_i : \Omega \to \mathbb{R}$ over a probability space $(\Omega, P)$:
$\liminf_{n \to \infty} \frac{1}{n} \mathbb{E}[\sum_{i=0}^{n-1} (\ell_{i+1} - \ell_i)] \ge
1 / f_{\max}$. -/
def MeetsStochasticTotalSamplingConstraint {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (fmax : ℝ) (ell : ℕ → Ω → ℝ) : Prop :=
  ((1 / fmax : ℝ) : EReal) ≤
    liminf
      (fun n : ℕ ↦
        (((∫ ω, (∑ i ∈ range n, (ell (i + 1) ω - ell i ω)) ∂P) / (n : ℝ) : ℝ) : EReal))
      atTop

private theorem integral_sum_range_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} (hint : ∀ i, Integrable (f i) P) (n : ℕ) :
    ∫ ω, (∑ i ∈ range n, (f (i + 1) ω - f i ω)) ∂P =
      ∑ i ∈ range n, (∫ ω, f (i + 1) ω ∂P - ∫ ω, f i ω ∂P) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ range m, (f (i + 1) ω - f i ω)) P := by
      clear ih
      induction m with
      | zero => simp
      | succ k ihk =>
        simp_rw [Finset.sum_range_succ]
        exact ihk.add ((hint (k + 1)).sub (hint k))
    have hdiff : Integrable (fun ω ↦ f (m + 1) ω - f m ω) P :=
      (hint (m + 1)).sub (hint m)
    simp_rw [Finset.sum_range_succ]
    rw [integral_add hsum_int hdiff, ih, integral_sub (hint (m + 1)) (hint m)]

/-- By linearity of expectation, when each random sampling instant $\ell_i$ is integrable,
`MeetsStochasticTotalSamplingConstraint` is equivalent to `MeetsTotalSamplingConstraint` for the
expected timestamp sequence $i \mapsto \mathbb{E}[\ell_i]$. -/
theorem meetsStochasticTotalSamplingConstraint_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {fmax : ℝ} {ell : ℕ → Ω → ℝ} (hint : ∀ i, Integrable (ell i) P) :
    MeetsStochasticTotalSamplingConstraint P fmax ell ↔
      MeetsTotalSamplingConstraint fmax (fun i ↦ ∫ ω, ell i ω ∂P) := by
  rw [MeetsStochasticTotalSamplingConstraint, meetsTotalSamplingConstraint_iff,
    avgInterSamplingLiminf_def]
  have hfun :
      (fun n : ℕ ↦
        (((∫ ω, (∑ i ∈ range n, (ell (i + 1) ω - ell i ω)) ∂P) / (n : ℝ) : ℝ) : EReal)) =
      fun n : ℕ ↦ ((interSamplingSum (fun i ↦ ∫ ω, ell i ω ∂P) n / (n : ℝ) : ℝ) : EReal) := by
    ext n
    congr 2
    rw [interSamplingSum_def, integral_sum_range_sub hint n]
  rw [hfun]

/-- Per-process Maximum-Age-First (MAF) sampling frequency constraint Eq. (4) on expected
timestamps: each process $k$ satisfies
$\liminf_{n \to \infty} \frac{1}{n} \sum_{i=0}^{n-1} (S_{i+1}^{[k]} - S_i^{[k]}) \ge
K / f_{\max}$. -/
def MeetsMAFSamplingConstraint {K : ℕ} (fmax : ℝ) (S : Fin K → ℕ → ℝ) : Prop :=
  ∀ k : Fin K, (((K : ℝ) / fmax : ℝ) : EReal) ≤ avgInterSamplingLiminf (S k)

/-- Unfolding lemma for `MeetsMAFSamplingConstraint`. -/
theorem meetsMAFSamplingConstraint_def {K : ℕ} (fmax : ℝ) (S : Fin K → ℕ → ℝ) :
    MeetsMAFSamplingConstraint fmax S =
      (∀ k : Fin K, (((K : ℝ) / fmax : ℝ) : EReal) ≤ avgInterSamplingLiminf (S k)) := by rfl

/-- Characterization lemma for `MeetsMAFSamplingConstraint`. -/
@[simp]
theorem meetsMAFSamplingConstraint_iff {K : ℕ} (fmax : ℝ) (S : Fin K → ℕ → ℝ) :
    MeetsMAFSamplingConstraint fmax S ↔
      ∀ k : Fin K, (((K : ℝ) / fmax : ℝ) : EReal) ≤ avgInterSamplingLiminf (S k) := by
  rw [meetsMAFSamplingConstraint_def]

/-- Stochastic per-process MAF sampling frequency constraint Eq. (4) directly on random sampling
instants $S_i^{[k]} : \Omega \to \mathbb{R}$ over $(\Omega, P)$. -/
def MeetsStochasticMAFSamplingConstraint {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (P : Measure Ω) (fmax : ℝ) (S : Fin K → ℕ → Ω → ℝ) : Prop :=
  ∀ k : Fin K, (((K : ℝ) / fmax : ℝ) : EReal) ≤
    liminf
      (fun n : ℕ ↦
        (((∫ ω, (∑ i ∈ range n, (S k (i + 1) ω - S k i ω)) ∂P) / (n : ℝ) : ℝ) : EReal))
      atTop

/-- By linearity of expectation, when every $S_i^{[k]}$ is integrable,
`MeetsStochasticMAFSamplingConstraint` reduces to `MeetsMAFSamplingConstraint` on expected
timestamps. -/
theorem meetsStochasticMAFSamplingConstraint_iff {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {P : Measure Ω} {fmax : ℝ} {S : Fin K → ℕ → Ω → ℝ}
    (hint : ∀ k i, Integrable (S k i) P) :
    MeetsStochasticMAFSamplingConstraint P fmax S ↔
      MeetsMAFSamplingConstraint fmax (fun k i ↦ ∫ ω, S k i ω ∂P) := by
  rw [MeetsStochasticMAFSamplingConstraint, meetsMAFSamplingConstraint_iff]
  refine forall_congr' fun k ↦ ?_
  rw [avgInterSamplingLiminf_def]
  have hfun :
      (fun n : ℕ ↦
        (((∫ ω, (∑ i ∈ range n, (S k (i + 1) ω - S k i ω)) ∂P) / (n : ℝ) : ℝ) : EReal)) =
      fun n : ℕ ↦ ((interSamplingSum (fun i ↦ ∫ ω, S k i ω ∂P) n / (n : ℝ) : ℝ) : EReal) := by
    ext n
    congr 2
    rw [interSamplingSum_def, integral_sum_range_sub (hint k) n]
  rw [hfun]

/-- Equal-share sampling rate identity $K / f_{\max} = 1 / (f_{\max} / K)$. -/
theorem perProcessSamplingPeriod_eq (K : ℕ) (fmax : ℝ) :
    (K : ℝ) / fmax = 1 / (fmax / (K : ℝ)) := by
  rw [one_div_div]

/-- A periodic per-process sampling schedule with steps $\Delta_k \ge K / f_{\max}$ meets the MAF
sampling constraint. -/
theorem meetsMAFSamplingConstraint_of_periodic {K : ℕ} {fmax : ℝ} (s₀ : Fin K → ℝ)
    {Δ : Fin K → ℝ} (hΔ : ∀ k : Fin K, (K : ℝ) / fmax ≤ Δ k) :
    MeetsMAFSamplingConstraint fmax (fun k n ↦ s₀ k + (n : ℝ) * Δ k) := by
  rw [meetsMAFSamplingConstraint_iff]
  intro k
  rw [avgInterSamplingLiminf_periodic]
  exact EReal.coe_le_coe_iff.mpr (hΔ k)

/-- Equal-share round-robin interleaving of a periodic global schedule satisfying the total
sampling constraint satisfies the per-process MAF sampling constraint. -/
theorem meetsMAFSamplingConstraint_of_equalShare {K : ℕ} {fmax Δ : ℝ} (s₀ : ℝ)
    (s_init : Fin K → ℝ)
    (htot : MeetsTotalSamplingConstraint fmax (fun n ↦ s₀ + (n : ℝ) * Δ)) :
    MeetsMAFSamplingConstraint fmax (fun k n ↦ s_init k + (n : ℝ) * ((K : ℝ) * Δ)) := by
  rw [meetsTotalSamplingConstraint_iff, avgInterSamplingLiminf_periodic,
    EReal.coe_le_coe_iff] at htot
  refine meetsMAFSamplingConstraint_of_periodic s_init (fun _ ↦ ?_)
  have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  calc
    (K : ℝ) / fmax = (K : ℝ) * (1 / fmax) := by ring
    _ ≤ (K : ℝ) * Δ := mul_le_mul_of_nonneg_left htot hK

/-- Delivery time $D_i^{[k]} = \tilde{S}_i^{[k]} + Y_i^{[k]}(M_i^{[k]})$ of the $i$th successfully
received sample from the $k$th process. -/
def deliveryTime (s_tilde y_last : ℝ) : ℝ :=
  s_tilde + y_last

/-- Unfolding lemma for `deliveryTime`. -/
theorem deliveryTime_def (s_tilde y_last : ℝ) :
    deliveryTime s_tilde y_last = s_tilde + y_last := by rfl

/-- When the service duration $y_{\mathrm{last}} \ge 0$, `s_tilde ≤ deliveryTime s_tilde y_last`. -/
theorem le_deliveryTime_of_nonneg {s_tilde y_last : ℝ} (hy : 0 ≤ y_last) :
    s_tilde ≤ deliveryTime s_tilde y_last := by
  rw [deliveryTime_def]
  linarith

/-- Age of Information (AoI) $\mathrm{AoI}^{[k]}(t) = t - \tilde{S}_i^{[k]}$ of the $k$th process at
time $t \in [D_i^{[k]}, D_{i+1}^{[k]})$. -/
def aoi (t s_tilde : ℝ) : ℝ :=
  t - s_tilde

/-- Unfolding lemma for `aoi`. -/
theorem aoi_def (t s_tilde : ℝ) :
    aoi t s_tilde = t - s_tilde := by rfl

/-- At the generation timestamp itself, the age of information vanishes. -/
@[simp, grind =]
theorem aoi_self (t : ℝ) :
    aoi t t = 0 := by
  rw [aoi_def, sub_self]

/-- At delivery $D_i^{[k]} = \tilde{S}_i^{[k]} + Y_i^{[k]}(M_i^{[k]})$, the age resets to the
successful attempt's service time. -/
@[simp, grind =]
theorem aoi_deliveryTime (s_tilde y_last : ℝ) :
    aoi (deliveryTime s_tilde y_last) s_tilde = y_last := by
  simp [aoi_def, deliveryTime_def]

/-- At time $\delta$ after delivery, the age equals `y_last + δ`. -/
theorem aoi_deliveryTime_add (s_tilde y_last δ : ℝ) :
    aoi (deliveryTime s_tilde y_last + δ) s_tilde = y_last + δ := by
  rw [aoi_def, deliveryTime_def]
  ring

/-- On $t \ge D_i^{[k]}$ with nonnegative service duration, the age of information is
nonnegative. -/
theorem aoi_nonneg_of_deliveryTime_le {s_tilde y_last t : ℝ} (hy : 0 ≤ y_last)
    (ht : deliveryTime s_tilde y_last ≤ t) :
    0 ≤ aoi t s_tilde := by
  rw [aoi_def]
  have hs : s_tilde ≤ deliveryTime s_tilde y_last := le_deliveryTime_of_nonneg hy
  linarith

/-- For a fixed generation timestamp, `aoi` is strictly increasing in $t$. -/
theorem strictMono_aoi_left (s_tilde : ℝ) :
    StrictMono (fun t ↦ aoi t s_tilde) := by
  intro t₁ t₂ ht
  simp only [aoi_def]
  linarith

/-- At a fixed time $t$, `aoi` is strictly decreasing in the generation timestamp. -/
theorem strictAnti_aoi_right (t : ℝ) :
    StrictAnti (fun s_tilde ↦ aoi t s_tilde) := by
  intro s₁ s₂ hs
  simp only [aoi_def]
  linarith

/-- Maximum-Age-First (MAF) scheduling predicate Eq. (3): process $k$ maximizes
$\mathrm{AoI}^{[j]}(t)$ among all $K$ processes at time $t$. -/
def IsMAFChoice {K : ℕ} (s_tilde : Fin K → ℝ) (t : ℝ) (k : Fin K) : Prop :=
  ∀ j : Fin K, aoi t (s_tilde j) ≤ aoi t (s_tilde k)

/-- Unfolding lemma for `IsMAFChoice`. -/
theorem isMAFChoice_def {K : ℕ} (s_tilde : Fin K → ℝ) (t : ℝ) (k : Fin K) :
    IsMAFChoice s_tilde t k = (∀ j : Fin K, aoi t (s_tilde j) ≤ aoi t (s_tilde k)) := by rfl

/-- Process $k$ is MAF-optimal at time $t$ iff its latest delivered timestamp is minimal. -/
theorem isMAFChoice_iff_le {K : ℕ} (s_tilde : Fin K → ℝ) (t : ℝ) (k : Fin K) :
    IsMAFChoice s_tilde t k ↔ ∀ j : Fin K, s_tilde k ≤ s_tilde j := by
  rw [isMAFChoice_def]
  refine forall_congr' (fun j ↦ ?_)
  rw [aoi_def, aoi_def, sub_le_sub_iff_left]

/-- Time invariance of MAF scheduling between deliveries: across erasure events (while $\tilde{S}$
is unchanged), the MAF choice $\kappa(t)$ does not change with $t$. -/
theorem isMAFChoice_time_invariant {K : ℕ} (s_tilde : Fin K → ℝ) (t₁ t₂ : ℝ) (k : Fin K) :
    IsMAFChoice s_tilde t₁ k ↔ IsMAFChoice s_tilde t₂ k := by
  rw [isMAFChoice_iff_le, isMAFChoice_iff_le]

/-- When $K > 0$, a Maximum-Age-First process always exists at every time $t$. -/
theorem exists_isMAFChoice {K : ℕ} (hK : 0 < K) (s_tilde : Fin K → ℝ) (t : ℝ) :
    ∃ k : Fin K, IsMAFChoice s_tilde t k := by
  have hne : (univ : Finset (Fin K)).Nonempty := by
    have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
    exact univ_nonempty
  obtain ⟨k, _, hk⟩ := exists_min_image univ s_tilde hne
  refine ⟨k, (isMAFChoice_iff_le s_tilde t k).mpr (fun j ↦ hk j (mem_univ j))⟩

/-! ### 3. Minimum Mean Square Error (MMSE) Estimation and Age-Penalty MSE -/

/-- Minimum mean square error (MMSE) estimator
$\hat{X}_t^{[k]} = X_{\tilde{S}_i^{[k]}}^{[k]} e^{-\theta_k (t - \tilde{S}_i^{[k]})}$ (Eq. (7)). -/
def mmseEstimate (θ_k x_s t s_tilde : ℝ) : ℝ :=
  x_s * Real.exp (-θ_k * (t - s_tilde))

/-- Unfolding lemma for `mmseEstimate`. -/
theorem mmseEstimate_def (θ_k x_s t s_tilde : ℝ) :
    mmseEstimate θ_k x_s t s_tilde = x_s * Real.exp (-θ_k * (t - s_tilde)) := by rfl

/-- At zero elapsed time, `mmseEstimate` equals the observed sample $x_s$. -/
@[simp, grind =]
theorem mmseEstimate_self (θ_k x_s t : ℝ) :
    mmseEstimate θ_k x_s t t = x_s := by
  simp [mmseEstimate_def]

/-- Instantaneous MSE
$\mathrm{mse}^{[k]}(t, \tilde{S}_i^{[k]}) =
\frac{\sigma_k^2}{2\theta_k}\left(1 - e^{-2\theta_k(t - \tilde{S}_i^{[k]})}\right)$ (Eq. (9)). -/
def instMSE (θ_k σ_k t s_tilde : ℝ) : ℝ :=
  (σ_k ^ 2 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * (t - s_tilde)))

/-- Unfolding lemma for `instMSE`. -/
theorem instMSE_def (θ_k σ_k t s_tilde : ℝ) :
    instMSE θ_k σ_k t s_tilde =
      (σ_k ^ 2 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * (t - s_tilde))) := by rfl

/-- At zero elapsed time, `instMSE` vanishes. -/
@[simp, grind =]
theorem instMSE_self (θ_k σ_k t : ℝ) :
    instMSE θ_k σ_k t t = 0 := by
  simp [instMSE_def]

/-- Age-penalty MSE function
$h_k(\Delta) = \frac{\sigma_k^2}{2\theta_k}(1 - e^{-2\theta_k \Delta})$. -/
def agePenaltyMSE (θ_k σ_k Δ : ℝ) : ℝ :=
  (σ_k ^ 2 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * Δ))

/-- Unfolding lemma for `agePenaltyMSE`. -/
theorem agePenaltyMSE_def (θ_k σ_k Δ : ℝ) :
    agePenaltyMSE θ_k σ_k Δ = (σ_k ^ 2 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * Δ)) := by rfl

/-- At zero age, `agePenaltyMSE` vanishes. -/
@[simp, grind =]
theorem agePenaltyMSE_zero (θ_k σ_k : ℝ) :
    agePenaltyMSE θ_k σ_k 0 = 0 := by
  simp [agePenaltyMSE_def]

/-- Under signal-independent sampling, `instMSE` depends on $(t, \tilde{S})$ solely via `aoi`. -/
theorem instMSE_eq_agePenaltyMSE_aoi (θ_k σ_k t s_tilde : ℝ) :
    instMSE θ_k σ_k t s_tilde = agePenaltyMSE θ_k σ_k (aoi t s_tilde) := by rfl

/-- Nonnegativity of `agePenaltyMSE` for $\theta_k \ge 0$ and $\Delta \ge 0$. -/
theorem agePenaltyMSE_nonneg {θ_k Δ : ℝ} (hθ : 0 ≤ θ_k) (hΔ : 0 ≤ Δ) (σ_k : ℝ) :
    0 ≤ agePenaltyMSE θ_k σ_k Δ := by
  rw [agePenaltyMSE_def]
  have h1 : 0 ≤ σ_k ^ 2 / (2 * θ_k) := by positivity
  have h2 : 0 ≤ 1 - Real.exp (-2 * θ_k * Δ) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    nlinarith
  exact mul_nonneg h1 h2

/-- Nonnegativity of `instMSE` for $\theta_k \ge 0$ and $\tilde{S} \le t$. -/
theorem instMSE_nonneg {θ_k s_tilde t : ℝ} (hθ : 0 ≤ θ_k) (hst : s_tilde ≤ t) (σ_k : ℝ) :
    0 ≤ instMSE θ_k σ_k t s_tilde := by
  rw [instMSE_eq_agePenaltyMSE_aoi]
  exact agePenaltyMSE_nonneg hθ (sub_nonneg.mpr hst) σ_k

/-- Strict positivity of `agePenaltyMSE` for $\theta_k > 0$, $\sigma_k > 0$, and $\Delta > 0$. -/
theorem agePenaltyMSE_pos {θ_k σ_k Δ : ℝ} (hθ : 0 < θ_k) (hσ : 0 < σ_k) (hΔ : 0 < Δ) :
    0 < agePenaltyMSE θ_k σ_k Δ := by
  rw [agePenaltyMSE_def]
  have h1 : 0 < σ_k ^ 2 / (2 * θ_k) := by positivity
  have h2 : 0 < 1 - Real.exp (-2 * θ_k * Δ) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    nlinarith
  exact mul_pos h1 h2

/-- `agePenaltyMSE` is strictly bounded above by the stationary variance
$\sigma_k^2 / (2\theta_k)$. -/
theorem agePenaltyMSE_lt_ouStationaryVar {θ_k σ_k : ℝ} (hθ : 0 < θ_k) (hσ : 0 < σ_k) (Δ : ℝ) :
    agePenaltyMSE θ_k σ_k Δ < ouStationaryVar θ_k σ_k := by
  rw [agePenaltyMSE_def, ouStationaryVar_def]
  have h1 : 0 < σ_k ^ 2 / (2 * θ_k) := by positivity
  have h2 : 1 - Real.exp (-2 * θ_k * Δ) < 1 := sub_lt_self 1 (Real.exp_pos _)
  nlinarith

/-- `agePenaltyMSE` is strictly increasing in the age $\Delta$ when $\theta_k > 0$ and
$\sigma_k > 0$. -/
theorem strictMono_agePenaltyMSE {θ_k σ_k : ℝ} (hθ : 0 < θ_k) (hσ : 0 < σ_k) :
    StrictMono (agePenaltyMSE θ_k σ_k) := by
  intro Δ₁ Δ₂ hΔ
  rw [agePenaltyMSE_def, agePenaltyMSE_def]
  have hc : 0 < σ_k ^ 2 / (2 * θ_k) := by positivity
  refine mul_lt_mul_of_pos_left ?_ hc
  rw [sub_lt_sub_iff_left, Real.exp_lt_exp]
  nlinarith

/-- Scalar derivative $\frac{d}{d\Delta} h_k(\Delta) = \sigma_k^2 e^{-2\theta_k \Delta}$. -/
theorem hasDerivAt_agePenaltyMSE {θ_k : ℝ} (hθ : θ_k ≠ 0) (σ_k Δ : ℝ) :
    HasDerivAt (agePenaltyMSE θ_k σ_k) (σ_k ^ 2 * Real.exp (-2 * θ_k * Δ)) Δ := by
  rw [funext (agePenaltyMSE_def θ_k σ_k)]
  have h_lin : HasDerivAt (fun x : ℝ ↦ -2 * θ_k * x) (-2 * θ_k) Δ := by
    simpa using (hasDerivAt_id Δ).const_mul (-2 * θ_k)
  have h_sub :
      HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-2 * θ_k * x))
        (0 - Real.exp (-2 * θ_k * Δ) * (-2 * θ_k)) Δ :=
    (hasDerivAt_const Δ 1).sub h_lin.exp
  convert h_sub.const_mul (σ_k ^ 2 / (2 * θ_k)) using 1
  field_simp [hθ]
  ring

/-- As $\Delta \to \infty$, `agePenaltyMSE` converges to `ouStationaryVar`. -/
theorem tendsto_agePenaltyMSE_atTop {θ_k : ℝ} (hθ : 0 < θ_k) (σ_k : ℝ) :
    Tendsto (agePenaltyMSE θ_k σ_k) atTop (𝓝 (ouStationaryVar θ_k σ_k)) := by
  rw [funext (agePenaltyMSE_def θ_k σ_k), ouStationaryVar_def]
  have h_neg : Tendsto (fun Δ : ℝ ↦ -2 * θ_k * Δ) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
  have h_sub : Tendsto (fun Δ : ℝ ↦ 1 - Real.exp (-2 * θ_k * Δ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp h_neg)
  simpa only [sub_zero, mul_one] using h_sub.const_mul (σ_k ^ 2 / (2 * θ_k))

/-- Conditional mean under `ouTransitionLaw` equals `mmseEstimate`. -/
@[simp]
theorem integral_ouTransitionLaw_eq_mmseEstimate (θ_k σ_k s_tilde t x_s : ℝ) :
    ∫ x, x ∂(ouTransitionLaw θ_k σ_k s_tilde t x_s) = mmseEstimate θ_k x_s t s_tilde := by
  rw [ouTransitionLaw_eq_gaussianReal, mmseEstimate_def, integral_id_gaussianReal]

/-- Conditional variance under `ouTransitionLaw` equals `instMSE` for $\theta_k > 0$ and
$\tilde{S} \le t$. -/
theorem integral_sq_sub_mmseEstimate_ouTransitionLaw {θ_k s_tilde t : ℝ} (hθ : 0 < θ_k)
    (hst : s_tilde ≤ t) (σ_k x_s : ℝ) :
    ∫ x, (x - mmseEstimate θ_k x_s t s_tilde) ^ 2 ∂(ouTransitionLaw θ_k σ_k s_tilde t x_s) =
      instMSE θ_k σ_k t s_tilde := by
  have h_var :
      Var[fun x ↦ x; ouTransitionLaw θ_k σ_k s_tilde t x_s] =
        (((instMSE θ_k σ_k t s_tilde).toNNReal : ℝ≥0) : ℝ) := by
    rw [ouTransitionLaw_eq_gaussianReal, ← instMSE_def, variance_fun_id_gaussianReal]
  rw [variance_eq_integral measurable_id'.aemeasurable,
    integral_ouTransitionLaw_eq_mmseEstimate] at h_var
  rw [h_var, Real.coe_toNNReal _ (instMSE_nonneg hθ.le hst σ_k)]

/-- Bias-variance decomposition of the quadratic estimation error under `ouTransitionLaw`. -/
theorem integral_sq_sub_ouTransitionLaw_eq_instMSE_add_sq {θ_k s_tilde t : ℝ} (hθ : 0 < θ_k)
    (hst : s_tilde ≤ t) (σ_k x_s c : ℝ) :
    ∫ x, (x - c) ^ 2 ∂(ouTransitionLaw θ_k σ_k s_tilde t x_s) =
      instMSE θ_k σ_k t s_tilde + (mmseEstimate θ_k x_s t s_tilde - c) ^ 2 := by
  let μ := mmseEstimate θ_k x_s t s_tilde
  let v := (instMSE θ_k σ_k t s_tilde).toNNReal
  have hlaw : ouTransitionLaw θ_k σ_k s_tilde t x_s = gaussianReal μ v :=
    ouTransitionLaw_eq_gaussianReal θ_k σ_k s_tilde t x_s
  have h_int_id : Integrable (fun x : ℝ ↦ x) (gaussianReal μ v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h_int_sub : Integrable (fun x : ℝ ↦ x - μ) (gaussianReal μ v) :=
    h_int_id.sub (integrable_const μ)
  have h_int_sq : Integrable (fun x : ℝ ↦ (x - μ) ^ 2) (gaussianReal μ v) :=
    ((memLp_id_gaussianReal 2).sub (memLp_const μ)).integrable_sq
  have h_decomp :
      (fun x : ℝ ↦ (x - c) ^ 2) =
        fun x : ℝ ↦ ((x - μ) ^ 2 + 2 * (μ - c) * (x - μ)) + (μ - c) ^ 2 := by
    ext x
    ring
  have h_zero : ∫ x, (x - μ) ∂(gaussianReal μ v) = 0 := by
    rw [integral_sub h_int_id (integrable_const μ), integral_id_gaussianReal,
      integral_const, probReal_univ, one_smul, sub_self]
  have h_add1 :
      ∫ x, ((x - μ) ^ 2 + 2 * (μ - c) * (x - μ)) + (μ - c) ^ 2 ∂(gaussianReal μ v) =
        (∫ x, (x - μ) ^ 2 + 2 * (μ - c) * (x - μ) ∂(gaussianReal μ v)) +
          ∫ x, (μ - c) ^ 2 ∂(gaussianReal μ v) :=
    integral_add (h_int_sq.add (h_int_sub.const_mul (2 * (μ - c)))) (integrable_const _)
  have h_add2 :
      ∫ x, (x - μ) ^ 2 + 2 * (μ - c) * (x - μ) ∂(gaussianReal μ v) =
        (∫ x, (x - μ) ^ 2 ∂(gaussianReal μ v)) +
          ∫ x, 2 * (μ - c) * (x - μ) ∂(gaussianReal μ v) :=
    integral_add h_int_sq (h_int_sub.const_mul (2 * (μ - c)))
  rw [hlaw, h_decomp, h_add1, h_add2, integral_const_mul, h_zero, mul_zero, add_zero,
    integral_const, probReal_univ, one_smul, ← hlaw,
    integral_sq_sub_mmseEstimate_ouTransitionLaw hθ hst]

/-- Minimum Mean Square Error (MMSE) optimality: `mmseEstimate` minimizes expected squared error
under `ouTransitionLaw` over all scalar estimates $c \in \mathbb{R}$. -/
theorem instMSE_le_integral_sq_sub_ouTransitionLaw {θ_k s_tilde t : ℝ} (hθ : 0 < θ_k)
    (hst : s_tilde ≤ t) (σ_k x_s c : ℝ) :
    instMSE θ_k σ_k t s_tilde ≤
      ∫ x, (x - c) ^ 2 ∂(ouTransitionLaw θ_k σ_k s_tilde t x_s) := by
  rw [integral_sq_sub_ouTransitionLaw_eq_instMSE_add_sq hθ hst]
  linarith [sq_nonneg (mmseEstimate θ_k x_s t s_tilde - c)]

/-- Long-term time-average MSE Eq. (10) defined via `Filter.limsup` in `EReal`. -/
def longTermAvgMSE (epochNum epochDen : ℕ → ℝ) : EReal :=
  limsup
    (fun T : ℕ ↦
      (((∑ i ∈ range T, epochNum i) / (∑ i ∈ range T, epochDen i) : ℝ) : EReal))
    atTop

/-- Unfolding lemma for `longTermAvgMSE`. -/
theorem longTermAvgMSE_def (epochNum epochDen : ℕ → ℝ) :
    longTermAvgMSE epochNum epochDen =
      limsup
        (fun T : ℕ ↦
          (((∑ i ∈ range T, epochNum i) / (∑ i ∈ range T, epochDen i) : ℝ) : EReal))
        atTop := by rfl

/-- Under stationary epoch distributions, `longTermAvgMSE` reduces to the single-epoch ratio
`num / den`. -/
theorem longTermAvgMSE_stationary {epochNum epochDen : ℕ → ℝ} {num den : ℝ}
    (hNum : ∀ i, epochNum i = num) (hDen : ∀ i, epochDen i = den) :
    longTermAvgMSE epochNum epochDen = ((num / den : ℝ) : EReal) := by
  rw [longTermAvgMSE_def]
  have h_ev :
      (fun T : ℕ ↦
        (((∑ i ∈ range T, epochNum i) / (∑ i ∈ range T, epochDen i) : ℝ) : EReal))
        =ᶠ[atTop] fun _ : ℕ ↦ ((num / den : ℝ) : EReal) := by
    filter_upwards [eventually_ne_atTop 0] with T hT
    have hT' : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
    simp [hNum, hDen, mul_div_mul_left num den hT']
  rw [limsup_congr h_ev, limsup_const]

/-- Sum-MSE penalty function $g(\overline{\mathrm{mse}^{[1]}}, \dots, \overline{\mathrm{mse}^{[K]}})
= \sum_{k=1}^K \overline{\mathrm{mse}^{[k]}}$. -/
def sumMSEPenalty {K : ℕ} (mseBar : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, mseBar k

/-- Unfolding lemma for `sumMSEPenalty`. -/
theorem sumMSEPenalty_def {K : ℕ} (mseBar : Fin K → ℝ) :
    sumMSEPenalty mseBar = ∑ k : Fin K, mseBar k := by rfl

end Papers.arxiv_2209_11213

end
