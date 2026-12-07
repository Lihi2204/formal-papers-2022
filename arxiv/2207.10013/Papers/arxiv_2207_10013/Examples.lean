module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Tallman, Mike West, "On Entropic
   Tilting and Predictive Conditioning", arXiv:2207.10013 (v2),
   https://arxiv.org/abs/2207.10013. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2207_10013.ExponentialFamilyDuality

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Theoretical Examples with Moment Constraints and Source Discrepancy Counterexamples

This module formalizes Sections 4.1–4.2 of Tallman and West, *On Entropic Tilting and Predictive
Conditioning* (`arXiv:2207.10013v2`), together with genuine-carrier counterexamples for all
compiled-source discrepancies.

## Main declarations

- `poissonScore`, `poissonTiltingParam`: univariate Poisson mean tilting (`ET.tex` §4.1),
  closed-form tilted Poisson family, cumulant $c(\tau) = \mu(\exp(\tau) - 1) = s - \mu$ (both
  convex and concave in $s$, not strictly convex in $s$), minimized KL metric
  $\kappa(s) = \mu + s \log(s / \mu) - s$ (strictly convex in $s$), and non-convexity of
  $\tau \mapsto \mu + (\tau - 1)\mu \exp(\tau)$.
- `equicorrMatrix`, `equicorrPrecMatrix`: bivariate equicorrelated normal mean tilting
  (`ET.tex` §4.2), exact tilted Gaussian law $N(V\tau, V)$, cumulant and KL quadratic forms,
  coordinate inversion $\tau = \Lambda s$, sign-region classifications, reciprocal cone
  characterizations for $0 < \rho < 1$ and $-1 < \rho < 0$, and convexity in both $s$ and $\tau$.
- `erratum_kl_at_zero_ne_zero`, `erratum_ret_nonmonotone_bivNormal`,
  `erratum_cov_not_posDef_of_zero_score`, `erratum_taylor_half_factor`,
  `erratum_bivNormal_cone_neg_rho`, `erratum_equalQuantile_sum_gt_one`,
  `erratum_eulerLagrange_integrand`: compiling genuine-carrier counterexamples for the
  compiled-source discrepancies in `arXiv:2207.10013v2`.

## Source correspondence

- `ET.tex` §4.1–§4.2 (lines 367–393), and discrepancy witnesses for
  lines 106, 145, 149–150, 257–258, 321, 361, 387, and 420.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2207_10013

section PoissonExample

/-- Scalar count score $s(n) = (n) \in \mathbb{R}^1$ for the Poisson mean example
(`ET.tex` §4.1). -/
def poissonScore (n : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ (n : ℝ)

/-- Definitional expansion of `poissonScore`. -/
lemma poissonScore_def (n : ℕ) :
    poissonScore n = WithLp.toLp 2 fun _ ↦ (n : ℝ) := by
  rfl

/-- Coordinate evaluation of `poissonScore`. -/
@[simp]
lemma poissonScore_apply (n : ℕ) (i : Fin 1) :
    poissonScore n i = (n : ℝ) := by
  rfl

private lemma inner_poissonScore (τ : EuclideanSpace ℝ (Fin 1)) (n : ℕ) :
    ⟪τ, poissonScore n⟫_ℝ = τ 0 * (n : ℝ) := by
  simp [PiLp.inner_apply, mul_comm]

private lemma integral_exp_inner_poissonScore (μ : ℝ≥0) (τ : EuclideanSpace ℝ (Fin 1)) :
    ∫ n, Real.exp ⟪τ, poissonScore n⟫_ℝ ∂poissonMeasure μ =
      Real.exp ((μ : ℝ) * (Real.exp (τ 0) - 1)) := by
  rw [integral_poissonMeasure]
  have hterm : (fun n : ℕ ↦ (Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ n / (Nat.factorial n : ℝ)) •
      Real.exp ⟪τ, poissonScore n⟫_ℝ) =
      fun n : ℕ ↦ Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ n / (Nat.factorial n : ℝ) *
        (Real.exp (τ 0)) ^ n := by
    ext n
    rw [smul_eq_mul, inner_poissonScore, ← Real.exp_nat_mul, mul_comm (n : ℝ) (τ 0)]
  rw [hterm, (TauCeti.Probability.hasSum_pow_poissonMeasure μ (Real.exp (τ 0))).tsum_eq]
  ring_nf

/-- Every $\tau \in \mathbb{R}^1$ belongs to the natural parameter domain of `poissonMeasure μ`
with score `poissonScore` (`ET.tex` §4.1). -/
theorem tiltedIntegrableExpSet_poissonMeasure (μ : ℝ≥0) :
    tiltedIntegrableExpSet (poissonMeasure μ) poissonScore = Set.univ := by
  ext τ
  simp only [mem_tiltedIntegrableExpSet_iff, Set.mem_univ, iff_true, integrable_poissonMeasure_iff]
  have hterm : (fun n : ℕ ↦ Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ n / (Nat.factorial n : ℝ) *
      ‖Real.exp ⟪τ, poissonScore n⟫_ℝ‖) =
      fun n : ℕ ↦ Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ n / (Nat.factorial n : ℝ) *
        (Real.exp (τ 0)) ^ n := by
    ext n
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, inner_poissonScore, ← Real.exp_nat_mul,
      mul_comm (n : ℝ) (τ 0)]
  rw [hterm]
  exact (TauCeti.Probability.hasSum_pow_poissonMeasure μ (Real.exp (τ 0))).summable

/-- Exponentially tilting `poissonMeasure μ` by $\tau$ yields the Poisson measure with rate
$\mu \exp(\tau_0)$ (`ET.tex` §4.1). -/
theorem scoreTiltedMeasure_poissonMeasure (μ : ℝ≥0) (τ : EuclideanSpace ℝ (Fin 1)) :
    scoreTiltedMeasure (poissonMeasure μ) poissonScore τ =
      poissonMeasure ⟨(μ : ℝ) * Real.exp (τ 0), by positivity⟩ := by
  let r : ℝ≥0 := ⟨(μ : ℝ) * Real.exp (τ 0), by positivity⟩
  change scoreTiltedMeasure (poissonMeasure μ) poissonScore τ = poissonMeasure r
  refine Measure.ext_of_singleton fun n ↦ ?_
  rw [scoreTiltedMeasure_def, tilted_apply_eq_ofReal_integral, poissonMeasure_singleton r n]
  have hset : ∫ a in ({n} : Set ℕ),
      Real.exp ⟪τ, poissonScore a⟫_ℝ /
        ∫ x, Real.exp ⟪τ, poissonScore x⟫_ℝ ∂poissonMeasure μ ∂poissonMeasure μ =
      (poissonMeasure μ).real {n} *
        (Real.exp ⟪τ, poissonScore n⟫_ℝ /
          ∫ x, Real.exp ⟪τ, poissonScore x⟫_ℝ ∂poissonMeasure μ) := by
    rw [integral_singleton, smul_eq_mul]
  rw [hset, poissonMeasure_real_singleton, integral_exp_inner_poissonScore, inner_poissonScore]
  congr 1
  have hr : (r : ℝ) = (μ : ℝ) * Real.exp (τ 0) := rfl
  rw [hr, mul_pow, ← Real.exp_nat_mul, mul_comm (n : ℝ) (τ 0)]
  have hexp : Real.exp (-((μ : ℝ) * Real.exp (τ 0))) =
      Real.exp (-(μ : ℝ)) / Real.exp ((μ : ℝ) * (Real.exp (τ 0) - 1)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hexp]
  ring

/-- Cumulant generating function for the Poisson mean example (`ET.tex` §4.1):
$c(\tau) = \mu(\exp(\tau_0) - 1)$. -/
theorem scoreCumulant_poissonMeasure (μ : ℝ≥0) (τ : EuclideanSpace ℝ (Fin 1)) :
    scoreCumulant (poissonMeasure μ) poissonScore τ = (μ : ℝ) * (Real.exp (τ 0) - 1) := by
  rw [scoreCumulant_def, integral_exp_inner_poissonScore, Real.log_exp]

/-- Expected score under the tilted Poisson measure (`ET.tex` §4.1):
$E_{f_\tau}[s(y)] = \mu \exp(\tau_0)$. -/
theorem scoreMean_poissonMeasure (μ : ℝ≥0) (τ : EuclideanSpace ℝ (Fin 1)) :
    scoreMean (poissonMeasure μ) poissonScore τ =
      WithLp.toLp 2 fun _ ↦ (μ : ℝ) * Real.exp (τ 0) := by
  ext i
  rw [Fin.fin_one_eq_zero i, scoreMean_def, scoreTiltedMeasure_poissonMeasure]
  let r : ℝ≥0 := ⟨(μ : ℝ) * Real.exp (τ 0), by positivity⟩
  have hint : Integrable poissonScore (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    have hnorm : ∀ n : ℕ, ‖poissonScore n‖ = (n : ℝ) := fun n ↦ by
      rw [EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq (Nat.cast_nonneg n)]
    simp_rw [hnorm]
    have hrpow := (integrable_poissonMeasure_iff.mp
      (TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one))
    convert hrpow using 2 with n
    rw [Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  have hproj : (∫ y, poissonScore y ∂poissonMeasure r) 0 =
      ∫ y, poissonScore y 0 ∂poissonMeasure r := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hint).symm
  rw [hproj]
  simp only [poissonScore_apply]
  rw [TauCeti.Probability.integral_natCast_poissonMeasure]
  rfl

/-- Optimal tilting parameter $\tau(s) = \log(s / \mu)$ for target Poisson mean $s$
(`ET.tex` §4.1). -/
noncomputable def poissonTiltingParam (μ s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ Real.log (s / μ)

/-- Definitional expansion of `poissonTiltingParam`. -/
lemma poissonTiltingParam_def (μ s : ℝ) :
    poissonTiltingParam μ s = WithLp.toLp 2 fun _ ↦ Real.log (s / μ) := by
  rfl

/-- Coordinate evaluation of `poissonTiltingParam`. -/
@[simp]
lemma poissonTiltingParam_apply (μ s : ℝ) (i : Fin 1) :
    poissonTiltingParam μ s i = Real.log (s / μ) := by
  rfl

/-- At `poissonTiltingParam μ s`, the tilted Poisson mean equals the target $s > 0$ when
$\mu > 0$ (`ET.tex` §4.1). -/
theorem scoreMean_poissonMeasure_tiltingParam {μ : ℝ≥0} (hμ : 0 < μ) {s : ℝ} (hs : 0 < s) :
    scoreMean (poissonMeasure μ) poissonScore (poissonTiltingParam μ s) =
      WithLp.toLp 2 fun _ ↦ s := by
  have hμ' : (0 : ℝ) < (μ : ℝ) := NNReal.coe_pos.mpr hμ
  rw [scoreMean_poissonMeasure]
  ext i
  simp only [poissonTiltingParam_apply]
  rw [Real.exp_log (div_pos hs hμ'), mul_div_cancel₀ _ hμ'.ne']

/-- Cumulant evaluated at the optimal tilting parameter equals $s - \mu$ (`ET.tex` §4.1). -/
theorem scoreCumulant_poissonMeasure_tiltingParam {μ : ℝ≥0} (hμ : 0 < μ) {s : ℝ} (hs : 0 < s) :
    scoreCumulant (poissonMeasure μ) poissonScore (poissonTiltingParam μ s) = s - (μ : ℝ) := by
  have hμ' : (0 : ℝ) < (μ : ℝ) := NNReal.coe_pos.mpr hμ
  rw [scoreCumulant_poissonMeasure, poissonTiltingParam_apply, Real.exp_log (div_pos hs hμ')]
  field_simp [hμ'.ne']

/-- $s \mapsto c(\tau(s)) = s - \mu$ is convex on $(0, \infty)$ (`ET.tex` §4.1, footnote 1). -/
theorem convexOn_scoreCumulant_poissonTiltingParam {μ : ℝ≥0} (hμ : 0 < μ) :
    ConvexOn ℝ (Set.Ioi 0)
      (fun s : ℝ ↦ scoreCumulant (poissonMeasure μ) poissonScore (poissonTiltingParam μ s)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  dsimp only
  have hxy : a • x + b • y ∈ Set.Ioi (0 : ℝ) := convex_Ioi (0 : ℝ) hx hy ha hb hab
  rw [scoreCumulant_poissonMeasure_tiltingParam hμ hxy,
    scoreCumulant_poissonMeasure_tiltingParam hμ hx,
    scoreCumulant_poissonMeasure_tiltingParam hμ hy]
  simp only [smul_eq_mul]
  linear_combination (μ : ℝ) * hab

/-- $s \mapsto c(\tau(s)) = s - \mu$ is also concave on $(0, \infty)$ (`ET.tex` §4.1,
footnote 1). -/
theorem concaveOn_scoreCumulant_poissonTiltingParam {μ : ℝ≥0} (hμ : 0 < μ) :
    ConcaveOn ℝ (Set.Ioi 0)
      (fun s : ℝ ↦ scoreCumulant (poissonMeasure μ) poissonScore (poissonTiltingParam μ s)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  dsimp only
  have hxy : a • x + b • y ∈ Set.Ioi (0 : ℝ) := convex_Ioi (0 : ℝ) hx hy ha hb hab
  rw [scoreCumulant_poissonMeasure_tiltingParam hμ hxy,
    scoreCumulant_poissonMeasure_tiltingParam hμ hx,
    scoreCumulant_poissonMeasure_tiltingParam hμ hy]
  simp only [smul_eq_mul]
  linear_combination -(μ : ℝ) * hab

/-- $s \mapsto c(\tau(s)) = s - \mu$ is not strictly convex on $(0, \infty)$ (`ET.tex` §4.1,
footnote 1). -/
theorem not_strictConvexOn_scoreCumulant_poissonTiltingParam {μ : ℝ≥0} (hμ : 0 < μ) :
    ¬ StrictConvexOn ℝ (Set.Ioi 0)
      (fun s : ℝ ↦ scoreCumulant (poissonMeasure μ) poissonScore (poissonTiltingParam μ s)) := by
  intro hsc
  have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have h3 : (3 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have hlt := hsc.2 h1 h3 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  dsimp only at hlt
  have h2 : (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (3 : ℝ) = 2 := by norm_num
  rw [h2, scoreCumulant_poissonMeasure_tiltingParam hμ (by norm_num : (0 : ℝ) < 2),
    scoreCumulant_poissonMeasure_tiltingParam hμ h1,
    scoreCumulant_poissonMeasure_tiltingParam hμ h3] at hlt
  simp only [smul_eq_mul] at hlt
  linarith

/-- Minimized KL divergence for the Poisson mean example as a function of $\tau$ (`ET.tex` §4.1):
$\mathrm{KL}_{p \mid f_\tau} = \mu + (\tau_0 - 1)\mu\exp(\tau_0)$. -/
theorem toReal_klDiv_poissonMeasure (μ : ℝ≥0) (τ : EuclideanSpace ℝ (Fin 1)) :
    (klDiv (scoreTiltedMeasure (poissonMeasure μ) poissonScore τ) (poissonMeasure μ)).toReal =
      (μ : ℝ) + (τ 0 - 1) * (μ : ℝ) * Real.exp (τ 0) := by
  have hτ : τ ∈ interior (tiltedIntegrableExpSet (poissonMeasure μ) poissonScore) := by
    rw [tiltedIntegrableExpSet_poissonMeasure, interior_univ]
    exact Set.mem_univ τ
  have : IsProbabilityMeasure (scoreTiltedMeasure (poissonMeasure μ) poissonScore τ) :=
    isProbabilityMeasure_scoreTiltedMeasure (interior_subset hτ)
  have hint : Integrable poissonScore (scoreTiltedMeasure (poissonMeasure μ) poissonScore τ) :=
    (memLp_score_scoreTiltedMeasure hτ 1).integrable le_rfl
  rw [toReal_klDiv_scoreTiltedMeasure (interior_subset hτ) hint, scoreMean_poissonMeasure,
    scoreCumulant_poissonMeasure]
  simp only [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    RCLike.inner_apply, conj_trivial]
  change (μ : ℝ) * Real.exp (τ 0) * τ 0 - (μ : ℝ) * (Real.exp (τ 0) - 1) =
    (μ : ℝ) + (τ 0 - 1) * (μ : ℝ) * Real.exp (τ 0)
  ring

/-- Minimized KL divergence for the Poisson mean example at target $s > 0$ (`ET.tex` §4.1):
$\kappa(s) = \mu + s \log(s / \mu) - s$. -/
theorem toReal_klDiv_poissonMeasure_tiltingParam {μ : ℝ≥0} (hμ : 0 < μ) {s : ℝ} (hs : 0 < s) :
    (klDiv (scoreTiltedMeasure (poissonMeasure μ) poissonScore (poissonTiltingParam μ s))
      (poissonMeasure μ)).toReal = (μ : ℝ) + s * Real.log (s / (μ : ℝ)) - s := by
  have hμ' : (0 : ℝ) < (μ : ℝ) := NNReal.coe_pos.mpr hμ
  rw [toReal_klDiv_poissonMeasure, poissonTiltingParam_apply, Real.exp_log (div_pos hs hμ')]
  field_simp [hμ'.ne']
  ring

/-- Strict convexity of the Poisson KL metric $s \mapsto \mu + s \log(s / \mu) - s$ on
$(0, \infty)$ for $\mu > 0$ (`ET.tex` §4.1). -/
theorem strictConvexOn_poissonKL {μ : ℝ≥0} (hμ : 0 < μ) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun s : ℝ ↦ (μ : ℝ) + s * Real.log (s / (μ : ℝ)) - s) := by
  have hμ' : (0 : ℝ) < (μ : ℝ) := NNReal.coe_pos.mpr hμ
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  dsimp only
  have hx0 : x ∈ Set.Ici (0 : ℝ) := le_of_lt hx
  have hy0 : y ∈ Set.Ici (0 : ℝ) := le_of_lt hy
  have hcomb : a • x + b • y ∈ Set.Ioi (0 : ℝ) := convex_Ioi (0 : ℝ) hx hy ha.le hb.le hab
  have hml := Real.strictConvexOn_mul_log.2 hx0 hy0 hxy ha hb hab
  have hlin (z : ℝ) (hz : 0 < z) :
      (μ : ℝ) + z * Real.log (z / (μ : ℝ)) - z =
        z * Real.log z + ((μ : ℝ) - z * (Real.log (μ : ℝ) + 1)) := by
    rw [Real.log_div hz.ne' hμ'.ne']
    ring
  rw [hlin (a • x + b • y) hcomb, hlin x hx, hlin y hy]
  simp only [smul_eq_mul] at hml ⊢
  nlinarith

/-- Non-convexity of the Poisson KL divergence $t \mapsto \mu + (t - 1)\mu\exp(t)$ as a function
of the natural parameter $t \in \mathbb{R}$ when $\mu > 0$ (`ET.tex` §4.1). -/
theorem not_convexOn_poissonKL_in_tau {μ : ℝ≥0} (hμ : 0 < μ) :
    ¬ ConvexOn ℝ Set.univ (fun t : ℝ ↦ (μ : ℝ) + (t - 1) * (μ : ℝ) * Real.exp t) := by
  have hμ' : (0 : ℝ) < (μ : ℝ) := NNReal.coe_pos.mpr hμ
  intro hconv
  have hle := hconv.2 (Set.mem_univ (-3 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hle
  have hmid : (1 / 2 : ℝ) • (-3 : ℝ) + (1 / 2 : ℝ) • (-1 : ℝ) = -2 := by norm_num
  rw [hmid] at hle
  simp only [smul_eq_mul] at hle
  have he1 : (-1 : ℝ) = -3 + 2 := by norm_num
  have he2 : (-2 : ℝ) = -3 + 1 := by norm_num
  rw [he1, he2, Real.exp_add, Real.exp_add] at hle
  have hexp1_gt_two : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [hexp2] at hle
  have hpos_e3 : 0 < Real.exp (-3) := Real.exp_pos (-3)
  have hprod : 0 < (Real.exp 1 - 1) * (Real.exp 1 - 2) := by nlinarith
  have hstrict : (μ : ℝ) * Real.exp (-3) * ((Real.exp 1 - 1) * (Real.exp 1 - 2)) > 0 :=
    mul_pos (mul_pos hμ' hpos_e3) hprod
  nlinarith

end PoissonExample

section BivariateNormalExample

/-- Two-dimensional equicorrelation covariance matrix
$V = \begin{pmatrix} 1 & \rho \\ \rho & 1 \end{pmatrix}$ (`ET.tex` §4.2, line 380). -/
def equicorrMatrix (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, ρ], ![ρ, 1]]

/-- Definitional expansion of `equicorrMatrix`. -/
lemma equicorrMatrix_def (ρ : ℝ) :
    equicorrMatrix ρ = Matrix.of ![![1, ρ], ![ρ, 1]] := by
  rfl

/-- Entry evaluation of `equicorrMatrix`. -/
@[simp]
lemma equicorrMatrix_apply (ρ : ℝ) (i j : Fin 2) :
    equicorrMatrix ρ i j = if i = j then 1 else ρ := by
  fin_cases i <;> fin_cases j <;> simp [equicorrMatrix_def]

/-- Two-dimensional equicorrelation precision matrix
$\Lambda = V^{-1} = (1 - \rho^2)^{-1} \begin{pmatrix} 1 & -\rho \\ -\rho & 1 \end{pmatrix}$
(`ET.tex` §4.2, line 380). -/
noncomputable def equicorrPrecMatrix (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 - ρ ^ 2)⁻¹ • Matrix.of ![![1, -ρ], ![-ρ, 1]]

/-- Definitional expansion of `equicorrPrecMatrix`. -/
lemma equicorrPrecMatrix_def (ρ : ℝ) :
    equicorrPrecMatrix ρ = (1 - ρ ^ 2)⁻¹ • Matrix.of ![![1, -ρ], ![-ρ, 1]] := by
  rfl

/-- Entry evaluation of `equicorrPrecMatrix`. -/
@[simp]
lemma equicorrPrecMatrix_apply (ρ : ℝ) (i j : Fin 2) :
    equicorrPrecMatrix ρ i j = (1 - ρ ^ 2)⁻¹ * if i = j then 1 else -ρ := by
  fin_cases i <;> fin_cases j <;> simp [equicorrPrecMatrix_def]

/-- `equicorrMatrix ρ` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_equicorrMatrix (ρ : ℝ) : (equicorrMatrix ρ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `equicorrPrecMatrix ρ` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_equicorrPrecMatrix (ρ : ℝ) : (equicorrPrecMatrix ρ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `equicorrMatrix ρ` is positive definite whenever $-1 < \rho < 1$ (`ET.tex` §4.2). -/
theorem posDef_equicorrMatrix {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    (equicorrMatrix ρ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_equicorrMatrix ρ, fun x hx ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, equicorrMatrix_apply,
    ↓reduceIte, zero_ne_one, one_ne_zero]
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hid : x 0 * (1 * x 0 + ρ * x 1) + x 1 * (ρ * x 0 + 1 * x 1) =
      (x 0 + ρ * x 1) ^ 2 + (1 - ρ ^ 2) * x 1 ^ 2 := by ring
  rw [hid]
  rcases eq_or_ne (x 1) 0 with hx1 | hx1
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
    rw [hx1]
    have hsq : (x 0 + ρ * 0) ^ 2 + (1 - ρ ^ 2) * 0 ^ 2 = x 0 ^ 2 := by ring
    rw [hsq]
    exact sq_pos_of_ne_zero hx0
  · have hpos1 : 0 < (1 - ρ ^ 2) * x 1 ^ 2 := mul_pos h1 (sq_pos_of_ne_zero hx1)
    nlinarith [sq_nonneg (x 0 + ρ * x 1)]

/-- Right inverse identity $V \Lambda = I$ whenever $\rho^2 \ne 1$ (`ET.tex` §4.2, line 380). -/
theorem equicorrMatrix_mul_equicorrPrecMatrix {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1) :
    equicorrMatrix ρ * equicorrPrecMatrix ρ = 1 := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := sub_ne_zero.mpr hρ.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [h1] <;> ring

/-- Left inverse identity $\Lambda V = I$ whenever $\rho^2 \ne 1$ (`ET.tex` §4.2, line 380). -/
theorem equicorrPrecMatrix_mul_equicorrMatrix {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1) :
    equicorrPrecMatrix ρ * equicorrMatrix ρ = 1 := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := sub_ne_zero.mpr hρ.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [h1] <;> ring

/-- Matrix inverse formula $V^{-1} = \Lambda$ whenever $\rho^2 \ne 1$ (`ET.tex` §4.2,
line 380). -/
theorem inv_equicorrMatrix {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1) :
    (equicorrMatrix ρ)⁻¹ = equicorrPrecMatrix ρ :=
  Matrix.inv_eq_right_inv (equicorrMatrix_mul_equicorrPrecMatrix hρ)

/-- `equicorrPrecMatrix ρ` is positive definite whenever $-1 < \rho < 1$ (`ET.tex` §4.2). -/
theorem posDef_equicorrPrecMatrix {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    (equicorrPrecMatrix ρ).PosDef := by
  have hρ : ρ ^ 2 ≠ 1 := by nlinarith
  rw [← inv_equicorrMatrix hρ]
  exact (posDef_equicorrMatrix hρ₁ hρ₂).inv

private lemma posDef_quadratic_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (τ x : EuclideanSpace ℝ ι) :
    ⟪x - S.toEuclideanLin τ, S⁻¹.toEuclideanLin (x - S.toEuclideanLin τ)⟫_ℝ =
      ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ - 2 * ⟪τ, x⟫_ℝ + ⟪τ, S.toEuclideanLin τ⟫_ℝ := by
  have hdet : IsUnit S.det := hS.det_pos.ne'.isUnit
  have hinv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdet
  have hmul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet
  have hSinvS : S⁻¹.toEuclideanLin (S.toEuclideanLin τ) = τ := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, hinv_mul, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hinner_cross : ⟪S.toEuclideanLin τ, S⁻¹.toEuclideanLin x⟫_ℝ = ⟪τ, x⟫_ℝ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hS.isHermitian.eq, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul, hmul_inv,
      Matrix.toLpLin_one, LinearMap.id_apply]
  rw [map_sub, hSinvS, inner_sub_left, inner_sub_right, inner_sub_right, hinner_cross,
    real_inner_comm x τ, real_inner_comm (S.toEuclideanLin τ) τ]
  ring

private lemma gaussianPDFReal_mul_exp_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (τ x : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 S x * Real.exp ⟪τ, x⟫_ℝ =
      Real.exp ((1 / 2 : ℝ) * ⟪τ, S.toEuclideanLin τ⟫_ℝ) *
        TauCeti.Probability.multivariateGaussianPDFReal (S.toEuclideanLin τ) S x := by
  simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, sub_zero,
    posDef_quadratic_shift hS τ x]
  rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

private lemma integrable_gaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal m S) volume := by
  have hdens : multivariateGaussian m S =
      volume.withDensity fun x ↦
        ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S x) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
      TauCeti.Probability.multivariateGaussianPDF_def]
  exact TauCeti.Probability.integrable_of_eq_withDensity hdens
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).aemeasurable
    (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S))

private lemma integral_gaussianPDFReal_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    ∫ x, TauCeti.Probability.multivariateGaussianPDFReal m S x ∂volume = 1 := by
  have h1 : ∫ x, (1 : ℝ) ∂(multivariateGaussian m S) = 1 := by
    rw [integral_const, probReal_univ, one_smul]
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
    TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.integral_withDensity_ofReal
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).aemeasurable
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S))] at h1
  simpa only [smul_eq_mul, mul_one] using h1

private lemma tiltedIntegrableExpSet_posDef_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    tiltedIntegrableExpSet (multivariateGaussian 0 S) id = Set.univ := by
  ext τ
  simp only [mem_tiltedIntegrableExpSet_iff, Set.mem_univ, iff_true, id_eq]
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
    TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 S).aemeasurable
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S))]
  have hfun : (fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 S x •
      Real.exp ⟪τ, x⟫_ℝ) =
      fun x ↦ Real.exp ((1 / 2 : ℝ) * ⟪τ, S.toEuclideanLin τ⟫_ℝ) *
        TauCeti.Probability.multivariateGaussianPDFReal (S.toEuclideanLin τ) S x := by
    ext x
    rw [smul_eq_mul, gaussianPDFReal_mul_exp_inner hS τ x]
  rw [hfun]
  exact (integrable_gaussianPDFReal hS (S.toEuclideanLin τ)).const_mul _

private lemma integral_exp_posDef_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (τ : EuclideanSpace ℝ ι) :
    ∫ x, Real.exp ⟪τ, x⟫_ℝ ∂(multivariateGaussian 0 S) =
      Real.exp ((1 / 2 : ℝ) * ⟪τ, S.toEuclideanLin τ⟫_ℝ) := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
    TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.integral_withDensity_ofReal
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 S).aemeasurable
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S))]
  have hfun : (fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 S x •
      Real.exp ⟪τ, x⟫_ℝ) =
      fun x ↦ Real.exp ((1 / 2 : ℝ) * ⟪τ, S.toEuclideanLin τ⟫_ℝ) *
        TauCeti.Probability.multivariateGaussianPDFReal (S.toEuclideanLin τ) S x := by
    ext x
    rw [smul_eq_mul, gaussianPDFReal_mul_exp_inner hS τ x]
  rw [hfun, integral_const_mul, integral_gaussianPDFReal_eq_one hS, mul_one]

private lemma scoreTiltedMeasure_posDef_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (τ : EuclideanSpace ℝ ι) :
    scoreTiltedMeasure (multivariateGaussian 0 S) id τ =
      multivariateGaussian (S.toEuclideanLin τ) S := by
  have hint_eq := integral_exp_posDef_gaussian hS τ
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
    TauCeti.Probability.multivariateGaussianPDF_def] at hint_eq
  rw [scoreTiltedMeasure_def, tilted_eq_withDensity_nnreal,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
    ← withDensity_mul _ (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S)
      (by fun_prop),
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS (S.toEuclideanLin τ)]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.mul_apply, TauCeti.Probability.multivariateGaussianPDF_def, id_eq]
  rw [← ENNReal.ofReal_eq_coe_nnreal,
    ← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S x)]
  congr 1
  rw [hint_eq, mul_div_assoc', gaussianPDFReal_mul_exp_inner hS τ x,
    mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

/-- Every $\tau \in \mathbb{R}^2$ lies in the natural parameter domain for the bivariate
equicorrelated Gaussian baseline $N(0, V)$ (`ET.tex` §4.2). -/
theorem tiltedIntegrableExpSet_multivariateGaussian_zero {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    tiltedIntegrableExpSet (multivariateGaussian 0 (equicorrMatrix ρ)) id = Set.univ :=
  tiltedIntegrableExpSet_posDef_gaussian (posDef_equicorrMatrix hρ₁ hρ₂)

/-- Exponentially tilting $N(0, V)$ by $\tau$ yields the shifted Gaussian $N(V\tau, V)$
(`ET.tex` §4.2, line 380). -/
theorem scoreTiltedMeasure_multivariateGaussian_zero {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (τ : EuclideanSpace ℝ (Fin 2)) :
    scoreTiltedMeasure (multivariateGaussian 0 (equicorrMatrix ρ)) id τ =
      multivariateGaussian ((equicorrMatrix ρ).toEuclideanLin τ) (equicorrMatrix ρ) :=
  scoreTiltedMeasure_posDef_gaussian (posDef_equicorrMatrix hρ₁ hρ₂) τ

/-- Cumulant generating function for the bivariate equicorrelated normal example
(`ET.tex` §4.2, line 381): $c(\tau) = \frac{1}{2} \tau' V \tau$. -/
theorem scoreCumulant_multivariateGaussian_zero {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (τ : EuclideanSpace ℝ (Fin 2)) :
    scoreCumulant (multivariateGaussian 0 (equicorrMatrix ρ)) id τ =
      (1 / 2 : ℝ) * ⟪τ, (equicorrMatrix ρ).toEuclideanLin τ⟫_ℝ := by
  rw [scoreCumulant_def]
  simp only [id_eq]
  rw [integral_exp_posDef_gaussian (posDef_equicorrMatrix hρ₁ hρ₂) τ, Real.log_exp]

/-- Expected score under the tilted bivariate normal measure (`ET.tex` §4.2, line 381):
$E_{f_\tau}[y] = V \tau$. -/
theorem scoreMean_multivariateGaussian_zero {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (τ : EuclideanSpace ℝ (Fin 2)) :
    scoreMean (multivariateGaussian 0 (equicorrMatrix ρ)) id τ =
      (equicorrMatrix ρ).toEuclideanLin τ := by
  rw [scoreMean_def, scoreTiltedMeasure_multivariateGaussian_zero hρ₁ hρ₂ τ]
  simp only [id_eq]
  exact integral_id_multivariateGaussian

/-- Score covariance matrix under the tilted bivariate normal measure (`ET.tex` §4.2):
$V_{f_\tau}(y) = V$. -/
theorem scoreCovMatrix_multivariateGaussian_zero {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (τ : EuclideanSpace ℝ (Fin 2)) :
    scoreCovMatrix (multivariateGaussian 0 (equicorrMatrix ρ)) id τ = equicorrMatrix ρ := by
  rw [scoreCovMatrix_def, scoreTiltedMeasure_multivariateGaussian_zero hρ₁ hρ₂ τ, Measure.map_id]
  exact TauCeti.Probability.covMatrix_multivariateGaussian _
    (posDef_equicorrMatrix hρ₁ hρ₂).posSemidef

/-- Minimized KL divergence for the bivariate equicorrelated normal example (`ET.tex` §4.2,
line 381): $\mathrm{KL}_{p \mid f_\tau} = \frac{1}{2} \tau' V \tau = \frac{1}{2} s' \Lambda s$
where $s = V\tau$. -/
theorem toReal_klDiv_multivariateGaussian_zero {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (τ : EuclideanSpace ℝ (Fin 2)) :
    (klDiv (scoreTiltedMeasure (multivariateGaussian 0 (equicorrMatrix ρ)) id τ)
      (multivariateGaussian 0 (equicorrMatrix ρ))).toReal =
        (1 / 2 : ℝ) * ⟪τ, (equicorrMatrix ρ).toEuclideanLin τ⟫_ℝ ∧
      (klDiv (scoreTiltedMeasure (multivariateGaussian 0 (equicorrMatrix ρ)) id τ)
        (multivariateGaussian 0 (equicorrMatrix ρ))).toReal =
          (1 / 2 : ℝ) *
            ⟪(equicorrMatrix ρ).toEuclideanLin τ,
              (equicorrPrecMatrix ρ).toEuclideanLin
                ((equicorrMatrix ρ).toEuclideanLin τ)⟫_ℝ := by
  have hτ : τ ∈
      interior (tiltedIntegrableExpSet (multivariateGaussian 0 (equicorrMatrix ρ)) id) := by
    rw [tiltedIntegrableExpSet_multivariateGaussian_zero hρ₁ hρ₂, interior_univ]
    exact Set.mem_univ τ
  have : IsProbabilityMeasure
      (scoreTiltedMeasure (multivariateGaussian 0 (equicorrMatrix ρ)) id τ) :=
    isProbabilityMeasure_scoreTiltedMeasure (interior_subset hτ)
  have hint : Integrable (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (scoreTiltedMeasure (multivariateGaussian 0 (equicorrMatrix ρ)) id τ) :=
    (memLp_score_scoreTiltedMeasure hτ 1).integrable le_rfl
  have hkl : (klDiv (scoreTiltedMeasure (multivariateGaussian 0 (equicorrMatrix ρ)) id τ)
      (multivariateGaussian 0 (equicorrMatrix ρ))).toReal =
      (1 / 2 : ℝ) * ⟪τ, (equicorrMatrix ρ).toEuclideanLin τ⟫_ℝ := by
    rw [toReal_klDiv_scoreTiltedMeasure (interior_subset hτ) hint,
      scoreMean_multivariateGaussian_zero hρ₁ hρ₂ τ,
      scoreCumulant_multivariateGaussian_zero hρ₁ hρ₂ τ]
    ring
  have hρ : ρ ^ 2 ≠ 1 := by nlinarith
  have hinv_app :
      (equicorrPrecMatrix ρ).toEuclideanLin ((equicorrMatrix ρ).toEuclideanLin τ) = τ := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul,
      equicorrPrecMatrix_mul_equicorrMatrix hρ, Matrix.toLpLin_one, LinearMap.id_apply]
  refine ⟨hkl, ?_⟩
  rw [hkl, hinv_app, real_inner_comm ((equicorrMatrix ρ).toEuclideanLin τ) τ]

/-- First coordinate of $V \tau$: $(V\tau)_0 = \tau_0 + \rho \tau_1$. -/
@[simp]
theorem equicorr_toEuclideanLin_apply_zero (ρ : ℝ) (τ : EuclideanSpace ℝ (Fin 2)) :
    ((equicorrMatrix ρ).toEuclideanLin τ) 0 = τ 0 + ρ * τ 1 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Second coordinate of $V \tau$: $(V\tau)_1 = \rho \tau_0 + \tau_1$. -/
@[simp]
theorem equicorr_toEuclideanLin_apply_one (ρ : ℝ) (τ : EuclideanSpace ℝ (Fin 2)) :
    ((equicorrMatrix ρ).toEuclideanLin τ) 1 = ρ * τ 0 + τ 1 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- First coordinate of $\Lambda s$: $(\Lambda s)_0 = (1 - \rho^2)^{-1}(s_0 - \rho s_1)$. -/
@[simp]
theorem equicorrPrec_toEuclideanLin_apply_zero (ρ : ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    ((equicorrPrecMatrix ρ).toEuclideanLin s) 0 = (1 - ρ ^ 2)⁻¹ * (s 0 - ρ * s 1) := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Second coordinate of $\Lambda s$: $(\Lambda s)_1 = (1 - \rho^2)^{-1}(s_1 - \rho s_0)$. -/
@[simp]
theorem equicorrPrec_toEuclideanLin_apply_one (ρ : ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    ((equicorrPrecMatrix ρ).toEuclideanLin s) 1 = (1 - ρ ^ 2)⁻¹ * (s 1 - ρ * s 0) := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Coordinate inversion formula $\tau_0 = (1 - \rho^2)^{-1}(s_0 - \rho s_1)$ when $s = V\tau$
and $\rho^2 \ne 1$ (`ET.tex` §4.2, line 384). -/
theorem equicorr_coord_inv_zero {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1) {s τ : EuclideanSpace ℝ (Fin 2)}
    (hs : s = (equicorrMatrix ρ).toEuclideanLin τ) :
    τ 0 = (1 - ρ ^ 2)⁻¹ * (s 0 - ρ * s 1) := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := sub_ne_zero.mpr hρ.symm
  rw [hs, equicorr_toEuclideanLin_apply_zero, equicorr_toEuclideanLin_apply_one]
  field_simp [h1]
  ring

/-- Coordinate inversion formula $\tau_1 = (1 - \rho^2)^{-1}(s_1 - \rho s_0)$ when $s = V\tau$
and $\rho^2 \ne 1$ (`ET.tex` §4.2, line 384). -/
theorem equicorr_coord_inv_one {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1) {s τ : EuclideanSpace ℝ (Fin 2)}
    (hs : s = (equicorrMatrix ρ).toEuclideanLin τ) :
    τ 1 = (1 - ρ ^ 2)⁻¹ * (s 1 - ρ * s 0) := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := sub_ne_zero.mpr hρ.symm
  rw [hs, equicorr_toEuclideanLin_apply_zero, equicorr_toEuclideanLin_apply_one]
  field_simp [h1]
  ring

/-- Sign region when $\rho \le 0$ (`ET.tex` §4.2, line 385): for $-1 < \rho \le 0$ and
$s = V\tau \ge 0$, both $\tau_0 \ge 0$ and $\tau_1 \ge 0$, with at least one strictly positive
whenever $s_0 > 0$ or $s_1 > 0$. -/
theorem equicorr_sign_region_nonpos_rho {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₀ : ρ ≤ 0)
    {s τ : EuclideanSpace ℝ (Fin 2)} (hs : s = (equicorrMatrix ρ).toEuclideanLin τ)
    (hs0 : 0 ≤ s 0) (hs1 : 0 ≤ s 1) :
    0 ≤ τ 0 ∧ 0 ≤ τ 1 ∧ ((0 < s 0 ∨ 0 < s 1) → (0 < τ 0 ∨ 0 < τ 1)) := by
  have hρ : ρ ^ 2 ≠ 1 := by nlinarith
  have hinv_pos : 0 < (1 - ρ ^ 2)⁻¹ := inv_pos.mpr (by nlinarith)
  rw [equicorr_coord_inv_zero hρ hs, equicorr_coord_inv_one hρ hs]
  have hnum0 : 0 ≤ s 0 - ρ * s 1 := by nlinarith
  have hnum1 : 0 ≤ s 1 - ρ * s 0 := by nlinarith
  refine ⟨mul_nonneg hinv_pos.le hnum0, mul_nonneg hinv_pos.le hnum1, fun hpos ↦ ?_⟩
  rcases hpos with h0 | h1
  · left
    exact mul_pos hinv_pos (by nlinarith)
  · right
    exact mul_pos hinv_pos (by nlinarith)

/-- Sign region 1 when $\rho > 0$ (`ET.tex` §4.2, line 385): if $\rho s_0 \ge s_1 \ge 0$, then
$\tau_0 \ge 0$ and $\tau_1 \le 0$. -/
theorem equicorr_sign_region_pos_rho_fst {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₂ : ρ < 1)
    {s τ : EuclideanSpace ℝ (Fin 2)} (hs : s = (equicorrMatrix ρ).toEuclideanLin τ)
    (hs1 : 0 ≤ s 1) (hcone : s 1 ≤ ρ * s 0) :
    0 ≤ τ 0 ∧ τ 1 ≤ 0 := by
  have hρ : ρ ^ 2 ≠ 1 := by nlinarith
  have hinv_pos : 0 < (1 - ρ ^ 2)⁻¹ := inv_pos.mpr (by nlinarith)
  rw [equicorr_coord_inv_zero hρ hs, equicorr_coord_inv_one hρ hs]
  have hs0 : 0 ≤ s 0 := by nlinarith
  have hnum0 : 0 ≤ s 0 - ρ * s 1 := by nlinarith
  have hnum1 : s 1 - ρ * s 0 ≤ 0 := sub_nonpos.mpr hcone
  exact ⟨mul_nonneg hinv_pos.le hnum0, mul_nonpos_of_nonneg_of_nonpos hinv_pos.le hnum1⟩

/-- Sign region 2 when $\rho > 0$ (`ET.tex` §4.2, line 385): if $\rho s_1 \ge s_0 \ge 0$, then
$\tau_0 \le 0$ and $\tau_1 \ge 0$. -/
theorem equicorr_sign_region_pos_rho_snd {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₂ : ρ < 1)
    {s τ : EuclideanSpace ℝ (Fin 2)} (hs : s = (equicorrMatrix ρ).toEuclideanLin τ)
    (hs0 : 0 ≤ s 0) (hcone : s 0 ≤ ρ * s 1) :
    τ 0 ≤ 0 ∧ 0 ≤ τ 1 := by
  have hρ : ρ ^ 2 ≠ 1 := by nlinarith
  have hinv_pos : 0 < (1 - ρ ^ 2)⁻¹ := inv_pos.mpr (by nlinarith)
  rw [equicorr_coord_inv_zero hρ hs, equicorr_coord_inv_one hρ hs]
  have hs1 : 0 ≤ s 1 := by nlinarith
  have hnum0 : s 0 - ρ * s 1 ≤ 0 := sub_nonpos.mpr hcone
  have hnum1 : 0 ≤ s 1 - ρ * s 0 := by nlinarith
  exact ⟨mul_nonpos_of_nonneg_of_nonpos hinv_pos.le hnum0, mul_nonneg hinv_pos.le hnum1⟩

/-- Sign region 3 when $\rho > 0$ (`ET.tex` §4.2, line 385): if
$\rho s_0 \le s_1 \le s_0 / \rho$ and $s_0 \ge 0$, then $\tau_0 \ge 0$ and $\tau_1 \ge 0$. -/
theorem equicorr_sign_region_pos_rho_both {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₂ : ρ < 1)
    {s τ : EuclideanSpace ℝ (Fin 2)} (hs : s = (equicorrMatrix ρ).toEuclideanLin τ)
    (_hs0 : 0 ≤ s 0) (hlow : ρ * s 0 ≤ s 1) (hhigh : s 1 ≤ s 0 / ρ) :
    0 ≤ τ 0 ∧ 0 ≤ τ 1 := by
  have hρ : ρ ^ 2 ≠ 1 := by nlinarith
  have hinv_pos : 0 < (1 - ρ ^ 2)⁻¹ := inv_pos.mpr (by nlinarith)
  rw [equicorr_coord_inv_zero hρ hs, equicorr_coord_inv_one hρ hs]
  have hprod : ρ * s 1 ≤ s 0 := by
    rw [le_div_iff₀ hρ₀] at hhigh
    linarith
  exact ⟨mul_nonneg hinv_pos.le (sub_nonneg.mpr hprod),
    mul_nonneg hinv_pos.le (sub_nonneg.mpr hlow)⟩

/-- Reciprocal cone characterization for positive correlation $0 < \rho < 1$ (`ET.tex` §4.2,
line 387): $V\tau \ge 0$ if and only if $\tau_1 \ge \max\{-\rho \tau_0, -\tau_0 / \rho\}$. -/
theorem equicorr_nonneg_mean_iff_pos_rho {ρ : ℝ} (hρ₀ : 0 < ρ) (_hρ₂ : ρ < 1)
    (τ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ ((equicorrMatrix ρ).toEuclideanLin τ) 0 ∧
      0 ≤ ((equicorrMatrix ρ).toEuclideanLin τ) 1 ↔
        max (-ρ * τ 0) (-τ 0 / ρ) ≤ τ 1 := by
  rw [equicorr_toEuclideanLin_apply_zero, equicorr_toEuclideanLin_apply_one, max_le_iff]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨by linarith, ?_⟩
    rw [div_le_iff₀ hρ₀]
    linarith
  · rintro ⟨h1, h0⟩
    rw [div_le_iff₀ hρ₀] at h0
    exact ⟨by linarith, by linarith⟩

/-- Reciprocal cone characterization for negative correlation $-1 < \rho < 0$ (sharp correction to
`ET.tex` §4.2, line 387): dividing by $\rho < 0$ reverses the second inequality, so
$V\tau \ge 0$ if and only if $-\rho \tau_0 \le \tau_1 \le -\tau_0 / \rho$. -/
theorem equicorr_nonneg_mean_iff_neg_rho {ρ : ℝ} (_hρ₁ : -1 < ρ) (hρ₀ : ρ < 0)
    (τ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ ((equicorrMatrix ρ).toEuclideanLin τ) 0 ∧
      0 ≤ ((equicorrMatrix ρ).toEuclideanLin τ) 1 ↔
        -ρ * τ 0 ≤ τ 1 ∧ τ 1 ≤ -τ 0 / ρ := by
  rw [equicorr_toEuclideanLin_apply_zero, equicorr_toEuclideanLin_apply_one]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨by linarith, ?_⟩
    rw [le_div_iff_of_neg hρ₀]
    linarith
  · rintro ⟨h1, h0⟩
    rw [le_div_iff_of_neg hρ₀] at h0
    exact ⟨by linarith, by linarith⟩

private lemma hermitian_quadratic_combo {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (x y : EuclideanSpace ℝ ι) {a b : ℝ}
    (hab : a + b = 1) :
    a * ((1 / 2 : ℝ) * ⟪x, M.toEuclideanLin x⟫_ℝ) +
      b * ((1 / 2 : ℝ) * ⟪y, M.toEuclideanLin y⟫_ℝ) -
      (1 / 2 : ℝ) * ⟪a • x + b • y, M.toEuclideanLin (a • x + b • y)⟫_ℝ =
        (1 / 2 : ℝ) * a * b * ⟪x - y, M.toEuclideanLin (x - y)⟫_ℝ := by
  have hsym : ⟪y, M.toEuclideanLin x⟫_ℝ = ⟪x, M.toEuclideanLin y⟫_ℝ := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hM.eq, real_inner_comm]
  rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [conj_trivial, hsym]
  have ha : a - a ^ 2 = a * b := by
    calc a - a ^ 2 = a * (1 - (a + b) + b) := by ring
      _ = a * b := by rw [hab]; ring
  have hb : b - b ^ 2 = a * b := by
    calc b - b ^ 2 = b * (1 - (a + b) + a) := by ring
      _ = a * b := by rw [hab]; ring
  linear_combination (1 / 2 : ℝ) * ⟪x, M.toLpLin 2 2 x⟫_ℝ * ha +
    (1 / 2 : ℝ) * ⟪y, M.toLpLin 2 2 y⟫_ℝ * hb

private lemma convexOn_half_inner_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪x, M.toEuclideanLin x⟫_ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  simp only [smul_eq_mul]
  have hdiff := hermitian_quadratic_combo hM.isHermitian x y hab
  have hnonneg : 0 ≤ ⟪x - y, M.toEuclideanLin (x - y)⟫_ℝ := by
    rw [Matrix.toLpLin_apply, PiLp.inner_apply]
    simpa [dotProduct, mul_comm] using hM.dotProduct_mulVec_nonneg (x - y).ofLp
  have hprod : 0 ≤ (1 / 2 : ℝ) * a * b * ⟪x - y, M.toEuclideanLin (x - y)⟫_ℝ := by
    positivity
  linarith

private lemma strictConvexOn_half_inner_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    StrictConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪x, M.toEuclideanLin x⟫_ℝ) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  dsimp only
  simp only [smul_eq_mul]
  have hdiff := hermitian_quadratic_combo hM.isHermitian x y hab
  have hne : (x - y).ofLp ≠ 0 := fun h0 ↦
    hxy (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0))
  have hpos : 0 < ⟪x - y, M.toEuclideanLin (x - y)⟫_ℝ := by
    rw [Matrix.toLpLin_apply, PiLp.inner_apply]
    simpa [dotProduct, star_trivial, mul_comm] using hM.dotProduct_mulVec_pos hne
  have hprod : 0 < (1 / 2 : ℝ) * a * b * ⟪x - y, M.toEuclideanLin (x - y)⟫_ℝ := by
    positivity
  linarith

/-- Convexity of the cumulant $c(\Lambda s) = \frac{1}{2} s' \Lambda s$ as a function of the
target mean $s \in \mathbb{R}^2$ (`ET.tex` §4.2, line 392). -/
theorem convexOn_scoreCumulant_bivNormal_in_s {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    ConvexOn ℝ Set.univ
      (fun s : EuclideanSpace ℝ (Fin 2) ↦
        scoreCumulant (multivariateGaussian 0 (equicorrMatrix ρ)) id
          ((equicorrPrecMatrix ρ).toEuclideanLin s)) := by
  have hρ : ρ ^ 2 ≠ 1 := by nlinarith
  have hconv := convexOn_half_inner_posSemidef (posDef_equicorrPrecMatrix hρ₁ hρ₂).posSemidef
  refine hconv.congr fun s _ ↦ ?_
  dsimp only
  rw [scoreCumulant_multivariateGaussian_zero hρ₁ hρ₂]
  have hmul : (equicorrMatrix ρ).toEuclideanLin ((equicorrPrecMatrix ρ).toEuclideanLin s) = s := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul,
      equicorrMatrix_mul_equicorrPrecMatrix hρ, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hmul, real_inner_comm ((equicorrPrecMatrix ρ).toEuclideanLin s) s]

/-- Strict convexity of $s \mapsto c(\Lambda s)$ on $\mathbb{R}^2$ when $-1 < \rho < 1$
(`ET.tex` §4.2, line 392). -/
theorem strictConvexOn_scoreCumulant_bivNormal_in_s {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    StrictConvexOn ℝ Set.univ
      (fun s : EuclideanSpace ℝ (Fin 2) ↦
        scoreCumulant (multivariateGaussian 0 (equicorrMatrix ρ)) id
          ((equicorrPrecMatrix ρ).toEuclideanLin s)) := by
  have hρ : ρ ^ 2 ≠ 1 := by nlinarith
  have hconv := strictConvexOn_half_inner_posDef (posDef_equicorrPrecMatrix hρ₁ hρ₂)
  refine hconv.congr fun s _ ↦ ?_
  dsimp only
  rw [scoreCumulant_multivariateGaussian_zero hρ₁ hρ₂]
  have hmul : (equicorrMatrix ρ).toEuclideanLin ((equicorrPrecMatrix ρ).toEuclideanLin s) = s := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul,
      equicorrMatrix_mul_equicorrPrecMatrix hρ, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hmul, real_inner_comm ((equicorrPrecMatrix ρ).toEuclideanLin s) s]

/-- Convexity of the KL divergence $\tau \mapsto \mathrm{KL}_{p \mid f_\tau}$ as a function of
the natural parameter $\tau \in \mathbb{R}^2$ (`ET.tex` §4.2, line 392). -/
theorem convexOn_klDiv_bivNormal_in_tau {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    ConvexOn ℝ Set.univ
      (fun τ : EuclideanSpace ℝ (Fin 2) ↦
        (klDiv (scoreTiltedMeasure (multivariateGaussian 0 (equicorrMatrix ρ)) id τ)
          (multivariateGaussian 0 (equicorrMatrix ρ))).toReal) := by
  have hconv := convexOn_half_inner_posSemidef (posDef_equicorrMatrix hρ₁ hρ₂).posSemidef
  refine hconv.congr fun τ _ ↦ ?_
  exact (toReal_klDiv_multivariateGaussian_zero hρ₁ hρ₂ τ).1.symm

/-- Strict convexity of $\tau \mapsto \mathrm{KL}_{p \mid f_\tau}$ on $\mathbb{R}^2$ when
$-1 < \rho < 1$ (`ET.tex` §4.2, line 392). -/
theorem strictConvexOn_klDiv_bivNormal_in_tau {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    StrictConvexOn ℝ Set.univ
      (fun τ : EuclideanSpace ℝ (Fin 2) ↦
        (klDiv (scoreTiltedMeasure (multivariateGaussian 0 (equicorrMatrix ρ)) id τ)
          (multivariateGaussian 0 (equicorrMatrix ρ))).toReal) := by
  have hconv := strictConvexOn_half_inner_posDef (posDef_equicorrMatrix hρ₁ hρ₂)
  refine hconv.congr fun τ _ ↦ ?_
  exact (toReal_klDiv_multivariateGaussian_zero hρ₁ hρ₂ τ).1.symm

end BivariateNormalExample

section ErrataCounterexamples

private lemma gaussianPDFReal_mul_exp_inner_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m τ x : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal m S x * Real.exp ⟪τ, x⟫_ℝ =
      Real.exp (⟪τ, m⟫_ℝ + (1 / 2 : ℝ) * ⟪τ, S.toEuclideanLin τ⟫_ℝ) *
        TauCeti.Probability.multivariateGaussianPDFReal (m + S.toEuclideanLin τ) S x := by
  have hshift := posDef_quadratic_shift hS τ (x - m)
  have hsub : x - (m + S.toEuclideanLin τ) = x - m - S.toEuclideanLin τ := by abel
  have hinner : ⟪τ, x - m⟫_ℝ = ⟪τ, x⟫_ℝ - ⟪τ, m⟫_ℝ := inner_sub_right _ _ _
  simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, hsub, hshift, hinner]
  rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

private lemma tiltedIntegrableExpSet_posDef_gaussian_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    tiltedIntegrableExpSet (multivariateGaussian m S) id = Set.univ := by
  ext τ
  simp only [mem_tiltedIntegrableExpSet_iff, Set.mem_univ, iff_true, id_eq]
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
    TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).aemeasurable
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S))]
  have hfun : (fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal m S x •
      Real.exp ⟪τ, x⟫_ℝ) =
      fun x ↦ Real.exp (⟪τ, m⟫_ℝ + (1 / 2 : ℝ) * ⟪τ, S.toEuclideanLin τ⟫_ℝ) *
        TauCeti.Probability.multivariateGaussianPDFReal (m + S.toEuclideanLin τ) S x := by
    ext x
    rw [smul_eq_mul, gaussianPDFReal_mul_exp_inner_mean hS m τ x]
  rw [hfun]
  exact (integrable_gaussianPDFReal hS (m + S.toEuclideanLin τ)).const_mul _

private lemma integral_exp_posDef_gaussian_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m τ : EuclideanSpace ℝ ι) :
    ∫ x, Real.exp ⟪τ, x⟫_ℝ ∂(multivariateGaussian m S) =
      Real.exp (⟪τ, m⟫_ℝ + (1 / 2 : ℝ) * ⟪τ, S.toEuclideanLin τ⟫_ℝ) := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
    TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.integral_withDensity_ofReal
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).aemeasurable
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S))]
  have hfun : (fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal m S x •
      Real.exp ⟪τ, x⟫_ℝ) =
      fun x ↦ Real.exp (⟪τ, m⟫_ℝ + (1 / 2 : ℝ) * ⟪τ, S.toEuclideanLin τ⟫_ℝ) *
        TauCeti.Probability.multivariateGaussianPDFReal (m + S.toEuclideanLin τ) S x := by
    ext x
    rw [smul_eq_mul, gaussianPDFReal_mul_exp_inner_mean hS m τ x]
  rw [hfun, integral_const_mul, integral_gaussianPDFReal_eq_one hS, mul_one]

private lemma scoreTiltedMeasure_posDef_gaussian_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m τ : EuclideanSpace ℝ ι) :
    scoreTiltedMeasure (multivariateGaussian m S) id τ =
      multivariateGaussian (m + S.toEuclideanLin τ) S := by
  have hint_eq := integral_exp_posDef_gaussian_mean hS m τ
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
    TauCeti.Probability.multivariateGaussianPDF_def] at hint_eq
  rw [scoreTiltedMeasure_def, tilted_eq_withDensity_nnreal,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
    ← withDensity_mul _ (TauCeti.Probability.measurable_multivariateGaussianPDF m S)
      (by fun_prop),
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS (m + S.toEuclideanLin τ)]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.mul_apply, TauCeti.Probability.multivariateGaussianPDF_def, id_eq]
  rw [← ENNReal.ofReal_eq_coe_nnreal,
    ← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S x)]
  congr 1
  rw [hint_eq, mul_div_assoc', gaussianPDFReal_mul_exp_inner_mean hS m τ x,
    mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

/-- **Erratum 1 (`ET.tex` §1.3 & §1.7, lines 106 & 145)**: the text writes $\kappa(\mathbf{0}) = 0$
instead of $\kappa(\mathbf{s}_{\mathbf{0}}) = 0$. For the shifted standard normal baseline
$p = N(1, I_1)$ on $\mathbb{R}^1$ with score $s(y) = y$, the baseline expected score is
$s_0 = 1 \ne 0$, the target $s = 0$ is attained in the interior by $\tau = -1$, and
$\kappa(0) = \mathrm{KL}_{p \mid f_{-1}} = \frac{1}{2} \ne 0$. -/
theorem erratum_kl_at_zero_ne_zero :
    let m : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let p : Measure (EuclideanSpace ℝ (Fin 1)) :=
      multivariateGaussian m (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let τ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    scoreMean p id 0 = m ∧
      m ≠ 0 ∧
      τ ∈ interior (tiltedIntegrableExpSet p id) ∧
      scoreMean p id τ = 0 ∧
      (klDiv (scoreTiltedMeasure p id τ) p).toReal = 1 / 2 ∧
      scoreCumulantConjugate p id 0 = 1 / 2 ∧
      scoreCumulantConjugate p id 0 ≠ 0 := by
  intro m p τ
  have hS : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have _ : IsProbabilityMeasure p := inferInstance
  have hdom : tiltedIntegrableExpSet p id = Set.univ :=
    tiltedIntegrableExpSet_posDef_gaussian_mean hS m
  have hτ_int : τ ∈ interior (tiltedIntegrableExpSet p id) := by
    rw [hdom, interior_univ]
    exact Set.mem_univ τ
  have hmean_fn : ∀ η : EuclideanSpace ℝ (Fin 1), scoreMean p id η = m + η := fun η ↦ by
    rw [scoreMean_def, scoreTiltedMeasure_posDef_gaussian_mean hS m η]
    simp only [id_eq, Matrix.toLpLin_one, LinearMap.id_apply]
    exact integral_id_multivariateGaussian
  have hmean0 : scoreMean p id 0 = m := by rw [hmean_fn 0, add_zero]
  have hm_ne : m ≠ 0 := by
    intro h0
    have := congrFun (congrArg WithLp.ofLp h0) 0
    simp [m] at this
  have hmean_tau : scoreMean p id τ = 0 := by
    rw [hmean_fn τ]
    ext i
    fin_cases i
    simp [m, τ]
  have hcum_tau : scoreCumulant p id τ = -1 / 2 := by
    rw [scoreCumulant_def]
    simp only [id_eq]
    rw [integral_exp_posDef_gaussian_mean hS m τ, Real.log_exp]
    simp [m, τ, Matrix.toLpLin_one, PiLp.inner_apply, EuclideanSpace.norm_sq_eq]
    norm_num
  have h_kl : (klDiv (scoreTiltedMeasure p id τ) p).toReal = 1 / 2 := by
    have _ : IsProbabilityMeasure (scoreTiltedMeasure p id τ) :=
      isProbabilityMeasure_scoreTiltedMeasure (interior_subset hτ_int)
    have hint : Integrable (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (scoreTiltedMeasure p id τ) :=
      (memLp_score_scoreTiltedMeasure hτ_int 1).integrable le_rfl
    rw [toReal_klDiv_scoreTiltedMeasure (interior_subset hτ_int) hint, hmean_tau, hcum_tau]
    simp
    norm_num
  have h_conj : scoreCumulantConjugate p id 0 = 1 / 2 := by
    rw [← hmean_tau, scoreCumulantConjugate_scoreMean_eq_of_mem_interior hτ_int,
      hmean_tau, hcum_tau]
    simp
    norm_num
  refine ⟨hmean0, hm_ne, hτ_int, hmean_tau, h_kl, h_conj, by rw [h_conj]; norm_num⟩

/-- **Erratum 2 (`ET.tex` §1.7, lines 149–150)**: the text claims that convexity of
$\kappa(\mathbf{s})$ implies
$\kappa(\mathbf{s}_1) > \kappa(\mathbf{s}) > \kappa(\mathbf{s}_{\mathbf{0}}) = 0$ for all
componentwise ordered $\mathbf{s}_1 > \mathbf{s} > \mathbf{s}_{\mathbf{0}}$. For the bivariate
equicorrelated normal baseline with $\rho = 1/2$, taking $s = (2, 1/10) > (0, 0)$ and
$s_1 = (21/10, 1) > s$ componentwise yields a strictly smaller KL divergence at $s_1$ than at
$s$. -/
theorem erratum_ret_nonmonotone_bivNormal :
    let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1 / 10]
    let s₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![21 / 10, 1]
    (0 < s 0 ∧ 0 < s 1) ∧ (s 0 < s₁ 0 ∧ s 1 < s₁ 1) ∧
      (1 / 2 : ℝ) * ⟪s₁, (equicorrPrecMatrix (1 / 2)).toEuclideanLin s₁⟫_ℝ <
        (1 / 2 : ℝ) * ⟪s, (equicorrPrecMatrix (1 / 2)).toEuclideanLin s⟫_ℝ := by
  dsimp only
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  simp only [PiLp.inner_apply, Fin.sum_univ_two, equicorrPrec_toEuclideanLin_apply_zero,
    equicorrPrec_toEuclideanLin_apply_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
  norm_num

/-- **Erratum 3 (`ET.tex` §3.3, line 321)**: the text asserts without qualification that
$V_{f_\tau}(s(y))$ is positive definite for all $\tau$. For the zero score function
$s(y) \equiv 0$ on the standard normal baseline $N(0, I_1)$, $V_{f_0}(s(y)) = 0$ is not positive
definite. -/
theorem erratum_cov_not_posDef_of_zero_score :
    let p : Measure (EuclideanSpace ℝ (Fin 1)) :=
      multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let score : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    ¬ (scoreCovMatrix p score 0).PosDef := by
  dsimp only
  intro hpos
  have hmem : (0 : EuclideanSpace ℝ (Fin 1)) ∈
      interior (tiltedIntegrableExpSet
        (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1)))) := by
    have huniv : tiltedIntegrableExpSet
        (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1))) = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ by simp
    rw [huniv, interior_univ]
    exact Set.mem_univ 0
  have h0 : scoreCovMatrix (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1))) 0 = 0 := by
    ext i j
    rw [scoreCovMatrix_apply hmem]
    simp
  rw [h0] at hpos
  have hlt := hpos.dotProduct_mulVec_pos (x := ![1]) (fun h ↦ one_ne_zero (congrFun h 0))
  simp at hlt

/-- **Erratum 4 (`ET.tex` §3.6, line 361)**: the quadratic Taylor approximation to $\kappa(s)$
writes $(s - s_0)' V^{-1} (s - s_0) = \tau' V \tau / 2$, omitting the factor $1/2$ on the left. For
the bivariate normal example with $\rho = 0$ ($V = \Lambda = I_2$) and any $s \ne 0$,
$\frac{1}{2} s' \Lambda s \ne s' \Lambda s$. -/
theorem erratum_taylor_half_factor {s : EuclideanSpace ℝ (Fin 2)} (hs : s ≠ 0) :
    (1 / 2 : ℝ) * ⟪s, (equicorrPrecMatrix 0).toEuclideanLin s⟫_ℝ ≠
      ⟪s, (equicorrPrecMatrix 0).toEuclideanLin s⟫_ℝ := by
  have hpos : 0 < ⟪s, (equicorrPrecMatrix 0).toEuclideanLin s⟫_ℝ := by
    have hne : s.ofLp ≠ 0 := fun h0 ↦ hs (WithLp.ofLp_injective 2 h0)
    rw [Matrix.toLpLin_apply, PiLp.inner_apply]
    simpa [dotProduct, star_trivial, mul_comm] using
      (posDef_equicorrPrecMatrix (by norm_num : (-1 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1)).dotProduct_mulVec_pos hne
  linarith

/-- **Erratum 5 (`ET.tex` §4.2, line 387)**: the reciprocal cone condition
$\tau_2 \ge \max\{-\rho \tau_1, -\tau_1 / \rho\}$ holds for $\rho > 0$ but fails when $\rho < 0$.
For $\rho = -1/2$ and $\tau = (-1, 3)$,
$\max\{-\rho \tau_0, -\tau_0 / \rho\} = -1/2 \le 3 = \tau_1$, yet the first expected score
coordinate is $(V\tau)_0 = -5/2 < 0$. -/
theorem erratum_bivNormal_cone_neg_rho :
    let ρ : ℝ := -1 / 2
    let τ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 3]
    max (-ρ * τ 0) (-τ 0 / ρ) ≤ τ 1 ∧ ((equicorrMatrix ρ).toEuclideanLin τ) 0 < 0 := by
  dsimp only
  simp only [equicorr_toEuclideanLin_apply_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- **Erratum 6 (`ET.tex` §5.1, line 420)**: the text specifies equal-quantile target probabilities
$s_i = q / (q + 1)$ for $i = 1, \dots, q$ while requiring $\mathbf{1}'\mathbf{s} < 1$ on line 418
(the intended formula is $s_i = 1 / (q + 1)$). For $q = 2$,
$\sum_{i=1}^2 \frac{2}{2 + 1} = \frac{4}{3} > 1$. -/
theorem erratum_equalQuantile_sum_gt_one :
    (1 : ℝ) < ∑ _ : Fin 2, ((2 : ℝ) / (2 + 1)) := by
  norm_num

/-- **Erratum 7 (`ET.tex` §2.4, lines 257–258)**: placing the constant $\langle \tau, s \rangle$
inside the Euler–Lagrange integrand $H(y, z) = z \log(z / p(y)) + \langle \tau, s \rangle -
z \langle \tau, s(y) \rangle$ fails whenever $\mu(\Omega) \ne 1$ (e.g., counting measure on
$\mathrm{Fin}\,2$), and $\partial_z H(y, z) = 1 + \log(z / p(y)) - \langle \tau, s(y) \rangle$
retains $-\log p(y)$ when $p(y) \ne 1$. -/
theorem erratum_eulerLagrange_integrand :
    let μ : Measure (Fin 2) := Measure.count
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let f : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let score : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    let s : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let τ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    (∫ y, (f y * Real.log (f y / p y) + ⟪τ, s⟫_ℝ - f y * ⟪τ, score y⟫_ℝ) ∂μ ≠
      (∫ y, f y * Real.log (f y / p y) ∂μ) + ⟪τ, s - ∫ y, f y • score y ∂μ⟫_ℝ) ∧
    (1 + Real.log ((1 : ℝ) / 2) - 0 ≠ 1 + Real.log (1 : ℝ) - 0) := by
  dsimp only
  constructor
  · have hinner_s : ⟪(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)),
        WithLp.toLp 2 ![1]⟫_ℝ = 1 := by
      rw [PiLp.inner_apply]
      simp
    have hlog1 : Real.log ((1 / 2 : ℝ) / (1 / 2)) = 0 := by norm_num
    have h1 : ∫ _ : Fin 2, ((1 / 2 : ℝ) * Real.log ((1 / 2) / (1 / 2)) + 1 - (1 / 2) * 1)
        ∂Measure.count = 1 := by
      rw [hlog1, integral_const, smul_eq_mul]
      simp [Measure.real_def]
      norm_num
    have h2 : ∫ _ : Fin 2, ((1 / 2 : ℝ) * Real.log ((1 / 2) / (1 / 2))) ∂Measure.count = 0 := by
      rw [hlog1]
      simp
    have h3 : ∫ _ : Fin 2, (1 / 2 : ℝ) • (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))
        ∂Measure.count = WithLp.toLp 2 ![1] := by
      rw [integral_const]
      ext i
      fin_cases i
      simp [Measure.real_def]
    simp only [hinner_s, h1, h2, h3, sub_self, inner_zero_right, add_zero, ne_eq,
      one_ne_zero, not_false_eq_true]
  · have hneg : Real.log ((1 : ℝ) / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
    rw [Real.log_one]
    linarith

end ErrataCounterexamples

end Papers.arxiv_2207_10013
