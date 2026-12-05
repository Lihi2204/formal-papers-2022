module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bobkov, Gennadiy Chistyakov,
   Friedrich Götze, "Richter's local limit theorem, its refinement, and related results",
   arXiv:2208.09534 (arXiv:2208.09534v2), https://arxiv.org/abs/2208.09534, DOI:
   https://doi.org/10.1007/s10986-023-09598-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2208_09534.CramerSeries

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Probability.Density

/-!
# Strong Subgaussianity, the Canonical Uniform Witness, and Remainder-Exponent Sharpness

This module formalizes the strong (sharp) subgaussianity condition of Section 1, constructs the
canonical non-Gaussian intended-domain witness $\mathrm{Unif}(-\sqrt{3}, \sqrt{3})$ together with
its i.i.d. coordinate process on $\mathbb{N} \to \mathbb{R}$, and establishes the genuine-carrier
remainder-exponent witness for Equation (6.6) of S. G. Bobkov, G. P. Chistyakov, and F. Götze,
*Richter's local limit theorem, its refinement, and related results* (`arXiv:2208.09534v2`), under
standard Lean axioms.

## Main declarations

- `IsStronglySubgaussian`: strong (sharp) subgaussianity predicate
  $\mathbb{E}[e^{t X}] \le e^{t^2 / 2}$ for all $t \in \mathbb{R}$, guarded by explicit
  almost-everywhere measurability and global exponential integrability, together with its bridge
  `isStronglySubgaussian_iff_hasSubgaussianMGF` to
  `ProbabilityTheory.HasSubgaussianMGF X 1 μ`, congruence and pushforward APIs, standard Gaussian
  and Rademacher positive witnesses, and shifted and rescaled negative benchmark witnesses.
- `IsStronglySubgaussian.integral_eq_zero`,
  `IsStronglySubgaussian.integrable_exp_abs_mul`,
  `IsStronglySubgaussian.integral_sq_le_one`,
  `IsStronglySubgaussian.variance_le_one`,
  `IsStronglySubgaussian.exists_even_four_le_cumulant_neg`: necessary zero-mean
  condition $\mathbb{E}[X] = 0$, global two-sided exponential integrability
  $\mathbb{E}[e^{b |X|}] < \infty$, second-moment and variance bound $\mathbb{E}[X^2] \le 1$, and
  first-nonzero-cumulant parity and negativity ($m$ even, $m \ge 4$, $\gamma_m < 0$) for unit
  second moment non-Gaussian strongly subgaussian laws.
- `stdUniformDensity`, `stdUniformLaw`,
  `stdUniformIIDMeasure`: the centered unit-variance uniform law
  $\mathrm{Unif}(-\sqrt{3}, \sqrt{3})$ on $\mathbb{R}$ and its canonical i.i.d. product measure on
  $\mathbb{N} \to \mathbb{R}$, with `IsProbabilityMeasure`, `HasPDF`, bounded density
  $(2\sqrt{3})^{-1}$, moments through order $4$, cumulants $\gamma_3 = 0$ and $\gamma_4 = -6/5 < 0$,
  non-normality, strong subgaussianity via $\sinh(\sqrt{3} t) / (\sqrt{3} t) \le e^{t^2 / 2}$,
  explicit Orlicz bound $\mathbb{E}[e^{(\log 2 / \sqrt{3}) |X|}] \le 2$, and coordinatewise
  mutual independence and identical distribution.
- `stdUniformLaw_remainder_exponent_eq`,
  `tendsto_atTop_stdUniformLaw_remainder`,
  `not_exists_pos_decay_stdUniformLaw_remainder`,
  `repaired_remainder_exponent_le`: evaluation and divergence as $n \to \infty$
  of $5 M \exp(-\varepsilon^2 n / (5200 M^2 n_0) + \tau^2 n / 2)$ on `stdUniformLaw` ($n_0 = 1$,
  $M = (2\sqrt{3})^{-1}$) at the boundary $\tau = \varepsilon / (80 M^2 n_0)$, together with the
  repaired exponential decay bound under tightened $|\tau|$.

## Source correspondence

- `main.tex`, Section 1 (lines 329–343) and Section 6
  (lines 1452–1495):
  - Equation (1.8), necessity of $\mathbb{E}[X] = 0$, variance bound, and even negative first
    non-zero cumulant $\gamma_m < 0$ ($m \ge 4$) (lines 329–343):
    `IsStronglySubgaussian`,
    `IsStronglySubgaussian.integral_eq_zero`,
    `IsStronglySubgaussian.integral_sq_le_one`,
    `IsStronglySubgaussian.variance_le_one`,
    `IsStronglySubgaussian.exists_even_four_le_cumulant_neg`.
  - Intended-domain non-Gaussian strongly subgaussian witness satisfying all standing assumptions of
    Corollary 1.3 and Theorem 1.4 (lines 318–366):
    `stdUniformDensity`,
    `stdUniformLaw`,
    `isStronglySubgaussian_id_stdUniformLaw`,
    `integral_exp_log_two_div_sqrt_three_abs_stdUniformLaw_le_two`,
    `stdUniformIIDMeasure`,
    `iIndepFun_eval_stdUniformIIDMeasure`,
    `hasLaw_eval_stdUniformIIDMeasure`.
  - Remainder exponent in Equations (6.6)–(6.9) (lines 1452–1495):
    `stdUniformLaw_remainder_exponent_eq`,
    `tendsto_atTop_stdUniformLaw_remainder`,
    `not_exists_pos_decay_stdUniformLaw_remainder`,
    `repaired_remainder_exponent_le`.

## Formalization Notes

In `arXiv:2208.09534v2`, Section 6 (lines 1452–1495), Equation (6.6) imposes the intermediate
condition $|\tau| \le \varepsilon / (80 M^2 n_0)$ and states that
$R_n e^{x^2 / 2} \le 5 M \exp(-c \varepsilon^2 n / (M^2 n_0))$ for an absolute constant $c > 0$
with $C = 5200$. Because $\tau^2$ scales with $(M^2 n_0)^{-2}$ whereas the main decay term scales
with $(M^2 n_0)^{-1}$, at $M = (2\sqrt{3})^{-1}$ and $n_0 = 1$ (realized by the genuine carrier
`stdUniformLaw`) setting $\tau = \varepsilon / (80 M^2 n_0)$ gives
$-\varepsilon^2 n / (5200 M^2 n_0) + \tau^2 n / 2 = (93 / 10400) \varepsilon^2 n > 0$, which
diverges to $+\infty$ as $n \to \infty$
(`tendsto_atTop_stdUniformLaw_remainder`). Tightening the constant $80$ in (6.6)
(for instance to $1000$, using $M \ge 1/12$ and $n_0 \ge 1$) restores uniform exponential decay
(`repaired_remainder_exponent_le`), leaving Theorem 1.4 unaffected since Theorem
1.4 asserts existence of an unspecified absolute constant $c > 0$ in
$\tau_0 = c \alpha^3 / (M^2 n_0)$.
-/

@[expose] public section

open Asymptotics Complex Filter Function MeasureTheory Metric Real Set TauCeti.Probability
open scoped ENNReal NNReal Nat ProbabilityTheory Topology

namespace Papers.arxiv_2208_09534

open ProbabilityTheory

/-! ### Strong subgaussianity: definition, congruence API, and benchmark witnesses -/

section StronglySubgaussianAPI

section General

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- A real-valued random variable $X$ on $(\Omega, \mu)$ is **strongly subgaussian** (also called
sharply subgaussian) if $X$ is $\mu$-almost everywhere measurable, $\exp(t X)$ is $\mu$-integrable
for every $t \in \mathbb{R}$, and $\mathrm{mgf}\,X\,\mu\,t \le \exp(t^2 / 2)$ for every
$t \in \mathbb{R}$. Explicit integrability guards against totalized zero values of
`ProbabilityTheory.mgf`. -/
def IsStronglySubgaussian (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  AEMeasurable X μ ∧ (∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X ω)) μ) ∧
    ∀ t : ℝ, mgf X μ t ≤ Real.exp (t ^ 2 / 2)

/-- Definitional unfolding of `IsStronglySubgaussian`. -/
theorem isStronglySubgaussian_def (X : Ω → ℝ) (μ : Measure Ω) :
    IsStronglySubgaussian X μ =
      (AEMeasurable X μ ∧ (∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X ω)) μ) ∧
        ∀ t : ℝ, mgf X μ t ≤ Real.exp (t ^ 2 / 2)) :=
  rfl

@[grind =]
theorem isStronglySubgaussian_iff {X : Ω → ℝ} {μ : Measure Ω} :
    IsStronglySubgaussian X μ ↔
      AEMeasurable X μ ∧ (∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X ω)) μ) ∧
        ∀ t : ℝ, mgf X μ t ≤ Real.exp (t ^ 2 / 2) :=
  Iff.rfl

/-- Almost-everywhere measurability extracted from `IsStronglySubgaussian`. -/
theorem IsStronglySubgaussian.aemeasurable {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsStronglySubgaussian X μ) : AEMeasurable X μ := h.1

/-- Global exponential integrability extracted from `IsStronglySubgaussian`. -/
theorem IsStronglySubgaussian.integrable_exp_mul {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsStronglySubgaussian X μ) (t : ℝ) : Integrable (fun ω ↦ Real.exp (t * X ω)) μ := h.2.1 t

/-- Moment-generating function upper bound $\mathrm{mgf}\,X\,\mu\,t \le \exp(t^2 / 2)$ extracted
from `IsStronglySubgaussian`. -/
theorem IsStronglySubgaussian.mgf_le {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsStronglySubgaussian X μ) (t : ℝ) : mgf X μ t ≤ Real.exp (t ^ 2 / 2) := h.2.2 t

/-- Equivalence between `IsStronglySubgaussian X μ` and `HasSubgaussianMGF X 1 μ`. -/
theorem isStronglySubgaussian_iff_hasSubgaussianMGF {X : Ω → ℝ} {μ : Measure Ω} :
    IsStronglySubgaussian X μ ↔ HasSubgaussianMGF X 1 μ :=
  ⟨fun h ↦ ⟨h.integrable_exp_mul, fun t ↦ by simpa using h.mgf_le t⟩,
    fun h ↦ ⟨h.aemeasurable, h.integrable_exp_mul, fun t ↦ by simpa using h.mgf_le t⟩⟩

/-- Views a strongly subgaussian random variable as having a sub-Gaussian MGF with parameter $1$. -/
theorem IsStronglySubgaussian.hasSubgaussianMGF {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsStronglySubgaussian X μ) : HasSubgaussianMGF X 1 μ :=
  isStronglySubgaussian_iff_hasSubgaussianMGF.mp h

/-- Cumulant-generating function bound $\mathrm{cgf}\,X\,\mu\,t \le t^2 / 2$ for a strongly
subgaussian random variable. -/
theorem IsStronglySubgaussian.cgf_le {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsStronglySubgaussian X μ) (t : ℝ) : cgf X μ t ≤ t ^ 2 / 2 := by
  simpa using h.hasSubgaussianMGF.cgf_le t

/-- Every real parameter belongs to `integrableExpSet X μ` when $X$ is strongly subgaussian. -/
theorem IsStronglySubgaussian.integrableExpSet_eq_univ {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsStronglySubgaussian X μ) : integrableExpSet X μ = Set.univ :=
  h.hasSubgaussianMGF.integrableExpSet_eq_univ

/-- For any strongly subgaussian random variable, $0$ belongs to the interior of
`integrableExpSet X μ`. -/
theorem IsStronglySubgaussian.zero_mem_interior_integrableExpSet {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsStronglySubgaussian X μ) : (0 : ℝ) ∈ interior (integrableExpSet X μ) := by
  simp [h.integrableExpSet_eq_univ]

/-- Strong subgaussianity implies Bochner integrability of $X$. -/
theorem IsStronglySubgaussian.integrable {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsStronglySubgaussian X μ) : Integrable X μ := h.hasSubgaussianMGF.integrable

/-- Strong subgaussianity implies $L^p$ integrability of $X$ for every finite exponent $p$. -/
theorem IsStronglySubgaussian.memLp {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsStronglySubgaussian X μ) (p : ℝ≥0) : MemLp X p μ := h.hasSubgaussianMGF.memLp p

/-- Strong subgaussianity is preserved under negation. -/
theorem IsStronglySubgaussian.neg {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsStronglySubgaussian X μ) : IsStronglySubgaussian (-X) μ :=
  isStronglySubgaussian_iff_hasSubgaussianMGF.mpr h.hasSubgaussianMGF.neg

/-- Strong subgaussianity is invariant under almost-everywhere equality. -/
theorem IsStronglySubgaussian.congr_ae {X Y : Ω → ℝ} {μ : Measure Ω}
    (h : IsStronglySubgaussian X μ) (hXY : X =ᵐ[μ] Y) : IsStronglySubgaussian Y μ :=
  isStronglySubgaussian_iff_hasSubgaussianMGF.mpr (h.hasSubgaussianMGF.congr hXY)

/-- Strong subgaussianity is invariant under identical distribution. -/
theorem IsStronglySubgaussian.congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {μ : Measure Ω}
    {μ' : Measure Ω'} (h : IsStronglySubgaussian X μ) (hXY : IdentDistrib X Y μ μ') :
    IsStronglySubgaussian Y μ' :=
  isStronglySubgaussian_iff_hasSubgaussianMGF.mpr (h.hasSubgaussianMGF.congr_identDistrib hXY)

/-- Pushforward characterization of strong subgaussianity along an almost-everywhere measurable
random variable. -/
@[simp, grind =]
theorem isStronglySubgaussian_id_map_iff {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) :
    IsStronglySubgaussian id (μ.map X) ↔ IsStronglySubgaussian X μ := by
  rw [isStronglySubgaussian_iff_hasSubgaussianMGF, isStronglySubgaussian_iff_hasSubgaussianMGF,
    HasSubgaussianMGF.id_map_iff hX]

@[simp]
theorem isStronglySubgaussian_zero_measure (X : Ω → ℝ) :
    IsStronglySubgaussian X (0 : Measure Ω) := by
  refine ⟨aemeasurable_zero_measure, fun _ ↦ integrable_zero_measure, fun t ↦ ?_⟩
  simp only [mgf_zero_measure]
  positivity

@[simp]
theorem isStronglySubgaussian_zero {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ] :
    IsStronglySubgaussian (0 : Ω → ℝ) μ := by
  refine ⟨aemeasurable_const, fun _ ↦ by simp, fun t ↦ ?_⟩
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hprob
  · simp only [mgf_zero_measure]
    positivity
  · simp only [Pi.zero_apply, mul_zero, Real.exp_zero, mgf, integral_const, probReal_univ, one_smul]
    exact Real.one_le_exp (by positivity)

/-- Two-sided exponential integrability: if $X$ is strongly subgaussian, then $\exp(b |X|)$ is
integrable for every $b \in \mathbb{R}$. -/
theorem IsStronglySubgaussian.integrable_exp_abs_mul {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsStronglySubgaussian X μ) (b : ℝ) :
    Integrable (fun ω ↦ Real.exp (b * |X ω|)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (b * |X ω|)) μ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).measurable.comp_aemeasurable
      h.aemeasurable |>.aestronglyMeasurable
  refine ((h.integrable_exp_mul b).add (h.integrable_exp_mul (-b))).mono' hmeas
    (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, Real.abs_exp]
  rcases le_total 0 (X ω) with hx | hx
  · rw [abs_of_nonneg hx]
    linarith [Real.exp_pos (-b * X ω)]
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
    linarith [Real.exp_pos (b * X ω)]

end General

section StandardDistributions

/-- The standard normal distribution `gaussianReal 0 1` is strongly subgaussian. -/
@[simp]
theorem isStronglySubgaussian_id_gaussianReal_std :
    IsStronglySubgaussian (id : ℝ → ℝ) (gaussianReal 0 1) := by
  refine ⟨aemeasurable_id, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hmem : t ∈ integrableExpSet (id : ℝ → ℝ) (gaussianReal 0 1) := by
      simp [integrableExpSet_id_gaussianReal]
    simpa [integrableExpSet] using hmem
  · simp [mgf_id_gaussianReal]

/-- Any random variable with standard normal law `gaussianReal 0 1` is strongly subgaussian. -/
theorem isStronglySubgaussian_of_hasLaw_gaussianReal_std {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} (hX : HasLaw X (gaussianReal 0 1) μ) :
    IsStronglySubgaussian X μ := by
  rw [← isStronglySubgaussian_id_map_iff hX.aemeasurable, hX.map_eq]
  exact isStronglySubgaussian_id_gaussianReal_std

/-- The symmetric Rademacher law $\frac{1}{2}(\delta_{-1} + \delta_1)$ is strongly subgaussian. -/
@[simp]
theorem isStronglySubgaussian_id_rademacherMeasure :
    IsStronglySubgaussian (id : ℝ → ℝ) rademacherMeasure := by
  rw [isStronglySubgaussian_iff_hasSubgaussianMGF]
  have hae : ∀ᵐ x ∂rademacherMeasure, (id : ℝ → ℝ) x ∈ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id] with x hx
    rcases hx with rfl | rfl <;> norm_num
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero aemeasurable_id hae
    integral_id_rademacherMeasure
  convert h
  ext
  norm_num

end StandardDistributions

end StronglySubgaussianAPI

/-! ### Moment bounds and cumulant parity/negativity for strongly subgaussian laws -/

section MomentAndCumulantProperties

private lemma nonpos_and_even_of_isLittleO_pow {F : ℝ → ℝ} {a : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hle : ∀ t : ℝ, F t ≤ 0)
    (ho : (fun t : ℝ ↦ F t - a * t ^ m) =o[𝓝 0] (fun t : ℝ ↦ t ^ m)) :
    a ≤ 0 ∧ (Odd m → a = 0) := by
  have hm_ne : m ≠ 0 := by omega
  have ha_le : a ≤ 0 := by
    by_contra! ha_pos
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (ho.def (half_pos ha_pos))
    set t := δ / 2
    have ht_pos : 0 < t := half_pos hδ
    have ht_dist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact half_lt_self hδ
    have hbound := hball ht_dist
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos ht_pos m)] at hbound
    have hF_pos : 0 < F t := by
      have h1 : -(a / 2 * t ^ m) ≤ F t - a * t ^ m := (abs_le.mp hbound).1
      have h2 : 0 < a / 2 * t ^ m := mul_pos (half_pos ha_pos) (pow_pos ht_pos m)
      linarith
    linarith [hle t]
  refine ⟨ha_le, fun hodd ↦ ?_⟩
  by_contra ha_ne
  have ha_neg : a < 0 := lt_of_le_of_ne ha_le ha_ne
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (ho.def (half_pos (neg_pos.mpr ha_neg)))
  set s := δ / 2
  have hs_pos : 0 < s := half_pos hδ
  have hs_dist : dist (-s) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hs_pos]
    exact half_lt_self hδ
  have hbound := hball hs_dist
  rw [hodd.neg_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
    abs_of_pos (pow_pos hs_pos m)] at hbound
  have hF_pos : 0 < F (-s) := by
    have h1 : -((-a / 2) * s ^ m) ≤ F (-s) - a * -(s ^ m) := (abs_le.mp hbound).1
    have h2 : 0 < (-a / 2) * s ^ m := mul_pos (half_pos (neg_pos.mpr ha_neg)) (pow_pos hs_pos m)
    linarith
  linarith [hle (-s)]

private lemma isLittleO_real_of_isBigO_complex_pow_succ {g : ℝ → ℝ} {G : ℂ → ℂ} {m : ℕ}
    (hmatch : ∀ t : ℝ, G (t : ℂ) = (g t : ℂ))
    (hO : G =O[𝓝 0] (fun z : ℂ ↦ ‖z‖ ^ (m + 1))) :
    g =o[𝓝 0] (fun t : ℝ ↦ t ^ m) := by
  have hO_real : g =O[𝓝 0] (fun t : ℝ ↦ |t| ^ (m + 1)) := by
    obtain ⟨C, hC⟩ := hO.bound
    refine Asymptotics.IsBigO.of_bound C ?_
    have hcont : ContinuousAt (fun t : ℝ ↦ (t : ℂ)) 0 := Complex.continuous_ofReal.continuousAt
    have hev : ∀ᶠ t : ℝ in 𝓝 0, ‖G (t : ℂ)‖ ≤ C * ‖(t : ℂ)‖ ^ (m + 1) :=
      hcont.eventually (by simpa using hC)
    filter_upwards [hev] with t ht
    rw [hmatch t, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs] at ht
    simpa [Real.norm_eq_abs] using ht
  have ho_pow : (fun t : ℝ ↦ |t| ^ (m + 1)) =o[𝓝 0] (fun t : ℝ ↦ t ^ m) := by
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg t) _), pow_succ, mul_comm,
      Real.norm_eq_abs, abs_pow]
    exact mul_le_mul_of_nonneg_right ht.le (pow_nonneg (abs_nonneg t) m)
  exact hO_real.trans_isLittleO ho_pow

section ProbabilitySpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

/-- **Zero mean is necessary for strong subgaussianity**: on a probability space, every strongly
subgaussian random variable satisfies $\int_\Omega X\,d\mu = 0$. -/
theorem IsStronglySubgaussian.integral_eq_zero (hsub : IsStronglySubgaussian X μ) :
    ∫ ω, X ω ∂μ = 0 := by
  have h0 := hsub.zero_mem_interior_integrableExpSet
  have hderiv : HasDerivAt (fun t : ℝ ↦ cgf X μ t - t ^ 2 / 2) (deriv (cgf X μ) 0) 0 := by
    have h1 : HasDerivAt (cgf X μ) (deriv (cgf X μ) 0) 0 :=
      (analyticAt_cgf h0).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2)
    simpa only [sub_zero] using h1.fun_sub h2
  have hmax : IsLocalMax (fun t : ℝ ↦ cgf X μ t - t ^ 2 / 2) 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simp only [cgf_zero, zero_pow (by positivity : 2 ≠ 0), zero_div, sub_zero, tsub_le_iff_right,
      zero_add]
    exact hsub.cgf_le t
  have hd0 : deriv (cgf X μ) 0 = 0 := hmax.hasDerivAt_eq_zero hderiv
  rw [← cumulant_one_eq_integral h0, cumulant_def, iteratedDeriv_one, hd0]

/-- First cumulant of a strongly subgaussian random variable on a probability space vanishes. -/
theorem IsStronglySubgaussian.cumulant_one_eq_zero (hsub : IsStronglySubgaussian X μ) :
    cumulant X 1 μ = 0 := by
  rw [cumulant_one_eq_integral hsub.zero_mem_interior_integrableExpSet, hsub.integral_eq_zero]

/-- **Second-moment bound for strong subgaussianity**: on a probability space, every strongly
subgaussian random variable satisfies $\int_\Omega X^2\,d\mu \le 1$. -/
theorem IsStronglySubgaussian.integral_sq_le_one (hsub : IsStronglySubgaussian X μ) :
    ∫ ω, X ω ^ 2 ∂μ ≤ 1 := by
  have h0 := hsub.zero_mem_interior_integrableExpSet
  have hA := analyticAt_complexCGF_zero h0
  let P : ℂ → ℂ := fun z ↦ (cumulant X 2 μ : ℂ) / 2 * z ^ 2
  have hAP : AnalyticAt ℂ P 0 := by fun_prop
  have hord : ((3 : ℕ) : ℕ∞) ≤ analyticOrderAt (complexCGF X μ - P) 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hA.sub hAP)]
    intro i hi
    change iteratedDeriv i (fun z ↦ complexCGF X μ z - P z) 0 = 0
    rw [iteratedDeriv_fun_sub hA.contDiffAt hAP.contDiffAt,
      iteratedDeriv_complexCGF_zero_eq_cumulant h0 i]
    have hPi : iteratedDeriv i P 0 = if i = 2 then (cumulant X 2 μ : ℂ) else 0 := by
      dsimp only [P]; rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      split_ifs <;> [norm_num; simp]
    rw [hPi]
    rcases i with _ | _ | _ | i' <;> [simp; simp [hsub.cumulant_one_eq_zero]; simp; omega]
  obtain ⟨g, hg, hfg⟩ := (natCast_le_analyticOrderAt (hA.sub hAP)).mp hord
  have hgO : g =O[𝓝 0] fun _ : ℂ ↦ (1 : ℝ) :=
    hg.continuousAt.norm.isBoundedUnder_le.isBigO_const one_ne_zero
  have hpow : (fun z : ℂ ↦ z ^ 3) =O[𝓝 0] fun z : ℂ ↦ ‖z‖ ^ 3 :=
    Asymptotics.isBigO_of_le _ fun z ↦ by simp
  have hO : (fun z : ℂ ↦ complexCGF X μ z - P z) =O[𝓝 0] fun z : ℂ ↦ ‖z‖ ^ 3 := by
    refine ((hpow.mul hgO).congr' ?_ (Eventually.of_forall fun z ↦ by simp)).trans
      (Asymptotics.isBigO_refl _ _)
    filter_upwards [hfg] with z hz; simpa [sub_zero, smul_eq_mul] using hz.symm
  have ho : (fun t : ℝ ↦ (cgf X μ t - t ^ 2 / 2) - ((cumulant X 2 μ - 1) / 2) * t ^ 2) =o[𝓝 0]
      (fun t : ℝ ↦ t ^ 2) :=
    isLittleO_real_of_isBigO_complex_pow_succ (G := fun z ↦ complexCGF X μ z - P z) (m := 2)
      (fun t ↦ by dsimp only [P]; rw [complexCGF_ofReal]; push_cast; ring) hO
  have hle : ∀ t : ℝ, cgf X μ t - t ^ 2 / 2 ≤ 0 := fun t ↦ sub_nonpos.mpr (hsub.cgf_le t)
  have hc2_le := (nonpos_and_even_of_isLittleO_pow (by omega) hle ho).1
  have hcum2 : cumulant X 2 μ = ∫ ω, X ω ^ 2 ∂μ := by
    rw [cumulant_two_eq_moment h0, moment_one, hsub.integral_eq_zero, moment_def]
    simp only [Pi.pow_apply]; ring
  linarith

/-- **Variance bound for strong subgaussianity**: on a probability space, every strongly
subgaussian random variable satisfies $\mathrm{Var}_\mu(X) \le 1$. -/
theorem IsStronglySubgaussian.variance_le_one (hsub : IsStronglySubgaussian X μ) :
    variance X μ ≤ 1 := by
  rw [← cumulant_two_eq_variance hsub.zero_mem_interior_integrableExpSet,
    cumulant_two_eq_moment hsub.zero_mem_interior_integrableExpSet, moment_one,
    hsub.integral_eq_zero, moment_def]
  simpa using hsub.integral_sq_le_one

/-- **Parity and negativity of the first non-zero cumulant**: if $X$ is strongly subgaussian on a
probability space $(\Omega, \mu)$ with unit second moment $\int_\Omega X^2\,d\mu = 1$ and
non-Gaussian law $\mu.\mathrm{map}\,X \ne \mathrm{gaussianReal}\,0\,1$, then the first non-zero
cumulant $\gamma_m$ ($m \ge 3$) has even order $m \ge 4$ and is strictly negative
($\gamma_m < 0$). -/
theorem IsStronglySubgaussian.exists_even_four_le_cumulant_neg (hsub : IsStronglySubgaussian X μ)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) (hne : μ.map X ≠ gaussianReal 0 1) :
    ∃ m : ℕ, Even m ∧ 4 ≤ m ∧ cumulant X m μ < 0 ∧
      ∀ k, 3 ≤ k → k < m → cumulant X k μ = 0 := by
  have hint1 : Integrable (fun ω ↦ Real.exp ((1 : ℝ) * |X ω|)) μ := hsub.integrable_exp_abs_mul 1
  have hmean := hsub.integral_eq_zero
  obtain ⟨m, hm3, hcm_ne, hzero⟩ := exists_first_nonzero_cumulant_of_ne_gaussianReal
    hsub.aemeasurable zero_lt_one hint1 hmean hsq hne
  have hO := isBigO_complexCGF_sub_cumulant hsub.aemeasurable zero_lt_one hint1 hmean hsq hm3 hzero
  have ho : (fun t : ℝ ↦ (cgf X μ t - t ^ 2 / 2) -
      (cumulant X m μ / (m.factorial : ℝ)) * t ^ m) =o[𝓝 0] (fun t : ℝ ↦ t ^ m) := by
    refine isLittleO_real_of_isBigO_complex_pow_succ (m := m) (fun t ↦ ?_) hO
    rw [complexCGF_ofReal]; push_cast; ring
  have hle : ∀ t : ℝ, cgf X μ t - t ^ 2 / 2 ≤ 0 := fun t ↦ sub_nonpos.mpr (hsub.cgf_le t)
  obtain ⟨ha_le, hodd_zero⟩ := nonpos_and_even_of_isLittleO_pow (by omega) hle ho
  have hmf_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hcm_le : cumulant X m μ ≤ 0 := by
    have hmul := mul_nonpos_of_nonpos_of_nonneg ha_le hmf_pos.le
    rwa [div_mul_cancel₀ _ hmf_pos.ne'] at hmul
  have hcm_lt : cumulant X m μ < 0 := lt_of_le_of_ne hcm_le hcm_ne
  have heven : Even m := Nat.not_odd_iff_even.mp fun hodd ↦
    div_ne_zero hcm_ne hmf_pos.ne' (hodd_zero hodd)
  have hm4 : 4 ≤ m := by
    rcases eq_or_lt_of_le hm3 with rfl | hgt
    · exact absurd heven (by decide)
    · omega
  exact ⟨m, heven, hm4, hcm_lt, hzero⟩

/-- Shifting a strongly subgaussian random variable by any non-zero constant destroys strong
subgaussianity on a probability space. -/
theorem not_isStronglySubgaussian_add_const_of_ne_zero (hsub : IsStronglySubgaussian X μ)
    {c : ℝ} (hc : c ≠ 0) :
    ¬ IsStronglySubgaussian (fun ω ↦ X ω + c) μ := by
  intro hshift
  have hmean := hshift.integral_eq_zero
  rw [integral_add hsub.integrable (integrable_const c), hsub.integral_eq_zero, zero_add,
    integral_const, probReal_univ, one_smul] at hmean
  exact hc hmean

end ProbabilitySpace

section NegativeBenchmarks

/-- Negative benchmark witness (non-zero mean): $x \mapsto x + 1$ under `gaussianReal 0 1` is not
strongly subgaussian. -/
theorem not_isStronglySubgaussian_add_one_gaussianReal_std :
    ¬ IsStronglySubgaussian (fun x : ℝ ↦ x + 1) (gaussianReal 0 1) :=
  not_isStronglySubgaussian_add_const_of_ne_zero isStronglySubgaussian_id_gaussianReal_std
    one_ne_zero

/-- Negative benchmark witness (centered but variance $> 1$): $x \mapsto 2 x$ under
`rademacherMeasure` has zero mean and bounded support, yet fails `IsStronglySubgaussian`. -/
theorem not_isStronglySubgaussian_two_mul_rademacherMeasure :
    ¬ IsStronglySubgaussian (fun x : ℝ ↦ 2 * x) rademacherMeasure := by
  intro hsub
  have hsq := hsub.integral_sq_le_one
  have heval : (∫ x : ℝ, (2 * x) ^ 2 ∂rademacherMeasure) = 4 := by
    rw [integral_rademacherMeasure]
    norm_num
  linarith

end NegativeBenchmarks

end MomentAndCumulantProperties

/-! ### Canonical distribution $\mathrm{Unif}(-\sqrt{3}, \sqrt{3})$ and i.i.d. sequence -/

section StdUniformLaw

/-- Probability density function of the centered unit-variance uniform distribution on
$(-\sqrt{3}, \sqrt{3})$, equal to $(2\sqrt{3})^{-1}$ on $(-\sqrt{3}, \sqrt{3})$ and $0$ outside. -/
noncomputable def stdUniformDensity (x : ℝ) : ℝ :=
  if x ∈ Set.Ioo (-Real.sqrt 3) (Real.sqrt 3) then (2 * Real.sqrt 3)⁻¹ else 0

/-- The centered unit-variance uniform probability measure $\mathrm{Unif}(-\sqrt{3}, \sqrt{3})$ on
$\mathbb{R}$, defined as Lebesgue measure weighted by `stdUniformDensity`. -/
noncomputable def stdUniformLaw : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (stdUniformDensity x))

/-- Definitional unfolding of `stdUniformDensity`. -/
theorem stdUniformDensity_def (x : ℝ) :
    stdUniformDensity x =
      if x ∈ Set.Ioo (-Real.sqrt 3) (Real.sqrt 3) then (2 * Real.sqrt 3)⁻¹ else 0 :=
  rfl

/-- Definitional unfolding of `stdUniformLaw`. -/
theorem stdUniformLaw_def :
    stdUniformLaw = volume.withDensity (fun x ↦ ENNReal.ofReal (stdUniformDensity x)) :=
  rfl

@[simp, grind =]
theorem stdUniformDensity_of_mem {x : ℝ} (hx : x ∈ Set.Ioo (-Real.sqrt 3) (Real.sqrt 3)) :
    stdUniformDensity x = (2 * Real.sqrt 3)⁻¹ := by simp [stdUniformDensity_def, hx]

@[simp, grind =]
theorem stdUniformDensity_of_notMem {x : ℝ} (hx : x ∉ Set.Ioo (-Real.sqrt 3) (Real.sqrt 3)) :
    stdUniformDensity x = 0 := by simp [stdUniformDensity_def, hx]

/-- At $0$, `stdUniformDensity` evaluates to $(2\sqrt{3})^{-1}$. -/
@[grind =]
theorem stdUniformDensity_zero : stdUniformDensity 0 = (2 * Real.sqrt 3)⁻¹ :=
  stdUniformDensity_of_mem ⟨by linarith [show (0 : ℝ) < Real.sqrt 3 by positivity], by positivity⟩

@[simp, grind =]
theorem stdUniformDensity_neg (x : ℝ) : stdUniformDensity (-x) = stdUniformDensity x := by
  have hmem : (-x ∈ Set.Ioo (-Real.sqrt 3) (Real.sqrt 3)) ↔
      x ∈ Set.Ioo (-Real.sqrt 3) (Real.sqrt 3) := by
    simp only [Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  simp only [stdUniformDensity_def, hmem]

/-- Nonnegativity of `stdUniformDensity`. -/
theorem stdUniformDensity_nonneg (x : ℝ) : 0 ≤ stdUniformDensity x := by
  rw [stdUniformDensity_def]; split_ifs <;> positivity

/-- Pointwise upper bound $\mathrm{stdUniformDensity}(x) \le 1 / (2\sqrt{3})$. -/
theorem stdUniformDensity_le (x : ℝ) : stdUniformDensity x ≤ 1 / (2 * Real.sqrt 3) := by
  rw [stdUniformDensity_def, one_div]; split_ifs <;> [exact le_rfl; positivity]

/-- Borel measurability of `stdUniformDensity`. -/
theorem measurable_stdUniformDensity : Measurable stdUniformDensity :=
  measurable_const.ite measurableSet_Ioo measurable_const

/-- Every function continuous on $[-\sqrt{3}, \sqrt{3}]$ is Bochner integrable with respect to
`stdUniformLaw`. -/
theorem integrable_stdUniformLaw_of_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-Real.sqrt 3) (Real.sqrt 3))) :
    Integrable g stdUniformLaw := by
  rw [stdUniformLaw_def, integrable_withDensity_ofReal_iff
    measurable_stdUniformDensity.aemeasurable (ae_of_all _ stdUniformDensity_nonneg)]
  have hcont : ContinuousOn (fun x ↦ (2 * Real.sqrt 3)⁻¹ * g x)
      (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)) := continuousOn_const.mul hg
  have hint := (hcont.integrableOn_Icc (μ := volume).mono_set
    Set.Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  refine hint.congr (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Set.Ioo (-Real.sqrt 3) (Real.sqrt 3)
  · simp [hx, smul_eq_mul]
  · simp [hx]

/-- Explicit interval-integral formula for expectations under `stdUniformLaw`. -/
theorem integral_stdUniformLaw_eq (g : ℝ → ℝ) :
    ∫ x, g x ∂stdUniformLaw =
      (2 * Real.sqrt 3)⁻¹ * ∫ x in (-Real.sqrt 3)..(Real.sqrt 3), g x := by
  rw [stdUniformLaw_def, integral_withDensity_ofReal
    measurable_stdUniformDensity.aemeasurable (ae_of_all _ stdUniformDensity_nonneg)]
  have hpt : (fun x ↦ stdUniformDensity x • g x) =
      Set.indicator (Set.Ioo (-Real.sqrt 3) (Real.sqrt 3))
        (fun x ↦ (2 * Real.sqrt 3)⁻¹ * g x) := by
    ext x
    by_cases hx : x ∈ Set.Ioo (-Real.sqrt 3) (Real.sqrt 3)
    · simp [hx, smul_eq_mul]
    · simp [hx]
  have hle : -Real.sqrt 3 ≤ Real.sqrt 3 := by linarith [Real.sqrt_nonneg 3]
  rw [hpt, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const_mul]

/-- `stdUniformLaw` has total mass $1$, hence is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureStdUniformLaw : IsProbabilityMeasure stdUniformLaw := by
  refine ⟨?_⟩
  have hint1 : Integrable stdUniformDensity volume := by
    have h := integrable_stdUniformLaw_of_continuousOn (g := fun _ ↦ (1 : ℝ)) continuousOn_const
    rw [stdUniformLaw_def, integrable_withDensity_ofReal_iff
      measurable_stdUniformDensity.aemeasurable (ae_of_all _ stdUniformDensity_nonneg)] at h
    simpa using h
  have hmass : ∫ x, stdUniformDensity x = 1 := by
    have h := integral_stdUniformLaw_eq (fun _ ↦ (1 : ℝ))
    rw [stdUniformLaw_def, integral_withDensity_ofReal
      measurable_stdUniformDensity.aemeasurable (ae_of_all _ stdUniformDensity_nonneg)] at h
    simp only [smul_eq_mul, mul_one, intervalIntegral.integral_const] at h
    have hs_ne : 2 * Real.sqrt 3 ≠ 0 := by positivity
    rw [h, show Real.sqrt 3 - -Real.sqrt 3 = 2 * Real.sqrt 3 by ring, inv_mul_cancel₀ hs_ne]
  rw [stdUniformLaw_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint1 (ae_of_all _ stdUniformDensity_nonneg), hmass,
    ENNReal.ofReal_one]

/-- The identity random variable under `stdUniformLaw` admits a Lebesgue probability density. -/
instance instHasPDFIdStdUniformLaw : HasPDF (id : ℝ → ℝ) stdUniformLaw volume :=
  hasPDF_of_hasLaw_withDensity measurable_stdUniformDensity.aemeasurable.ennreal_ofReal
    ⟨aemeasurable_id, by simp [stdUniformLaw_def]⟩

/-- Named theorem form of `HasPDF (id : ℝ → ℝ) stdUniformLaw volume`. -/
theorem hasPDF_id_stdUniformLaw : HasPDF (id : ℝ → ℝ) stdUniformLaw volume :=
  inferInstance

/-- Almost-everywhere identification of `pdf (id : ℝ → ℝ) stdUniformLaw volume` with
`ENNReal.ofReal ∘ stdUniformDensity`. -/
theorem pdf_id_stdUniformLaw_ae_eq :
    pdf (id : ℝ → ℝ) stdUniformLaw volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (stdUniformDensity x) :=
  pdf_eq_of_hasLaw_withDensity measurable_stdUniformDensity.aemeasurable.ennreal_ofReal
    ⟨aemeasurable_id, by simp [stdUniformLaw_def]⟩

/-- Almost-everywhere density upper bound
$\mathrm{pdf}\,\mathrm{id}\,\mathrm{stdUniformLaw}\,\mathrm{volume} \le (2\sqrt{3})^{-1}$. -/
theorem pdf_id_stdUniformLaw_ae_le :
    pdf (id : ℝ → ℝ) stdUniformLaw volume ≤ᵐ[volume]
      fun _ ↦ ENNReal.ofReal (1 / (2 * Real.sqrt 3)) := by
  filter_upwards [pdf_id_stdUniformLaw_ae_eq] with x hx
  rw [hx]
  exact ENNReal.ofReal_le_ofReal (stdUniformDensity_le x)

/-- First moment of `stdUniformLaw`: $\int x\,d\mathrm{stdUniformLaw}(x) = 0$. -/
@[simp, grind =]
theorem integral_id_stdUniformLaw : ∫ x, x ∂stdUniformLaw = 0 := by
  rw [integral_stdUniformLaw_eq]
  have hp := integral_pow (a := -Real.sqrt 3) (b := Real.sqrt 3) 1
  simp only [pow_one] at hp; rw [hp]; ring

/-- Second moment of `stdUniformLaw`: $\int x^2\,d\mathrm{stdUniformLaw}(x) = 1$. -/
@[simp, grind =]
theorem integral_sq_stdUniformLaw : ∫ x, x ^ 2 ∂stdUniformLaw = 1 := by
  rw [integral_stdUniformLaw_eq, integral_pow]
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hnum : (Real.sqrt 3 ^ (2 + 1) - (-Real.sqrt 3) ^ (2 + 1)) / ((2 : ℕ) + 1 : ℝ) =
      2 * Real.sqrt 3 := by
    norm_num
    calc (Real.sqrt 3 ^ 3 - (-Real.sqrt 3) ^ 3) / 3
        = 2 * Real.sqrt 3 ^ 2 * Real.sqrt 3 / 3 := by ring
      _ = 2 * Real.sqrt 3 := by rw [hs2]; ring
  rw [hnum]; field_simp [hs_ne]

/-- Unit variance of `stdUniformLaw`: $\mathrm{Var}_{\mathrm{stdUniformLaw}}(\mathrm{id}) = 1$. -/
@[simp, grind =]
theorem variance_id_stdUniformLaw : variance (id : ℝ → ℝ) stdUniformLaw = 1 := by
  have hmem : MemLp (id : ℝ → ℝ) 2 stdUniformLaw :=
    memLp_of_integrable_exp_abs aemeasurable_id zero_lt_one
      (integrable_stdUniformLaw_of_continuousOn
        (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).continuousOn) 2
  rw [variance_eq_sub hmem]; simp

/-- Third moment of `stdUniformLaw`: $\int x^3\,d\mathrm{stdUniformLaw}(x) = 0$. -/
@[simp, grind =]
theorem integral_pow_three_stdUniformLaw : ∫ x, x ^ 3 ∂stdUniformLaw = 0 := by
  rw [integral_stdUniformLaw_eq, integral_pow]; ring

/-- Fourth moment of `stdUniformLaw`: $\int x^4\,d\mathrm{stdUniformLaw}(x) = 9 / 5$. -/
@[simp, grind =]
theorem integral_pow_four_stdUniformLaw : ∫ x, x ^ 4 ∂stdUniformLaw = 9 / 5 := by
  rw [integral_stdUniformLaw_eq, integral_pow]
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hnum : (Real.sqrt 3 ^ (4 + 1) - (-Real.sqrt 3) ^ (4 + 1)) / ((4 : ℕ) + 1 : ℝ) =
      18 / 5 * Real.sqrt 3 := by
    norm_num
    calc (Real.sqrt 3 ^ 5 - (-Real.sqrt 3) ^ 5) / 5
        = 2 * (Real.sqrt 3 ^ 2) ^ 2 * Real.sqrt 3 / 5 := by ring
      _ = 18 / 5 * Real.sqrt 3 := by rw [hs2]; ring
  rw [hnum]; field_simp [hs_ne]; ring

/-- Third cumulant of `stdUniformLaw`: $\gamma_3 = 0$. -/
@[simp, grind =]
theorem cumulant_id_three_stdUniformLaw : cumulant (id : ℝ → ℝ) 3 stdUniformLaw = 0 := by
  have hint : Integrable (fun x : ℝ ↦ Real.exp ((1 : ℝ) * |x|)) stdUniformLaw :=
    integrable_stdUniformLaw_of_continuousOn
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).continuousOn
  rw [cumulant_three_of_integral_eq_zero aemeasurable_id zero_lt_one hint integral_id_stdUniformLaw]
  exact integral_pow_three_stdUniformLaw

/-- Fourth cumulant of `stdUniformLaw`: $\gamma_4 = -6 / 5$. -/
@[simp, grind =]
theorem cumulant_id_four_stdUniformLaw : cumulant (id : ℝ → ℝ) 4 stdUniformLaw = -6 / 5 := by
  have hint : Integrable (fun x : ℝ ↦ Real.exp ((1 : ℝ) * |x|)) stdUniformLaw :=
    integrable_stdUniformLaw_of_continuousOn
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).continuousOn
  rw [cumulant_four_of_integral_sq_eq_one aemeasurable_id zero_lt_one hint
    integral_id_stdUniformLaw integral_sq_stdUniformLaw]
  change (∫ x : ℝ, x ^ 4 ∂stdUniformLaw) - 3 = -6 / 5
  rw [integral_pow_four_stdUniformLaw]; norm_num

/-- Strict negativity of the fourth cumulant of `stdUniformLaw`. -/
theorem cumulant_id_four_stdUniformLaw_neg : cumulant (id : ℝ → ℝ) 4 stdUniformLaw < 0 := by
  rw [cumulant_id_four_stdUniformLaw]; norm_num

/-- `stdUniformLaw` is distinct from the standard Gaussian measure `gaussianReal 0 1`. -/
theorem stdUniformLaw_ne_gaussianReal_std : stdUniformLaw ≠ gaussianReal 0 1 := by
  intro heq
  have hc4 := cumulant_id_four_stdUniformLaw
  rw [heq, cumulant_id_gaussianReal_of_three_le 0 1 (by omega)] at hc4
  norm_num at hc4

private lemma six_pow_mul_factorial_le_odd_factorial (k : ℕ) :
    6 ^ k * k.factorial ≤ (2 * k + 1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : 6 * (k + 1) ≤ (2 * k + 3) * (2 * k + 2) := by nlinarith
    calc 6 ^ (k + 1) * (k + 1).factorial
        = (6 * (k + 1)) * (6 ^ k * k.factorial) := by rw [pow_succ, Nat.factorial_succ]; ring
      _ ≤ ((2 * k + 3) * (2 * k + 2)) * (2 * k + 1).factorial := Nat.mul_le_mul hstep ih
      _ = (2 * (k + 1) + 1).factorial := by
          change ((2 * k + 3) * (2 * k + 2)) * (2 * k + 1).factorial = (2 * k + 3).factorial
          rw [Nat.factorial_succ (2 * k + 2), Nat.factorial_succ (2 * k + 1), mul_assoc]

private lemma sinh_div_le_exp_sq_div_six {u : ℝ} (hu : u ≠ 0) :
    Real.sinh u / u ≤ Real.exp (u ^ 2 / 6) := by
  have hsinh : HasSum (fun k : ℕ ↦ u ^ (2 * k) / ((2 * k + 1).factorial : ℝ))
      (Real.sinh u / u) := by
    refine ((Real.hasSum_sinh u).div_const u).congr_fun fun k ↦ ?_
    rw [pow_succ, div_div, mul_comm ((2 * k + 1).factorial : ℝ) u, ← div_div,
      mul_div_cancel_right₀ _ hu]
  have hexp : HasSum (fun k : ℕ ↦ (u ^ 2 / 6) ^ k / (k.factorial : ℝ))
      (Real.exp (u ^ 2 / 6)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (u ^ 2 / 6)
  refine hasSum_le (fun k ↦ ?_) hsinh hexp
  have hu2k : 0 ≤ (u ^ 2) ^ k := pow_nonneg (sq_nonneg u) k
  have hpow : u ^ (2 * k) = (u ^ 2) ^ k := pow_mul u 2 k
  have hden1 : (0 : ℝ) < 6 ^ k * (k.factorial : ℝ) := by positivity
  have hden2 : 6 ^ k * (k.factorial : ℝ) ≤ ((2 * k + 1).factorial : ℝ) := by
    exact_mod_cast six_pow_mul_factorial_le_odd_factorial k
  calc u ^ (2 * k) / ((2 * k + 1).factorial : ℝ)
      = (u ^ 2) ^ k / ((2 * k + 1).factorial : ℝ) := by rw [hpow]
    _ ≤ (u ^ 2) ^ k / (6 ^ k * (k.factorial : ℝ)) :=
        div_le_div_of_nonneg_left hu2k hden1 hden2
    _ = (u ^ 2 / 6) ^ k / (k.factorial : ℝ) := by rw [div_pow, div_div]

/-- Closed-form moment-generating function of `stdUniformLaw` for $t \ne 0$:
$\mathrm{mgf}\,\mathrm{id}\,\mathrm{stdUniformLaw}\,t = \frac{\sinh(\sqrt{3} t)}{\sqrt{3} t}$. -/
theorem mgf_id_stdUniformLaw_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    mgf (id : ℝ → ℝ) stdUniformLaw t = Real.sinh (Real.sqrt 3 * t) / (Real.sqrt 3 * t) := by
  rw [mgf, integral_stdUniformLaw_eq]
  have hderiv : ∀ x ∈ Set.uIcc (-Real.sqrt 3) (Real.sqrt 3),
      HasDerivAt (fun y : ℝ ↦ Real.exp (t * y) / t) (Real.exp (t * x)) x := fun x _ ↦ by
    have h := ((Real.hasDerivAt_exp (t * x)).comp x ((hasDerivAt_id x).const_mul t)).div_const t
    refine h.congr_deriv ?_
    field_simp [ht]
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.exp (t * x)) volume
      (-Real.sqrt 3) (Real.sqrt 3) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [id_eq]
  rw [heval, Real.sinh_eq, show t * -Real.sqrt 3 = -(Real.sqrt 3 * t) by ring,
    show t * Real.sqrt 3 = Real.sqrt 3 * t by ring]
  have hs_ne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [ht, hs_ne]

/-- **Strong subgaussianity of `stdUniformLaw`**: the uniform distribution on
$(-\sqrt{3}, \sqrt{3})$ satisfies $\mathbb{E}[e^{t X}] \le e^{t^2 / 2}$ for all
$t \in \mathbb{R}$. -/
@[simp]
theorem isStronglySubgaussian_id_stdUniformLaw :
    IsStronglySubgaussian (id : ℝ → ℝ) stdUniformLaw := by
  refine ⟨aemeasurable_id, fun t ↦ ?_, fun t ↦ ?_⟩
  · exact integrable_stdUniformLaw_of_continuousOn
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  · rcases eq_or_ne t 0 with rfl | ht
    · simp
    · rw [mgf_id_stdUniformLaw_of_ne_zero ht]
      have hs_ne : Real.sqrt 3 * t ≠ 0 := mul_ne_zero (by positivity) ht
      have hsq : (Real.sqrt 3 * t) ^ 2 / 6 = t ^ 2 / 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        ring
      simpa only [hsq] using sinh_div_le_exp_sq_div_six hs_ne

/-- Positivity of the explicit Orlicz scale $\alpha = \log 2 / \sqrt{3}$ for `stdUniformLaw`. -/
theorem log_two_div_sqrt_three_pos : 0 < Real.log 2 / Real.sqrt 3 :=
  div_pos (Real.log_pos one_lt_two) (by positivity)

/-- Integrability of $\exp((\log 2 / \sqrt{3}) |x|)$ under `stdUniformLaw`. -/
theorem integrable_exp_log_two_div_sqrt_three_abs_stdUniformLaw :
    Integrable (fun x : ℝ ↦ Real.exp ((Real.log 2 / Real.sqrt 3) * |x|)) stdUniformLaw :=
  isStronglySubgaussian_id_stdUniformLaw.integrable_exp_abs_mul (Real.log 2 / Real.sqrt 3)

/-- Explicit Orlicz moment bound
$\int \exp((\log 2 / \sqrt{3}) |x|)\,d\mathrm{stdUniformLaw} \le 2$. -/
theorem integral_exp_log_two_div_sqrt_three_abs_stdUniformLaw_le_two :
    ∫ x : ℝ, Real.exp ((Real.log 2 / Real.sqrt 3) * |x|) ∂stdUniformLaw ≤ 2 := by
  rw [integral_stdUniformLaw_eq]
  have hs_pos : 0 < Real.sqrt 3 := by positivity
  have hle_Icc : ∀ x ∈ Set.Icc (-Real.sqrt 3) (Real.sqrt 3),
      Real.exp ((Real.log 2 / Real.sqrt 3) * |x|) ≤ 2 := fun x hx ↦ by
    have hx_abs : |x| ≤ Real.sqrt 3 := abs_le.mpr hx
    have hlog_nn : 0 ≤ Real.log 2 / Real.sqrt 3 := log_two_div_sqrt_three_pos.le
    calc Real.exp ((Real.log 2 / Real.sqrt 3) * |x|)
        ≤ Real.exp ((Real.log 2 / Real.sqrt 3) * Real.sqrt 3) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx_abs hlog_nn)
      _ = Real.exp (Real.log 2) := by rw [div_mul_cancel₀ _ hs_pos.ne']
      _ = 2 := Real.exp_log two_pos
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ Real.exp ((Real.log 2 / Real.sqrt 3) * |x|)) volume
      (-Real.sqrt 3) (Real.sqrt 3) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (by linarith : -Real.sqrt 3 ≤ Real.sqrt 3)
    hint intervalIntegrable_const hle_Icc
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show Real.sqrt 3 - -Real.sqrt 3 = 2 * Real.sqrt 3 by ring] at hmono
  calc (2 * Real.sqrt 3)⁻¹ *
        ∫ x in (-Real.sqrt 3)..(Real.sqrt 3), Real.exp ((Real.log 2 / Real.sqrt 3) * |x|)
      ≤ (2 * Real.sqrt 3)⁻¹ * (2 * Real.sqrt 3 * 2) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = 2 := by field_simp [hs_pos.ne']

/-- Canonical infinite-product probability measure on $\mathbb{N} \to \mathbb{R}$ whose coordinates
are independent copies of `stdUniformLaw`. -/
noncomputable def stdUniformIIDMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ stdUniformLaw)

/-- Definitional unfolding of `stdUniformIIDMeasure`. -/
theorem stdUniformIIDMeasure_def :
    stdUniformIIDMeasure = Measure.infinitePi (fun _ : ℕ ↦ stdUniformLaw) :=
  rfl

/-- `stdUniformIIDMeasure` is a probability measure on $\mathbb{N} \to \mathbb{R}$. -/
instance instIsProbabilityMeasureStdUniformIIDMeasure :
    IsProbabilityMeasure stdUniformIIDMeasure := by
  rw [stdUniformIIDMeasure_def]
  infer_instance

/-- Mutual independence of the coordinate projections $\omega \mapsto \omega(k)$ under
`stdUniformIIDMeasure`. -/
theorem iIndepFun_eval_stdUniformIIDMeasure :
    iIndepFun (fun k (ω : ℕ → ℝ) ↦ ω k) stdUniformIIDMeasure := by
  rw [stdUniformIIDMeasure_def, iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop),
    Measure.map_id']
  congr
  funext k
  exact ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stdUniformLaw) k).map_eq).symm

/-- Every coordinate projection $\omega \mapsto \omega(k)$ has law `stdUniformLaw` under
`stdUniformIIDMeasure`. -/
theorem hasLaw_eval_stdUniformIIDMeasure (k : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω k) stdUniformLaw stdUniformIIDMeasure := by
  rw [stdUniformIIDMeasure_def]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stdUniformLaw) k).hasLaw

/-- Every coordinate projection $\omega \mapsto \omega(k)$ is strongly subgaussian under
`stdUniformIIDMeasure`. -/
theorem isStronglySubgaussian_eval_stdUniformIIDMeasure (k : ℕ) :
    IsStronglySubgaussian (fun ω : ℕ → ℝ ↦ ω k) stdUniformIIDMeasure := by
  have hlaw := hasLaw_eval_stdUniformIIDMeasure k
  rw [← isStronglySubgaussian_id_map_iff hlaw.aemeasurable, hlaw.map_eq]
  exact isStronglySubgaussian_id_stdUniformLaw

end StdUniformLaw

/-! ### Genuine-carrier remainder-exponent witness and repaired decay bound -/

section RemainderExponentWitness

/-- On `stdUniformLaw` ($n_0 = 1$, $M = 1 / (2\sqrt{3})$), for any $\varepsilon > 0$ the boundary
choice $\tau = \varepsilon / (80 M^2 \cdot 1)$ satisfies $|\tau| \le \varepsilon / (80 M^2 \cdot 1)$
and evaluates the exact remainder exponent
$-\varepsilon^2 n / (5200 M^2 \cdot 1) + \tau^2 n / 2$ to the strictly positive multiple
$(93 / 10400) \varepsilon^2 n$ for every $n \ge 1$. -/
theorem stdUniformLaw_remainder_exponent_eq {ε : ℝ} (hε : 0 < ε) :
    let M : ℝ := 1 / (2 * Real.sqrt 3)
    let τ : ℝ := ε / (80 * M ^ 2 * 1)
    |τ| ≤ ε / (80 * M ^ 2 * 1) ∧
      (∀ n : ℕ, -((ε ^ 2 * (n : ℝ)) / (5200 * M ^ 2 * 1)) + τ ^ 2 * (n : ℝ) / 2 =
        (93 / 10400) * ε ^ 2 * (n : ℝ)) ∧
      ∀ n : ℕ, 1 ≤ n →
        0 < -((ε ^ 2 * (n : ℝ)) / (5200 * M ^ 2 * 1)) + τ ^ 2 * (n : ℝ) / 2 := by
  intro M τ
  have hM2 : M ^ 2 = 1 / 12 := by
    dsimp only [M]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hτ_pos : 0 < τ := by dsimp only [M, τ]; positivity
  have hexp_eq : ∀ n : ℕ, -((ε ^ 2 * (n : ℝ)) / (5200 * M ^ 2 * 1)) + τ ^ 2 * (n : ℝ) / 2 =
      (93 / 10400) * ε ^ 2 * (n : ℝ) := fun n ↦ by dsimp only [τ]; rw [hM2]; ring
  refine ⟨by rw [abs_of_pos hτ_pos], hexp_eq, fun n hn ↦ ?_⟩
  rw [hexp_eq n]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  positivity

/-- For any $\varepsilon > 0$, on `stdUniformLaw` ($n_0 = 1$, $M = 1 / (2\sqrt{3})$) at
$\tau = \varepsilon / (80 M^2 \cdot 1)$, the remainder quantity
$5 M \exp(-\varepsilon^2 n / (5200 M^2 \cdot 1) + \tau^2 n / 2)$ diverges to $+\infty$ as
$n \to \infty$. -/
theorem tendsto_atTop_stdUniformLaw_remainder {ε : ℝ} (hε : 0 < ε) :
    let M : ℝ := 1 / (2 * Real.sqrt 3)
    let τ : ℝ := ε / (80 * M ^ 2 * 1)
    Filter.Tendsto
      (fun n : ℕ ↦ 5 * M * Real.exp (-((ε ^ 2 * (n : ℝ)) / (5200 * M ^ 2 * 1)) +
        τ ^ 2 * (n : ℝ) / 2))
      Filter.atTop Filter.atTop := by
  intro M τ
  have hM_pos : 0 < 5 * M := by dsimp only [M]; positivity
  have hexp_eq := (stdUniformLaw_remainder_exponent_eq hε).2.1
  have hlin : Filter.Tendsto (fun n : ℕ ↦ (93 / 10400 : ℝ) * ε ^ 2 * (n : ℝ))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  have hcomp : Filter.Tendsto
      (fun n : ℕ ↦ 5 * M * Real.exp ((93 / 10400 : ℝ) * ε ^ 2 * (n : ℝ)))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hM_pos (Real.tendsto_exp_atTop.comp hlin)
  exact hcomp.congr fun n ↦ by dsimp only [M, τ] at hexp_eq ⊢; rw [hexp_eq n]

/-- Genuine-carrier witness on `stdUniformLaw` ($n_0 = 1$, $M = 1 / (2\sqrt{3})$,
$\alpha = \log 2 / \sqrt{3}$): for every $\varepsilon \in (0, \alpha^3 / 80]$, setting
$\tau = \varepsilon / (80 M^2 \cdot 1)$ satisfies both $|\tau| \le \varepsilon / (80 M^2 \cdot 1)$
and $0 < \varepsilon \le \alpha^3 / 80$, yet no constant $c > 0$ can bound
$5 M \exp(-\varepsilon^2 n / (5200 M^2 \cdot 1) + \tau^2 n / 2) \le
5 M \exp(-c \varepsilon^2 n / (M^2 \cdot 1))$ for all $n \ge 4$. -/
theorem not_exists_pos_decay_stdUniformLaw_remainder {ε : ℝ} (hε : 0 < ε)
    (hε_le : ε ≤ (Real.log 2 / Real.sqrt 3) ^ 3 / 80) :
    let M : ℝ := 1 / (2 * Real.sqrt 3)
    let τ : ℝ := ε / (80 * M ^ 2 * 1)
    (|τ| ≤ ε / (80 * M ^ 2 * 1) ∧ ε ≤ (Real.log 2 / Real.sqrt 3) ^ 3 / 80) ∧
      ¬ ∃ c > 0, ∀ n : ℕ, 4 ≤ n →
        5 * M * Real.exp (-((ε ^ 2 * (n : ℝ)) / (5200 * M ^ 2 * 1)) + τ ^ 2 * (n : ℝ) / 2) ≤
          5 * M * Real.exp (-((c * ε ^ 2 * (n : ℝ)) / (M ^ 2 * 1))) := by
  intro M τ
  have hM_pos : 0 < 5 * M := by dsimp only [M]; positivity
  have hM2_pos : 0 < M ^ 2 * 1 := by dsimp only [M]; positivity
  obtain ⟨hτ_le, _, hpos⟩ := stdUniformLaw_remainder_exponent_eq hε
  refine ⟨⟨hτ_le, hε_le⟩, ?_⟩
  rintro ⟨c, hc, hbound⟩
  have h4 := hbound 4 (le_rfl)
  have hexp_le : -((ε ^ 2 * (4 : ℕ)) / (5200 * M ^ 2 * 1)) + τ ^ 2 * (4 : ℕ) / 2 ≤
      -((c * ε ^ 2 * (4 : ℕ)) / (M ^ 2 * 1)) :=
    Real.exp_le_exp.mp (le_of_mul_le_mul_left h4 hM_pos)
  have h_lhs_pos : 0 < -((ε ^ 2 * (4 : ℕ)) / (5200 * M ^ 2 * 1)) + τ ^ 2 * (4 : ℕ) / 2 :=
    hpos 4 (by omega)
  have h_rhs_neg : -((c * ε ^ 2 * (4 : ℕ)) / (M ^ 2 * 1)) < 0 := by
    rw [neg_lt_zero]
    positivity
  linarith

/-- Repaired exponential-decay bound: whenever $M \ge 1 / 12$, $n_0 \ge 1$, and $|\tau|$ is
restricted to $|\tau| \le \varepsilon / (1000 M^2 n_0)$, both
$-\varepsilon^2 n / (5200 M^2 n_0) + \tau^2 n / 2$ and
$-\varepsilon^2 n / (5200 M^2 n_0) + \tau^2 n$ are bounded above by
$-(1 / 25000) \varepsilon^2 n / (M^2 n_0)$ for every $n \in \mathbb{N}$. -/
theorem repaired_remainder_exponent_le {M ε τ : ℝ} {n₀ : ℕ} (hM : 1 / 12 ≤ M) (hn₀ : 1 ≤ n₀)
    (hτ : |τ| ≤ ε / (1000 * M ^ 2 * (n₀ : ℝ))) (n : ℕ) :
    -((ε ^ 2 * (n : ℝ)) / (5200 * M ^ 2 * (n₀ : ℝ))) + τ ^ 2 * (n : ℝ) ≤
      -((1 / 25000 : ℝ) * ε ^ 2 * (n : ℝ) / (M ^ 2 * (n₀ : ℝ))) := by
  have hM_pos : 0 < M := by linarith
  have hn₀_ge : (1 : ℝ) ≤ n₀ := Nat.one_le_cast.mpr hn₀
  have hMn₀_ge : 1 / 144 ≤ M ^ 2 * (n₀ : ℝ) := by
    have hM2 : 1 / 144 ≤ M ^ 2 := by nlinarith
    nlinarith
  have hMn₀_pos : 0 < M ^ 2 * (n₀ : ℝ) := by positivity
  have hτ2 : τ ^ 2 ≤ (144 / 1000000 : ℝ) * (ε ^ 2 / (M ^ 2 * (n₀ : ℝ))) := by
    have h1 : τ ^ 2 ≤ (ε / (1000 * M ^ 2 * (n₀ : ℝ))) ^ 2 := by
      rw [← sq_abs τ]; exact pow_le_pow_left₀ (abs_nonneg τ) hτ 2
    have h2 : (ε / (1000 * M ^ 2 * (n₀ : ℝ))) ^ 2 =
        (1 / (1000000 * (M ^ 2 * (n₀ : ℝ)))) * (ε ^ 2 / (M ^ 2 * (n₀ : ℝ))) := by
      field_simp [hMn₀_pos.ne']; ring
    have h3 : 1 / (1000000 * (M ^ 2 * (n₀ : ℝ))) ≤ 144 / 1000000 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_right h3 (by positivity)))
  have hτ2n : τ ^ 2 * (n : ℝ) ≤ (144 / 1000000 : ℝ) * (ε ^ 2 / (M ^ 2 * (n₀ : ℝ))) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hτ2 (Nat.cast_nonneg n)
  have hcoef : -(1 / 5200 : ℝ) + 144 / 1000000 ≤ -(1 / 25000 : ℝ) := by norm_num
  calc -((ε ^ 2 * (n : ℝ)) / (5200 * M ^ 2 * (n₀ : ℝ))) + τ ^ 2 * (n : ℝ)
      ≤ (-(1 / 5200 : ℝ) + 144 / 1000000) * (ε ^ 2 * (n : ℝ) / (M ^ 2 * (n₀ : ℝ))) := by
        have heq1 : -((ε ^ 2 * (n : ℝ)) / (5200 * M ^ 2 * (n₀ : ℝ))) =
            -(1 / 5200 : ℝ) * (ε ^ 2 * (n : ℝ) / (M ^ 2 * (n₀ : ℝ))) := by ring
        have heq2 : (144 / 1000000 : ℝ) * (ε ^ 2 / (M ^ 2 * (n₀ : ℝ))) * (n : ℝ) =
            (144 / 1000000 : ℝ) * (ε ^ 2 * (n : ℝ) / (M ^ 2 * (n₀ : ℝ))) := by ring
        linarith
    _ ≤ -(1 / 25000 : ℝ) * (ε ^ 2 * (n : ℝ) / (M ^ 2 * (n₀ : ℝ))) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = -((1 / 25000 : ℝ) * ε ^ 2 * (n : ℝ) / (M ^ 2 * (n₀ : ℝ))) := by ring

end RemainderExponentWitness

end Papers.arxiv_2208_09534
