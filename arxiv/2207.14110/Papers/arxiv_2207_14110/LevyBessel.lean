module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge González-Camus, "Well-posedness for
   Cauchy fractional problems involving discrete convolution operators", arXiv:2207.14110v2,
   https://arxiv.org/abs/2207.14110. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Papers.arxiv_2207_14110.SpecialFunctions

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.Probability.Distributions.Stable.Exponent

/-!
# Stable Lévy Densities, Bromwich Contours, and Modified Bessel Identities

Formalizes the stable Lévy subordinator density $f_{t,\alpha}(\lambda)$, its Bromwich vertical
contour integral, real and half-plane Laplace transforms, Banach-algebra exponential integrability,
and integer-order modified Bessel identities from Appendices A.2 and A.3 of Jorge González-Camus,
*Well-posedness for Cauchy fractional problems involving discrete convolution operators*
(`arXiv:2207.14110v2`), in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_14110.levyDensity`,
  `Papers.arxiv_2207_14110.bromwichLevyIntegral`: stable Lévy subordinator density
  $f_{t,\alpha}(\lambda) = \eta_{2\alpha}(t, \lambda)$ and its Bromwich vertical-line integral.
- `Papers.arxiv_2207_14110.levyDensity_nonneg`,
  `Papers.arxiv_2207_14110.levyDensity_of_nonpos`,
  `Papers.arxiv_2207_14110.levyDensity_pos_iff`,
  `Papers.arxiv_2207_14110.continuous_levyDensity`,
  `Papers.arxiv_2207_14110.measurable_levyDensity`,
  `Papers.arxiv_2207_14110.integrable_levyDensity`,
  `Papers.arxiv_2207_14110.integrableOn_levyDensity`,
  `Papers.arxiv_2207_14110.integral_levyDensity_Ioi`,
  `Papers.arxiv_2207_14110.laplace_levyDensity`,
  `Papers.arxiv_2207_14110.levyDensity_convolution`: nonnegativity, positivity support,
  regularity, integrability, total mass $1$, real Laplace transform, and convolution semigroup
  law.
- `Papers.arxiv_2207_14110.complex_laplace_levyDensity`,
  `Papers.arxiv_2207_14110.integrableOn_levyDensity_smul_exp_Ioi`,
  `Papers.arxiv_2207_14110.bromwichLevyIntegral_eq_levyDensity`: right-half-plane complex
  Laplace transform, Banach-algebra Phillips subordination integrability, and Cauchy-contour
  equivalence with the Bromwich integral on all of $\mathbb{R}$.
- `Papers.arxiv_2207_14110.besselI_int_nonneg`,
  `Papers.arxiv_2207_14110.hasSum_besselI_mul_zpow`,
  `Papers.arxiv_2207_14110.hasSum_real_besselI_mul_zpow`,
  `Papers.arxiv_2207_14110.hasSum_besselI_int`,
  `Papers.arxiv_2207_14110.hasSum_besselI_mul_besselI`,
  `Papers.arxiv_2207_14110.hasSum_real_besselI_mul_besselI`: nonnegativity of integer-order
  $I_n$, complex and real Laurent generating series, total sum $\sum_{n \in \mathbb{Z}} I_n(x) =
  \mathrm{e}^x$, and Neumann addition identity $I_n(x + y) = \sum_{k \in \mathbb{Z}}
  I_{n-k}(x) I_k(y)$.

## Source correspondence

* `main.tex` (Appendix A.2, lines 753–778): `levyDensity`,
  `bromwichLevyIntegral`, `levyDensity_nonneg`, `levyDensity_of_nonpos`, `levyDensity_pos_iff`,
  `continuous_levyDensity`, `measurable_levyDensity`, `integrable_levyDensity`,
  `integrableOn_levyDensity`, `integral_levyDensity_Ioi`, `laplace_levyDensity`,
  `levyDensity_convolution`, `complex_laplace_levyDensity`,
  `integrableOn_levyDensity_smul_exp_Ioi`, and `bromwichLevyIntegral_eq_levyDensity`.
* `main.tex` (Appendix A.3, lines 781–793):
  `besselI_int_nonneg`, `hasSum_besselI_mul_zpow`, `hasSum_real_besselI_mul_zpow`,
  `hasSum_besselI_int`, `hasSum_besselI_mul_besselI`, and `hasSum_real_besselI_mul_besselI`.
-/

public section

open Filter MeasureTheory Set
open scoped Interval Nat Real Topology

namespace Papers.arxiv_2207_14110

/-! ### Part 1: Stable Lévy Density and Bromwich Contour Integral -/

/-- Stable Lévy subordinator density $f_{t,\alpha}(\lambda) = \eta_{2\alpha}(t, \lambda)$ for
$0 < \alpha < 1$, $t > 0$, and $\lambda \in \mathbb{R}$, extended by $0$ for $t \le 0$. -/
noncomputable def levyDensity (α t lam : ℝ) : ℝ :=
  ProbabilityTheory.stableSubDensity (2 * α) t lam

/-- Definitional unfolding of `levyDensity`. -/
lemma levyDensity_def (α t lam : ℝ) :
    levyDensity α t lam = ProbabilityTheory.stableSubDensity (2 * α) t lam := by rfl

/-- Bromwich vertical-line contour integral
$$\frac{1}{2\pi\mathrm{i}} \int_{\sigma - \mathrm{i}\infty}^{\sigma + \mathrm{i}\infty}
  \mathrm{e}^{z \lambda - t z^\alpha}\,\mathrm{d}z$$
parameterized along $z = \sigma + \mathrm{i} y$ ($y \in \mathbb{R}$), where $\mathrm{d}z =
\mathrm{i}\,\mathrm{d}y$ cancels the factor $\mathrm{i}$ in $(2\pi\mathrm{i})^{-1}$ to
$(2\pi)^{-1}$. -/
noncomputable def bromwichLevyIntegral (α t σ lam : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ,
    Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (lam : ℂ) -
      (t : ℂ) * ((σ : ℂ) + (y : ℂ) * Complex.I) ^ (α : ℂ))

/-- Definitional unfolding of `bromwichLevyIntegral`. -/
lemma bromwichLevyIntegral_def (α t σ lam : ℝ) :
    bromwichLevyIntegral α t σ lam = (2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ,
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (lam : ℂ) -
        (t : ℂ) * ((σ : ℂ) + (y : ℂ) * Complex.I) ^ (α : ℂ)) := by rfl

/-- Nonnegativity of the stable Lévy density $f_{t,\alpha}(\lambda) \ge 0$. -/
theorem levyDensity_nonneg (α t lam : ℝ) : 0 ≤ levyDensity α t lam := by
  rw [levyDensity_def]
  exact ProbabilityTheory.stableSubDensity_nonneg (2 * α) t lam

/-- Vanishing of the stable Lévy density for $\lambda \le 0$ when $0 < \alpha < 1$. -/
theorem levyDensity_of_nonpos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (t : ℝ) {lam : ℝ}
    (hlam : lam ≤ 0) : levyDensity α t lam = 0 := by
  rw [levyDensity_def]
  exact ProbabilityTheory.stableSubDensity_of_nonpos_right (by linarith) (by linarith) t hlam

/-- Strict positivity characterization $0 < f_{t,\alpha}(\lambda) \iff 0 < \lambda$ for
$0 < \alpha < 1$ and $t > 0$. -/
theorem levyDensity_pos_iff {α t lam : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (ht : 0 < t) :
    0 < levyDensity α t lam ↔ 0 < lam := by
  rw [levyDensity_def]
  exact ProbabilityTheory.stableSubDensity_pos_iff (by linarith) (by linarith) ht

/-- Continuity of $\lambda \mapsto f_{t,\alpha}(\lambda)$ on $\mathbb{R}$. -/
theorem continuous_levyDensity (α t : ℝ) : Continuous (levyDensity α t) := by
  rw [show levyDensity α t = ProbabilityTheory.stableSubDensity (2 * α) t from
    funext (levyDensity_def α t)]
  exact ProbabilityTheory.continuous_stableSubDensity (2 * α) t

/-- Measurability of $\lambda \mapsto f_{t,\alpha}(\lambda)$ on $\mathbb{R}$. -/
theorem measurable_levyDensity (α t : ℝ) : Measurable (levyDensity α t) :=
  (continuous_levyDensity α t).measurable

/-- Global integrability of $\lambda \mapsto f_{t,\alpha}(\lambda)$ on $\mathbb{R}$. -/
theorem integrable_levyDensity (α t : ℝ) : Integrable (levyDensity α t) := by
  rw [show levyDensity α t = ProbabilityTheory.stableSubDensity (2 * α) t from
    funext (levyDensity_def α t)]
  exact ProbabilityTheory.integrable_stableSubDensity (2 * α) t

/-- Integrability of $\lambda \mapsto f_{t,\alpha}(\lambda)$ on $(0, \infty)$. -/
theorem integrableOn_levyDensity (α t : ℝ) : IntegrableOn (levyDensity α t) (Set.Ioi 0) :=
  (integrable_levyDensity α t).integrableOn

/-- Total probability mass $\int_0^\infty f_{t,\alpha}(\lambda)\,\mathrm{d}\lambda = 1$ for
$0 < \alpha < 1$ and $t > 0$. -/
theorem integral_levyDensity_Ioi {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (ht : 0 < t) :
    ∫ lam in Set.Ioi 0, levyDensity α t lam = 1 := by
  simp_rw [levyDensity_def]
  exact ProbabilityTheory.setIntegral_stableSubDensity_Ioi (by linarith) (by linarith) ht

/-- Real Laplace transform $\int_0^\infty \mathrm{e}^{-\lambda a} f_{t,\alpha}(\lambda)\,
\mathrm{d}\lambda = \mathrm{e}^{-t a^\alpha}$ for $0 < \alpha < 1$, $t > 0$, and $a \ge 0$. -/
theorem laplace_levyDensity {α t a : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (ht : 0 < t) (ha : 0 ≤ a) :
    ∫ lam in Set.Ioi 0, Real.exp (-(lam * a)) * levyDensity α t lam =
      Real.exp (-(t * a ^ α)) := by
  have h := ProbabilityTheory.laplace_stableSubDensity (α := 2 * α) (t := t) (u := a)
    (by linarith) (by linarith) ht ha
  rw [show (2 * α) / 2 = α by ring] at h
  refine (setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_).trans h
  rw [levyDensity_def, mul_comm lam a]

/-- Convolution semigroup property $\int_{\mathbb{R}} f_{t_1,\alpha}(s) f_{t_2,\alpha}(u - s)\,
\mathrm{d}s = f_{t_1 + t_2,\alpha}(u)$ for $0 < \alpha < 1$ and $t_1, t_2 > 0$. -/
theorem levyDensity_convolution {α t₁ t₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (u : ℝ) :
    ∫ s : ℝ, levyDensity α t₁ s * levyDensity α t₂ (u - s) = levyDensity α (t₁ + t₂) u := by
  simp_rw [levyDensity_def]
  exact ProbabilityTheory.stableSubDensity_convolution (by linarith) (by linarith) ht₁ ht₂ u

private lemma cos_pi_mul_div_two_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 < Real.cos (π * α / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

private lemma re_cpow_ge_im {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {z : ℂ} (hz : 0 ≤ z.re) :
    Real.cos (π * α / 2) * |z.im| ^ α ≤ (z ^ (α : ℂ)).re := by
  have hcos : 0 < Real.cos (π * α / 2) := cos_pi_mul_div_two_pos hα₀ hα₁
  by_cases hz0 : z = 0
  · subst hz0
    simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα₀.ne'), Real.zero_rpow hα₀.ne']
  · have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have harg_le : |z.arg| ≤ π / 2 := by
      by_contra hgt
      push Not at hgt
      have hcos_neg : Real.cos |z.arg| < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Complex.abs_arg_le_pi z])
      rw [Real.cos_abs] at hcos_neg
      have hre : z.re < 0 := by
        rw [← Complex.norm_mul_cos_arg z]
        exact mul_neg_of_pos_of_neg hnorm hcos_neg
      linarith
    have hcos_ge : Real.cos (π * α / 2) ≤ Real.cos (α * z.arg) := by
      rw [← Real.cos_abs (α * z.arg), abs_mul, abs_of_pos hα₀]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos]) (by nlinarith)
    have hre_cpow : Real.cos (π * α / 2) * ‖z‖ ^ α ≤ (z ^ (α : ℂ)).re := by
      rw [Complex.cpow_def_of_ne_zero hz0, Complex.exp_re]
      have hre_log : (Complex.log z * (α : ℂ)).re = Real.log ‖z‖ * α := by
        rw [Complex.mul_re, Complex.log_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero]
      have him_log : (Complex.log z * (α : ℂ)).im = α * z.arg := by
        rw [Complex.mul_im, Complex.log_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          zero_add, mul_comm]
      rw [hre_log, him_log, ← Real.rpow_def_of_pos hnorm, mul_comm (‖z‖ ^ α)]
      exact mul_le_mul_of_nonneg_right hcos_ge (Real.rpow_nonneg hnorm.le α)
    have him : |z.im| ^ α ≤ ‖z‖ ^ α :=
      Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_im_le_norm z) hα₀.le
    exact (mul_le_mul_of_nonneg_left him hcos.le).trans hre_cpow

private lemma continuousAt_cpow_of_re_nonneg {α : ℝ} (hα₀ : 0 < α) {z₀ : ℂ} (hz₀ : 0 ≤ z₀.re) :
    ContinuousAt (fun z : ℂ ↦ z ^ (α : ℂ)) z₀ := by
  by_cases hz : z₀ = 0
  · subst hz
    rw [ContinuousAt, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα₀.ne')]
    have hlim : Tendsto (fun z : ℂ ↦ ‖z‖ ^ α) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun z : ℂ ↦ ‖z‖ ^ α) 0 :=
        (continuous_norm.continuousAt (x := (0 : ℂ))).rpow_const (Or.inr hα₀.le)
      simpa [Real.zero_rpow hα₀.ne'] using hc.tendsto
    refine squeeze_zero_norm (fun z ↦ ?_) hlim
    by_cases h0 : z = 0
    · subst h0
      simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα₀.ne'), Real.zero_rpow hα₀.ne']
    · rw [Complex.cpow_def_of_ne_zero h0, Complex.norm_exp]
      have hre : (Complex.log z * (α : ℂ)).re = Real.log ‖z‖ * α := by
        rw [Complex.mul_re, Complex.log_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero]
      rw [hre, ← Real.rpow_def_of_pos (norm_pos_iff.mpr h0)]
  · have hslit : z₀ ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      rcases hz₀.eq_or_lt with hre0 | hpos
      · right; intro him0; exact hz (Complex.ext hre0.symm him0)
      · exact Or.inl hpos
    exact (differentiableAt_id.cpow_const hslit).continuousAt

/-- Right-half-plane complex Laplace transform of the stable Lévy density: for $0 < \alpha < 1$,
$t > 0$, and $\mathrm{Re}(z) \ge 0$,
$$\int_0^\infty f_{t,\alpha}(\lambda)\,\mathrm{e}^{-\lambda z}\,\mathrm{d}\lambda =
  \mathrm{e}^{-t z^\alpha}.$$ -/
theorem complex_laplace_levyDensity {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (ht : 0 < t)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ∫ lam in Set.Ioi 0, (levyDensity α t lam : ℂ) * Complex.exp (-((lam : ℂ) * z)) =
      Complex.exp (-((t : ℂ) * z ^ (α : ℂ))) := by
  let L : ℂ → ℂ := fun w ↦
    ∫ lam in Set.Ioi 0, (levyDensity α t lam : ℂ) * Complex.exp (-((lam : ℂ) * w))
  let R : ℂ → ℂ := fun w ↦ Complex.exp (-((t : ℂ) * w ^ (α : ℂ)))
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hL_int : ∀ {w : ℂ}, 0 ≤ w.re →
      IntegrableOn (fun lam : ℝ ↦ (levyDensity α t lam : ℂ) * Complex.exp (-((lam : ℂ) * w)))
        (Set.Ioi 0) := by
    intro w hw
    have hcont : Continuous
        (fun lam : ℝ ↦ (levyDensity α t lam : ℂ) * Complex.exp (-((lam : ℂ) * w))) :=
      (Complex.continuous_ofReal.comp (continuous_levyDensity α t)).mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const).neg)
    refine (integrableOn_levyDensity α t).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
    have hre : (-((lam : ℂ) * w)).re = -(lam * w.re) := by simp [Complex.mul_re]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (levyDensity_nonneg α t lam),
      Complex.norm_exp, hre]
    exact mul_le_of_le_one_right (levyDensity_nonneg α t lam)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam.le hw)))
  have hL_diff : DifferentiableOn ℂ L U := by
    intro w₀ hw₀
    change 0 < w₀.re at hw₀
    let δ : ℝ := w₀.re / 2
    have hδ : 0 < δ := half_pos hw₀
    let F : ℂ → ℝ → ℂ := fun w lam ↦
      (levyDensity α t lam : ℂ) * Complex.exp (-((lam : ℂ) * w))
    let F' : ℂ → ℝ → ℂ := fun w lam ↦
      (levyDensity α t lam : ℂ) * (-((lam : ℂ)) * Complex.exp (-((lam : ℂ) * w)))
    have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) (volume.restrict (Set.Ioi 0)) :=
      Eventually.of_forall fun w ↦ Continuous.aestronglyMeasurable <| by
        dsimp only [F]
        exact (Complex.continuous_ofReal.comp (continuous_levyDensity α t)).mul
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const).neg)
    have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (Set.Ioi 0)) :=
      Continuous.aestronglyMeasurable <| by
        dsimp only [F']
        exact (Complex.continuous_ofReal.comp (continuous_levyDensity α t)).mul
          (Complex.continuous_ofReal.neg.mul
            (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const).neg))
    have h_bound : ∀ᵐ lam ∂volume.restrict (Set.Ioi 0), ∀ w ∈ Metric.ball w₀ δ,
        ‖F' w lam‖ ≤ δ⁻¹ * levyDensity α t lam := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam w hw
      have hw_re : δ < w.re := by
        rw [Metric.mem_ball, dist_eq_norm] at hw
        have hre_abs : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
          simpa only [Complex.sub_re] using Complex.abs_re_le_norm (w - w₀)
        have : w₀.re - w.re ≤ |w.re - w₀.re| := by
          rw [abs_sub_comm]; exact le_abs_self _
        dsimp only [δ] at hre_abs hw ⊢
        linarith
      have hre : (-((lam : ℂ) * w)).re = -(lam * w.re) := by simp [Complex.mul_re]
      have hlam_pos : 0 < lam := hlam
      have h_exp : lam * Real.exp (-(lam * w.re)) ≤ δ⁻¹ := by
        have h1 : δ * lam ≤ Real.exp (δ * lam) := by linarith [Real.add_one_le_exp (δ * lam)]
        have h2 : Real.exp (-(lam * w.re)) ≤ Real.exp (-(δ * lam)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        calc lam * Real.exp (-(lam * w.re))
            ≤ lam * Real.exp (-(δ * lam)) := mul_le_mul_of_nonneg_left h2 hlam_pos.le
          _ = (δ * lam) * Real.exp (-(δ * lam)) * δ⁻¹ := by field_simp [hδ.ne']
          _ ≤ Real.exp (δ * lam) * Real.exp (-(δ * lam)) * δ⁻¹ := by gcongr
          _ = δ⁻¹ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      dsimp only [F']
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (levyDensity_nonneg α t lam), Real.norm_of_nonneg hlam_pos.le,
        Complex.norm_exp, hre]
      calc levyDensity α t lam * (lam * Real.exp (-(lam * w.re)))
          ≤ levyDensity α t lam * δ⁻¹ :=
            mul_le_mul_of_nonneg_left h_exp (levyDensity_nonneg α t lam)
        _ = δ⁻¹ * levyDensity α t lam := mul_comm _ _
    have h_diff : ∀ᵐ lam ∂volume.restrict (Set.Ioi 0), ∀ w ∈ Metric.ball w₀ δ,
        HasDerivAt (F · lam) (F' w lam) w := by
      filter_upwards with lam w _
      dsimp only [F, F']
      have h1 : HasDerivAt (fun x : ℂ ↦ -((lam : ℂ) * x)) (-(lam : ℂ)) w :=
        ((hasDerivAt_id w).const_mul (lam : ℂ)).neg.congr_deriv (by ring)
      exact (h1.cexp.const_mul (levyDensity α t lam : ℂ)).congr_deriv (by ring)
    have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds w₀ hδ) hF_meas (hL_int hw₀.le) hF'_meas h_bound
      ((integrableOn_levyDensity α t).const_mul δ⁻¹) h_diff).2
    exact hderiv.differentiableAt.differentiableWithinAt
  have hR_diff : DifferentiableOn ℂ R U := by
    intro w hw
    have hslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
    exact ((differentiableAt_id.cpow_const hslit).const_mul (t : ℂ)).neg.cexp.differentiableWithinAt
  have hL_ana : AnalyticOnNhd ℂ L U := hL_diff.analyticOnNhd hU_open
  have hR_ana : AnalyticOnNhd ℂ R U := hR_diff.analyticOnNhd hU_open
  have h_real : ∀ a : ℝ, 0 < a → L (a : ℂ) = R (a : ℂ) := by
    intro a ha
    have hlap := laplace_levyDensity hα₀ hα₁ ht ha.le
    let g : ℝ → ℝ := fun lam ↦ Real.exp (-(lam * a)) * levyDensity α t lam
    have hg_int : IntegrableOn g (Set.Ioi 0) := by
      have hcont : Continuous g :=
        (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).mul
          (continuous_levyDensity α t)
      refine (integrableOn_levyDensity α t).mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (levyDensity_nonneg α t lam)]
      exact mul_le_of_le_one_left (levyDensity_nonneg α t lam)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam.le ha.le)))
    have hcomm := Complex.ofRealCLM.integral_comp_comm hg_int
    have hlhs : L (a : ℂ) = ((∫ lam in Set.Ioi 0, g lam : ℝ) : ℂ) := by
      refine (setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_).trans hcomm
      dsimp only [g, Complex.ofRealCLM_apply]
      rw [mul_comm (Real.exp (-(lam * a))) (levyDensity α t lam), Complex.ofReal_mul,
        Complex.ofReal_exp]
      push_cast; ring
    have hrhs : R (a : ℂ) = ((Real.exp (-(t * a ^ α)) : ℝ) : ℂ) := by
      dsimp only [R]
      rw [← Complex.ofReal_cpow ha.le, Complex.ofReal_exp]
      push_cast; rfl
    rw [hlhs, hrhs, hlap]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), L w = R w := by
    let seq : ℕ → ℂ := fun n ↦ ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
    have hseq_ne : ∀ n : ℕ, seq n ≠ 1 := by
      intro n h
      have hre := congrArg Complex.re h
      simp only [seq, Complex.ofReal_re, Complex.one_re] at hre
      have hinv : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa only [add_zero, one_div] using
        (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    have hseq_tend_C : Tendsto seq atTop (𝓝 (1 : ℂ)) := by
      simpa only [seq, Function.comp_def, Complex.ofReal_one] using
        (Complex.continuous_ofReal.tendsto 1).comp h0
    have hseq_tend : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend_C
        (Eventually.of_forall hseq_ne)
    exact hseq_tend.frequently
      (Frequently.of_forall fun n : ℕ ↦ h_real (1 + ((n : ℝ) + 1)⁻¹) (by positivity))
  have heqOn : EqOn L R U :=
    hL_ana.eqOn_of_preconnected_of_frequently_eq hR_ana
      (convex_halfSpace_re_gt 0).isPreconnected (by simp [U]) hfreq
  let seq : ℕ → ℂ := fun n ↦ z + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
  have hseq_mem : ∀ n : ℕ, seq n ∈ U := by
    intro n
    change 0 < (seq n).re
    have hinv : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    simp only [seq, Complex.add_re, Complex.ofReal_re]
    linarith
  have hseq_tend : Tendsto seq atTop (𝓝 z) := by
    simpa [seq, one_div] using tendsto_const_nhds.add
      ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
  have hL_lim : Tendsto (fun n : ℕ ↦ L (seq n)) atTop (𝓝 (L z)) := by
    refine tendsto_integral_of_dominated_convergence (levyDensity α t)
      (fun n ↦ Continuous.aestronglyMeasurable <|
        (Complex.continuous_ofReal.comp (continuous_levyDensity α t)).mul
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const).neg))
      (integrableOn_levyDensity α t)
      (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
      have hre : (-((lam : ℂ) * seq n)).re = -(lam * (seq n).re) := by simp [Complex.mul_re]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (levyDensity_nonneg α t lam),
        Complex.norm_exp, hre]
      exact mul_le_of_le_one_right (levyDensity_nonneg α t lam)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam.le (hseq_mem n).le)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam _
      exact tendsto_const_nhds.mul
        ((Complex.continuous_exp.continuousAt.tendsto).comp
          (tendsto_const_nhds.mul hseq_tend).neg)
  have hR_lim : Tendsto (fun n : ℕ ↦ R (seq n)) atTop (𝓝 (R z)) :=
    ((Complex.continuous_exp.continuousAt.tendsto).comp
      ((tendsto_const_nhds.mul
        ((continuousAt_cpow_of_re_nonneg hα₀ hz).tendsto.comp hseq_tend)).neg))
  have hL_eq_R : ∀ n : ℕ, L (seq n) = R (seq n) := fun n ↦ heqOn (hseq_mem n)
  exact tendsto_nhds_unique hL_lim (hR_lim.congr fun n ↦ (hL_eq_R n).symm)

/-- Phillips subordination integrability in a real Banach algebra: if
$\|\exp(\lambda a)\| \le M$ for all $\lambda \ge 0$, then
$\lambda \mapsto f_{t,\alpha}(\lambda) \exp(\lambda a)$ is Bochner integrable on $(0, \infty)$. -/
theorem integrableOn_levyDensity_smul_exp_Ioi {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {α t M : ℝ} (_hα₀ : 0 < α) (_hα₁ : α < 1) (a : A)
    (hbd : ∀ lam : ℝ, 0 ≤ lam → ‖NormedSpace.exp (lam • a)‖ ≤ M) :
    IntegrableOn (fun lam : ℝ ↦ levyDensity α t lam • NormedSpace.exp (lam • a)) (Set.Ioi 0) := by
  have hexp_cont : Continuous (fun lam : ℝ ↦ NormedSpace.exp (lam • a)) :=
    (continuous_iff_continuousAt.mpr fun x ↦
      (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt).comp
      (continuous_id.smul continuous_const)
  have hmeas : AEStronglyMeasurable
      (fun lam : ℝ ↦ levyDensity α t lam • NormedSpace.exp (lam • a))
      (volume.restrict (Set.Ioi 0)) :=
    ((continuous_levyDensity α t).smul hexp_cont).aestronglyMeasurable
  refine ((integrableOn_levyDensity α t).mul_const M).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
  rw [norm_smul, Real.norm_of_nonneg (levyDensity_nonneg α t lam)]
  exact mul_le_mul_of_nonneg_left (hbd lam hlam.le) (levyDensity_nonneg α t lam)

private lemma cpow_sgn_ofReal_pos_mul_I {r α sgn : ℝ} (hr : 0 < r)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    (((sgn * r : ℝ) : ℂ) * Complex.I) ^ (α : ℂ) =
      ((r ^ α * Real.cos (π * α / 2) : ℝ) : ℂ) +
        ((sgn * (r ^ α * Real.sin (π * α / 2)) : ℝ) : ℂ) * Complex.I := by
  let w : ℂ := (Real.log r : ℂ) + ((sgn * (π / 2) : ℝ) : ℂ) * Complex.I
  have hexp_w : Complex.exp w = ((sgn * r : ℝ) : ℂ) * Complex.I := by
    dsimp only [w]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
    rcases hsgn with rfl | rfl
    · simp [Complex.exp_pi_div_two_mul_I]
    · rw [neg_one_mul, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
      push_cast; ring
  have hlog_w : Complex.log (((sgn * r : ℝ) : ℂ) * Complex.I) = w := by
    rw [← hexp_w, Complex.log_exp]
    · rcases hsgn with rfl | rfl <;> simp [w] <;> linarith [Real.pi_pos]
    · rcases hsgn with rfl | rfl <;> simp [w] <;> linarith [Real.pi_pos]
  have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  have hne : ((sgn * r : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hsgn_ne hr.ne')) Complex.I_ne_zero
  rw [Complex.cpow_def_of_ne_zero hne, hlog_w]
  have hwα : w * (α : ℂ) =
      ((Real.log r * α : ℝ) : ℂ) + ((sgn * (π * α / 2) : ℝ) : ℂ) * Complex.I := by
    dsimp only [w]; push_cast; ring
  rw [hwα, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr,
    Complex.exp_mul_I]
  rcases hsgn with rfl | rfl
  · simp only [one_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  · simp only [neg_one_mul, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring

private lemma charFun_stableSubMeasure_two_mul_eq {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 ≤ t) (u : ℝ) :
    charFun (ProbabilityTheory.stableSubMeasure (2 * α) t) u =
      Complex.exp (-((t : ℂ) * (-(u : ℂ) * Complex.I) ^ (α : ℂ))) := by
  have h2α₀ : 0 < 2 * α := by positivity
  have h2α₂ : 2 * α < 2 := by linarith
  have hhalf : 2 * α / 2 = α := by ring
  rw [ProbabilityTheory.stableSubMeasure_def,
    TauCeti.Probability.charFun_stableMeasure ⟨by linarith, by linarith⟩ (by simp) _ _ u,
    TauCeti.Probability.stableCharacteristicExponent_add_location_eq_s1_of_ne_one
      (by linarith) (by linarith),
    ProbabilityTheory.stableS1Location_stableSub h2α₂, hhalf]
  have hrpow := ProbabilityTheory.stableSubScale_rpow h2α₀ h2α₂ ht
  rw [hhalf] at hrpow
  have habs : |(ProbabilityTheory.stableSubScale (2 * α) t : ℝ) * u| ^ α =
      t * Real.cos (π * α / 2) * |u| ^ α := by
    rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _),
      Real.mul_rpow (NNReal.coe_nonneg _) (abs_nonneg u), hrpow]
  rw [habs]
  have hcos_ne : Real.cos (π * α / 2) ≠ 0 := (cos_pi_mul_div_two_pos hα₀ hα₁).ne'
  have htan : Real.cos (π * α / 2) * Real.tan (π * α / 2) = Real.sin (π * α / 2) := by
    rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos_ne]
  congr 1
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hv : 0 < -u := neg_pos.mpr hu
    have heq : -(u : ℂ) * Complex.I = (((1 * (-u) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [Real.sign_of_neg hu, abs_of_neg hu, heq, cpow_sgn_ofReal_pos_mul_I hv (Or.inl rfl)]
    simp only [zero_mul, zero_add, one_mul]
    have htrig : (-1 : ℝ) * (t * Real.cos (π * α / 2) * (-u) ^ α) * Real.tan (π * α / 2) =
        -(t * (-u) ^ α * Real.sin (π * α / 2)) := by
      calc (-1 : ℝ) * (t * Real.cos (π * α / 2) * (-u) ^ α) * Real.tan (π * α / 2)
          = -(t * (-u) ^ α * (Real.cos (π * α / 2) * Real.tan (π * α / 2))) := by ring
        _ = -(t * (-u) ^ α * Real.sin (π * α / 2)) := by rw [htan]
    rw [htrig]; push_cast; ring
  · simp [Real.zero_rpow hα₀.ne', Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα₀.ne')]
  · have heq : -(u : ℂ) * Complex.I = ((((-1) * u : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [Real.sign_of_pos hu, abs_of_pos hu, heq, cpow_sgn_ofReal_pos_mul_I hu (Or.inr rfl)]
    simp only [zero_mul, zero_add, one_mul]
    have htrig : t * Real.cos (π * α / 2) * u ^ α * Real.tan (π * α / 2) =
        t * u ^ α * Real.sin (π * α / 2) := by
      calc t * Real.cos (π * α / 2) * u ^ α * Real.tan (π * α / 2)
          = t * u ^ α * (Real.cos (π * α / 2) * Real.tan (π * α / 2)) := by ring
        _ = t * u ^ α * Real.sin (π * α / 2) := by rw [htan]
    rw [htrig]; push_cast; ring

private lemma ofReal_levyDensity_eq_fourier {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 < t) (lam : ℝ) :
    (levyDensity α t lam : ℂ) =
      (2 * (π : ℂ))⁻¹ * ∫ y : ℝ,
        Complex.exp (((y : ℂ) * Complex.I) * (lam : ℂ) -
          (t : ℂ) * ((y : ℂ) * Complex.I) ^ (α : ℂ)) := by
  rw [levyDensity_def]
  let μ : Measure ℝ := ProbabilityTheory.stableSubMeasure (2 * α) t
  have h2α₀ : 0 < 2 * α := by positivity
  have h2α₂ : 2 * α < 2 := by linarith
  let _ : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_stableSubMeasure h2α₀ h2α₂ t
  let g : ℝ → ℂ := fun u ↦ Complex.exp (-((u : ℂ) * (lam : ℂ) * Complex.I)) * charFun μ u
  have hpdf : ProbabilityTheory.stableSubDensity (2 * α) t lam =
      (2 * π)⁻¹ * (∫ u : ℝ, g u).re := by
    rw [ProbabilityTheory.stableSubDensity_def, ite_eq_left ht,
      TauCeti.Probability.stablePDFReal_def, Measure.charFunDensity_def,
      ← ProbabilityTheory.stableSubMeasure_def]
  have hint_char : Integrable (charFun μ) :=
    TauCeti.Probability.integrable_charFun_stableMeasure _ _
      (ProbabilityTheory.stableSubScale_pos h2α₀ h2α₂ ht) _
  have hint_g : Integrable g :=
    (Measure.integrable_cexp_mul_charFun_iff (μ := μ) lam).mpr hint_char
  have hg_conj : ∀ u : ℝ, g (-u) = starRingEnd ℂ (g u) := by
    intro u
    dsimp only [g]
    rw [map_mul, charFun_neg, ← Complex.exp_conj]
    congr 2; simp
  have him_zero : (∫ u : ℝ, g u).im = 0 := by
    have him_int : (∫ u : ℝ, g u).im = ∫ u : ℝ, (g u).im := (integral_im hint_g).symm
    have hneg : (∫ u : ℝ, (g u).im) = -(∫ u : ℝ, (g u).im) := by
      calc (∫ u : ℝ, (g u).im)
          = ∫ u : ℝ, (g (-u)).im := by
              simpa using (Measure.integral_comp_mul_left (fun u ↦ (g u).im) (-1)).symm
        _ = ∫ u : ℝ, -(g u).im := integral_congr_ae (ae_of_all _ fun u ↦ by
              dsimp only; rw [hg_conj u, Complex.conj_im])
        _ = -(∫ u : ℝ, (g u).im) := integral_neg _
    linarith
  have hcomplex : (ProbabilityTheory.stableSubDensity (2 * α) t lam : ℂ) =
      (2 * (π : ℂ))⁻¹ * ∫ u : ℝ, g u := by
    rw [hpdf, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    exact Complex.ext rfl him_zero.symm
  have hcomp_neg : (∫ u : ℝ, g (-u)) = ∫ u : ℝ, g u := by
    simpa using Measure.integral_comp_mul_left g (-1)
  rw [hcomplex, ← hcomp_neg]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [g, μ]
  rw [charFun_stableSubMeasure_two_mul_eq hα₀ hα₁ ht.le (-y), ← Complex.exp_add]
  congr 1; push_cast; ring_nf

private lemma norm_bromwichIntegrand_le {α t lam x y : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 < t) (hx : 0 ≤ x) :
    ‖Complex.exp (((x : ℂ) + (y : ℂ) * Complex.I) * (lam : ℂ) -
        (t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (α : ℂ))‖ ≤
      Real.exp (x * lam) * Real.exp (-(t * Real.cos (π * α / 2)) * |y| ^ α) := by
  rw [Complex.norm_exp]
  have hre : (((x : ℂ) + (y : ℂ) * Complex.I) * (lam : ℂ) -
      (t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (α : ℂ)).re =
      x * lam - t * (((x : ℂ) + (y : ℂ) * Complex.I) ^ (α : ℂ)).re := by
    simp [Complex.mul_re]
  have hge := re_cpow_ge_im hα₀ hα₁ (z := (x : ℂ) + (y : ℂ) * Complex.I) (by simpa using hx)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at hge
  rw [hre, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma integrable_exp_neg_const_mul_abs_rpow {α c : ℝ} (hα₀ : 0 < α) (hc : 0 < c) :
    Integrable fun y : ℝ ↦ Real.exp (-c * |y| ^ α) := by
  have h0 := (TauCeti.integrable_abs_rpow_mul_exp_neg_abs_rpow_iff hα₀ (q := 0)).mpr (by norm_num)
  simp only [Real.rpow_zero, one_mul] at h0
  let a : ℝ := c ^ (1 / α)
  have ha : 0 < a := Real.rpow_pos_of_pos hc _
  refine (h0.comp_mul_left' ha.ne').congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [abs_mul, abs_of_pos ha, Real.mul_rpow ha.le (abs_nonneg y), ← Real.rpow_mul hc.le,
    one_div_mul_cancel hα₀.ne', Real.rpow_one, neg_mul]

private lemma integrable_bromwich_line {α t x lam : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 < t) (hx : 0 ≤ x) :
    Integrable fun y : ℝ ↦
      Complex.exp (((x : ℂ) + (y : ℂ) * Complex.I) * (lam : ℂ) -
        (t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (α : ℂ)) := by
  let c : ℝ := t * Real.cos (π * α / 2)
  have hc : 0 < c := mul_pos ht (cos_pi_mul_div_two_pos hα₀ hα₁)
  refine ((integrable_exp_neg_const_mul_abs_rpow hα₀ hc).const_mul (Real.exp (x * lam))).mono'
    ?_ (ae_of_all _ fun y ↦ norm_bromwichIntegrand_le hα₀ hα₁ ht hx)
  refine Continuous.aestronglyMeasurable ?_
  refine Complex.continuous_exp.comp (Continuous.sub (by fun_prop) (continuous_const.mul ?_))
  rw [continuous_iff_continuousAt]
  intro y
  exact (continuousAt_cpow_of_re_nonneg hα₀ (by simpa using hx)).comp
    (Continuous.continuousAt (by fun_prop))

/-- **Bromwich contour equivalence for the stable Lévy density**: for $0 < \alpha < 1$, $t > 0$,
$\sigma > 0$, and every $\lambda \in \mathbb{R}$,
$$\frac{1}{2\pi\mathrm{i}} \int_{\sigma - \mathrm{i}\infty}^{\sigma + \mathrm{i}\infty}
  \mathrm{e}^{z\lambda - t z^\alpha}\,\mathrm{d}z = f_{t,\alpha}(\lambda).$$ -/
theorem bromwichLevyIntegral_eq_levyDensity {α t σ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 < t) (hσ : 0 < σ) (lam : ℝ) :
    bromwichLevyIntegral α t σ lam = (levyDensity α t lam : ℂ) := by
  let S : ℂ → ℂ := fun z ↦ Complex.exp (z * (lam : ℂ) - (t : ℂ) * z ^ (α : ℂ))
  let c : ℝ := t * Real.cos (π * α / 2)
  have hc : 0 < c := mul_pos ht (cos_pi_mul_div_two_pos hα₀ hα₁)
  have hS_diff : DifferentiableOn ℂ S {z : ℂ | 0 < z.re} := fun z hz ↦
    ((differentiableAt_id.mul_const _).sub
      ((differentiableAt_id.cpow_const
        (Complex.mem_slitPlane_iff.mpr (Or.inl hz))).const_mul _)).cexp.differentiableWithinAt
  have h_shift_pos : ∀ ε : ℝ, 0 < ε → ε ≤ σ →
      (∫ y : ℝ, S ((ε : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y : ℝ, S ((σ : ℂ) + (y : ℂ) * Complex.I) := by
    intro ε hε hεσ
    have hrect : ∀ R : ℝ,
        Complex.I * (∫ y in -R..R, S ((σ : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in -R..R, S ((ε : ℂ) + (y : ℂ) * Complex.I)) =
        (∫ x in ε..σ, S ((x : ℂ) + (R : ℂ) * Complex.I)) -
          (∫ x in ε..σ, S ((x : ℂ) + (-R : ℝ) * Complex.I)) := by
      intro R
      have hsub : [[(⟨ε, -R⟩ : ℂ).re, (⟨σ, R⟩ : ℂ).re]] ×ℂ
          [[(⟨ε, -R⟩ : ℂ).im, (⟨σ, R⟩ : ℂ).im]] ⊆ {z : ℂ | 0 < z.re} := by
        intro z hz
        rw [Complex.mem_reProdIm] at hz
        simp only [uIcc_of_le hεσ] at hz
        exact hε.trans_le hz.1.1
      have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn S
        ⟨ε, -R⟩ ⟨σ, R⟩ (hS_diff.mono hsub)
      simp only [smul_eq_mul, Complex.ofReal_neg] at h0 ⊢
      linear_combination h0
    have hedge : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        Tendsto (fun R : ℝ ↦ ∫ x in ε..σ, S ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I))
          atTop (𝓝 0) := by
      intro sgn hsgn
      have hlim : Tendsto (fun R : ℝ ↦
          (σ - ε) * (Real.exp (σ * |lam|) * Real.exp (-c * R ^ α))) atTop (𝓝 0) := by
        have hbot : Tendsto (fun R : ℝ ↦ -c * R ^ α) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) (tendsto_rpow_atTop hα₀)
        simpa using (tendsto_const_nhds (x := σ - ε)).mul
          ((tendsto_const_nhds (x := Real.exp (σ * |lam|))).mul
            (Real.tendsto_exp_atBot.comp hbot))
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := ε) (b := σ)
        (C := Real.exp (σ * |lam|) * Real.exp (-c * R ^ α))
        (f := fun x : ℝ ↦ S ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)) (fun x hx ↦ ?_)
      · rwa [abs_of_nonneg (sub_nonneg.mpr hεσ), mul_comm _ (σ - ε)] at hbd
      · rw [Set.uIoc_of_le hεσ] at hx
        have hnb := norm_bromwichIntegrand_le hα₀ hα₁ ht (hε.le.trans hx.1.le) (lam := lam)
          (y := sgn * R)
        have hxlam : x * lam ≤ σ * |lam| := by
          calc x * lam ≤ |x * lam| := le_abs_self _
            _ = |x| * |lam| := abs_mul _ _
            _ = x * |lam| := by rw [abs_of_nonneg (hε.le.trans hx.1.le)]
            _ ≤ σ * |lam| := mul_le_mul_of_nonneg_right hx.2 (abs_nonneg lam)
        have habs : |sgn * R| = R := by
          rcases hsgn with rfl | rfl <;> simp [abs_of_nonneg hR]
        rw [habs] at hnb
        refine hnb.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxlam)
          (Real.exp_pos _).le)
    have hL : Tendsto (fun R : ℝ ↦
        Complex.I * (∫ y in -R..R, S ((σ : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in -R..R, S ((ε : ℂ) + (y : ℂ) * Complex.I)))
        atTop (𝓝 (Complex.I * (∫ y : ℝ, S ((σ : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y : ℝ, S ((ε : ℂ) + (y : ℂ) * Complex.I)))) :=
      ((intervalIntegral_tendsto_integral (integrable_bromwich_line hα₀ hα₁ ht hσ.le)
        tendsto_neg_atTop_atBot tendsto_id).const_mul Complex.I).sub
        ((intervalIntegral_tendsto_integral (integrable_bromwich_line hα₀ hα₁ ht hε.le)
          tendsto_neg_atTop_atBot tendsto_id).const_mul Complex.I)
    have hR : Tendsto (fun R : ℝ ↦
        (∫ x in ε..σ, S ((x : ℂ) + (R : ℂ) * Complex.I)) -
          (∫ x in ε..σ, S ((x : ℂ) + (-R : ℝ) * Complex.I))) atTop (𝓝 0) := by
      have hp := hedge 1 (Or.inl rfl)
      have hn := hedge (-1) (Or.inr rfl)
      simp only [one_mul, neg_one_mul] at hp hn
      simpa using hp.sub hn
    have hdiff0 := tendsto_nhds_unique hL (hR.congr fun R ↦ (hrect R).symm)
    have hI_mul : Complex.I * ((∫ y : ℝ, S ((σ : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ y : ℝ, S ((ε : ℂ) + (y : ℂ) * Complex.I))) = 0 := by
      linear_combination hdiff0
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hI_mul).resolve_left Complex.I_ne_zero)).symm
  let seq : ℕ → ℝ := fun n ↦ σ / ((n : ℝ) + 1)
  have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n ↦ by dsimp only [seq]; positivity
  have hseq_le : ∀ n : ℕ, seq n ≤ σ := fun n ↦ by
    dsimp only [seq]
    exact div_le_self hσ.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hseq_tend : Tendsto seq atTop (𝓝 0) := by
    simpa [seq, div_eq_mul_inv] using
      (tendsto_const_nhds (x := σ)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have h_dct : Tendsto (fun n : ℕ ↦ ∫ y : ℝ, S ((seq n : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, S ((y : ℂ) * Complex.I))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y : ℝ ↦ Real.exp (σ * |lam|) * Real.exp (-c * |y| ^ α))
      (fun n ↦ (integrable_bromwich_line hα₀ hα₁ ht (hseq_pos n).le).aestronglyMeasurable)
      ((integrable_exp_neg_const_mul_abs_rpow hα₀ hc).const_mul (Real.exp (σ * |lam|)))
      (fun n ↦ ae_of_all _ fun y ↦ ?_)
      (ae_of_all _ fun y ↦ ?_)
    · have hnb := norm_bromwichIntegrand_le hα₀ hα₁ ht (hseq_pos n).le (lam := lam) (y := y)
      have hxlam : seq n * lam ≤ σ * |lam| := by
        calc seq n * lam ≤ |seq n * lam| := le_abs_self _
          _ = |seq n| * |lam| := abs_mul _ _
          _ = seq n * |lam| := by rw [abs_of_pos (hseq_pos n)]
          _ ≤ σ * |lam| := mul_le_mul_of_nonneg_right (hseq_le n) (abs_nonneg lam)
      exact hnb.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxlam) (Real.exp_pos _).le)
    · have hpt : Tendsto (fun n : ℕ ↦ (seq n : ℂ) + (y : ℂ) * Complex.I)
          atTop (𝓝 ((y : ℂ) * Complex.I)) := by
        simpa using ((Complex.continuous_ofReal.tendsto 0).comp hseq_tend).add tendsto_const_nhds
      have hcp : Tendsto (fun n : ℕ ↦ ((seq n : ℂ) + (y : ℂ) * Complex.I) ^ (α : ℂ))
          atTop (𝓝 (((y : ℂ) * Complex.I) ^ (α : ℂ))) :=
        (continuousAt_cpow_of_re_nonneg hα₀ (by simp)).tendsto.comp hpt
      exact (Complex.continuous_exp.continuousAt.tendsto).comp
        ((hpt.mul tendsto_const_nhds).sub (tendsto_const_nhds.mul hcp))
  have h_const : (fun n : ℕ ↦ ∫ y : ℝ, S ((seq n : ℂ) + (y : ℂ) * Complex.I)) =
      fun _ ↦ ∫ y : ℝ, S ((σ : ℂ) + (y : ℂ) * Complex.I) :=
    funext fun n ↦ h_shift_pos (seq n) (hseq_pos n) (hseq_le n)
  rw [h_const] at h_dct
  have h_eq : (∫ y : ℝ, S ((σ : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ, S ((y : ℂ) * Complex.I) :=
    tendsto_nhds_unique tendsto_const_nhds h_dct
  rw [bromwichLevyIntegral_def]
  change (2 * (π : ℂ))⁻¹ * ∫ y : ℝ, S ((σ : ℂ) + (y : ℂ) * Complex.I) = _
  rw [h_eq, ofReal_levyDensity_eq_fourier hα₀ hα₁ ht lam]

/-! ### Part 2: Modified Bessel `I_n` Identities -/

/-- Nonnegativity of integer-order modified Bessel functions $I_n(x) \ge 0$ for $n \in \mathbb{Z}$
and $x \ge 0$. -/
theorem besselI_int_nonneg (n : ℤ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.besselI (n : ℝ) x := by
  wlog! hn : 0 ≤ n
  · rw [← Real.besselI_neg_int n x]
    simpa [Int.cast_neg] using this (-n) hx (by omega)
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rw [Int.cast_natCast, ← (Real.hasSum_besselI_natCast m x).tsum_eq]
  exact tsum_nonneg fun j ↦ by positivity

/-- Complex Laurent generating series for the integer-order modified Bessel functions: for every
$z \in \mathbb{C}$ and $w \in \mathbb{C} \setminus \{0\}$,
$$\sum_{n \in \mathbb{Z}} I_n(z)\, w^n = \exp\!\left(\frac{z}{2}\left(w + w^{-1}\right)\right).$$ -/
theorem hasSum_besselI_mul_zpow (z : ℂ) {w : ℂ} (hw : w ≠ 0) :
    HasSum (fun n : ℤ ↦ Complex.besselI (n : ℂ) z * w ^ n)
      (Complex.exp (z / 2 * (w + w⁻¹))) := by
  have hIw : -Complex.I * w ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hw
  have hJ := Complex.hasSum_besselJ_mul_zpow (Complex.I * z) hIw
  have hexp : (Complex.I * z) / 2 * ((-Complex.I * w) - (-Complex.I * w)⁻¹) =
      z / 2 * (w + w⁻¹) := by
    have hinv : (-Complex.I * w)⁻¹ = Complex.I * w⁻¹ := by
      rw [mul_inv, inv_neg, Complex.inv_I, neg_neg]
    rw [hinv]
    linear_combination -z / 2 * (w + w⁻¹) * Complex.I_sq
  rw [hexp] at hJ
  refine hJ.congr_fun fun n ↦ ?_
  rw [Complex.besselI_int_eq_besselJ n z, mul_zpow, ← Complex.inv_I, inv_zpow, ← zpow_neg]
  ring

/-- Real Laurent generating series for the integer-order modified Bessel functions: for every
$x \in \mathbb{R}$ and $w \in \mathbb{R} \setminus \{0\}$,
$$\sum_{n \in \mathbb{Z}} I_n(x)\, w^n = \exp\!\left(\frac{x}{2}\left(w + w^{-1}\right)\right).$$ -/
theorem hasSum_real_besselI_mul_zpow (x : ℝ) {w : ℝ} (hw : w ≠ 0) :
    HasSum (fun n : ℤ ↦ Real.besselI (n : ℝ) x * w ^ n)
      (Real.exp (x / 2 * (w + w⁻¹))) := by
  refine Complex.hasSum_ofReal.mp ?_
  have hC := hasSum_besselI_mul_zpow (x : ℂ) (Complex.ofReal_ne_zero.mpr hw)
  rw [show ((Real.exp (x / 2 * (w + w⁻¹)) : ℝ) : ℂ) =
      Complex.exp ((x : ℂ) / 2 * ((w : ℂ) + (w : ℂ)⁻¹)) by push_cast; rfl]
  refine hC.congr_fun fun n ↦ ?_
  rw [Complex.ofReal_mul, Real.ofReal_besselI_intCast n x, Complex.ofReal_zpow]

/-- Total sum of integer-order modified Bessel functions:
$\sum_{n \in \mathbb{Z}} I_n(x) = \mathrm{e}^x$ for every $x \in \mathbb{R}$. -/
theorem hasSum_besselI_int (x : ℝ) :
    HasSum (fun n : ℤ ↦ Real.besselI (n : ℝ) x) (Real.exp x) := by
  have h := hasSum_real_besselI_mul_zpow x one_ne_zero
  simp only [one_zpow, mul_one, inv_one] at h
  rwa [show x / 2 * (1 + 1) = x by ring] at h

private lemma summable_norm_besselI_int (z : ℂ) :
    Summable fun n : ℤ ↦ ‖Complex.besselI (n : ℂ) z‖ := by
  have hnat : Summable fun m : ℕ ↦ ‖Complex.besselI (m : ℂ) z‖ := by
    let C : ℝ := Real.exp ((‖z‖ / 2) ^ 2)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((Real.summable_pow_div_factorial (‖z‖ / 2)).mul_left C)
    have hterm_le (j : ℕ) :
        ‖(z / 2) ^ (2 * j + m) / ((j.factorial : ℂ) * (j + m).factorial)‖ ≤
          (((‖z‖ / 2) ^ 2) ^ j / j.factorial) * ((‖z‖ / 2) ^ m / m.factorial) := by
      rw [norm_div, norm_pow, norm_div, Complex.norm_ofNat, norm_mul,
        Complex.norm_natCast, Complex.norm_natCast, pow_add, pow_mul]
      have hfac : (m.factorial : ℝ) ≤ ((j + m).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_left m j))
      calc ((‖z‖ / 2) ^ 2) ^ j * (‖z‖ / 2) ^ m / ((j.factorial : ℝ) * (j + m).factorial)
          ≤ ((‖z‖ / 2) ^ 2) ^ j * (‖z‖ / 2) ^ m / ((j.factorial : ℝ) * m.factorial) := by gcongr
        _ = (((‖z‖ / 2) ^ 2) ^ j / j.factorial) * ((‖z‖ / 2) ^ m / m.factorial) := by ring
    have hsum_dom : HasSum (fun j : ℕ ↦
        (((‖z‖ / 2) ^ 2) ^ j / j.factorial) * ((‖z‖ / 2) ^ m / m.factorial))
        (C * ((‖z‖ / 2) ^ m / m.factorial)) := by
      have hexp : HasSum (fun j : ℕ ↦ ((‖z‖ / 2) ^ 2) ^ j / j.factorial) C := by
        simpa [C, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((‖z‖ / 2) ^ 2)
      exact hexp.mul_right _
    have hsub_sum := hsum_dom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    rw [← (Complex.hasSum_besselI_natCast m z).tsum_eq]
    exact (norm_tsum_le_tsum_norm hsub_sum).trans
      ((Summable.tsum_le_tsum hterm_le hsub_sum hsum_dom.summable).trans hsum_dom.tsum_eq.le)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, hnat.congr fun m ↦ ?_⟩
  rw [Int.cast_neg, Complex.besselI_neg_int, Int.cast_natCast]

private lemma integral_cexp_mul_cos_mul_cexp_neg (n : ℤ) (z : ℂ) :
    ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (z * Real.cos θ) * Complex.exp (-(n : ℂ) * θ * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.besselI (n : ℂ) z := by
  have hdom : HasSum (fun m : ℤ ↦ ∫ θ in (-Real.pi)..Real.pi,
        Complex.besselI (m : ℂ) z * Complex.exp (((m - n : ℤ) : ℂ) * θ * Complex.I))
      (∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (z * Real.cos θ) * Complex.exp (-(n : ℂ) * θ * Complex.I)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m _ ↦ ‖Complex.besselI (m : ℂ) z‖) (fun m ↦ by fun_prop)
      (fun m ↦ ae_of_all _ fun θ _ ↦ ?_)
      (ae_of_all _ fun _ _ ↦ summable_norm_besselI_int z)
      intervalIntegrable_const (ae_of_all _ fun θ _ ↦ ?_)
    · rw [norm_mul, show ((m - n : ℤ) : ℂ) * θ * Complex.I =
          (((m - n : ℤ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    · have hw := (hasSum_besselI_mul_zpow z (Complex.exp_ne_zero ((θ : ℂ) * Complex.I))).mul_right
        (Complex.exp (-(n : ℂ) * θ * Complex.I))
      have hcos : z / 2 * (Complex.exp ((θ : ℂ) * Complex.I) +
          (Complex.exp ((θ : ℂ) * Complex.I))⁻¹) = z * Real.cos θ := by
        rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.cos,
          show -((θ : ℂ) * Complex.I) = -(θ : ℂ) * Complex.I by ring]
        ring
      rw [hcos] at hw
      refine hw.congr_fun fun m ↦ ?_
      rw [← Complex.exp_int_mul, mul_assoc (Complex.besselI (m : ℂ) z), ← Complex.exp_add]
      congr 2; push_cast; ring
  have heval (m : ℤ) : (∫ θ in (-Real.pi)..Real.pi,
        Complex.besselI (m : ℂ) z * Complex.exp (((m - n : ℤ) : ℂ) * θ * Complex.I)) =
      if m = n then 2 * (Real.pi : ℂ) * Complex.besselI (n : ℂ) z else 0 := by
    rw [intervalIntegral.integral_const_mul, TauCeti.integral_cexp_intCast_mul_mul_I]
    by_cases hmn : m = n
    · subst hmn; simp [mul_comm]
    · simp [hmn, sub_ne_zero.mpr hmn]
  simp_rw [heval] at hdom
  exact ((hasSum_ite_eq n (2 * (Real.pi : ℂ) * Complex.besselI (n : ℂ) z)).unique hdom).symm

/-- **Neumann addition identity (complex form)** for integer-order modified Bessel functions:
$$I_n(x + y) = \sum_{k \in \mathbb{Z}} I_{n - k}(x)\, I_k(y)$$
for every $n \in \mathbb{Z}$ and $x, y \in \mathbb{C}$. -/
theorem hasSum_besselI_mul_besselI (n : ℤ) (x y : ℂ) :
    HasSum (fun k : ℤ ↦ Complex.besselI ((n - k : ℤ) : ℂ) x * Complex.besselI (k : ℂ) y)
      (Complex.besselI (n : ℂ) (x + y)) := by
  have hsx := summable_norm_besselI_int x
  have hsy := summable_norm_besselI_int y
  have hsxy : Summable fun p : ℤ × ℤ ↦
      ‖Complex.besselI (p.1 : ℂ) x‖ * ‖Complex.besselI (p.2 : ℂ) y‖ :=
    Summable.mul_of_nonneg hsx hsy (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hdom : HasSum (fun p : ℤ × ℤ ↦ ∫ θ in (-Real.pi)..Real.pi,
        (Complex.besselI (p.1 : ℂ) x * Complex.besselI (p.2 : ℂ) y) *
          Complex.exp (((p.1 + p.2 - n : ℤ) : ℂ) * θ * Complex.I))
      (∫ θ in (-Real.pi)..Real.pi,
        Complex.exp ((x + y) * Real.cos θ) * Complex.exp (-(n : ℂ) * θ * Complex.I)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun p _ ↦ ‖Complex.besselI (p.1 : ℂ) x‖ * ‖Complex.besselI (p.2 : ℂ) y‖)
      (fun p ↦ by fun_prop) (fun p ↦ ae_of_all _ fun θ _ ↦ ?_)
      (ae_of_all _ fun _ _ ↦ hsxy) intervalIntegrable_const
      (ae_of_all _ fun θ _ ↦ ?_)
    · rw [norm_mul, norm_mul, show ((p.1 + p.2 - n : ℤ) : ℂ) * θ * Complex.I =
          (((p.1 + p.2 - n : ℤ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    · have hcos_eq : ∀ z : ℂ, z / 2 * (Complex.exp ((θ : ℂ) * Complex.I) +
          (Complex.exp ((θ : ℂ) * Complex.I))⁻¹) = z * Real.cos θ := by
        intro z
        rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.cos,
          show -((θ : ℂ) * Complex.I) = -(θ : ℂ) * Complex.I by ring]
        ring
      have h1 := hasSum_besselI_mul_zpow x (Complex.exp_ne_zero ((θ : ℂ) * Complex.I))
      have h2 := hasSum_besselI_mul_zpow y (Complex.exp_ne_zero ((θ : ℂ) * Complex.I))
      rw [hcos_eq x] at h1
      rw [hcos_eq y] at h2
      have hnorm1 : Summable fun j : ℤ ↦
          ‖Complex.besselI (j : ℂ) x * (Complex.exp ((θ : ℂ) * Complex.I)) ^ j‖ :=
        hsx.congr fun j ↦ by
          rw [norm_mul, ← Complex.exp_int_mul,
            show (j : ℂ) * ((θ : ℂ) * Complex.I) = ((j * θ : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hnorm2 : Summable fun k : ℤ ↦
          ‖Complex.besselI (k : ℂ) y * (Complex.exp ((θ : ℂ) * Complex.I)) ^ k‖ :=
        hsy.congr fun k ↦ by
          rw [norm_mul, ← Complex.exp_int_mul,
            show (k : ℂ) * ((θ : ℂ) * Complex.I) = ((k * θ : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hprod := (h1.mul h2 (summable_mul_of_summable_norm hnorm1 hnorm2)).mul_right
        (Complex.exp (-(n : ℂ) * θ * Complex.I))
      rw [← Complex.exp_add, ← add_mul] at hprod
      refine hprod.congr_fun fun p ↦ ?_
      rw [← Complex.exp_int_mul, ← Complex.exp_int_mul]
      symm
      calc (Complex.besselI (p.1 : ℂ) x * Complex.exp ((p.1 : ℂ) * ((θ : ℂ) * Complex.I))) *
            (Complex.besselI (p.2 : ℂ) y * Complex.exp ((p.2 : ℂ) * ((θ : ℂ) * Complex.I))) *
            Complex.exp (-(n : ℂ) * θ * Complex.I)
          = (Complex.besselI (p.1 : ℂ) x * Complex.besselI (p.2 : ℂ) y) *
              (Complex.exp ((p.1 : ℂ) * ((θ : ℂ) * Complex.I)) *
                Complex.exp ((p.2 : ℂ) * ((θ : ℂ) * Complex.I)) *
                Complex.exp (-(n : ℂ) * θ * Complex.I)) := by ring
        _ = (Complex.besselI (p.1 : ℂ) x * Complex.besselI (p.2 : ℂ) y) *
              Complex.exp (((p.1 + p.2 - n : ℤ) : ℂ) * θ * Complex.I) := by
            rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [integral_cexp_mul_cos_mul_cexp_neg n (x + y)] at hdom
  have hinj : Function.Injective (fun k : ℤ ↦ (n - k, k)) :=
    fun _ _ h ↦ (Prod.mk.inj h).2
  have hz_off : ∀ p : ℤ × ℤ, p ∉ Set.range (fun k : ℤ ↦ (n - k, k)) →
      (∫ θ in (-Real.pi)..Real.pi,
        (Complex.besselI (p.1 : ℂ) x * Complex.besselI (p.2 : ℂ) y) *
          Complex.exp (((p.1 + p.2 - n : ℤ) : ℂ) * θ * Complex.I)) = 0 := by
    rintro ⟨j, k⟩ hjk
    have hne : j + k - n ≠ 0 := by
      intro h; exact hjk ⟨k, by dsimp only; exact Prod.ext (by omega) rfl⟩
    rw [intervalIntegral.integral_const_mul, TauCeti.integral_cexp_intCast_mul_mul_I,
      ite_eq_right hne, mul_zero]
  rw [← hinj.hasSum_iff hz_off] at hdom
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  convert hdom.mul_left (2 * (Real.pi : ℂ))⁻¹ using 1
  · ext k
    dsimp only [Function.comp_apply]
    rw [show n - k + k - n = 0 by omega, intervalIntegral.integral_const_mul,
      TauCeti.integral_cexp_intCast_mul_mul_I, ite_eq_left rfl]
    field_simp [hpi]
  · rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

/-- **Neumann addition identity (real form)** for integer-order modified Bessel functions:
$$I_n(x + y) = \sum_{k \in \mathbb{Z}} I_{n - k}(x)\, I_k(y)$$
for every $n \in \mathbb{Z}$ and $x, y \in \mathbb{R}$. -/
theorem hasSum_real_besselI_mul_besselI (n : ℤ) (x y : ℝ) :
    HasSum (fun k : ℤ ↦ Real.besselI ((n - k : ℤ) : ℝ) x * Real.besselI (k : ℝ) y)
      (Real.besselI (n : ℝ) (x + y)) := by
  refine Complex.hasSum_ofReal.mp ?_
  have hC := hasSum_besselI_mul_besselI n (x : ℂ) (y : ℂ)
  rw [← Complex.ofReal_add, ← Real.ofReal_besselI_intCast n (x + y)] at hC
  refine hC.congr_fun fun k ↦ ?_
  rw [Complex.ofReal_mul, Real.ofReal_besselI_intCast (n - k) x, Real.ofReal_besselI_intCast k y]

end Papers.arxiv_2207_14110
