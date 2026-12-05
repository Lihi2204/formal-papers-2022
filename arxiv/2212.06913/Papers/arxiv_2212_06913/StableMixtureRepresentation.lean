module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manfred Marvin Marchione and Enzo Orsingher, "Pseudoprocesses related to higher-order equations
of vibrations of rods", arXiv:2212.06913 (v1), https://arxiv.org/abs/2212.06913. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2212_06913.CauchyMixtureModality
public import Papers.arxiv_2212_06913.SubordinatedFresnel
public import TauCeti.Probability.Distributions.Stable.Basic
public import TauCeti.Probability.Distributions.Stable.Operations

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Probability.Distributions.Cauchy
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Stable Sign-Mixture Representations, Cauchy Specialization, and Source Discrepancy Witnesses

Formalizes the stochastic-process representation of subordinated symmetric and asymmetric Fresnel
pseudoprocesses as sign-randomized asymmetric Lévy stable processes, their Cauchy mixture
specialization at $\theta = 1/\alpha$, and compiling mathematical counterexamples and sharp
repairs for the two source discrepancies in Marchione and Orsingher (`arXiv:2212.06913v1`).

## Main declarations

- `Papers.arxiv_2212_06913.subordinatedSymmetricFresnelCharFun`,
  `Papers.arxiv_2212_06913.subordinatedSymmetricFresnelCharFun_eq`,
  `Papers.arxiv_2212_06913.subordinatedAsymmetricFresnelCharFun`,
  `Papers.arxiv_2212_06913.subordinatedAsymmetricFresnelCharFun_eq`: characteristic functions
  of the subordinated symmetric and asymmetric Fresnel pseudoprocesses $Y_{2\alpha, \theta}(t)$
  and $Y_{2\alpha, \theta}^{(p)}(t)$ (Section 4 Eq. (38) and Section 5 Eq. (48)).
- `Papers.arxiv_2212_06913.stableProcessMeasure`,
  `Papers.arxiv_2212_06913.stableSignMixtureMeasure`,
  `Papers.arxiv_2212_06913.isProbabilityMeasure_stableSignMixtureMeasure`,
  `Papers.arxiv_2212_06913.charFun_stableProcessMeasure`,
  `Papers.arxiv_2212_06913.charFun_stableSignMixtureMeasure`: genuine probability measures for
  the asymmetric stable process $H_\nu(\sigma, \beta, \mu; t)$ and its $(p, 1 - p)$ sign mixture
  $Z_\nu(\sigma, \beta, \mu; t)$ built on `TauCeti.Probability.stableMeasure` (Section 4
  Eqs. (39)–(40) and Section 5 Eq. (49)).
- `Papers.arxiv_2212_06913.subordinatedSymmetricFresnel_charFun_eq_stableSignMixture`,
  `Papers.arxiv_2212_06913.subordinatedAsymmetricFresnel_charFun_eq_stableSignMixture`:
  distributional identification of $Y_{2\alpha, \theta}(t)$ and $Y_{2\alpha, \theta}^{(p)}(t)$
  with $Z_\nu(\sigma, \beta, 0; t)$ (Section 1 Eq. (13), Section 4 Eqs. (41)–(42), and
  Section 5 Eq. (50)).
- `Papers.arxiv_2212_06913` Cauchy specialization at $\theta = 1/\alpha$
  (`subordinatedAsymmetricFresnel_cauchy_charFun_eq_fourier_cauchyMixturePDF`,
  `subordinatedSymmetricFresnel_cauchy_charFun_eq_fourier_cauchyMixturePDF`):
  bridging to `cauchyMixturePDF` and its modality/inflection analysis (Section 1 Eq. (14),
  Section 4 Eqs. (43)–(44), and Section 5 Eq. (51)).
- `Papers.arxiv_2212_06913.erratum_paramvalues_counterexample_nu_one`,
  `Papers.arxiv_2212_06913.erratum_paramvalues_counterexample_same_sign`,
  `Papers.arxiv_2212_06913.erratum_paramvalues_counterexample_skew_bound`,
  `Papers.arxiv_2212_06913.erratum_paramvalues_sharp_repair`,
  `Papers.arxiv_2212_06913.erratum_asymm_genuineprob_counterexample`: compiling counterexamples
  and sharp repairs for the parameter-inversion and Eq. (48) sign errata in `arXiv:2212.06913v1`.

## Source correspondence

* `MarchioneOrsingherManuscript.tex` (`arXiv:2212.06913v1`,
  compiled text before `\end{document}`):
  - Section 1, Eqs. (13)–(14):
    `subordinatedAsymmetricFresnel_charFun_eq_stableSignMixture`,
    `subordinatedSymmetricFresnel_cauchy_charFun_eq_fourier_cauchyMixturePDF`.
  - Section 4, Eqs. (38)–(42):
    `subordinatedSymmetricFresnelCharFun`, `subordinatedSymmetricFresnelCharFun_eq`,
    `charFun_stableProcessMeasure`, `charFun_stableSignMixtureMeasure`,
    `subordinatedSymmetricFresnel_charFun_eq_stableSignMixture`.
  - Section 4, Eqs. (43)–(44) and
    Section 5, Eq. (51):
    `subordinatedAsymmetricFresnel_cauchy_charFun_eq_fourier_cauchyMixturePDF`,
    `subordinatedSymmetricFresnel_cauchy_charFun_eq_fourier_cauchyMixturePDF`.
  - Section 5, Eqs. (48)–(50): `subordinatedAsymmetricFresnelCharFun`,
    `subordinatedAsymmetricFresnelCharFun_eq`,
    `subordinatedAsymmetricFresnel_charFun_eq_stableSignMixture`.
-/

open MeasureTheory Set Filter
open scoped NNReal Topology FourierTransform

namespace Papers.arxiv_2212_06913

public section

/-! ### 1. Characteristic Functions of Subordinated Fresnel Pseudoprocesses -/

/-- Characteristic function of the subordinated symmetric fractional Fresnel pseudoprocess
$Y_{2\alpha, \theta}(t) = F_{2\alpha}(S_\theta(t))$ obtained by integrating
$\widehat{u}_{2\alpha}(\gamma, s)$ against the $\theta$-stable subordinator law:
$$\mathbb{E}\!\left[e^{\mathrm{i}\gamma Y_{2\alpha, \theta}(t)}\right] =
  \int \widehat{u}_{2\alpha}(\gamma, s)\,\mathbb{P}(S_\theta(t) \in \mathrm{d}s).$$ -/
noncomputable def subordinatedSymmetricFresnelCharFun (α θ t γ : ℝ) : ℂ :=
  ∫ s : ℝ, symmetricFresnelCharFun α γ s ∂(ProbabilityTheory.stableSubMeasure (2 * θ) t)

/-- Definitional unfolding of `subordinatedSymmetricFresnelCharFun`. -/
theorem subordinatedSymmetricFresnelCharFun_def (α θ t γ : ℝ) :
    subordinatedSymmetricFresnelCharFun α θ t γ =
      ∫ s : ℝ, symmetricFresnelCharFun α γ s ∂(ProbabilityTheory.stableSubMeasure (2 * θ) t) := by
  unfold subordinatedSymmetricFresnelCharFun
  rfl

/-- Characteristic function of the subordinated asymmetric fractional Fresnel pseudoprocess
$Y_{2\alpha, \theta}^{(p)}(t) = F_{2\alpha}^{(p)}(S_\theta(t))$:
$$\mathbb{E}\!\left[e^{\mathrm{i}\gamma Y_{2\alpha, \theta}^{(p)}(t)}\right] =
  \int \widehat{u}_{2\alpha, p}(\gamma, s)\,\mathbb{P}(S_\theta(t) \in \mathrm{d}s).$$ -/
noncomputable def subordinatedAsymmetricFresnelCharFun (α p θ t γ : ℝ) : ℂ :=
  ∫ s : ℝ, asymmetricFresnelCharFun α p γ s ∂(ProbabilityTheory.stableSubMeasure (2 * θ) t)

/-- Definitional unfolding of `subordinatedAsymmetricFresnelCharFun`. -/
theorem subordinatedAsymmetricFresnelCharFun_def (α p θ t γ : ℝ) :
    subordinatedAsymmetricFresnelCharFun α p θ t γ =
      ∫ s : ℝ, asymmetricFresnelCharFun α p γ s
        ∂(ProbabilityTheory.stableSubMeasure (2 * θ) t) := by
  unfold subordinatedAsymmetricFresnelCharFun
  rfl

/-- At $p = 1/2$, `subordinatedAsymmetricFresnelCharFun` reduces to
`subordinatedSymmetricFresnelCharFun`. -/
theorem subordinatedAsymmetricFresnelCharFun_half {α : ℝ} (hα : 0 < α) (θ t γ : ℝ) :
    subordinatedAsymmetricFresnelCharFun α (1 / 2) θ t γ =
      subordinatedSymmetricFresnelCharFun α θ t γ := by
  simp only [subordinatedAsymmetricFresnelCharFun_def, subordinatedSymmetricFresnelCharFun_def]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  exact asymmetricFresnelCharFun_half hα γ s

private lemma integral_cexp_phase_stableSubMeasure
    {α θ t : ℝ} (hα : 0 < α) (hθ0 : 0 < θ) (hθ1 : θ < 1) (ht : 0 ≤ t) (γ : ℝ) :
    (∫ s : ℝ, Complex.exp (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * s : ℝ) : ℂ))
        ∂(ProbabilityTheory.stableSubMeasure (2 * θ) t)) =
      Complex.exp (-((t : ℂ) * ((|γ| ^ (α * θ) : ℝ) : ℂ) *
        (((Real.cos (Real.pi * θ / 2) : ℝ) : ℂ) -
          Complex.I * (Real.sign γ : ℂ) * ((Real.sin (Real.pi * θ / 2) : ℝ) : ℂ)))) := by
  have h2θ0 : 0 < 2 * θ := by linarith
  have h2θ2 : 2 * θ < 2 := by linarith
  have : IsProbabilityMeasure (ProbabilityTheory.stableSubMeasure (2 * θ) t) :=
    ProbabilityTheory.isProbabilityMeasure_stableSubMeasure h2θ0 h2θ2 t
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp [Real.zero_rpow (mul_pos hα hθ0).ne']
  let u : ℝ := Real.sign γ * |γ| ^ α
  have hchar_rew :
      (∫ s : ℝ, Complex.exp (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * s : ℝ) : ℂ))
          ∂(ProbabilityTheory.stableSubMeasure (2 * θ) t)) =
        charFun (ProbabilityTheory.stableSubMeasure (2 * θ) t) u := by
    rw [charFun_apply_real]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only; congr 1; dsimp [u]; push_cast; ring
  rw [hchar_rew, charFun_stableSubMeasure_two_mul hθ0 hθ1 ht u]
  congr 1
  have hsgn_abs : |Real.sign γ| = 1 := by
    rcases lt_or_gt_of_ne hγ with hlt | hgt
    · rw [Real.sign_of_neg hlt]; norm_num
    · rw [Real.sign_of_pos hgt]; norm_num
  have hu_abs : |u| ^ θ = |γ| ^ (α * θ) := by
    dsimp [u]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), hsgn_abs, one_mul,
      ← Real.rpow_mul (abs_nonneg _)]
  have hexp_sgn :
      Complex.exp (-((Real.pi * θ / 2 * Real.sign u : ℝ) : ℂ) * Complex.I) =
        ((Real.cos (Real.pi * θ / 2) : ℝ) : ℂ) -
          Complex.I * (Real.sign γ : ℂ) * ((Real.sin (Real.pi * θ / 2) : ℝ) : ℂ) := by
    have hsgn_u : Real.sign u = Real.sign γ := by
      dsimp [u]
      rcases lt_or_gt_of_ne hγ with hlt | hgt
      · have hpos : 0 < |γ| ^ α := Real.rpow_pos_of_pos (abs_pos.mpr hlt.ne) _
        rw [Real.sign_of_neg hlt, neg_one_mul, Real.sign_of_neg (neg_lt_zero.mpr hpos)]
      · have hpos : 0 < |γ| ^ α := Real.rpow_pos_of_pos (abs_pos.mpr hgt.ne') _
        rw [Real.sign_of_pos hgt, one_mul, Real.sign_of_pos hpos]
    rw [hsgn_u]
    rcases lt_or_gt_of_ne hγ with hlt | hgt
    · rw [Real.sign_of_neg hlt]
      have harg : -((Real.pi * θ / 2 * (-1 : ℝ) : ℝ) : ℂ) * Complex.I =
          ((Real.pi * θ / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I]
      push_cast; ring
    · rw [Real.sign_of_pos hgt]
      have harg : -((Real.pi * θ / 2 * (1 : ℝ) : ℝ) : ℂ) * Complex.I =
          ((-(Real.pi * θ / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
  rw [hu_abs, hexp_sgn]

/-- Characteristic function of the subordinated asymmetric Fresnel pseudoprocess
$Y_{2\alpha, \theta}^{(p)}(t)$ for $\alpha > 0$, $\theta \in (0, 1)$, $p \in \mathbb{R}$,
and $t \ge 0$:
$$\mathbb{E}\!\left[e^{\mathrm{i}\gamma Y_{2\alpha, \theta}^{(p)}(t)}\right] =
  p\,e^{-t|\gamma|^{\alpha\theta}\cos\frac{\pi\theta}{2}
    \left(1 - \mathrm{i}\tan\frac{\pi\theta}{2}\mathrm{sgn}(\gamma)\right)} +
  (1 - p)\,e^{-t|\gamma|^{\alpha\theta}\cos\frac{\pi\theta}{2}
    \left(1 + \mathrm{i}\tan\frac{\pi\theta}{2}\mathrm{sgn}(\gamma)\right)}.$$ -/
theorem subordinatedAsymmetricFresnelCharFun_eq
    {α θ t : ℝ} (hα : 0 < α) (hθ0 : 0 < θ) (hθ1 : θ < 1) (ht : 0 ≤ t) (p γ : ℝ) :
    subordinatedAsymmetricFresnelCharFun α p θ t γ =
      (p : ℂ) * Complex.exp (-((t : ℂ) * ((|γ| ^ (α * θ) : ℝ) : ℂ) *
        ((Real.cos (Real.pi * θ / 2) : ℝ) : ℂ) *
        (1 - Complex.I * ((Real.tan (Real.pi * θ / 2) : ℝ) : ℂ) * (Real.sign γ : ℂ)))) +
      ((1 - p : ℝ) : ℂ) * Complex.exp (-((t : ℂ) * ((|γ| ^ (α * θ) : ℝ) : ℂ) *
        ((Real.cos (Real.pi * θ / 2) : ℝ) : ℂ) *
        (1 + Complex.I * ((Real.tan (Real.pi * θ / 2) : ℝ) : ℂ) * (Real.sign γ : ℂ)))) := by
  have h2θ0 : 0 < 2 * θ := by linarith
  have h2θ2 : 2 * θ < 2 := by linarith
  have : IsProbabilityMeasure (ProbabilityTheory.stableSubMeasure (2 * θ) t) :=
    ProbabilityTheory.isProbabilityMeasure_stableSubMeasure h2θ0 h2θ2 t
  let μ : Measure ℝ := ProbabilityTheory.stableSubMeasure (2 * θ) t
  have hi1 : Integrable
      (fun s : ℝ ↦ Complex.exp (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * s : ℝ) : ℂ))) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul measurable_id)))).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    rw [show Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * s : ℝ) : ℂ) =
        ((Real.sign γ * (|γ| ^ α * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hi2 : Integrable
      (fun s : ℝ ↦ Complex.exp (-(Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * s : ℝ) : ℂ)))) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul measurable_id))).neg).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    rw [show -(Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * s : ℝ) : ℂ)) =
        ((-(Real.sign γ * (|γ| ^ α * s)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hneg_eval :
      (∫ s : ℝ, Complex.exp (-(Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * s : ℝ) : ℂ))) ∂μ) =
        Complex.exp (-((t : ℂ) * ((|γ| ^ (α * θ) : ℝ) : ℂ) *
          (((Real.cos (Real.pi * θ / 2) : ℝ) : ℂ) +
            Complex.I * (Real.sign γ : ℂ) * ((Real.sin (Real.pi * θ / 2) : ℝ) : ℂ)))) := by
    have hcongr :
        (fun s : ℝ ↦ Complex.exp (-(Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * s : ℝ) : ℂ)))) =
          fun s : ℝ ↦
            Complex.exp (Complex.I * (Real.sign (-γ) : ℂ) * ((|-γ| ^ α * s : ℝ) : ℂ)) := by
      ext s; rw [Real.sign_neg, abs_neg]; congr 2; push_cast; ring
    rw [hcongr, integral_cexp_phase_stableSubMeasure hα hθ0 hθ1 ht (-γ),
      abs_neg, Real.sign_neg]
    congr 1; push_cast; ring
  rw [subordinatedAsymmetricFresnelCharFun_def]
  change (∫ s : ℝ, asymmetricFresnelCharFun α p γ s ∂μ) = _
  simp only [asymmetricFresnelCharFun_def]
  rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
    integral_cexp_phase_stableSubMeasure hα hθ0 hθ1 ht γ, hneg_eval]
  have hcos_ne : Real.cos (Real.pi * θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩).ne'
  have htan : Real.cos (Real.pi * θ / 2) * Real.tan (Real.pi * θ / 2) =
      Real.sin (Real.pi * θ / 2) := by
    rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos_ne]
  have htan_c : ((Real.cos (Real.pi * θ / 2) : ℝ) : ℂ) * ((Real.tan (Real.pi * θ / 2) : ℝ) : ℂ) =
      ((Real.sin (Real.pi * θ / 2) : ℝ) : ℂ) := by
    exact_mod_cast htan
  congr 2
  · congr 1
    calc -((t : ℂ) * ((|γ| ^ (α * θ) : ℝ) : ℂ) *
          (((Real.cos (Real.pi * θ / 2) : ℝ) : ℂ) -
            Complex.I * (Real.sign γ : ℂ) * ((Real.sin (Real.pi * θ / 2) : ℝ) : ℂ)))
        = -((t : ℂ) * ((|γ| ^ (α * θ) : ℝ) : ℂ) *
            (((Real.cos (Real.pi * θ / 2) : ℝ) : ℂ) -
              Complex.I * (((Real.cos (Real.pi * θ / 2) : ℝ) : ℂ) *
                ((Real.tan (Real.pi * θ / 2) : ℝ) : ℂ)) * (Real.sign γ : ℂ))) := by
          rw [htan_c]; ring
      _ = _ := by ring
  · congr 1
    calc -((t : ℂ) * ((|γ| ^ (α * θ) : ℝ) : ℂ) *
          (((Real.cos (Real.pi * θ / 2) : ℝ) : ℂ) +
            Complex.I * (Real.sign γ : ℂ) * ((Real.sin (Real.pi * θ / 2) : ℝ) : ℂ)))
        = -((t : ℂ) * ((|γ| ^ (α * θ) : ℝ) : ℂ) *
            (((Real.cos (Real.pi * θ / 2) : ℝ) : ℂ) +
              Complex.I * (((Real.cos (Real.pi * θ / 2) : ℝ) : ℂ) *
                ((Real.tan (Real.pi * θ / 2) : ℝ) : ℂ)) * (Real.sign γ : ℂ))) := by
          rw [htan_c]; ring
      _ = _ := by ring

/-- Characteristic function of the subordinated symmetric Fresnel pseudoprocess
$Y_{2\alpha, \theta}(t)$ for $\alpha > 0$, $\theta \in (0, 1)$, and $t \ge 0$:
$$\mathbb{E}\!\left[e^{\mathrm{i}\gamma Y_{2\alpha, \theta}(t)}\right] =
  \frac{1}{2}\left[
    e^{-t|\gamma|^{\alpha\theta}\cos\frac{\pi\theta}{2}
      \left(1 + \mathrm{i}\tan\frac{\pi\theta}{2}\mathrm{sgn}(\gamma)\right)} +
    e^{-t|\gamma|^{\alpha\theta}\cos\frac{\pi\theta}{2}
      \left(1 - \mathrm{i}\tan\frac{\pi\theta}{2}\mathrm{sgn}(\gamma)\right)}
  \right].$$ -/
theorem subordinatedSymmetricFresnelCharFun_eq
    {α θ t : ℝ} (hα : 0 < α) (hθ0 : 0 < θ) (hθ1 : θ < 1) (ht : 0 ≤ t) (γ : ℝ) :
    subordinatedSymmetricFresnelCharFun α θ t γ =
      (1 / 2 : ℂ) *
        (Complex.exp (-((t : ℂ) * ((|γ| ^ (α * θ) : ℝ) : ℂ) *
          ((Real.cos (Real.pi * θ / 2) : ℝ) : ℂ) *
          (1 + Complex.I * ((Real.tan (Real.pi * θ / 2) : ℝ) : ℂ) * (Real.sign γ : ℂ)))) +
         Complex.exp (-((t : ℂ) * ((|γ| ^ (α * θ) : ℝ) : ℂ) *
          ((Real.cos (Real.pi * θ / 2) : ℝ) : ℂ) *
          (1 - Complex.I * ((Real.tan (Real.pi * θ / 2) : ℝ) : ℂ) * (Real.sign γ : ℂ))))) := by
  rw [← subordinatedAsymmetricFresnelCharFun_half hα,
    subordinatedAsymmetricFresnelCharFun_eq hα hθ0 hθ1 ht (1 / 2) γ]
  push_cast
  ring

/-! ### 2. Stable Process Sign Mixtures and Distributional Equivalence -/

/-- Marginal probability measure of the asymmetric Lévy stable process
$H_\nu(\sigma, \beta, \mu; t)$ in Samorodnitsky–Taqqu $S_1$ parameterization, built from
`TauCeti.Probability.stableMeasure` with $S_0$-to-$S_1$ location shift
$m = \mu t + \beta s \tan(\pi\nu/2)$ and scale $s = (\sigma t^{1/\nu})_+$. -/
noncomputable def stableProcessMeasure (ν σ β μ t : ℝ) : Measure ℝ :=
  let s : ℝ≥0 := Real.toNNReal (σ * t ^ (1 / ν))
  let m : ℝ := μ * t + β * (s : ℝ) * Real.tan (Real.pi * ν / 2)
  TauCeti.Probability.stableMeasure ν β s m

/-- Probability measure of the $(p, 1 - p)$ sign-randomized stable process
$Z_\nu(\sigma, \beta, \mu; t) = \pm H_\nu(\sigma, \beta, \mu; t)$. -/
noncomputable def stableSignMixtureMeasure (ν σ β μ t p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • stableProcessMeasure ν σ β μ t +
    ENNReal.ofReal (1 - p) • (stableProcessMeasure ν σ β μ t).map (fun x ↦ -x)

/-- `stableSignMixtureMeasure` is a genuine probability measure whenever $\nu \in (0, 2]$,
$|\beta| \le 1$, and $p \in [0, 1]$. -/
theorem isProbabilityMeasure_stableSignMixtureMeasure
    {ν β p : ℝ} (hν : ν ∈ Ioc (0 : ℝ) 2) (hβ : |β| ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (σ μ t : ℝ) :
    IsProbabilityMeasure (stableSignMixtureMeasure ν σ β μ t p) where
  measure_univ := by
    have hH : IsProbabilityMeasure (stableProcessMeasure ν σ β μ t) :=
      TauCeti.Probability.isProbabilityMeasure_stableMeasure hν hβ _ _
    have hHneg : IsProbabilityMeasure ((stableProcessMeasure ν σ β μ t).map (fun x ↦ -x)) :=
      (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr hH
    simp only [stableSignMixtureMeasure, add_apply, smul_apply, smul_eq_mul,
      measure_univ, mul_one, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel,
      ENNReal.ofReal_one]

/-- Characteristic function of `stableProcessMeasure ν σ β μ t` for
$\nu \in (0, 2] \setminus \{1\}$, $|\beta| \le 1$, $\sigma > 0$, $t > 0$, and
$\mu, \gamma \in \mathbb{R}$:
$$\mathbb{E}\!\left[e^{\mathrm{i}\gamma H_\nu(\sigma, \beta, \mu; t)}\right] =
  \exp\!\left(-t\sigma^\nu |\gamma|^\nu \left(1 - \mathrm{i}\beta\,\mathrm{sgn}(\gamma)
    \tan\frac{\pi\nu}{2}\right) + \mathrm{i}\mu t\gamma\right).$$ -/
theorem charFun_stableProcessMeasure
    {ν σ β : ℝ} (hν0 : 0 < ν) (hν2 : ν ≤ 2) (hν1 : ν ≠ 1) (hβ : |β| ≤ 1)
    (hσ : 0 < σ) {t : ℝ} (ht : 0 < t) (μ γ : ℝ) :
    charFun (stableProcessMeasure ν σ β μ t) γ =
      Complex.exp (-((t : ℂ) * ((σ ^ ν : ℝ) : ℂ) * ((|γ| ^ ν : ℝ) : ℂ) *
        (1 - Complex.I * (β : ℂ) * (Real.sign γ : ℂ) *
          ((Real.tan (Real.pi * ν / 2) : ℝ) : ℂ))) +
        Complex.I * (μ : ℂ) * (t : ℂ) * (γ : ℂ)) := by
  let s : ℝ≥0 := Real.toNNReal (σ * t ^ (1 / ν))
  let m : ℝ := μ * t + β * (s : ℝ) * Real.tan (Real.pi * ν / 2)
  have hs_val : (s : ℝ) = σ * t ^ (1 / ν) := Real.coe_toNNReal _ (by positivity)
  have hs_rpow : (s : ℝ) ^ ν = σ ^ ν * t := by
    rw [hs_val, Real.mul_rpow hσ.le (Real.rpow_nonneg ht.le _),
      ← Real.rpow_mul ht.le, one_div_mul_cancel hν0.ne', Real.rpow_one]
  have hs1_loc : TauCeti.Probability.stableS1Location ν β s m = μ * t := by
    rw [TauCeti.Probability.stableS1Location_of_ne_one hν1 β m]
    dsimp [m]; ring
  have hst_abs : |((s : ℝ) * γ)| ^ ν = σ ^ ν * t * |γ| ^ ν := by
    rw [abs_mul, abs_of_nonneg s.coe_nonneg,
      Real.mul_rpow s.coe_nonneg (abs_nonneg γ), hs_rpow]
  change charFun (TauCeti.Probability.stableMeasure ν β s m) γ = _
  rw [TauCeti.Probability.charFun_stableMeasure ⟨hν0, hν2⟩ hβ s m γ,
    TauCeti.Probability.stableCharacteristicExponent_add_location_eq_s1_of_ne_one
      hν1 hν0.ne' β s m γ,
    hs1_loc, hst_abs]
  congr 1
  push_cast
  ring

/-- Characteristic function of `stableSignMixtureMeasure ν σ β μ t p` for $p \in [0, 1]$:
$$\mathbb{E}\!\left[e^{\mathrm{i}\gamma Z_\nu(\sigma, \beta, \mu; t)}\right] =
  p\,\mathbb{E}\!\left[e^{\mathrm{i}\gamma H_\nu(\sigma, \beta, \mu; t)}\right] +
  (1 - p)\,\mathbb{E}\!\left[e^{-\mathrm{i}\gamma H_\nu(\sigma, \beta, \mu; t)}\right].$$ -/
theorem charFun_stableSignMixtureMeasure
    {ν β p : ℝ} (hν : ν ∈ Ioc (0 : ℝ) 2) (hβ : |β| ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (σ μ t γ : ℝ) :
    charFun (stableSignMixtureMeasure ν σ β μ t p) γ =
      (p : ℂ) * charFun (stableProcessMeasure ν σ β μ t) γ +
      ((1 - p : ℝ) : ℂ) * charFun (stableProcessMeasure ν σ β μ t) (-γ) := by
  let H : Measure ℝ := stableProcessMeasure ν σ β μ t
  have hH : IsProbabilityMeasure H :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hν hβ _ _
  have hHneg : IsProbabilityMeasure (H.map (fun x ↦ -x)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr hH
  have hf_cont : Continuous (fun x : ℝ ↦ Complex.exp ((γ : ℂ) * (x : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_id)).mul continuous_const)
  have hf_int1 :
      Integrable (fun x : ℝ ↦ Complex.exp ((γ : ℂ) * (x : ℂ) * Complex.I))
        (ENNReal.ofReal p • stableProcessMeasure ν σ β μ t) :=
    (Integrable.of_bound hf_cont.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [show (γ : ℂ) * (x : ℂ) * Complex.I = ((γ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])).smul_measure ENNReal.ofReal_ne_top
  have hf_int2 :
      Integrable (fun x : ℝ ↦ Complex.exp ((γ : ℂ) * (x : ℂ) * Complex.I))
        (ENNReal.ofReal (1 - p) • (stableProcessMeasure ν σ β μ t).map (fun x ↦ -x)) :=
    (Integrable.of_bound hf_cont.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [show (γ : ℂ) * (x : ℂ) * Complex.I = ((γ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])).smul_measure ENNReal.ofReal_ne_top
  rw [charFun_apply_real, stableSignMixtureMeasure,
    integral_add_measure hf_int1 hf_int2, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    integral_map measurable_neg.aemeasurable hf_cont.aestronglyMeasurable,
    charFun_apply_real, charFun_apply_real]
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; congr 1; push_cast; ring

/-- Distributional identification of the subordinated asymmetric Fresnel pseudoprocess
$Y_{2\alpha, \theta}^{(p)}(t)$ with the $(1 - p, p)$ sign mixture of asymmetric stable
processes $Z_\nu(\sigma, \beta, 0; t)$. -/
theorem subordinatedAsymmetricFresnel_charFun_eq_stableSignMixture
    {α θ t : ℝ} (hα : 1 < α) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hαθ_ne : α * θ ≠ 1) (hαθ_lt : α * θ < 2)
    (hskew : |-(Real.tan (Real.pi * θ / 2) / Real.tan (Real.pi * (α * θ) / 2))| ≤ 1)
    (ht : 0 < t) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (γ : ℝ) :
    let ν : ℝ := α * θ
    let β : ℝ := -(Real.tan (Real.pi * θ / 2) / Real.tan (Real.pi * (α * θ) / 2))
    let σ : ℝ := (Real.cos (Real.pi * θ / 2)) ^ (1 / (α * θ))
    subordinatedAsymmetricFresnelCharFun α p θ t γ =
      charFun (stableSignMixtureMeasure ν σ β 0 t (1 - p)) γ := by
  intro ν β σ
  have hα_pos : 0 < α := by linarith
  have hν_pos : 0 < ν := mul_pos hα_pos hθ0
  have hcos_pos : 0 < Real.cos (Real.pi * θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos hcos_pos _
  have hσ_rpow : σ ^ ν = Real.cos (Real.pi * θ / 2) := by
    dsimp [σ]
    rw [← Real.rpow_mul hcos_pos.le, one_div_mul_cancel hν_pos.ne', Real.rpow_one]
  have htan_ν_ne : Real.tan (Real.pi * ν / 2) ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]
    refine div_ne_zero (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne' ?_
    · calc Real.pi * ν / 2 < Real.pi * 2 / 2 := by gcongr
        _ = Real.pi := by ring
    · intro hcos
      rcases Real.cos_eq_zero_iff.mp hcos with ⟨k, hk⟩
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hν_eq : ν = 2 * (k : ℝ) + 1 := by
        apply mul_left_cancel₀ hpi
        linarith
      have h0_lt : (0 : ℝ) < 2 * (k : ℝ) + 1 := by linarith
      have h_lt2 : (2 : ℝ) * (k : ℝ) + 1 < 2 := by linarith
      have hlt0 : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast h0_lt
      have hlt2 : 2 * k + 1 < (2 : ℤ) := by exact_mod_cast h_lt2
      have hk0 : k = 0 := by omega
      apply hαθ_ne
      change ν = 1
      rw [hν_eq, hk0]
      norm_num
  have hβ_tan : β * Real.tan (Real.pi * ν / 2) = -Real.tan (Real.pi * θ / 2) := by
    dsimp [β]; rw [neg_mul, div_mul_cancel₀ _ htan_ν_ne]
  rw [subordinatedAsymmetricFresnelCharFun_eq hα_pos hθ0 hθ1 ht.le p γ,
    charFun_stableSignMixtureMeasure ⟨hν_pos, hαθ_lt.le⟩ hskew
      (sub_nonneg.mpr hp1) (sub_le_self 1 hp0) σ 0 t γ,
    charFun_stableProcessMeasure hν_pos hαθ_lt.le hαθ_ne hskew hσ_pos ht 0 γ,
    charFun_stableProcessMeasure hν_pos hαθ_lt.le hαθ_ne hskew hσ_pos ht 0 (-γ),
    hσ_rpow, abs_neg, Real.sign_neg, sub_sub_cancel]
  rw [add_comm (((1 - p : ℝ) : ℂ) * _)]
  have hβ_tan_c : (β : ℂ) * ((Real.tan (Real.pi * ν / 2) : ℝ) : ℂ) =
      -((Real.tan (Real.pi * θ / 2) : ℝ) : ℂ) := by exact_mod_cast hβ_tan
  congr 2
  · congr 1
    change -((t : ℂ) * ((|γ| ^ ν : ℝ) : ℂ) * ((Real.cos (Real.pi * θ / 2) : ℝ) : ℂ) *
          (1 - Complex.I * ((Real.tan (Real.pi * θ / 2) : ℝ) : ℂ) * (Real.sign γ : ℂ))) = _
    calc -((t : ℂ) * ((|γ| ^ ν : ℝ) : ℂ) * ((Real.cos (Real.pi * θ / 2) : ℝ) : ℂ) *
          (1 - Complex.I * ((Real.tan (Real.pi * θ / 2) : ℝ) : ℂ) * (Real.sign γ : ℂ)))
        = -((t : ℂ) * ((Real.cos (Real.pi * θ / 2) : ℝ) : ℂ) * ((|γ| ^ ν : ℝ) : ℂ) *
            (1 - Complex.I * (-(Real.sign γ : ℂ)) *
              (-((Real.tan (Real.pi * θ / 2) : ℝ) : ℂ)))) +
          Complex.I * (0 : ℂ) * (t : ℂ) * (-(γ : ℂ)) := by ring
      _ = _ := by
          rw [← hβ_tan_c]
          dsimp only [β, ν]
          simp only [Complex.ofReal_neg, Complex.ofReal_zero, Complex.ofReal_div]
          ring
  · congr 1
    change -((t : ℂ) * ((|γ| ^ ν : ℝ) : ℂ) * ((Real.cos (Real.pi * θ / 2) : ℝ) : ℂ) *
          (1 + Complex.I * ((Real.tan (Real.pi * θ / 2) : ℝ) : ℂ) * (Real.sign γ : ℂ))) = _
    calc -((t : ℂ) * ((|γ| ^ ν : ℝ) : ℂ) * ((Real.cos (Real.pi * θ / 2) : ℝ) : ℂ) *
          (1 + Complex.I * ((Real.tan (Real.pi * θ / 2) : ℝ) : ℂ) * (Real.sign γ : ℂ)))
        = -((t : ℂ) * ((Real.cos (Real.pi * θ / 2) : ℝ) : ℂ) * ((|γ| ^ ν : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign γ : ℂ) *
              (-((Real.tan (Real.pi * θ / 2) : ℝ) : ℂ)))) +
          Complex.I * (0 : ℂ) * (t : ℂ) * (γ : ℂ) := by ring
      _ = _ := by
          rw [← hβ_tan_c]
          dsimp only [β, ν]
          simp only [Complex.ofReal_neg, Complex.ofReal_zero, Complex.ofReal_div]
          ring

/-- Symmetric ($p = 1/2$) specialization of
`subordinatedAsymmetricFresnel_charFun_eq_stableSignMixture`. -/
theorem subordinatedSymmetricFresnel_charFun_eq_stableSignMixture
    {α θ t : ℝ} (hα : 1 < α) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hαθ_ne : α * θ ≠ 1) (hαθ_lt : α * θ < 2)
    (hskew : |-(Real.tan (Real.pi * θ / 2) / Real.tan (Real.pi * (α * θ) / 2))| ≤ 1)
    (ht : 0 < t) (γ : ℝ) :
    let ν : ℝ := α * θ
    let β : ℝ := -(Real.tan (Real.pi * θ / 2) / Real.tan (Real.pi * (α * θ) / 2))
    let σ : ℝ := (Real.cos (Real.pi * θ / 2)) ^ (1 / (α * θ))
    subordinatedSymmetricFresnelCharFun α θ t γ =
      charFun (stableSignMixtureMeasure ν σ β 0 t (1 / 2)) γ := by
  have hα_pos : 0 < α := by linarith
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h1 := subordinatedAsymmetricFresnel_charFun_eq_stableSignMixture hα hθ0 hθ1 hαθ_ne hαθ_lt
    hskew ht (p := 1 / 2) (by norm_num) (by norm_num) γ
  dsimp only at h1
  rw [subordinatedAsymmetricFresnelCharFun_half hα_pos, hhalf] at h1
  exact h1

/-! ### 3. Cauchy Mixture Specialization ($\theta = 1 / \alpha$) -/

/-- Fourier transform / characteristic function identity connecting the subordinated asymmetric
Fresnel pseudoprocess at $\theta = 1/\alpha$ to `cauchyMixturePDF`: for every
$\alpha > 1$, $p \in \mathbb{R}$, $t > 0$, and $\gamma \in \mathbb{R}$,
$$\mathbb{E}\!\left[e^{\mathrm{i}\gamma Y_{2\alpha, 1/\alpha}^{(p)}(t)}\right] =
  \int_{-\infty}^{+\infty} e^{\mathrm{i}\gamma x}\,
    \mathrm{cauchyMixturePDF}\ \alpha\ p\ t\ x\,\mathrm{d}x.$$ -/
theorem subordinatedAsymmetricFresnel_cauchy_charFun_eq_fourier_cauchyMixturePDF
    {α t : ℝ} (hα : 1 < α) (ht : 0 < t) (p γ : ℝ) :
    subordinatedAsymmetricFresnelCharFun α p (1 / α) t γ =
      ∫ x : ℝ, Complex.exp ((γ * x : ℝ) * Complex.I) * (cauchyMixturePDF α p t x : ℂ) := by
  have hα_pos : 0 < α := by linarith
  have hθ0 : 0 < 1 / α := div_pos zero_lt_one hα_pos
  have hθ1 : 1 / α < 1 := (div_lt_one hα_pos).mpr hα
  have hαθ : α * (1 / α) = 1 := mul_one_div_cancel hα_pos.ne'
  have hang : Real.pi * (1 / α) / 2 = Real.pi / (2 * α) := by ring
  let s : ℝ≥0 := ⟨t * Real.cos (Real.pi / (2 * α)), (mul_pos ht (cos_pi_div_two_mul_pos hα)).le⟩
  have hs_pos : 0 < (s : ℝ) := mul_pos ht (cos_pi_div_two_mul_pos hα)
  have hs_ne : s ≠ 0 := by exact_mod_cast hs_pos.ne'
  have hcauchy_nonneg : ∀ (μ x : ℝ), 0 ≤ ProbabilityTheory.cauchyPDFReal μ s x := by
    intro μ x
    rw [ProbabilityTheory.cauchyPDFReal_def]
    positivity
  have h_cauchy_int : ∀ μ : ℝ,
      (∫ x : ℝ, Complex.exp ((γ * x : ℝ) * Complex.I) *
        (ProbabilityTheory.cauchyPDFReal μ s x : ℂ)) =
        Complex.exp ((μ * γ : ℝ) * Complex.I - |(s : ℝ) * γ|) := by
    intro μ
    have h1 :
        (∫ x : ℝ, Complex.exp ((γ * x : ℝ) * Complex.I) *
          (ProbabilityTheory.cauchyPDFReal μ s x : ℂ)) =
          charFun (ProbabilityTheory.cauchyMeasure μ s) γ := by
      rw [charFun_apply_real, ProbabilityTheory.cauchyMeasure_of_scale_ne_zero μ hs_ne]
      unfold ProbabilityTheory.cauchyPDF
      rw [TauCeti.Probability.integral_withDensity_ofReal
        (ProbabilityTheory.measurable_cauchyPDFReal μ s).aemeasurable
        (Eventually.of_forall (hcauchy_nonneg μ))]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Complex.real_smul]
      push_cast; ring
    rw [h1, TauCeti.Probability.charFun_cauchyMeasure μ s γ]
    congr 1
    rw [abs_mul, abs_of_pos hs_pos]
    push_cast; ring
  have hint_c : ∀ μ : ℝ,
      Integrable (fun x : ℝ ↦ Complex.exp ((γ * x : ℝ) * Complex.I) *
        (ProbabilityTheory.cauchyPDFReal μ s x : ℂ)) volume := by
    intro μ
    refine (ProbabilityTheory.integrable_cauchyPDFReal μ (γ := s)).mono'
      ((Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul measurable_id)).mul measurable_const)).mul
        (Complex.continuous_ofReal.measurable.comp
          (ProbabilityTheory.measurable_cauchyPDFReal μ s))).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (hcauchy_nonneg μ x)]
  have h_rhs :
      (∫ x : ℝ, Complex.exp ((γ * x : ℝ) * Complex.I) * (cauchyMixturePDF α p t x : ℂ)) =
        (p : ℂ) * Complex.exp (((t * Real.sin (Real.pi / (2 * α))) * γ : ℝ) * Complex.I -
          |(s : ℝ) * γ|) +
        ((1 - p : ℝ) : ℂ) *
          Complex.exp (((-t * Real.sin (Real.pi / (2 * α))) * γ : ℝ) * Complex.I -
            |(s : ℝ) * γ|) := by
    have hcongr :
        (fun x : ℝ ↦ Complex.exp ((γ * x : ℝ) * Complex.I) * (cauchyMixturePDF α p t x : ℂ)) =
          fun x : ℝ ↦
            (p : ℂ) * (Complex.exp ((γ * x : ℝ) * Complex.I) *
              (ProbabilityTheory.cauchyPDFReal (t * Real.sin (Real.pi / (2 * α))) s x : ℂ)) +
            ((1 - p : ℝ) : ℂ) * (Complex.exp ((γ * x : ℝ) * Complex.I) *
              (ProbabilityTheory.cauchyPDFReal (-t * Real.sin (Real.pi / (2 * α))) s x : ℂ)) := by
      ext x
      rw [cauchyMixturePDF_eq_cauchyPDFReal hα ht p x]
      push_cast; ring
    rw [hcongr, integral_add ((hint_c _).const_mul _) ((hint_c _).const_mul _),
      integral_const_mul, integral_const_mul, h_cauchy_int, h_cauchy_int]
  rw [subordinatedAsymmetricFresnelCharFun_eq hα_pos hθ0 hθ1 ht.le p γ, h_rhs, hαθ, hang,
    Real.rpow_one]
  have hcos_ne : Real.cos (Real.pi / (2 * α)) ≠ 0 := (cos_pi_div_two_mul_pos hα).ne'
  have htan : Real.cos (Real.pi / (2 * α)) * Real.tan (Real.pi / (2 * α)) =
      Real.sin (Real.pi / (2 * α)) := by
    rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos_ne]
  have hs_abs : |(s : ℝ) * γ| = t * Real.cos (Real.pi / (2 * α)) * |γ| := by
    dsimp [s]; rw [abs_mul, abs_of_pos hs_pos]; rfl
  have hsgn_abs : Real.sign γ * |γ| = γ := by
    rcases lt_trichotomy γ 0 with hlt | rfl | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · simp
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
  rw [hs_abs]
  congr 2
  · congr 1
    have h1 : Real.cos (Real.pi / (2 * α)) * Real.tan (Real.pi / (2 * α)) *
        Real.sign γ * |γ| = Real.sin (Real.pi / (2 * α)) * γ := by
      rw [htan, mul_assoc, hsgn_abs]
    have h1c : ((Real.cos (Real.pi / (2 * α)) : ℝ) : ℂ) *
        ((Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ) * (Real.sign γ : ℂ) * ((|γ| : ℝ) : ℂ) =
        ((Real.sin (Real.pi / (2 * α)) * γ : ℝ) : ℂ) := by
      exact_mod_cast h1
    calc -((t : ℂ) * ((|γ| : ℝ) : ℂ) * ((Real.cos (Real.pi / (2 * α)) : ℝ) : ℂ) *
          (1 - Complex.I * ((Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ) * (Real.sign γ : ℂ)))
        = -((t : ℂ) * ((Real.cos (Real.pi / (2 * α)) : ℝ) : ℂ) * ((|γ| : ℝ) : ℂ)) +
            Complex.I * (t : ℂ) *
              (((Real.cos (Real.pi / (2 * α)) : ℝ) : ℂ) *
                ((Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ) * (Real.sign γ : ℂ) *
                ((|γ| : ℝ) : ℂ)) := by ring
      _ = _ := by rw [h1c]; push_cast; ring
  · congr 1
    have h1 : Real.cos (Real.pi / (2 * α)) * Real.tan (Real.pi / (2 * α)) *
        Real.sign γ * |γ| = Real.sin (Real.pi / (2 * α)) * γ := by
      rw [htan, mul_assoc, hsgn_abs]
    have h1c : ((Real.cos (Real.pi / (2 * α)) : ℝ) : ℂ) *
        ((Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ) * (Real.sign γ : ℂ) * ((|γ| : ℝ) : ℂ) =
        ((Real.sin (Real.pi / (2 * α)) * γ : ℝ) : ℂ) := by
      exact_mod_cast h1
    calc -((t : ℂ) * ((|γ| : ℝ) : ℂ) * ((Real.cos (Real.pi / (2 * α)) : ℝ) : ℂ) *
          (1 + Complex.I * ((Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ) * (Real.sign γ : ℂ)))
        = -((t : ℂ) * ((Real.cos (Real.pi / (2 * α)) : ℝ) : ℂ) * ((|γ| : ℝ) : ℂ)) -
            Complex.I * (t : ℂ) *
              (((Real.cos (Real.pi / (2 * α)) : ℝ) : ℂ) *
                ((Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ) * (Real.sign γ : ℂ) *
                ((|γ| : ℝ) : ℂ)) := by ring
      _ = _ := by rw [h1c]; push_cast; ring

/-- Symmetric ($p = 1/2$) specialization at $\theta = 1/\alpha$ for `1 < α`, `0 < t`,
and `γ : ℝ`. -/
theorem subordinatedSymmetricFresnel_cauchy_charFun_eq_fourier_cauchyMixturePDF
    {α t : ℝ} (hα : 1 < α) (ht : 0 < t) (γ : ℝ) :
    subordinatedSymmetricFresnelCharFun α (1 / α) t γ =
      ∫ x : ℝ, Complex.exp ((γ * x : ℝ) * Complex.I) * (cauchyMixturePDF α (1 / 2) t x : ℂ) := by
  have hα_pos : 0 < α := by linarith
  rw [← subordinatedAsymmetricFresnelCharFun_half hα_pos]
  exact subordinatedAsymmetricFresnel_cauchy_charFun_eq_fourier_cauchyMixturePDF hα ht (1 / 2) γ

/-! ### 4. Compiling Counterexamples and Sharp Repairs for Source Discrepancies -/

/-- Counterexample 1a to Section 4 line 368: at $\nu = 1 \in (0, 2)$, the tangent denominator
$\tan(\pi\nu/2) = \tan(\pi/2)$ is undefined (pole of $\tan$), so no $\alpha > 1$ and
$\theta \in (0, 1)$ can satisfy $\alpha\theta = 1$ with $\beta = -\tan(\pi\theta/2)/\tan(\pi\nu/2)$
non-zero. -/
theorem erratum_paramvalues_counterexample_nu_one :
    (1 : ℝ) ∈ Ioo (0 : ℝ) 2 ∧
      ¬ ∃ (α θ : ℝ), 1 < α ∧ 0 < θ ∧ θ < 1 ∧ α * θ = 1 ∧
        -(Real.tan (Real.pi * θ / 2) / Real.tan (Real.pi * (α * θ) / 2)) = 1 / 2 := by
  refine ⟨⟨zero_lt_one, by norm_num⟩, ?_⟩
  rintro ⟨α, θ, _, _, _, h1, hβ⟩
  rw [h1, mul_one, Real.tan_pi_div_two, div_zero, neg_zero] at hβ
  norm_num at hβ

/-- Counterexample 1b to Section 4 line 368: for $\nu = 1/2 \in (0, 2)$ and
$\beta = 1/2 \in (-1, 1) \setminus \{0\}$, there do NOT exist $\alpha > 1$ and $\theta \in (0, 1)$
satisfying $\alpha\theta = \nu$ and $\beta = -\tan(\pi\theta/2)/\tan(\pi\alpha\theta/2)$ (because
both tangents are strictly positive, forcing $\beta < 0$). -/
theorem erratum_paramvalues_counterexample_same_sign :
    (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 2 ∧ (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 ∧ (1 / 2 : ℝ) ≠ 0 ∧
      ¬ ∃ (α θ : ℝ), 1 < α ∧ 0 < θ ∧ θ < 1 ∧ α * θ = 1 / 2 ∧
        -(Real.tan (Real.pi * θ / 2) / Real.tan (Real.pi * (α * θ) / 2)) = 1 / 2 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  rintro ⟨α, θ, _, hθ0, hθ1, hhalf, hβ⟩
  have ht1 : 0 < Real.tan (Real.pi * θ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by nlinarith [Real.pi_pos])
  have ht2 : 0 < Real.tan (Real.pi * (α * θ) / 2) := by
    rw [hhalf]
    exact Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by nlinarith [Real.pi_pos])
  have hneg : -(Real.tan (Real.pi * θ / 2) / Real.tan (Real.pi * (α * θ) / 2)) < 0 :=
    neg_lt_zero.mpr (div_pos ht1 ht2)
  linarith

/-- Counterexample 1c to Section 4 line 368: for $\alpha = 8/5 > 1$ and $\theta = 9/10 \in (0, 1)$
(so $\nu = \alpha\theta = 36/25 \in (1, 2)$), the skewness parameter
$\beta = -\tan(\pi\theta/2)/\tan(\pi\alpha\theta/2)$ satisfies $|\beta| > 1$, violating the
stable skewness constraint $\beta \in [-1, 1]$ because $(\alpha + 1)\theta = 117/50 > 2$. -/
theorem erratum_paramvalues_counterexample_skew_bound :
    1 < (8 / 5 : ℝ) ∧ 0 < (9 / 10 : ℝ) ∧ (9 / 10 : ℝ) < 1 ∧
      (8 / 5 : ℝ) * (9 / 10) ∈ Ioo (1 : ℝ) 2 ∧
      1 < |-(Real.tan (Real.pi * (9 / 10) / 2) /
            Real.tan (Real.pi * ((8 / 5) * (9 / 10)) / 2))| := by
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  have h1 : Real.pi * (9 / 10) / 2 = Real.pi / 2 - Real.pi / 20 := by ring
  have h2 : Real.pi * ((8 / 5 : ℝ) * (9 / 10)) / 2 = 11 * Real.pi / 50 + Real.pi / 2 := by ring
  have htan_add :
      Real.tan (11 * Real.pi / 50 + Real.pi / 2) = -(Real.tan (11 * Real.pi / 50))⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two,
      Real.tan_eq_sin_div_cos]
    field_simp
  rw [h1, h2, Real.tan_pi_div_two_sub, htan_add, abs_neg]
  have htan20_pos : 0 < Real.tan (Real.pi / 20) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
  have htan50_pos : 0 < Real.tan (11 * Real.pi / 50) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
  have htan_lt : Real.tan (Real.pi / 20) < Real.tan (11 * Real.pi / 50) :=
    Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  rw [div_neg, abs_neg, abs_of_pos (div_pos (inv_pos.mpr htan20_pos) (inv_pos.mpr htan50_pos)),
    div_eq_mul_inv, inv_inv, ← div_eq_inv_mul, one_lt_div htan20_pos]
  exact htan_lt

/-- Sharp repair for Section 4 line 368: for any $\nu \in (0, 2) \setminus \{1\}$ and
$\beta \in (-1, 1)$ satisfying the sign compatibility condition $(\nu - 1)\beta > 0$ (i.e.,
$\beta \in (-1, 0)$ when $\nu \in (0, 1)$, and $\beta \in (0, 1)$ when $\nu \in (1, 2)$),
there exist unique $\alpha > 1$ and $\theta \in (0, 1)$ such that $\alpha\theta = \nu$ and
$\beta = -\tan(\pi\theta/2)/\tan(\pi\alpha\theta/2)$. -/
theorem erratum_paramvalues_sharp_repair
    {ν β : ℝ} (hν0 : 0 < ν) (hν2 : ν < 2) (hν1 : ν ≠ 1)
    (hβ_lo : -1 < β) (hβ_hi : β < 1) (hsign : 0 < (ν - 1) * β) :
    ∃ (α θ : ℝ), 1 < α ∧ 0 < θ ∧ θ < 1 ∧ α * θ = ν ∧
      -(Real.tan (Real.pi * θ / 2) / Real.tan (Real.pi * (α * θ) / 2)) = β := by
  let T : ℝ := -β * Real.tan (Real.pi * ν / 2)
  have hT_pos : 0 < T := by
    rcases lt_or_gt_of_ne hν1 with hlt | hgt
    · have hβ_neg : β < 0 := by nlinarith
      have htan_pos : 0 < Real.tan (Real.pi * ν / 2) :=
        Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by nlinarith [Real.pi_pos])
      dsimp [T]; nlinarith
    · have hβ_pos : 0 < β := by nlinarith
      have hsplit : Real.pi * ν / 2 = Real.pi * (ν - 1) / 2 + Real.pi / 2 := by ring
      have hsin_pos : 0 < Real.sin (Real.pi * (ν - 1) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
      have hcos_pos : 0 < Real.cos (Real.pi * (ν - 1) / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      have htan_neg : Real.tan (Real.pi * ν / 2) < 0 := by
        rw [hsplit, Real.tan_eq_sin_div_cos, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
        exact div_neg_of_pos_of_neg hcos_pos (neg_lt_zero.mpr hsin_pos)
      dsimp [T]; nlinarith
  let θ : ℝ := (2 / Real.pi) * Real.arctan T
  let α : ℝ := ν / θ
  have hθ0 : 0 < θ := mul_pos (by positivity) (Real.arctan_pos.mpr hT_pos)
  have hθ_lt_min : θ < min 1 ν := by
    rcases lt_or_gt_of_ne hν1 with hlt | hgt
    · rw [min_eq_right hlt.le]
      have hβ_neg : β < 0 := by nlinarith
      have htan_pos : 0 < Real.tan (Real.pi * ν / 2) :=
        Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by nlinarith [Real.pi_pos])
      have hT_lt : T < Real.tan (Real.pi * ν / 2) := by dsimp [T]; nlinarith
      have harctan_lt : Real.arctan T < Real.pi * ν / 2 := by
        calc Real.arctan T < Real.arctan (Real.tan (Real.pi * ν / 2)) :=
              Real.arctan_strictMono hT_lt
          _ = Real.pi * ν / 2 :=
              Real.arctan_tan (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      dsimp [θ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]
      linarith
    · rw [min_eq_left hgt.le]
      have harctan_lt : Real.arctan T < Real.pi / 2 := Real.arctan_lt_pi_div_two T
      dsimp [θ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]
      linarith
  have hθ1 : θ < 1 := lt_of_lt_of_le hθ_lt_min (min_le_left _ _)
  have hθν : θ < ν := lt_of_lt_of_le hθ_lt_min (min_le_right _ _)
  have hα1 : 1 < α := (one_lt_div hθ0).mpr hθν
  have hαθ : α * θ = ν := div_mul_cancel₀ ν hθ0.ne'
  have htan_θ : Real.tan (Real.pi * θ / 2) = T := by
    have harg : Real.pi * θ / 2 = Real.arctan T := by
      dsimp [θ]; field_simp [Real.pi_ne_zero]
    rw [harg, Real.tan_arctan]
  have htan_ν_ne : Real.tan (Real.pi * ν / 2) ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]
    refine div_ne_zero (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_pos])).ne' ?_
    intro hcos
    rw [Real.cos_eq_zero_iff] at hcos
    rcases hcos with ⟨k, hk⟩
    have hν_eq : (2 * (k : ℝ) + 1) = ν := by
      have hmul : (2 * (k : ℝ) + 1) * Real.pi = ν * Real.pi := by nlinarith [Real.pi_pos]
      exact mul_right_cancel₀ Real.pi_ne_zero hmul
    have hk_lo : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast hν_eq ▸ hν0
    have hk_hi : 2 * k + 1 < (2 : ℤ) := by exact_mod_cast hν_eq ▸ hν2
    have hk0 : k = 0 := by omega
    rw [hk0] at hν_eq
    norm_num at hν_eq
    exact hν1 hν_eq.symm
  refine ⟨α, θ, hα1, hθ0, hθ1, hαθ, ?_⟩
  rw [hαθ, htan_θ]
  dsimp [T]
  rw [neg_mul, neg_div, neg_neg]
  exact mul_div_cancel_right₀ β htan_ν_ne

/-- Counterexample to Section 5 Eq. (48) (`\label{asymm_genuineprob}`, line 398): at
$\alpha = 2$, $\theta = 1/2$, $p = 1$, $t = 1$, and $\gamma = 1$, the true characteristic function
$\mathbb{E}[e^{\mathrm{i} Y_{4, 1/2}^{(1)}(1)}] = \exp(-(1 - \mathrm{i})/\sqrt{2})$ has
strictly positive imaginary part $\sin(1/\sqrt{2}) e^{-1/\sqrt{2}} > 0$, whereas Eq. (48) in the
manuscript swaps $p$ and $1 - p$ and yields $\exp(-(1 + \mathrm{i})/\sqrt{2})$ with strictly
negative imaginary part $-\sin(1/\sqrt{2}) e^{-1/\sqrt{2}} < 0$. -/
theorem erratum_asymm_genuineprob_counterexample :
    subordinatedAsymmetricFresnelCharFun 2 1 (1 / 2) 1 1 =
      Complex.exp (-(((1 : ℂ) - Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ))) ∧
    0 < (subordinatedAsymmetricFresnelCharFun 2 1 (1 / 2) 1 1).im ∧
    (Complex.exp (-(((1 : ℂ) + Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ)))).im < 0 := by
  have heval :
      subordinatedAsymmetricFresnelCharFun 2 1 (1 / 2) 1 1 =
        Complex.exp (-(((1 : ℂ) - Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ))) := by
    rw [subordinatedAsymmetricFresnelCharFun_eq (by norm_num) (by norm_num) (by norm_num)
      zero_le_one 1 1]
    have hang : Real.pi * (1 / 2 : ℝ) / 2 = Real.pi / 4 := by ring
    have hexp : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rw [hang, hexp, Real.cos_pi_div_four, Real.tan_pi_div_four, abs_one, Real.one_rpow,
      Real.sign_one]
    push_cast
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) / 2 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
      field_simp [hne]; rw [sq, hsq]
    simp only [one_mul, sub_self, zero_mul, add_zero, mul_one]
    congr 1
    calc -(((Real.sqrt 2 : ℝ) : ℂ) / 2 * (1 - Complex.I))
        = -(((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 - Complex.I)) := by rw [h2]
      _ = -(((1 : ℂ) - Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ)) := by rw [div_eq_inv_mul]
  have harg1 :
      -(((1 : ℂ) - Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ)) =
        ((-(1 / Real.sqrt 2) : ℝ) : ℂ) + ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; rw [div_eq_mul_inv]; ring
  have harg2 :
      -(((1 : ℂ) + Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ)) =
        ((-(1 / Real.sqrt 2) : ℝ) : ℂ) + ((-(1 / Real.sqrt 2) : ℝ) : ℂ) * Complex.I := by
    push_cast; rw [div_eq_mul_inv]; ring
  have hsin_pos : 0 < Real.sin (1 / Real.sqrt 2) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    have h1 : 1 / Real.sqrt 2 ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    linarith [Real.two_le_pi]
  refine ⟨heval, ?_, ?_⟩
  · rw [heval, harg1, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_mul, zero_add, mul_one]
    exact mul_pos (Real.exp_pos _) hsin_pos
  · rw [harg2, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp, Real.sin_neg]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_mul, zero_add, mul_one]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_lt_zero.mpr hsin_pos)

end

end Papers.arxiv_2212_06913
