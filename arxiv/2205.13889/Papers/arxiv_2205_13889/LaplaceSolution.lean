module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Rybczyński, Zbigniew Włodarczyk,
   "Non-exponential decay in classical stochastic processes with memory", arXiv:2205.13889 (v1),
   https://arxiv.org/abs/2205.13889, DOI: https://doi.org/10.5506/APhysPolB.54.2-A2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Papers.arxiv_2205_13889.MemoryMaster

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Cauchy
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Laplace-Transform Formal Solution and Noise Correlator (Appendix A, Part 1)

Formalizes the Laplace-transform derivations in Appendix A (`sec:Appendix`, Eqs. (A1), (A3),
(A4), (A5)) of Rybczyński and Włodarczyk (`arXiv:2205.13889v1`):

1. **Kernel Laplace transform & characteristic polynomial (Eq. (A4), L267)**:
   `laplaceTransform_memoryKernel` evaluates
   $\mathcal{L}[\gamma e^{-|t|/\tau}](s) = \tau \gamma / (\tau s + 1)$ (`kernelLaplace`),
   establishes `s + K(s) = (\tau s^2 + s + \tau\gamma) / (\tau s + 1)`, and formalizes the
   Line 267 erratum (`charPoly_l267_discrepancy`, `charPoly_l267_counterexample`) where the paper
   omits $\tau$ in the constant term ($s + \tau s^2 + \gamma = 0$ instead of
   $s + \tau s^2 + \tau\gamma = 0$).
2. **Pathwise Laplace transform, 2D noise correlator, and variance identity (Eqs. (A1), (A3),
   (A5))**: Laplace derivative and convolution identities (`laplaceTransform_deriv`,
   `laplaceTransform_conv`), pathwise Eq. (A1) (`pathwise_master_laplace_eq`), exact 2D Laplace
   transform of $\gamma e^{-|t-t'|/\tau}$ (`noiseLaplace2D_expCorrelator`) with the Line 264 /
   Eq. (A5) missing-$\tau$ erratum (`noiseLaplace2D_l264_discrepancy`,
   `noiseLaplace2D_l264_counterexample`), and the two-time covariance identity Eq. (A3)
   (`covariance_laplace_2D_eq`).
3. **Joint non-vacuity stochastic witnesses**: `exists_noiseLaplace2D_stochastic_witness`
   (stationary mean-zero Cauchy-frequency cosine/sine process on `Bool × Bool × ℝ` realizing Eq.
   (A5)) and `exists_covariance_laplace_witness` (Bernoulli master-equation witness realizing Eqs.
   (A1) and (A3)).

Residue evaluation and Bromwich contour inversion recovering `survivalOverdamped` (Eq. (11)),
`survivalCritical`, and `survivalUnderdamped` live in
`Papers.arxiv_2205_13889.BromwichInversion`.

Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2205_13889

open Complex Filter MeasureTheory Set Topology
open scoped Interval

/-! ### 1. Kernel Laplace Transform (Eq. (A4)), Rational Form, and Line 267 Erratum -/

private lemma re_pos_ne_zero {z : ℂ} (hz : 0 < z.re) : z ≠ 0 :=
  fun h ↦ by simp [h] at hz

private lemma one_add_tau_mul_ne_zero {τ : ℝ} (hτ : 0 < τ) {s : ℂ} (hs : -1 / τ < s.re) :
    (τ : ℂ) * s + 1 ≠ 0 := by
  refine re_pos_ne_zero ?_
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.one_re]
  have hmul : τ * (-1 / τ) < τ * s.re := mul_lt_mul_of_pos_left hs hτ
  have hneg : τ * (-1 / τ) = -1 := by field_simp [hτ.ne']
  linarith

/-- Laplace transform of the exponential memory kernel,
$K(s) = \tau \gamma / (\tau s + 1)$ (Eq. (A4), with $K(s)$ misprinted as $K(t)$ on L259). -/
noncomputable def kernelLaplace (γ τ : ℝ) (s : ℂ) : ℂ :=
  (γ * τ : ℂ) / ((τ : ℂ) * s + 1)
theorem kernelLaplace_def (γ τ : ℝ) :
    kernelLaplace γ τ = fun s ↦ (γ * τ : ℂ) / ((τ : ℂ) * s + 1) := by rfl
@[simp, grind =] theorem kernelLaplace_apply (γ τ : ℝ) (s : ℂ) :
    kernelLaplace γ τ s = (γ * τ : ℂ) / ((τ : ℂ) * s + 1) := by rfl

/-- Characteristic quadratic polynomial $\tau s^2 + s + \tau \gamma$ of $s + K(s)$. -/
noncomputable def charPoly (γ τ : ℝ) (s : ℂ) : ℂ :=
  (τ : ℂ) * s ^ 2 + s + (τ : ℂ) * (γ : ℂ)
theorem charPoly_def (γ τ : ℝ) :
    charPoly γ τ = fun s ↦ (τ : ℂ) * s ^ 2 + s + (τ : ℂ) * (γ : ℂ) := by rfl
@[simp, grind =] theorem charPoly_apply (γ τ : ℝ) (s : ℂ) :
    charPoly γ τ s = (τ : ℂ) * s ^ 2 + s + (τ : ℂ) * (γ : ℂ) := by rfl

/-- Bromwich integrand factor $P_0 / (s + K(s))$ from Eq. (A2). -/
noncomputable def meanLaplaceRatio (P₀ γ τ : ℝ) (s : ℂ) : ℂ :=
  (P₀ : ℂ) / (s + kernelLaplace γ τ s)
theorem meanLaplaceRatio_def (P₀ γ τ : ℝ) :
    meanLaplaceRatio P₀ γ τ = fun s ↦ (P₀ : ℂ) / (s + kernelLaplace γ τ s) := by rfl
@[simp, grind =] theorem meanLaplaceRatio_apply (P₀ γ τ : ℝ) (s : ℂ) :
    meanLaplaceRatio P₀ γ τ s = (P₀ : ℂ) / (s + kernelLaplace γ τ s) := by rfl

/-- Cleared rational form $P_0 (\tau s + 1) / (\tau s^2 + s + \tau \gamma)$ of
`meanLaplaceRatio P₀ γ τ s`, analytic away from the roots of `charPoly γ τ` (including at
$s = -1 / \tau$ when $\gamma \neq 0$). -/
noncomputable def meanLaplaceRational (P₀ γ τ : ℝ) (s : ℂ) : ℂ :=
  (P₀ : ℂ) * ((τ : ℂ) * s + 1) / charPoly γ τ s
theorem meanLaplaceRational_def (P₀ γ τ : ℝ) : meanLaplaceRational P₀ γ τ =
    fun s ↦ (P₀ : ℂ) * ((τ : ℂ) * s + 1) / charPoly γ τ s := by rfl
@[simp, grind =] theorem meanLaplaceRational_apply (P₀ γ τ : ℝ) (s : ℂ) :
    meanLaplaceRational P₀ γ τ s = (P₀ : ℂ) * ((τ : ℂ) * s + 1) / charPoly γ τ s := by rfl

private lemma cexp_neg_mul_expCorrelator_eqOn (γ τ : ℝ) (s : ℂ) : Set.EqOn
    (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (γ * expCorrelator τ t : ℂ))
    (fun t : ℝ ↦ (γ : ℂ) * Complex.exp (-(s + ((1 / τ : ℝ) : ℂ)) * (t : ℂ)))
    (Set.Ioi 0) := fun t ht ↦ by
  dsimp only; rw [expCorrelator_of_nonneg τ (le_of_lt (Set.mem_Ioi.mp ht)),
    Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring

theorem integrableOn_cexp_neg_mul_expCorrelator (γ : ℝ) {τ : ℝ} {s : ℂ} (hs : -1 / τ < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (γ * expCorrelator τ t : ℂ))
      (Set.Ioi 0) := by
  have ha : (-(s + ((1 / τ : ℝ) : ℂ))).re < 0 := by
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
    linarith [show -(1 / τ) < s.re by rwa [neg_div] at hs]
  have hint : IntegrableOn
      (fun t : ℝ ↦ (γ : ℂ) * Complex.exp (-(s + ((1 / τ : ℝ) : ℂ)) * (t : ℂ))) (Set.Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi ha 0).const_mul (γ : ℂ)
  exact hint.congr_fun (cexp_neg_mul_expCorrelator_eqOn γ τ s).symm measurableSet_Ioi

/-- **Kernel Laplace transform (Eq. (A4))**: for $\tau > 0$ and $\mathrm{Re}(s) > -1 / \tau$,
$\mathcal{L}[\gamma e^{-|t|/\tau}](s) = \tau \gamma / (\tau s + 1)$. -/
theorem laplaceTransform_memoryKernel (γ : ℝ) {τ : ℝ} (hτ : 0 < τ) {s : ℂ}
    (hs : -1 / τ < s.re) :
    LaplaceTransform.laplaceTransform (fun t ↦ γ * expCorrelator τ t) s =
      kernelLaplace γ τ s := by
  rw [LaplaceTransform.laplaceTransform_def, kernelLaplace_apply]
  simp_rw [Complex.ofReal_mul]
  have ha : (-(s + ((1 / τ : ℝ) : ℂ))).re < 0 := by
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
    linarith [show -(1 / τ) < s.re by rwa [neg_div] at hs]
  rw [setIntegral_congr_fun measurableSet_Ioi (cexp_neg_mul_expCorrelator_eqOn γ τ s),
    integral_const_mul, integral_exp_mul_complex_Ioi ha 0]
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hden : (τ : ℂ) * s + 1 ≠ 0 := one_add_tau_mul_ne_zero hτ hs
  have hadd : s + ((1 / τ : ℝ) : ℂ) ≠ 0 := fun h0 ↦ hden <| by
    have := congrArg ((τ : ℂ) * ·) h0
    push_cast at this; rwa [mul_add, mul_one_div_cancel hτc, mul_zero] at this
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, mul_one_div]
  rw [div_eq_div_iff hadd hden]; push_cast; field_simp [hτc]

theorem add_kernelLaplace_eq {γ τ : ℝ} {s : ℂ} (hden : (τ : ℂ) * s + 1 ≠ 0) :
    s + kernelLaplace γ τ s = charPoly γ τ s / ((τ : ℂ) * s + 1) := by
  rw [kernelLaplace_apply, charPoly_apply, eq_div_iff hden, add_mul, div_mul_cancel₀ _ hden]; ring

theorem add_kernelLaplace_eq_zero_iff {γ τ : ℝ} {s : ℂ} (hden : (τ : ℂ) * s + 1 ≠ 0) :
    s + kernelLaplace γ τ s = 0 ↔ charPoly γ τ s = 0 := by
  rw [add_kernelLaplace_eq hden, div_eq_zero_iff]; simp [hden]

theorem meanLaplaceRatio_eq_rational {P₀ γ τ : ℝ} {s : ℂ} (hden : (τ : ℂ) * s + 1 ≠ 0) :
    meanLaplaceRatio P₀ γ τ s = meanLaplaceRational P₀ γ τ s := by
  rw [meanLaplaceRatio_apply, meanLaplaceRational_apply, add_kernelLaplace_eq hden,
    div_div_eq_mul_div]

/-- **Line 267 Erratum (General Discrepancy)**: whenever $\tau \neq 1$ and $\gamma \neq 0$,
no zero of $s + K(s)$ away from $-1/\tau$ can satisfy the paper's misprinted equation
$s + \tau s^2 + \gamma = 0$; the true numerator of $s + K(s)$ is $s + \tau s^2 + \tau\gamma$. -/
theorem charPoly_l267_discrepancy {γ τ : ℝ} (hγ : γ ≠ 0) (hτ : τ ≠ 1) {s : ℂ}
    (hden : (τ : ℂ) * s + 1 ≠ 0) (hzero : s + kernelLaplace γ τ s = 0) :
    s + (τ : ℂ) * s ^ 2 + (γ : ℂ) ≠ 0 := by
  have hchar : charPoly γ τ s = 0 := (add_kernelLaplace_eq_zero_iff hden).mp hzero
  rw [charPoly_apply] at hchar; intro hbad
  rcases mul_eq_zero.mp (by linear_combination hchar - hbad :
    ((τ : ℂ) - 1) * (γ : ℂ) = 0) with h | h
  exacts [hτ (Complex.ofReal_inj.mp (sub_eq_zero.mp h)), hγ (Complex.ofReal_inj.mp h)]

/-- **Line 267 Erratum (Concrete Counterexamples)**: at $\tau = 2$, $s = -1/3$ is a genuine zero
of $s + K(s)$ for $\gamma = 1/18$ that fails $s + \tau s^2 + \gamma = 0$, while at $\gamma = 1/8$,
$s = -1/4$ solves $s + \tau s^2 + \gamma = 0$ yet $s + K(s) \neq 0$. -/
theorem charPoly_l267_counterexample :
    ((-1 / 3 : ℂ) + kernelLaplace (1 / 18) 2 (-1 / 3) = 0 ∧
      (-1 / 3 : ℂ) + (2 : ℂ) * (-1 / 3 : ℂ) ^ 2 + ((1 / 18 : ℝ) : ℂ) ≠ 0) ∧
    ((-1 / 4 : ℂ) + (2 : ℂ) * (-1 / 4 : ℂ) ^ 2 + ((1 / 8 : ℝ) : ℂ) = 0 ∧
      (-1 / 4 : ℂ) + kernelLaplace (1 / 8) 2 (-1 / 4) ≠ 0) := by
  simp only [kernelLaplace_apply]; push_cast; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num

/-! ### 2. Pathwise Laplace Identity (Eq. (A1)), 2D Correlator (Eq. (A5)), and Eq. (A3) -/

/-- **Laplace transform of a derivative**: if $P$ is continuous on $[0, \infty)$ with derivative
$P'$ on $(0, \infty)$ and $e^{-s t} P(t) \to 0$ as $t \to \infty$, then
$\mathcal{L}[P'](s) = s\,\mathcal{L}[P](s) - P(0)$. -/
theorem laplaceTransform_deriv {P P' : ℝ → ℝ} {s : ℂ}
    (hP_cont : ContinuousOn P (Set.Ici 0))
    (hP_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt P (P' t) t)
    (hP_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (P t : ℂ)) (Set.Ioi 0))
    (hP'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (P' t : ℂ)) (Set.Ioi 0))
    (hP_lim : Tendsto (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (P t : ℂ)) atTop (𝓝 0)) :
    LaplaceTransform.laplaceTransform P' s =
      s * LaplaceTransform.laplaceTransform P s - (P 0 : ℂ) := by
  let F : ℝ → ℂ := fun t ↦ Complex.exp (-s * (t : ℂ)) * (P t : ℂ)
  let F' : ℝ → ℂ := fun t ↦ Complex.exp (-s * (t : ℂ)) * (P' t : ℂ)
  have hIoi_eq : ∀ a : ℝ, 0 < a →
      -s * (∫ t in Set.Ioi a, F t) + (∫ t in Set.Ioi a, F' t) = -F a := fun a ha ↦ by
    have hI : ∀ {g : ℝ → ℂ} {b : ℝ}, a ≤ b → IntegrableOn g (Set.Ioi 0) →
        IntervalIntegrable g volume a b := fun {_ _} hab hg ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        (hg.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi ha.le)))
    have hF_deriv : ∀ b, a ≤ b → -s * (∫ t in a..b, F t) + (∫ t in a..b, F' t) = F b - F a :=
      fun b hab ↦ by
        have hFc : ContinuousOn F (Set.Icc a b) :=
          ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * (t : ℂ))).continuousOn).mul
            (Complex.continuous_ofReal.comp_continuousOn
              (hP_cont.mono fun _ hx ↦ ha.le.trans hx.1))
        have hFd : ∀ t ∈ Set.Ioo a b, HasDerivAt F (-s * F t + F' t) t := fun t ht ↦ by
          have hd1 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)))
              (-s * Complex.exp (-s * (t : ℂ))) t :=
            (((hasDerivAt_id t).ofReal_comp.const_mul (-s)).cexp).congr_deriv
              (by simp [mul_comm])
          exact (hd1.mul (hP_deriv t (ha.trans ht.1)).ofReal_comp).congr_deriv
            (by dsimp only [F, F']; ring)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hFc hFd
          (((hI hab hP_int).const_mul (-s)).add (hI hab hP'_int))
        rwa [intervalIntegral.integral_add ((hI hab hP_int).const_mul (-s)) (hI hab hP'_int),
          intervalIntegral.integral_const_mul] at hftc
    have hL := ((intervalIntegral_tendsto_integral_Ioi a
        (hP_int.mono_set (Set.Ioi_subset_Ioi ha.le)) tendsto_id).const_mul (-s)).add
      (intervalIntegral_tendsto_integral_Ioi a
        (hP'_int.mono_set (Set.Ioi_subset_Ioi ha.le)) tendsto_id)
    exact tendsto_nhds_unique (hL.congr' (eventually_atTop.mpr ⟨a, hF_deriv⟩))
      (by simpa [F] using hP_lim.sub_const (F a))
  have hIoi_lim : ∀ g : ℝ → ℂ, IntegrableOn g (Set.Ioi 0) →
      Tendsto (fun a : ℝ ↦ ∫ t in Set.Ioi a, g t) (𝓝[>] 0) (𝓝 (∫ t in Set.Ioi 0, g t)) :=
    fun g hg ↦ by
      have heq : (fun a : ℝ ↦ ∫ t in Set.Ioi a, g t) =ᶠ[𝓝[>] 0]
          fun a ↦ ∫ t in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioi a) g t := by
        filter_upwards [self_mem_nhdsWithin] with a ha
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
          Set.indicator_indicator,
          Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (Set.mem_Ioi.mp ha).le)]
      rw [tendsto_congr' heq]
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖)
        (.of_forall fun a ↦ hg.aestronglyMeasurable.indicator measurableSet_Ioi)
        (.of_forall fun a ↦ .of_forall fun t ↦ by
          rw [Set.indicator_apply]; split_ifs <;> simp [norm_nonneg]) hg.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (Set.mem_Ioi.mp ht))] with a ha
      simp [Set.indicator_of_mem (Set.mem_Ioi.mpr ha)]
  have hP0 : Tendsto (fun a : ℝ ↦ (P a : ℂ)) (𝓝[>] 0) (𝓝 (P 0 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((hP_cont 0 le_rfl).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self))
  have hexp0 : Tendsto (fun a : ℝ ↦ Complex.exp (-s * (a : ℂ))) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((by fun_prop : Continuous fun a : ℝ ↦
      Complex.exp (-s * (a : ℂ))).tendsto 0).mono_left nhdsWithin_le_nhds
  have hF0 : Tendsto (fun a : ℝ ↦ -F a) (𝓝[>] 0) (𝓝 (-(P 0 : ℂ))) := by
    simpa [F] using (hexp0.mul hP0).neg
  have heq0 := tendsto_nhds_unique
    ((((hIoi_lim F hP_int).const_mul (-s)).add (hIoi_lim F' hP'_int)).congr'
      (eventually_nhdsWithin_of_forall hIoi_eq)) hF0
  rw [LaplaceTransform.laplaceTransform_def, LaplaceTransform.laplaceTransform_def]
  change (∫ t in Set.Ioi (0 : ℝ), F' t) = s * (∫ t in Set.Ioi (0 : ℝ), F t) - (P 0 : ℂ)
  linear_combination heq0

private lemma measurePreserving_shear :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.2)) volume volume := by
  refine ⟨by fun_prop, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (by fun_prop) hs, Measure.volume_eq_prod ℝ ℝ,
    Measure.prod_apply_symm (hs.preimage (by fun_prop)), Measure.prod_apply_symm hs]
  congr 1; ext v; exact measure_preimage_add_right volume v ((fun u ↦ (u, v)) ⁻¹' s)

private lemma conv_integrable_and_eq {κ P : ℝ → ℝ} {s : ℂ}
    (hκ_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (κ t : ℂ)) (Set.Ioi 0))
    (hP_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (P t : ℂ)) (Set.Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦
        Complex.exp (-s * (t : ℂ)) * ((∫ r in (0 : ℝ)..t, κ (t - r) * P r : ℝ) : ℂ))
      (Set.Ioi 0) ∧
      LaplaceTransform.laplaceTransform (fun t ↦ ∫ r in (0 : ℝ)..t, κ (t - r) * P r) s =
        LaplaceTransform.laplaceTransform κ s * LaplaceTransform.laplaceTransform P s := by
  let f₁ : ℝ → ℂ := fun u ↦ Complex.exp (-s * (u : ℂ)) * (κ u : ℂ)
  let f₂ : ℝ → ℂ := fun v ↦ Complex.exp (-s * (v : ℂ)) * (P v : ℂ)
  let Φ : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun p ↦ (p.1 + p.2, p.2), invFun := fun q ↦ (q.1 - q.2, q.2)
      left_inv := fun p ↦ by ext <;> simp, right_inv := fun q ↦ by ext <;> simp
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  let H : ℝ × ℝ → ℂ := Set.indicator (Set.Ioi 0 ×ˢ Set.Ioi 0) (fun p ↦ f₁ p.1 * f₂ p.2)
  let G : ℝ → ℝ → ℂ := fun t v ↦ H (Φ.symm (t, v))
  have hH_int : Integrable H volume := (integrable_indicator_iff
      (measurableSet_Ioi.prod measurableSet_Ioi)).mpr (by
    have h := hκ_int.smul_prod hP_int
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ] at h)
  have hmp : MeasurePreserving Φ.toMeasurableEquiv volume volume := measurePreserving_shear
  have hG_int : Integrable (Function.uncurry G) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    exact (hmp.integrable_comp_emb Φ.toMeasurableEquiv.measurableEmbedding).mp
      (by simpa [Function.uncurry, G, Function.comp_def] using hH_int)
  have hG_eq : ∀ t v : ℝ, G t v =
      if 0 < v ∧ v < t then Complex.exp (-s * (t : ℂ)) * (κ (t - v) * P v : ℂ) else 0 :=
    fun t v ↦ by
      change Set.indicator _ _ (t - v, v) = _; rw [Set.indicator_apply]
      by_cases h : 0 < v ∧ v < t
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim,
          ite_eq_left_iff.mpr fun hn ↦ (hn ⟨sub_pos.mpr h.2, h.1⟩).elim]
        dsimp only [f₁, f₂]; push_cast; rw [mul_mul_mul_comm, ← Complex.exp_add]; congr 2; ring
      · rw [ite_eq_right_iff.mpr fun hp ↦ (h hp).elim,
          ite_eq_right_iff.mpr fun hp ↦ (h ⟨hp.2, sub_pos.mp hp.1⟩).elim]
  have hinner_ae : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi 0), (∫ v : ℝ, G t v) =
      Complex.exp (-s * (t : ℂ)) * ((∫ r in (0 : ℝ)..t, κ (t - r) * P r : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae hG_int.prod_right_ae] with t ht _
    have heq_t : G t = Set.indicator (Set.Ioo 0 t)
        (fun v ↦ Complex.exp (-s * (t : ℂ)) * (κ (t - v) * P v : ℂ)) :=
      funext fun v ↦ by rw [hG_eq t v, Set.indicator_apply]; simp only [Set.mem_Ioo]
    rw [heq_t, integral_indicator measurableSet_Ioo, integral_const_mul,
      intervalIntegral.integral_of_le (Set.mem_Ioi.mp ht).le, integral_Ioc_eq_integral_Ioo]
    simp_rw [← Complex.ofReal_mul, integral_complex_ofReal]
  refine ⟨hG_int.integral_prod_left.integrableOn.congr hinner_ae, ?_⟩
  rw [LaplaceTransform.laplaceTransform_def, LaplaceTransform.laplaceTransform_def,
    LaplaceTransform.laplaceTransform_def]
  have hL : (∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (-s * (t : ℂ)) * ((∫ r in (0 : ℝ)..t, κ (t - r) * P r : ℝ) : ℂ)) =
      ∫ t : ℝ, ∫ v : ℝ, G t v := by
    rw [← setIntegral_congr_ae measurableSet_Ioi
      ((ae_restrict_iff' measurableSet_Ioi).mp hinner_ae)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
    have h0 : G t = 0 := funext fun v ↦ by
      rw [hG_eq t v]; split_ifs with h; exacts [False.elim (ht (h.1.trans h.2)), rfl]
    simp [h0]
  have hR : (∫ v : ℝ, ∫ t : ℝ, G t v) =
      (∫ u in Set.Ioi (0 : ℝ), f₁ u) * ∫ v in Set.Ioi (0 : ℝ), f₂ v := by
    have hprod := integral_prod_symm (Function.uncurry G) hG_int
    simp only [Function.uncurry] at hprod
    rw [← hprod, ← Measure.volume_eq_prod ℝ ℝ,
      show (∫ q : ℝ × ℝ, G q.1 q.2) = ∫ p : ℝ × ℝ, H p from hmp.symm.integral_comp' H]
    dsimp only [H]
    rw [integral_indicator (measurableSet_Ioi.prod measurableSet_Ioi),
      Measure.volume_eq_prod ℝ ℝ, setIntegral_prod_mul]
  exact hL.trans ((integral_integral_swap hG_int).trans hR)

/-- **Laplace transform of Volterra convolution**:
$\mathcal{L}\bigl[\int_0^t \kappa(t-r) P(r)\,dr\bigr](s) =
\mathcal{L}[\kappa](s)\,\mathcal{L}[P](s)$. -/
theorem laplaceTransform_conv {κ P : ℝ → ℝ} {s : ℂ}
    (hκ_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (κ t : ℂ)) (Set.Ioi 0))
    (hP_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (P t : ℂ)) (Set.Ioi 0)) :
    LaplaceTransform.laplaceTransform (fun t ↦ ∫ r in (0 : ℝ)..t, κ (t - r) * P r) s =
      LaplaceTransform.laplaceTransform κ s * LaplaceTransform.laplaceTransform P s :=
  (conv_integrable_and_eq hκ_int hP_int).2

/-- **Pathwise formal solution in Laplace space (Eq. (A1))**: if $P$ solves the pathwise master
equation $P'(t) = -\int_0^t \kappa(t-r) P(r)\,dr + \eta(t)$ on $(0, \infty)$ with exponential
decay $e^{-s t} P(t) \to 0$, then
$\mathcal{L}[P](s) = (P(0) + \mathcal{L}[\eta](s)) / (s + \mathcal{L}[\kappa](s))$. -/
theorem pathwise_master_laplace_eq {κ P η : ℝ → ℝ} {s : ℂ}
    (hP_cont : ContinuousOn P (Set.Ici 0))
    (hP_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt P
      (-(∫ r in (0 : ℝ)..t, κ (t - r) * P r) + η t) t)
    (hκ_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (κ t : ℂ)) (Set.Ioi 0))
    (hP_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (P t : ℂ)) (Set.Ioi 0))
    (hη_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (η t : ℂ)) (Set.Ioi 0))
    (hP_lim : Tendsto (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (P t : ℂ)) atTop (𝓝 0))
    (hden : s + LaplaceTransform.laplaceTransform κ s ≠ 0) :
    LaplaceTransform.laplaceTransform P s =
      ((P 0 : ℂ) + LaplaceTransform.laplaceTransform η s) /
        (s + LaplaceTransform.laplaceTransform κ s) := by
  let C : ℝ → ℝ := fun t ↦ ∫ r in (0 : ℝ)..t, κ (t - r) * P r
  let fC : ℝ → ℂ := fun t ↦ Complex.exp (-s * (t : ℂ)) * (C t : ℂ)
  obtain ⟨hC_int, hC_eq⟩ := conv_integrable_and_eq hκ_int hP_int
  have heq : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((-C t + η t : ℝ) : ℂ)) =
      fun t : ℝ ↦ (-fC) t + Complex.exp (-s * (t : ℂ)) * (η t : ℂ) :=
    funext fun t ↦ by dsimp only [fC, Pi.neg_apply]; push_cast; ring
  have hderiv_lap := laplaceTransform_deriv hP_cont hP_deriv hP_int
    (heq ▸ hC_int.neg.add hη_int) hP_lim
  have hP'_lap : LaplaceTransform.laplaceTransform (fun t ↦ -C t + η t) s =
      -LaplaceTransform.laplaceTransform C s + LaplaceTransform.laplaceTransform η s := by
    rw [LaplaceTransform.laplaceTransform_def, LaplaceTransform.laplaceTransform_def,
      LaplaceTransform.laplaceTransform_def, heq, integral_add hC_int.neg hη_int]
    simp_rw [Pi.neg_apply]; rw [integral_neg]
  rw [hP'_lap, hC_eq] at hderiv_lap
  rw [eq_div_iff hden]; linear_combination -hderiv_lap

/-- Specialization of Eq. (A1) to the exponential kernel $\kappa(t) = \gamma e^{-|t|/\tau}$. -/
theorem pathwise_master_laplace_expCorrelator {γ τ : ℝ} (hτ : 0 < τ) {P η : ℝ → ℝ} {s : ℂ}
    (hs : -1 / τ < s.re) (hP_cont : ContinuousOn P (Set.Ici 0))
    (hP_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt P
      (-(∫ r in (0 : ℝ)..t, γ * expCorrelator τ (t - r) * P r) + η t) t)
    (hP_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (P t : ℂ)) (Set.Ioi 0))
    (hη_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (η t : ℂ)) (Set.Ioi 0))
    (hP_lim : Tendsto (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (P t : ℂ)) atTop (𝓝 0))
    (hden : s + kernelLaplace γ τ s ≠ 0) :
    LaplaceTransform.laplaceTransform P s =
      ((P 0 : ℂ) + LaplaceTransform.laplaceTransform η s) / (s + kernelLaplace γ τ s) := by
  rw [← laplaceTransform_memoryKernel γ hτ hs] at hden ⊢
  exact pathwise_master_laplace_eq hP_cont hP_deriv
    (by simpa only [Complex.ofReal_mul] using integrableOn_cexp_neg_mul_expCorrelator γ hs)
    hP_int hη_int hP_lim hden

private lemma integrableOn_expCorrelator_2D (γ : ℝ) {τ : ℝ} (hτ : 0 < τ) {s s' : ℂ}
    (hs : 0 < s.re) (hs' : 0 < s'.re) :
    IntegrableOn (fun p : ℝ × ℝ ↦
        Complex.exp (-s * (p.1 : ℂ) - s' * (p.2 : ℂ)) * (γ * expCorrelator τ (p.1 - p.2) : ℂ))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have hprod : IntegrableOn
      (fun p : ℝ × ℝ ↦ |γ| * (Real.exp (-s.re * p.1) * Real.exp (-s'.re * p.2)))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
    have h := ((exp_neg_integrableOn_Ioi 0 hs).smul_prod
      (exp_neg_integrableOn_Ioi 0 hs')).const_mul |γ|
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ] at h
  have hcont : Continuous fun p : ℝ × ℝ ↦
      Complex.exp (-s * (p.1 : ℂ) - s' * (p.2 : ℂ)) * (γ * expCorrelator τ (p.1 - p.2) : ℂ) := by
    have h1 : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-s * (p.1 : ℂ) - s' * (p.2 : ℂ)) := by
      fun_prop
    exact h1.mul (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_expCorrelator τ).comp (continuous_fst.sub continuous_snd))))
  refine hprod.mono' hcont.aestronglyMeasurable
    (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun p _ ↦ ?_)
  rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    Complex.norm_exp, show (-s * (p.1 : ℂ) - s' * (p.2 : ℂ)).re =
      -s.re * p.1 + (-s'.re * p.2) by simp [sub_eq_add_neg], Real.exp_add]
  have hcor : |expCorrelator τ (p.1 - p.2)| ≤ 1 := by
    rw [abs_of_nonneg (expCorrelator_nonneg _ _), expCorrelator_apply, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) hτ.le
  calc Real.exp (-s.re * p.1) * Real.exp (-s'.re * p.2) * (|γ| * |expCorrelator τ (p.1 - p.2)|)
      ≤ Real.exp (-s.re * p.1) * Real.exp (-s'.re * p.2) * (|γ| * 1) := by gcongr
    _ = |γ| * (Real.exp (-s.re * p.1) * Real.exp (-s'.re * p.2)) := by ring

private lemma noiseLaplace2D_wedge {τ : ℝ} (hτ : 0 < τ) {a b : ℂ} (ha : 0 < a.re)
    (hb : 0 < b.re) :
    (∫ p in {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2},
        Complex.exp (-a * (p.1 : ℂ) - b * (p.2 : ℂ)) * (expCorrelator τ (p.1 - p.2) : ℂ)) =
      1 / ((a + b) * (b + ((1 / τ : ℝ) : ℂ))) := by
  let W : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}
  let F : ℝ × ℝ → ℂ := fun p ↦
    Complex.exp (-a * (p.1 : ℂ) - b * (p.2 : ℂ)) * (expCorrelator τ (p.1 - p.2) : ℂ)
  have hW_meas : MeasurableSet W :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  have hW_sub : W ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0 := fun p hp ↦ ⟨hp.1, hp.1.trans hp.2⟩
  have hW_int : Integrable (W.indicator F) volume := (integrable_indicator_iff hW_meas).mpr
    (by simpa [F] using (integrableOn_expCorrelator_2D 1 hτ ha hb).mono_set hW_sub)
  rw [← integral_indicator hW_meas, Measure.volume_eq_prod ℝ ℝ, integral_prod _ hW_int]
  have hbτ : (-(b + ((1 / τ : ℝ) : ℂ))).re < 0 := by
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]; linarith [one_div_pos.mpr hτ]
  have hab : (-(a + b)).re < 0 := by simp only [Complex.neg_re, Complex.add_re]; linarith
  have hinner : ∀ t ∈ Set.Ioi (0 : ℝ), (∫ t' : ℝ, W.indicator F (t, t')) =
      Complex.exp (-(a + b) * (t : ℂ)) / (b + ((1 / τ : ℝ) : ℂ)) := fun t ht ↦ by
    have hind : (fun t' : ℝ ↦ W.indicator F (t, t')) = Set.indicator (Set.Ioi t) fun t' ↦
        Complex.exp (((1 / τ : ℝ) - a) * (t : ℂ)) *
          Complex.exp (-(b + ((1 / τ : ℝ) : ℂ)) * (t' : ℂ)) := funext fun t' ↦ by
      rw [Set.indicator_apply, Set.indicator_apply]
      simp only [W, F, Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_Ioi.mp ht, true_and]
      split_ifs with ht'
      · rw [← expCorrelator_neg, neg_sub, expCorrelator_of_nonneg τ (sub_pos.mpr ht').le,
          Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      · rfl
    rw [hind, integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_exp_mul_complex_Ioi hbτ t, neg_div_neg_eq, ← mul_div_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ))]
  · rw [setIntegral_congr_fun measurableSet_Ioi hinner]; simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_exp_mul_complex_Ioi hab 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]
    rw [← mul_inv]; push_cast; ring
  · intro t ht
    have h0 : (fun t' : ℝ ↦ W.indicator F (t, t')) = 0 := funext fun t' ↦ by
      rw [Set.indicator_apply]; split_ifs with h; exacts [False.elim (ht h.1), rfl]
    simp [h0]

/-- **2D Laplace transform of the exponential noise correlator (Eq. (A5))**: for $\tau > 0$ and
$\mathrm{Re}(s), \mathrm{Re}(s') > 0$,
$$\int_0^\infty\!\!\int_0^\infty e^{-s t - s' t'} \gamma e^{-|t-t'|/\tau}\,dt'\,dt =
  \frac{\gamma \tau (2 + \tau s + \tau s')}{(s + s')(1 + \tau s)(1 + \tau s')}.$$
Note the $\tau$ factor in the numerator (omitted in Eq. (A5), L264). -/
theorem noiseLaplace2D_expCorrelator (γ : ℝ) {τ : ℝ} (hτ : 0 < τ) {s s' : ℂ} (hs : 0 < s.re)
    (hs' : 0 < s'.re) :
    (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
        Complex.exp (-s * (p.1 : ℂ) - s' * (p.2 : ℂ)) * (γ * expCorrelator τ (p.1 - p.2) : ℂ)) =
      (γ * τ : ℂ) * (2 + (τ : ℂ) * s + (τ : ℂ) * s') /
        ((s + s') * (1 + (τ : ℂ) * s) * (1 + (τ : ℂ) * s')) := by
  let F : ℝ × ℝ → ℂ := fun p ↦
    Complex.exp (-s * (p.1 : ℂ) - s' * (p.2 : ℂ)) * (expCorrelator τ (p.1 - p.2) : ℂ)
  have hF_pull : (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
      Complex.exp (-s * (p.1 : ℂ) - s' * (p.2 : ℂ)) * (γ * expCorrelator τ (p.1 - p.2) : ℂ)) =
      (γ : ℂ) * ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), F p := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun p _ ↦ by
      dsimp only [F]; ring
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1}
  have hB_meas : MeasurableSet B := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_snd)
  have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun p hA hB ↦ not_lt_of_ge hA.2 hB.2
  have hAB_union : Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) = A ∪ B := by
    ext p; simp only [Set.mem_prod, Set.mem_Ioi, Set.mem_union, A, B, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ (le_or_gt p.2 p.1).elim (fun h ↦ Or.inl ⟨h2, h⟩)
        (fun h ↦ Or.inr ⟨h1, h⟩),
      fun h ↦ h.elim (fun ⟨h2, hle⟩ ↦ ⟨h2.trans_le hle, h2⟩) (fun ⟨h1, hlt⟩ ↦ ⟨h1, h1.trans hlt⟩)⟩
  have hF_int : IntegrableOn F (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
    simpa [F] using integrableOn_expCorrelator_2D 1 hτ hs hs'
  have hA_val : (∫ p in A, F p) = 1 / ((s' + s) * (s + ((1 / τ : ℝ) : ℂ))) := by
    let A' : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
    have hdiag_null : volume {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      rw [Measure.volume_eq_prod ℝ ℝ,
        Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
      have h0 : (fun x : ℝ ↦ volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2})) = 0 := by
        ext x
        have : (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = {x} := by ext y; simp [eq_comm]
        rw [this]; simp
      rw [h0]; exact lintegral_zero
    have hAE : A =ᵐ[volume] A' := by
      filter_upwards [compl_mem_ae_iff.mpr hdiag_null] with p hp
      simp only [A, A', Set.mem_ofPred_eq]
      exact ⟨fun ⟨h2, hle⟩ ↦ ⟨h2, lt_of_le_of_ne hle (Ne.symm hp)⟩, fun ⟨h2, hlt⟩ ↦ ⟨h2, hlt.le⟩⟩
    rw [setIntegral_congr_set hAE]
    have hswap := setIntegral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      Set.univ Set.univ (fun p : ℝ × ℝ ↦ A'.indicator F p)
    have hA'_meas : MeasurableSet A' := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
    have hind : (∫ p in A', F p) = ∫ p in B,
        Complex.exp (-s' * (p.1 : ℂ) - s * (p.2 : ℂ)) * (expCorrelator τ (p.1 - p.2) : ℂ) := by
      rw [← integral_indicator hA'_meas, ← setIntegral_univ (μ := volume),
        Measure.volume_eq_prod ℝ ℝ, ← Set.univ_prod_univ, ← hswap, Set.univ_prod_univ,
        setIntegral_univ, ← Measure.volume_eq_prod ℝ ℝ,
        show (fun z : ℝ × ℝ ↦ A'.indicator F z.swap) = B.indicator (fun p : ℝ × ℝ ↦
            Complex.exp (-s' * (p.1 : ℂ) - s * (p.2 : ℂ)) * (expCorrelator τ (p.1 - p.2) : ℂ))
          from funext fun ⟨u, v⟩ ↦ by
            simp only [Set.indicator_apply, Set.mem_ofPred_eq, A', B, Prod.swap_prod_mk]
            split_ifs with h
            · dsimp only [F]; rw [← expCorrelator_neg, neg_sub]; ring_nf
            · rfl,
        integral_indicator hB_meas]
    exact hind.trans (noiseLaplace2D_wedge hτ hs' hs)
  rw [hF_pull, hAB_union, setIntegral_union hAB_disj hB_meas
    (hF_int.mono_set (hAB_union ▸ Set.subset_union_left))
    (hF_int.mono_set (hAB_union ▸ Set.subset_union_right)),
    hA_val, noiseLaplace2D_wedge hτ hs hs']
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hss' : s + s' ≠ 0 := re_pos_ne_zero (by simp; linarith)
  have h1_ne : ∀ z : ℂ, 0 < z.re → 1 + (τ : ℂ) * z ≠ 0 := fun z hz ↦ re_pos_ne_zero
    (by simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]; nlinarith)
  have hinv : (τ : ℂ) * ((1 / τ : ℝ) : ℂ) = 1 := by push_cast; exact mul_one_div_cancel hτc
  have hsym : ∀ u v : ℂ, 0 < u.re → 0 < v.re → u + v ≠ 0 →
      1 / ((u + v) * (v + ((1 / τ : ℝ) : ℂ))) = (τ : ℂ) / ((u + v) * (1 + (τ : ℂ) * v)) :=
    fun u v hu hv huv ↦ by
      have hvτ : v + ((1 / τ : ℝ) : ℂ) ≠ 0 :=
        re_pos_ne_zero (by simp; linarith [inv_pos.mpr hτ])
      rw [div_eq_div_iff (mul_ne_zero huv hvτ) (mul_ne_zero huv (h1_ne v hv))]
      linear_combination -(u + v) * hinv
  rw [hsym s' s hs' hs (by rwa [add_comm]), add_comm s' s, hsym s s' hs hs' hss',
    div_add_div _ _ (mul_ne_zero hss' (h1_ne s hs)) (mul_ne_zero hss' (h1_ne s' hs')),
    mul_div_assoc', div_eq_div_iff
      (mul_ne_zero (mul_ne_zero hss' (h1_ne s hs)) (mul_ne_zero hss' (h1_ne s' hs')))
      (mul_ne_zero (mul_ne_zero hss' (h1_ne s hs)) (h1_ne s' hs'))]
  ring

/-- **Line 264 / Eq. (A5) Erratum (General Discrepancy)**: whenever $\gamma \neq 0$, $\tau > 0$,
$\tau \neq 1$, and $2 + \tau s + \tau s' \neq 0$ (e.g. for real $s, s' > 0$), the paper's Eq. (A5)
right-hand side $\gamma (2 + \tau s + \tau s') / ((s + s')(1 + \tau s)(1 + \tau s'))$ omits the
factor $\tau$ in the numerator. -/
theorem noiseLaplace2D_l264_discrepancy {γ τ : ℝ} (hγ : γ ≠ 0) (hτ : 0 < τ) (hτ1 : τ ≠ 1)
    {s s' : ℂ} (hs : 0 < s.re) (hs' : 0 < s'.re) (hnum : 2 + (τ : ℂ) * s + (τ : ℂ) * s' ≠ 0) :
    (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
        Complex.exp (-s * (p.1 : ℂ) - s' * (p.2 : ℂ)) * (γ * expCorrelator τ (p.1 - p.2) : ℂ)) ≠
      (γ : ℂ) * (2 + (τ : ℂ) * s + (τ : ℂ) * s') /
        ((s + s') * (1 + (τ : ℂ) * s) * (1 + (τ : ℂ) * s')) := by
  rw [noiseLaplace2D_expCorrelator γ hτ hs hs']
  have h1_ne : ∀ z : ℂ, 0 < z.re → 1 + (τ : ℂ) * z ≠ 0 := fun z hz ↦ re_pos_ne_zero
    (by simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]; nlinarith)
  have hden : (s + s') * (1 + (τ : ℂ) * s) * (1 + (τ : ℂ) * s') ≠ 0 :=
    mul_ne_zero (mul_ne_zero (re_pos_ne_zero (by simp; linarith)) (h1_ne s hs)) (h1_ne s' hs')
  intro heq
  have hmul := congrArg (· * ((s + s') * (1 + (τ : ℂ) * s) * (1 + (τ : ℂ) * s'))) heq
  rw [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at hmul
  rcases mul_eq_zero.mp (by linear_combination hmul :
      ((γ : ℂ) * ((τ : ℂ) - 1)) * (2 + (τ : ℂ) * s + (τ : ℂ) * s') = 0) with hgt | h0
  · rcases mul_eq_zero.mp hgt with hγ0 | hτ0
    exacts [hγ (Complex.ofReal_inj.mp hγ0), hτ1 (Complex.ofReal_inj.mp (sub_eq_zero.mp hτ0))]
  · exact hnum h0

/-- **Line 264 / Eq. (A5) Erratum (Concrete Counterexample)**: at $\gamma = 1, \tau = 2, s = 1$,
and $s' = 1$, the exact 2D Laplace integral equals $2/3$, whereas the paper's Eq. (A5) formula
evaluates to $1/3$. -/
theorem noiseLaplace2D_l264_counterexample :
    (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
        Complex.exp (-(1 : ℂ) * (p.1 : ℂ) - (1 : ℂ) * (p.2 : ℂ)) *
          ((1 : ℝ) * expCorrelator 2 (p.1 - p.2) : ℂ)) = (2 / 3 : ℂ) ∧
      ((1 : ℂ) * (2 + (2 : ℂ) * 1 + (2 : ℂ) * 1) /
        (((1 : ℂ) + 1) * (1 + (2 : ℂ) * 1) * (1 + (2 : ℂ) * 1))) = (1 / 3 : ℂ) ∧
      (2 / 3 : ℂ) ≠ (1 / 3 : ℂ) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [noiseLaplace2D_expCorrelator 1 (by norm_num : (0 : ℝ) < 2)
    (by simp : (0 : ℝ) < (1 : ℂ).re) (by simp : (0 : ℝ) < (1 : ℂ).re)]
  push_cast; norm_num

/-- **Stochastic 2D Laplace correlator (Eq. (A5))**: for a mean-zero noise process $\eta$ with
exponential two-time covariance $\mathrm{Cov}(\eta(t), \eta(t')) = \gamma e^{-|t-t'|/\tau}$,
Fubini exchanges the ensemble average with the 2D Laplace integral to yield
$\mathbb{E}[N(s) N(s')] = \mathcal{L}_{2\mathrm{D}}[\kappa](s, s')$. -/
theorem noiseLaplace2D_stochastic_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {η : Ω → ℝ → ℝ} {γ τ : ℝ} (hτ : 0 < τ) {s s' : ℂ} (hs : 0 < s.re)
    (hs' : 0 < s'.re) (hη_mean : ∀ t ∈ Set.Ioi (0 : ℝ), ∫ ω, η ω t ∂μ = 0)
    (hη_l2 : ∀ t ∈ Set.Ioi (0 : ℝ), MemLp (fun ω ↦ η ω t) 2 μ)
    (hκ : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ t' ∈ Set.Ioi (0 : ℝ),
      memoryKernel μ η t t' = γ * expCorrelator τ (t - t'))
    (hFubini : Integrable (fun q : Ω × (ℝ × ℝ) ↦
        Complex.exp (-s * (q.2.1 : ℂ) - s' * (q.2.2 : ℂ)) * (η q.1 q.2.1 * η q.1 q.2.2 : ℂ))
      (μ.prod (volume.restrict (Set.Ioi 0 ×ˢ Set.Ioi 0)))) :
    (∫ ω, LaplaceTransform.laplaceTransform (η ω) s *
        LaplaceTransform.laplaceTransform (η ω) s' ∂μ) =
      (γ * τ : ℂ) * (2 + (τ : ℂ) * s + (τ : ℂ) * s') /
        ((s + s') * (1 + (τ : ℂ) * s) * (1 + (τ : ℂ) * s')) := by
  let S : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioi 0
  let Φ : Ω → (ℝ × ℝ) → ℂ := fun ω p ↦
    Complex.exp (-s * (p.1 : ℂ) - s' * (p.2 : ℂ)) * (η ω p.1 * η ω p.2 : ℂ)
  have hS_meas : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioi
  have hLHS : (∫ ω, LaplaceTransform.laplaceTransform (η ω) s *
        LaplaceTransform.laplaceTransform (η ω) s' ∂μ) = ∫ ω, (∫ p in S, Φ ω p) ∂μ := by
    refine integral_congr_ae ?_; filter_upwards [hFubini.prod_right_ae] with ω _
    rw [LaplaceTransform.laplaceTransform_def, LaplaceTransform.laplaceTransform_def,
      ← setIntegral_prod_mul (μ := volume) (ν := volume)]
    exact setIntegral_congr_fun hS_meas fun p _ ↦ by
      dsimp only [Φ]; rw [mul_mul_mul_comm, ← Complex.exp_add]; congr 2; ring
  have hRHS : (∫ p in S, ∫ ω, Φ ω p ∂μ) =
      ∫ p in S, Complex.exp (-s * (p.1 : ℂ) - s' * (p.2 : ℂ)) *
        (γ * expCorrelator τ (p.1 - p.2) : ℂ) := by
    refine setIntegral_congr_fun hS_meas fun p hp ↦ ?_
    dsimp only [Φ]
    have hcomp := Complex.ofRealCLM.integral_comp_comm
      ((hη_l2 p.1 hp.1).integrable_mul (hη_l2 p.2 hp.2))
    rw [integral_const_mul]; congr 1
    simp only [Complex.ofRealCLM_apply, Pi.mul_apply] at hcomp
    simp_rw [← Complex.ofReal_mul]
    rw [hcomp, ← hκ p.1 hp.1 p.2 hp.2, memoryKernel_eq_integral_mul_of_mean_zero
      (hη_l2 p.1 hp.1) (hη_l2 p.2 hp.2) (hη_mean p.1 hp.1)]
  rw [hLHS]; change (∫ ω, (∫ p in S, Φ ω p) ∂μ) = _
  rw [integral_integral_swap hFubini]; exact hRHS.trans (noiseLaplace2D_expCorrelator γ hτ hs hs')

/-- **Two-time fluctuation covariance in Laplace space (Eq. (A3))**: when $P(\omega, t)$ solves
the pathwise master equation with deterministic $P(\omega, 0) = P_0$ and mean
$S(t) = \mathbb{E}[P(\cdot, t)]$, the fluctuation $\delta P(\omega, t) = P(\omega, t) - S(t)$
satisfies $\mathcal{L}[\delta P(\omega)](s) = \mathcal{L}[\eta(\omega)](s) / (s + K(s))$, so the
2D Laplace transform of $\mathrm{Cov}(P(t), P(t'))$ (whose diagonal $t = t'$ is
$\mathrm{Var}(P(t))$) equals $\mathbb{E}[N(s) N(s')] / ((s + K(s))(s' + K(s')))$. -/
theorem covariance_laplace_2D_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P η : Ω → ℝ → ℝ} {γ τ P₀ : ℝ} (hτ : 0 < τ) {S : ℝ → ℝ}
    {s s' : ℂ} (hs : 0 < s.re) (hs' : 0 < s'.re)
    (hP_0 : ∀ ω, P ω 0 = P₀) (hS_0 : S 0 = P₀)
    (hP_mean : ∀ t ∈ Set.Ioi (0 : ℝ), ∫ ω, P ω t ∂μ = S t)
    (hP_l2 : ∀ t ∈ Set.Ioi (0 : ℝ), MemLp (fun ω ↦ P ω t) 2 μ)
    (hP_cont : ∀ ω, ContinuousOn (P ω) (Set.Ici 0)) (hS_cont : ContinuousOn S (Set.Ici 0))
    (hP_deriv : ∀ ω, ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (P ω)
      (-(∫ r in (0 : ℝ)..t, γ * expCorrelator τ (t - r) * P ω r) + η ω t) t)
    (hS_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt S
      (-(∫ r in (0 : ℝ)..t, γ * expCorrelator τ (t - r) * S r)) t)
    (hP_int : ∀ ω, ∀ z ∈ ({s, s'} : Finset ℂ),
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (P ω t : ℂ)) (Set.Ioi 0))
    (hS_int : ∀ z ∈ ({s, s'} : Finset ℂ),
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (S t : ℂ)) (Set.Ioi 0))
    (hη_int : ∀ ω, ∀ z ∈ ({s, s'} : Finset ℂ),
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (η ω t : ℂ)) (Set.Ioi 0))
    (hP_lim : ∀ ω, ∀ z ∈ ({s, s'} : Finset ℂ),
      Tendsto (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (P ω t : ℂ)) atTop (𝓝 0))
    (hS_lim : ∀ z ∈ ({s, s'} : Finset ℂ),
      Tendsto (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (S t : ℂ)) atTop (𝓝 0))
    (hden_s : s + kernelLaplace γ τ s ≠ 0) (hden_s' : s' + kernelLaplace γ τ s' ≠ 0)
    (hFubini_P : Integrable (fun q : Ω × (ℝ × ℝ) ↦
        Complex.exp (-s * (q.2.1 : ℂ) - s' * (q.2.2 : ℂ)) *
          (((P q.1 q.2.1 - S q.2.1) * (P q.1 q.2.2 - S q.2.2) : ℝ) : ℂ))
      (μ.prod (volume.restrict (Set.Ioi 0 ×ˢ Set.Ioi 0)))) :
    (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
        Complex.exp (-s * (p.1 : ℂ) - s' * (p.2 : ℂ)) *
          (ProbabilityTheory.covariance (fun ω ↦ P ω p.1) (fun ω ↦ P ω p.2) μ : ℂ)) =
      (∫ ω, LaplaceTransform.laplaceTransform (η ω) s *
          LaplaceTransform.laplaceTransform (η ω) s' ∂μ) /
        ((s + kernelLaplace γ τ s) * (s' + kernelLaplace γ τ s')) := by
  let δP : Ω → ℝ → ℝ := fun ω t ↦ P ω t - S t
  have hs_τ : -1 / τ < s.re := (div_neg_of_neg_of_pos (by norm_num) hτ).trans hs
  have hs'_τ : -1 / τ < s'.re := (div_neg_of_neg_of_pos (by norm_num) hτ).trans hs'
  have hδ_lap : ∀ ω, ∀ z ∈ ({s, s'} : Finset ℂ), -1 / τ < z.re → z + kernelLaplace γ τ z ≠ 0 →
      LaplaceTransform.laplaceTransform (δP ω) z =
        LaplaceTransform.laplaceTransform (η ω) z / (z + kernelLaplace γ τ z) := by
    intro ω z hz hzτ hzden
    have hP_lap := pathwise_master_laplace_expCorrelator hτ hzτ (hP_cont ω) (hP_deriv ω)
      (hP_int ω z hz) (hη_int ω z hz) (hP_lim ω z hz) hzden
    have hS_lap := pathwise_master_laplace_expCorrelator (η := (0 : ℝ → ℝ)) hτ hzτ hS_cont
      (fun t ht ↦ by simpa using hS_deriv t ht) (hS_int z hz) (by simp) (hS_lim z hz) hzden
    rw [LaplaceTransform.laplaceTransform_def, show (fun t : ℝ ↦
        Complex.exp (-z * (t : ℂ)) * (δP ω t : ℂ)) = fun t : ℝ ↦
        Complex.exp (-z * (t : ℂ)) * (P ω t : ℂ) - Complex.exp (-z * (t : ℂ)) * (S t : ℂ) from
      funext fun t ↦ by dsimp only [δP]; push_cast; ring, integral_sub (hP_int ω z hz)
      (hS_int z hz), ← LaplaceTransform.laplaceTransform_def,
      ← LaplaceTransform.laplaceTransform_def, hP_lap, hS_lap, hP_0 ω, hS_0]
    simp only [LaplaceTransform.laplaceTransform_zero, add_zero]; ring
  let Φ : Ω → (ℝ × ℝ) → ℂ := fun ω p ↦
    Complex.exp (-s * (p.1 : ℂ) - s' * (p.2 : ℂ)) * (δP ω p.1 * δP ω p.2 : ℂ)
  let Tset : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioi 0
  have hT_meas : MeasurableSet Tset := measurableSet_Ioi.prod measurableSet_Ioi
  have hFubini' : Integrable (Function.uncurry Φ) (μ.prod (volume.restrict Tset)) :=
    hFubini_P.congr (.of_forall fun q ↦ by simp [Function.uncurry_def, Φ, δP])
  have hL : (∫ p in Tset, Complex.exp (-s * (p.1 : ℂ) - s' * (p.2 : ℂ)) *
        (ProbabilityTheory.covariance (fun ω ↦ P ω p.1) (fun ω ↦ P ω p.2) μ : ℂ)) =
      ∫ p in Tset, ∫ ω, Φ ω p ∂μ := by
    refine setIntegral_congr_fun hT_meas fun p hp ↦ ?_
    dsimp only [Φ]; rw [integral_const_mul]; congr 1
    have h1 : MemLp (fun ω ↦ δP ω p.1) 2 μ := (hP_l2 p.1 hp.1).sub (memLp_const (S p.1))
    have h2 : MemLp (fun ω ↦ δP ω p.2) 2 μ := (hP_l2 p.2 hp.2).sub (memLp_const (S p.2))
    have hcov : ProbabilityTheory.covariance (fun ω ↦ P ω p.1) (fun ω ↦ P ω p.2) μ =
        ∫ ω, δP ω p.1 * δP ω p.2 ∂μ := by
      rw [← ProbabilityTheory.covariance_sub_const_left
          ((hP_l2 p.1 hp.1).integrable one_le_two) (S p.1),
        ← ProbabilityTheory.covariance_sub_const_right
          ((hP_l2 p.2 hp.2).integrable one_le_two) (S p.2),
        ProbabilityTheory.covariance_eq_sub h1 h2, show ∫ ω, δP ω p.1 ∂μ = 0 by
          simp [δP, integral_sub ((hP_l2 p.1 hp.1).integrable one_le_two) (integrable_const _),
            hP_mean p.1 hp.1], zero_mul, sub_zero]; rfl
    have hcomp := Complex.ofRealCLM.integral_comp_comm (h1.integrable_mul h2)
    simp only [Complex.ofRealCLM_apply, Pi.mul_apply] at hcomp
    simp_rw [← Complex.ofReal_mul]; rw [hcov, hcomp]
  have heq_ω : (fun ω ↦ ∫ p in Tset, Φ ω p) = fun ω ↦
      (LaplaceTransform.laplaceTransform (η ω) s * LaplaceTransform.laplaceTransform (η ω) s') /
        ((s + kernelLaplace γ τ s) * (s' + kernelLaplace γ τ s')) := funext fun ω ↦ by
    rw [← div_mul_div_comm, ← hδ_lap ω s (by simp) hs_τ hden_s,
      ← hδ_lap ω s' (by simp) hs'_τ hden_s', LaplaceTransform.laplaceTransform_def,
      LaplaceTransform.laplaceTransform_def, ← setIntegral_prod_mul (μ := volume) (ν := volume)]
    exact setIntegral_congr_fun hT_meas fun p _ ↦ by
      dsimp only [Φ]; rw [mul_mul_mul_comm, ← Complex.exp_add]; congr 2; ring
  rw [hL]; change (∫ p in Tset, ∫ ω, Φ ω p ∂μ) = _; rw [← integral_integral_swap hFubini']
  simp_rw [heq_ω, div_eq_mul_inv]; rw [integral_mul_const]

/-! ### 3. Joint Non-Vacuity Stochastic Witnesses (Eqs. (A1), (A3), and (A5)) -/

private noncomputable abbrev fairBernoulliMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

private lemma integral_fairBernoulli_prod {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {g : Bool × α → ℝ} (hg : Integrable g (fairBernoulliMeasure.prod ν)) :
    ∫ p, g p ∂(fairBernoulliMeasure.prod ν) =
      (1 / 2) * (∫ y, g (true, y) ∂ν) + (1 / 2) * (∫ y, g (false, y) ∂ν) := by
  rw [MeasureTheory.integral_prod _ hg, ProbabilityTheory.integral_bernoulliMeasure]
  simp only [smul_eq_mul]; norm_num

/-- **Joint Non-Vacuity Stochastic Witness (Eq. (A5))**: on `Bool × Bool × ℝ` equipped with the
product of two fair Bernoulli measures and `cauchyMeasure 0 1`, the stationary mean-zero noise
$\eta((u, b, \omega), t) = \sqrt{2}\, s(u)\, (\mathbf{1}_b \cos(\omega t) + \mathbf{1}_{\neg b}
\sin(\omega t))$ has exact exponential correlator `expCorrelator 1 (t - t')`, satisfies all
hypotheses of `noiseLaplace2D_stochastic_eq`, and yields $\mathbb{E}[N(1) N(1)] = 1/2$. -/
theorem exists_noiseLaplace2D_stochastic_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (η : Ω → ℝ → ℝ),
      (∀ t ∈ Set.Ioi (0 : ℝ), ∫ ω, η ω t ∂μ = 0) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), MemLp (fun ω ↦ η ω t) 2 μ) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), ∀ t' ∈ Set.Ioi (0 : ℝ),
        memoryKernel μ η t t' = 1 * expCorrelator 1 (t - t')) ∧
      Integrable (fun q : Ω × (ℝ × ℝ) ↦
          Complex.exp (-(1 : ℂ) * (q.2.1 : ℂ) - (1 : ℂ) * (q.2.2 : ℂ)) *
            (η q.1 q.2.1 * η q.1 q.2.2 : ℂ))
        (μ.prod (volume.restrict (Set.Ioi 0 ×ˢ Set.Ioi 0))) ∧
      (∫ ω, LaplaceTransform.laplaceTransform (η ω) (1 : ℂ) *
          LaplaceTransform.laplaceTransform (η ω) (1 : ℂ) ∂μ) = (1 / 2 : ℂ) := by
  let μc : Measure ℝ := ProbabilityTheory.cauchyMeasure 0 1
  let μb : Measure (Bool × ℝ) := fairBernoulliMeasure.prod μc
  let μ : Measure (Bool × Bool × ℝ) := fairBernoulliMeasure.prod μb
  have hμc : IsProbabilityMeasure μc := inferInstance
  have hμb : IsProbabilityMeasure μb := inferInstance
  have hμ : IsProbabilityMeasure μ := inferInstance
  let sign : Bool → ℝ := fun u ↦ cond u 1 (-1)
  let c1 : Bool → ℝ := fun b ↦ cond b 1 0
  let c2 : Bool → ℝ := fun b ↦ cond b 0 1
  let η : (Bool × Bool × ℝ) → ℝ → ℝ := fun q t ↦
    Real.sqrt 2 * sign q.1 * (c1 q.2.1 * Real.cos (q.2.2 * t) + c2 q.2.1 * Real.sin (q.2.2 * t))
  have hη_cont : ∀ t : ℝ, Continuous fun q : Bool × Bool × ℝ ↦ η q t := fun t ↦
    (continuous_const.mul ((continuous_of_discreteTopology (f := sign)).comp
      continuous_fst)).mul
      (((continuous_of_discreteTopology (f := c1)).comp (continuous_fst.comp continuous_snd)).mul
        (Real.continuous_cos.comp ((continuous_snd.comp continuous_snd).mul continuous_const))
      |>.add
      (((continuous_of_discreteTopology (f := c2)).comp (continuous_fst.comp continuous_snd)).mul
        (Real.continuous_sin.comp ((continuous_snd.comp continuous_snd).mul continuous_const))))
  have hη_bd : ∀ q : Bool × Bool × ℝ, ∀ t : ℝ, |η q t| ≤ Real.sqrt 2 := fun q t ↦ by
    rcases q with ⟨u, b, x⟩
    have htrig : |c1 b * Real.cos (x * t) + c2 b * Real.sin (x * t)| ≤ 1 := by
      cases b <;> simp [c1, c2, Real.abs_sin_le_one, Real.abs_cos_le_one]
    have hsg : |sign u| = 1 := by cases u <;> simp [sign]
    calc |η (u, b, x) t| = Real.sqrt 2 * |sign u| *
          |c1 b * Real.cos (x * t) + c2 b * Real.sin (x * t)| := by
          dsimp only [η]; rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      _ ≤ Real.sqrt 2 * 1 * 1 := by gcongr; exact hsg.le
      _ = Real.sqrt 2 := by ring
  have hη_l2 : ∀ t : ℝ, MemLp (fun q ↦ η q t) 2 μ := fun t ↦
    MemLp.of_bound (hη_cont t).aestronglyMeasurable (Real.sqrt 2)
      (.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hη_bd q t)
  have hη_mean : ∀ t : ℝ, ∫ q, η q t ∂μ = 0 := fun t ↦ by
    have h1 := integral_fairBernoulli_prod (ν := μb) (g := fun q ↦ η q t)
      ((hη_l2 t).integrable one_le_two)
    change ∫ q, η q t ∂μ = _ at h1
    have hneg : ∀ p : Bool × ℝ, η (false, p) t = -η (true, p) t := fun _ ↦ by
      simp [η, sign]
    simp_rw [hneg, integral_neg] at h1; linarith
  have hκ : ∀ t t' : ℝ, memoryKernel μ η t t' = 1 * expCorrelator 1 (t - t') := fun t t' ↦ by
    rw [memoryKernel_eq_integral_mul_of_mean_zero (hη_l2 t) (hη_l2 t') (hη_mean t), one_mul]
    have hint : Integrable (fun q ↦ η q t * η q t') μ :=
      ((hη_l2 t).integrable_mul (hη_l2 t'))
    have h1 := integral_fairBernoulli_prod (ν := μb) (g := fun q ↦ η q t * η q t') hint
    have hsame : ∀ b x, η (false, b, x) t * η (false, b, x) t' =
        η (true, b, x) t * η (true, b, x) t' := fun _ _ ↦ by simp [η, sign]
    have hinner : Integrable (fun p : Bool × ℝ ↦ η (true, p) t * η (true, p) t') μb :=
      Integrable.of_bound ((hη_cont t).comp (continuous_const.prodMk continuous_id) |>.mul
        ((hη_cont t').comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable 2
        (.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (hη_bd (true, p) t) (hη_bd (true, p) t')
            (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by norm_num))
    have h2 := integral_fairBernoulli_prod (ν := μc)
      (g := fun p : Bool × ℝ ↦ η (true, p) t * η (true, p) t') hinner
    have hcos_t : (fun x : ℝ ↦ η (true, true, x) t * η (true, true, x) t') =
        fun x ↦ 2 * (Real.cos (x * t) * Real.cos (x * t')) := funext fun x ↦ by
      simp [η, sign, c1, c2]
      linear_combination (Real.cos (x * t) * Real.cos (x * t')) *
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hsin_t : (fun x : ℝ ↦ η (true, false, x) t * η (true, false, x) t') =
        fun x ↦ 2 * (Real.sin (x * t) * Real.sin (x * t')) := funext fun x ↦ by
      simp [η, sign, c1, c2]
      linear_combination (Real.sin (x * t) * Real.sin (x * t')) *
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hc_int : Integrable (fun x : ℝ ↦ 2 * (Real.cos (x * t) * Real.cos (x * t'))) μc :=
      Integrable.of_bound (by fun_prop : Continuous fun x : ℝ ↦
        2 * (Real.cos (x * t) * Real.cos (x * t'))).aestronglyMeasurable 2 (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h1 := Real.abs_cos_le_one (x * t); have h2 := Real.abs_cos_le_one (x * t')
          nlinarith [abs_nonneg (Real.cos (x * t)), abs_nonneg (Real.cos (x * t'))])
    have hs_int : Integrable (fun x : ℝ ↦ 2 * (Real.sin (x * t) * Real.sin (x * t'))) μc :=
      Integrable.of_bound (by fun_prop : Continuous fun x : ℝ ↦
        2 * (Real.sin (x * t) * Real.sin (x * t'))).aestronglyMeasurable 2 (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h1 := Real.abs_sin_le_one (x * t); have h2 := Real.abs_sin_le_one (x * t')
          nlinarith [abs_nonneg (Real.sin (x * t)), abs_nonneg (Real.sin (x * t'))])
    have hcomb : (1 / 2 : ℝ) * (∫ x, 2 * (Real.cos (x * t) * Real.cos (x * t')) ∂μc) +
        (1 / 2) * (∫ x, 2 * (Real.sin (x * t) * Real.sin (x * t')) ∂μc) =
        ∫ x, Real.cos (x * (t - t')) ∂μc := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hc_int.const_mul _)
        (hs_int.const_mul _)]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      have hsub := Real.cos_sub (x * t) (x * t')
      rw [show x * t - x * t' = x * (t - t') by ring] at hsub; linarith
    change (∫ q, η q t * η q t' ∂μ) = _
    rw [h1, show (fun p : Bool × ℝ ↦ η (false, p) t * η (false, p) t') =
        fun p ↦ η (true, p) t * η (true, p) t' from funext fun ⟨b, x⟩ ↦ hsame b x,
      show (1 / 2 : ℝ) * (∫ y, η (true, y) t * η (true, y) t' ∂μb) +
        (1 / 2) * (∫ y, η (true, y) t * η (true, y) t' ∂μb) =
        ∫ y, η (true, y) t * η (true, y) t' ∂μb by ring,
      h2, show (fun x ↦ η (true, (true, x)) t * η (true, (true, x)) t') =
        fun x ↦ 2 * (Real.cos (x * t) * Real.cos (x * t')) from hcos_t,
      show (fun x ↦ η (true, (false, x)) t * η (true, (false, x)) t') =
        fun x ↦ 2 * (Real.sin (x * t) * Real.sin (x * t')) from hsin_t, hcomb,
      show μc = ProbabilityTheory.cauchyMeasure 0 1 from rfl,
      TauCeti.Probability.integral_cauchyMeasure_eq 0 one_ne_zero]
    have hcexp := congrArg Complex.re
      (TauCeti.Probability.integral_exp_mul_I_mul_cauchyPDFReal_zero_loc
        (γ := 1) one_ne_zero (t - t'))
    have hint_c : Integrable (fun x : ℝ ↦
        Complex.exp (((t - t' : ℝ) : ℂ) * (x : ℂ) * Complex.I) *
          (ProbabilityTheory.cauchyPDFReal 0 1 x : ℂ)) :=
      (ProbabilityTheory.integrable_cauchyPDFReal 0).mono
        (((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (((t - t' : ℝ) : ℂ) * (x : ℂ) *
          Complex.I)).aestronglyMeasurable).mul
          (Complex.measurable_ofReal.comp
            (ProbabilityTheory.measurable_cauchyPDFReal 0 1)).aestronglyMeasurable)
        (.of_forall fun x ↦ by
          rw [norm_mul, show ((t - t' : ℝ) : ℂ) * (x : ℂ) * Complex.I =
              (((t - t') * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])
    have hre : (∫ x : ℝ, Complex.exp (((t - t' : ℝ) : ℂ) * (x : ℂ) * Complex.I) *
          (ProbabilityTheory.cauchyPDFReal 0 1 x : ℂ)).re =
        ∫ x : ℝ, ProbabilityTheory.cauchyPDFReal 0 1 x • Real.cos (x * (t - t')) := by
      rw [← RCLike.re_to_complex, ← integral_re hint_c]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [RCLike.re_to_complex, smul_eq_mul, show ((t - t' : ℝ) : ℂ) * (x : ℂ) * Complex.I =
          ((x * (t - t') : ℝ) : ℂ) * Complex.I by push_cast; ring,
        mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rw [← hre, hcexp, Complex.ofReal_re, expCorrelator_apply, div_one]
    simp only [NNReal.coe_one, one_mul]
  have hFubini : Integrable (fun q : (Bool × Bool × ℝ) × (ℝ × ℝ) ↦
      Complex.exp (-(1 : ℂ) * (q.2.1 : ℂ) - (1 : ℂ) * (q.2.2 : ℂ)) *
        (η q.1 q.2.1 * η q.1 q.2.2 : ℂ))
      (μ.prod (volume.restrict (Set.Ioi 0 ×ˢ Set.Ioi 0))) := by
    have hcont_q : Continuous fun q : (Bool × Bool × ℝ) × (ℝ × ℝ) ↦
        Complex.exp (-(1 : ℂ) * (q.2.1 : ℂ) - (1 : ℂ) * (q.2.2 : ℂ)) *
          (η q.1 q.2.1 * η q.1 q.2.2 : ℂ) := by
      have hη_joint : Continuous fun r : (Bool × Bool × ℝ) × ℝ ↦ η r.1 r.2 :=
        (continuous_const.mul ((continuous_of_discreteTopology (f := sign)).comp
          (continuous_fst.comp continuous_fst))).mul
          (((continuous_of_discreteTopology (f := c1)).comp
              (continuous_fst.comp (continuous_snd.comp continuous_fst))).mul
            (Real.continuous_cos.comp
              ((continuous_snd.comp (continuous_snd.comp continuous_fst)).mul continuous_snd))
          |>.add
          (((continuous_of_discreteTopology (f := c2)).comp
              (continuous_fst.comp (continuous_snd.comp continuous_fst))).mul
            (Real.continuous_sin.comp
              ((continuous_snd.comp (continuous_snd.comp continuous_fst)).mul continuous_snd))))
      refine (by fun_prop : Continuous fun q : (Bool × Bool × ℝ) × (ℝ × ℝ) ↦
        Complex.exp (-(1 : ℂ) * (q.2.1 : ℂ) - (1 : ℂ) * (q.2.2 : ℂ))).mul
        ((Complex.continuous_ofReal.comp
          (hη_joint.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).mul
          (Complex.continuous_ofReal.comp
            (hη_joint.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))
    have hvol : Integrable (fun p : ℝ × ℝ ↦ 2 * (Real.exp (-p.1) * Real.exp (-p.2)))
        (volume.restrict (Set.Ioi 0 ×ˢ Set.Ioi 0)) := by
      have he : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi 0) := by
        simpa using exp_neg_integrableOn_Ioi 0 one_pos
      have h := (he.mul_prod he).const_mul 2
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ] at h
    refine ((integrable_const (1 : ℝ)).mul_prod hvol).mono' hcont_q.aestronglyMeasurable
      (.of_forall fun q ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, Complex.norm_exp,
      show (-(1 : ℂ) * (q.2.1 : ℂ) - (1 : ℂ) * (q.2.2 : ℂ)).re = -q.2.1 + -q.2.2 by
        simp [sub_eq_add_neg], Real.exp_add, one_mul]
    have hbd2 := mul_le_mul (hη_bd q.1 q.2.1) (hη_bd q.1 q.2.2) (abs_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (by norm_num)] at hbd2
    exact (mul_le_mul_of_nonneg_left hbd2 (by positivity)).trans_eq (by ring)
  have heq := noiseLaplace2D_stochastic_eq (γ := 1) (τ := 1) one_pos (s := 1) (s' := 1)
    (by simp) (by simp) (fun t _ ↦ hη_mean t) (fun t _ ↦ hη_l2 t)
    (fun t _ t' _ ↦ hκ t t') hFubini
  have hval : ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) * (2 + (1 : ℂ) * 1 + (1 : ℂ) * 1) /
      ((1 + 1) * (1 + (1 : ℂ) * 1) * (1 + (1 : ℂ) * 1)) = (1 / 2 : ℂ) := by
    simp only [Complex.ofReal_one]; norm_num
  exact ⟨Bool × Bool × ℝ, inferInstance, μ, hμ, η, fun t _ ↦ hη_mean t, fun t _ ↦ hη_l2 t,
    fun t _ t' _ ↦ hκ t t', hFubini, heq.trans hval⟩

private noncomputable def covWitS0 (t : ℝ) : ℝ :=
  2 * Real.exp ((-1 / 3 : ℝ) * t) - Real.exp ((-2 / 3 : ℝ) * t)

private noncomputable def covWitS0' (t : ℝ) : ℝ :=
  (-2 / 3 : ℝ) * Real.exp ((-1 / 3 : ℝ) * t) + (2 / 3 : ℝ) * Real.exp ((-2 / 3 : ℝ) * t)

private def covWitSign (ω : Bool) : ℝ := cond ω 1 (-1)

private noncomputable def covWitP (ω : Bool) (t : ℝ) : ℝ :=
  covWitS0 t + covWitSign ω * t

private noncomputable def covWitEta (ω : Bool) (t : ℝ) : ℝ :=
  covWitSign ω * (1 + ∫ r in (0 : ℝ)..t, ((2 / 9 : ℝ) * expCorrelator 1 (t - r)) * r)

/-- **Joint Non-Vacuity Stochastic Witness (Eqs. (A1) and (A3))**: on fair Bernoulli `Bool`,
$P(\omega, t) = 2 e^{-t/3} - e^{-2t/3} + s(\omega) t$ with $\gamma = 2/9$, $\tau = 1$, $P_0 = 1$,
and $s = s' = 1$ jointly satisfies all hypotheses of `pathwise_master_laplace_expCorrelator` and
`covariance_laplace_2D_eq`, giving the 2D Laplace covariance equal to $1$. -/
theorem exists_covariance_laplace_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (P η : Bool → ℝ → ℝ) (S : ℝ → ℝ),
      (∀ ω, P ω 0 = 1) ∧ S 0 = 1 ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), ∫ ω, P ω t ∂μ = S t) ∧
      (∀ ω, LaplaceTransform.laplaceTransform (P ω) (1 : ℂ) =
        ((1 : ℂ) + LaplaceTransform.laplaceTransform (η ω) (1 : ℂ)) /
          ((1 : ℂ) + kernelLaplace (2 / 9) 1 (1 : ℂ))) ∧
      (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
          Complex.exp (-(1 : ℂ) * (p.1 : ℂ) - (1 : ℂ) * (p.2 : ℂ)) *
            (ProbabilityTheory.covariance (fun ω ↦ P ω p.1) (fun ω ↦ P ω p.2) μ : ℂ)) = 1 ∧
      (∫ ω, LaplaceTransform.laplaceTransform (η ω) (1 : ℂ) *
          LaplaceTransform.laplaceTransform (η ω) (1 : ℂ) ∂μ) /
        (((1 : ℂ) + kernelLaplace (2 / 9) 1 (1 : ℂ)) *
          ((1 : ℂ) + kernelLaplace (2 / 9) 1 (1 : ℂ))) = 1 := by
  let μ : Measure Bool := fairBernoulliMeasure
  have hμ : IsProbabilityMeasure μ := inferInstance
  let γ : ℝ := 2 / 9; let τ : ℝ := 1; let κ : ℝ → ℝ := fun u ↦ γ * expCorrelator τ u
  have hS_cont : Continuous covWitS0 := by unfold covWitS0; fun_prop
  have hS_0 : covWitS0 0 = 1 := by simp [covWitS0]; norm_num
  have hP_0 : ∀ ω, covWitP ω 0 = 1 := fun ω ↦ by simp [covWitP, hS_0]
  have hS_d1 : ∀ r : ℝ, HasDerivAt covWitS0 (covWitS0' r) r := fun r ↦ by
    have hd : ∀ c : ℝ, HasDerivAt (fun x : ℝ ↦ Real.exp (c * x)) (c * Real.exp (c * r)) r :=
      fun c ↦ by simpa [mul_comm] using ((hasDerivAt_id r).const_mul c).exp
    exact (((hd (-1 / 3)).const_mul 2).sub (hd (-2 / 3))).congr_deriv
      (by simp only [covWitS0']; ring)
  have hS_volt : IsMasterVolterraSol γ τ covWitS0 :=
    (isMasterVolterraSol_iff_isDampedDecayODEOn (by norm_num : 0 < τ)).mpr <|
      (isDampedDecayODEOn_iff _ _ _).mpr ⟨covWitS0', fun t _ ↦ (hS_d1 t).hasDerivWithinAt,
        fun t _ ↦ by
          have hd : ∀ c : ℝ,
              HasDerivAt (fun x : ℝ ↦ Real.exp (c * x)) (c * Real.exp (c * t)) t :=
            fun c ↦ by simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp
          exact ((((hd (-1 / 3)).const_mul (-2 / 3)).add
            ((hd (-2 / 3)).const_mul (2 / 3))).congr_deriv
              (by simp only [covWitS0', covWitS0, τ, γ]; ring)).hasDerivWithinAt,
        hS_0, by simp [covWitS0']; norm_num⟩
  have hS_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt covWitS0 (-(∫ r in (0 : ℝ)..t, γ * expCorrelator τ (t - r) * covWitS0 r)) t :=
    fun t ht ↦ (((isMasterVolterraSol_iff _ _ _).mp hS_volt).2.2 t
      (Set.Ioi_subset_Ici_self ht)).hasDerivAt (Ici_mem_nhds ht)
  have hP_deriv : ∀ ω, ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (covWitP ω)
      (-(∫ r in (0 : ℝ)..t, γ * expCorrelator τ (t - r) * covWitP ω r) + covWitEta ω t) t :=
    fun ω t ht ↦ by
      have hc1 : Continuous fun r : ℝ ↦ κ (t - r) * covWitS0 r :=
        (continuous_const.mul ((continuous_expCorrelator τ).comp
          (continuous_const.sub continuous_id))).mul hS_cont
      have hc2 : Continuous fun r : ℝ ↦ κ (t - r) * r :=
        (continuous_const.mul ((continuous_expCorrelator τ).comp
          (continuous_const.sub continuous_id))).mul continuous_id
      have hsplit : (∫ r in (0 : ℝ)..t, γ * expCorrelator τ (t - r) * covWitP ω r) =
          (∫ r in (0 : ℝ)..t, γ * expCorrelator τ (t - r) * covWitS0 r) +
            covWitSign ω * ∫ r in (0 : ℝ)..t, κ (t - r) * r := by
        rw [show (fun r ↦ γ * expCorrelator τ (t - r) * covWitP ω r) =
            fun r ↦ κ (t - r) * covWitS0 r + covWitSign ω * (κ (t - r) * r) from
            funext fun r ↦ by simp only [covWitP, κ]; ring,
          intervalIntegral.integral_add (hc1.intervalIntegrable (μ := volume) 0 t)
            ((hc2.const_mul (covWitSign ω)).intervalIntegrable (μ := volume) 0 t),
          intervalIntegral.integral_const_mul]
      have hS'_eq := ((hS_deriv t ht).deriv).symm.trans ((hS_d1 t).deriv)
      have hval : -(∫ r in (0 : ℝ)..t, γ * expCorrelator τ (t - r) * covWitP ω r) +
          covWitEta ω t = covWitS0' t + covWitSign ω := by
        rw [hsplit, ← hS'_eq]; dsimp only [covWitEta]; ring
      rw [hval]
      exact (hS_d1 t).add (by simpa using (hasDerivAt_id t).const_mul (covWitSign ω))
  have hint_bool : ∀ f : Bool → ℝ, ∫ ω, f ω ∂μ = (1 / 2) * f true + (1 / 2) * f false :=
    fun f ↦ by
      rw [show μ = ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ from rfl,
        ProbabilityTheory.integral_bernoulliMeasure]
      simp only [smul_eq_mul]; norm_num
  have hP_mean : ∀ t ∈ Set.Ioi (0 : ℝ), ∫ ω, covWitP ω t ∂μ = covWitS0 t := fun t _ ↦ by
    rw [hint_bool]; simp [covWitP, covWitSign]; ring
  have hS_bd : ∀ t : ℝ, 0 ≤ t → |covWitS0 t| ≤ 3 := fun t ht ↦ by
    have h1 : Real.exp ((-1 / 3 : ℝ) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : Real.exp ((-2 / 3 : ℝ) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact (abs_sub _ _).trans (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.exp_pos _)]; linarith)
  have he0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi 0 one_pos
  have he1 : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-t)) (Set.Ioi 0) := by
    simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 one_pos
  have he2 : IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-t)) (Set.Ioi 0) := by
    simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 2 one_pos
  have hS_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(1 : ℂ) * (t : ℂ)) * (covWitS0 t : ℂ))
      (Set.Ioi 0) :=
    (he0.const_mul 3).mono' ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-(1 : ℂ) * (t : ℂ)) * (covWitS0 t : ℂ)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        rw [norm_mul, Complex.norm_exp, show (-(1 : ℂ) * (t : ℂ)).re = -t by simp,
          Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hS_bd t (Set.mem_Ioi.mp ht).le) (Real.exp_pos _).le)
  have hP_cont : ∀ ω, Continuous (covWitP ω) := fun ω ↦
    hS_cont.add (continuous_const.mul continuous_id)
  have hP_int : ∀ ω, IntegrableOn (fun t : ℝ ↦
      Complex.exp (-(1 : ℂ) * (t : ℂ)) * (covWitP ω t : ℂ)) (Set.Ioi 0) := fun ω ↦
    ((he0.const_mul 3).add he1).mono' (((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-(1 : ℂ) * (t : ℂ))).mul
        (Complex.continuous_ofReal.comp (hP_cont ω))).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
        have hsg : |covWitSign ω| = 1 := by cases ω <;> simp [covWitSign]
        have hP_bd : |covWitP ω t| ≤ 3 + t := (abs_add_le _ _).trans (by
          rw [abs_mul, hsg, one_mul, abs_of_nonneg ht0]; linarith [hS_bd t ht0])
        rw [norm_mul, Complex.norm_exp, show (-(1 : ℂ) * (t : ℂ)).re = -t by simp,
          Complex.norm_real, Real.norm_eq_abs, Pi.add_apply]
        exact (mul_le_mul_of_nonneg_left hP_bd (Real.exp_pos _).le).trans_eq (by ring))
  have hη_cont : ∀ ω, Continuous (covWitEta ω) := fun ω ↦ by
    have hk : Continuous κ := continuous_const.mul (continuous_expCorrelator τ)
    have hκ_int : Continuous fun t : ℝ ↦ ∫ r in (0 : ℝ)..t, κ (t - r) * r := by
      have heq : (fun t : ℝ ↦ ∫ r in (0 : ℝ)..t, κ (t - r) * r) =
          fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, κ u * (t - u) := funext fun t ↦ by
        rw [show (fun r ↦ κ (t - r) * r) = fun r ↦ κ (t - r) * (t - (t - r)) from
            funext fun r ↦ by ring_nf,
          intervalIntegral.integral_comp_sub_left (fun u ↦ κ u * (t - u)) t, sub_self, sub_zero]
      have hadd : (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, κ u * (t - u)) =
          fun t : ℝ ↦ t * (∫ u in (0 : ℝ)..t, κ u) - ∫ u in (0 : ℝ)..t, κ u * u :=
        funext fun t ↦ by
          have hi1 : IntervalIntegrable (fun u : ℝ ↦ t * κ u) volume 0 t :=
            (continuous_const.mul hk).intervalIntegrable 0 t
          have hi2 : IntervalIntegrable (fun u : ℝ ↦ κ u * u) volume 0 t :=
            (hk.mul continuous_id).intervalIntegrable 0 t
          rw [show (fun u ↦ κ u * (t - u)) = fun u ↦ t * κ u - κ u * u from
              funext fun u ↦ by ring,
            intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
      rw [heq, hadd]
      exact (continuous_id.mul (intervalIntegral.continuous_primitive
        (fun a b ↦ hk.intervalIntegrable a b) 0)).sub
        (intervalIntegral.continuous_primitive
          (fun a b ↦ (hk.mul continuous_id).intervalIntegrable a b) 0)
    exact continuous_const.mul (continuous_const.add hκ_int)
  have hη_int : ∀ ω, IntegrableOn (fun t : ℝ ↦
      Complex.exp (-(1 : ℂ) * (t : ℂ)) * (covWitEta ω t : ℂ)) (Set.Ioi 0) := fun ω ↦
    (he0.add he2).mono' (((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-(1 : ℂ) * (t : ℂ))).mul (Complex.continuous_ofReal.comp
        (hη_cont ω))).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
        have hI_bd : 0 ≤ ∫ r in (0 : ℝ)..t, κ (t - r) * r ∧
            (∫ r in (0 : ℝ)..t, κ (t - r) * r) ≤ t ^ 2 := by
          refine ⟨intervalIntegral.integral_nonneg ht0 fun r hr ↦
            mul_nonneg (mul_nonneg (by norm_num) (expCorrelator_nonneg τ _)) hr.1, ?_⟩
          have hm := intervalIntegral.integral_mono_on (μ := volume) ht0
            (((continuous_const.mul ((continuous_expCorrelator τ).comp
              (continuous_const.sub continuous_id))).mul continuous_id).intervalIntegrable 0 t)
            (continuous_const.intervalIntegrable (μ := volume) 0 t)
            (f := fun r ↦ κ (t - r) * r) (g := fun _ ↦ t) fun r hr ↦ by
              have hle : expCorrelator τ (t - r) ≤ 1 := by
                rw [expCorrelator_apply, Real.exp_le_one_iff]
                exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (by norm_num)
              have hr0 : 0 ≤ r := hr.1
              have hrt : r ≤ t := hr.2
              nlinarith [show κ (t - r) = (2 / 9 : ℝ) * expCorrelator τ (t - r) from rfl]
          simpa [sq] using hm
        have hsg : |covWitSign ω| = 1 := by cases ω <;> simp [covWitSign]
        have hbd : |covWitEta ω t| ≤ 1 + t ^ 2 := by
          dsimp only [covWitEta]; rw [abs_mul, hsg, one_mul, abs_of_nonneg (by linarith [hI_bd.1])]
          linarith [hI_bd.2]
        rw [norm_mul, Complex.norm_exp, show (-(1 : ℂ) * (t : ℂ)).re = -t by simp,
          Complex.norm_real, Real.norm_eq_abs, Pi.add_apply]
        exact (mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le).trans_eq (by ring))
  have hS_lim : Tendsto (fun t : ℝ ↦ Complex.exp (-(1 : ℂ) * (t : ℂ)) * (covWitS0 t : ℂ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hexp : Tendsto (fun t : ℝ ↦ 3 * Real.exp (-t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 3
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩) hexp
    rw [norm_mul, Complex.norm_exp, show (-(1 : ℂ) * (t : ℂ)).re = -t by simp,
      Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hS_bd t ht) (Real.exp_pos _).le
  have hP_lim : ∀ ω, Tendsto (fun t : ℝ ↦ Complex.exp (-(1 : ℂ) * (t : ℂ)) * (covWitP ω t : ℂ))
      atTop (𝓝 0) := fun ω ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hexp : Tendsto (fun t : ℝ ↦ 3 * Real.exp (-t) + t * Real.exp (-t)) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 3).add
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩) hexp
    have hsg : |covWitSign ω| = 1 := by cases ω <;> simp [covWitSign]
    have hP_bd : |covWitP ω t| ≤ 3 + t := (abs_add_le _ _).trans (by
      rw [abs_mul, hsg, one_mul, abs_of_nonneg ht]; linarith [hS_bd t ht])
    rw [norm_mul, Complex.norm_exp, show (-(1 : ℂ) * (t : ℂ)).re = -t by simp,
      Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hP_bd (Real.exp_pos _).le).trans_eq (by ring)
  have hden : (1 : ℂ) + kernelLaplace γ τ (1 : ℂ) ≠ 0 := by
    rw [kernelLaplace_apply]; dsimp only [γ, τ]; push_cast; norm_num
  have hFubini_P : Integrable (fun q : Bool × (ℝ × ℝ) ↦
      Complex.exp (-(1 : ℂ) * (q.2.1 : ℂ) - (1 : ℂ) * (q.2.2 : ℂ)) *
        (((covWitP q.1 q.2.1 - covWitS0 q.2.1) * (covWitP q.1 q.2.2 - covWitS0 q.2.2) : ℝ) : ℂ))
      (μ.prod (volume.restrict (Set.Ioi 0 ×ˢ Set.Ioi 0))) := by
    have heq_f : (fun q : Bool × (ℝ × ℝ) ↦
        Complex.exp (-(1 : ℂ) * (q.2.1 : ℂ) - (1 : ℂ) * (q.2.2 : ℂ)) *
          (((covWitP q.1 q.2.1 - covWitS0 q.2.1) *
            (covWitP q.1 q.2.2 - covWitS0 q.2.2) : ℝ) : ℂ)) =
        fun q ↦ (1 : ℂ) * (Complex.exp (-(1 : ℂ) * (q.2.1 : ℂ)) * (q.2.1 : ℂ) *
          (Complex.exp (-(1 : ℂ) * (q.2.2 : ℂ)) * (q.2.2 : ℂ))) := funext fun q ↦ by
      have hsq : covWitSign q.1 * covWitSign q.1 = 1 := by cases q.1 <;> norm_num [covWitSign]
      simp only [covWitP, add_sub_cancel_left]
      rw [show (covWitSign q.1 * q.2.1) * (covWitSign q.1 * q.2.2) = q.2.1 * q.2.2 by
        linear_combination (q.2.1 * q.2.2) * hsq]
      push_cast
      rw [one_mul,
        show (-1 * (q.2.1 : ℂ) - (q.2.2 : ℂ)) =
            -(1 : ℂ) * (q.2.1 : ℂ) + -(1 : ℂ) * (q.2.2 : ℂ) by ring,
        Complex.exp_add]
      ring
    have hc_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(1 : ℂ) * (t : ℂ)) * (t : ℂ))
        (Set.Ioi 0) :=
      he1.mono' ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-(1 : ℂ) * (t : ℂ)) * (t : ℂ)).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
          rw [norm_mul, Complex.norm_exp, show (-(1 : ℂ) * (t : ℂ)).re = -t by simp,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Set.mem_Ioi.mp ht).le, mul_comm])
    have hvol : Integrable (fun p : ℝ × ℝ ↦ Complex.exp (-(1 : ℂ) * (p.1 : ℂ)) * (p.1 : ℂ) *
        (Complex.exp (-(1 : ℂ) * (p.2 : ℂ)) * (p.2 : ℂ)))
        (volume.restrict (Set.Ioi 0 ×ˢ Set.Ioi 0)) := by
      have h := hc_int.mul_prod hc_int
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ] at h
    rw [heq_f]; exact (integrable_const (1 : ℂ)).mul_prod hvol
  have hP_l2 : ∀ t : ℝ, MemLp (fun ω ↦ covWitP ω t) 2 μ := fun t ↦
    MemLp.of_bound (Measurable.aestronglyMeasurable (by measurability)) (|covWitS0 t| + |t|)
      (.of_forall fun ω ↦ by
        have hsg : |covWitSign ω| = 1 := by cases ω <;> simp [covWitSign]
        dsimp only [covWitP]; rw [Real.norm_eq_abs]
        exact (abs_add_le _ _).trans (by rw [abs_mul, hsg, one_mul]))
  have hcov_eq := covariance_laplace_2D_eq (μ := μ) (P := covWitP) (η := covWitEta)
    (γ := γ) (τ := τ) (P₀ := 1) one_pos (s := 1) (s' := 1) (by simp) (by simp) hP_0 hS_0
    hP_mean (fun t _ ↦ hP_l2 t)
    (fun ω ↦ (hS_cont.add (continuous_const.mul continuous_id)).continuousOn)
    hS_cont.continuousOn hP_deriv hS_deriv
    (fun ω z hz ↦ by rw [show z = 1 from by simpa using hz]; exact hP_int ω)
    (fun z hz ↦ by rw [show z = 1 from by simpa using hz]; exact hS_int)
    (fun ω z hz ↦ by rw [show z = 1 from by simpa using hz]; exact hη_int ω)
    (fun ω z hz ↦ by rw [show z = 1 from by simpa using hz]; exact hP_lim ω)
    (fun z hz ↦ by rw [show z = 1 from by simpa using hz]; exact hS_lim)
    hden hden hFubini_P
  have hLHS : (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
      Complex.exp (-(1 : ℂ) * (p.1 : ℂ) - (1 : ℂ) * (p.2 : ℂ)) *
        (ProbabilityTheory.covariance (fun ω ↦ covWitP ω p.1)
          (fun ω ↦ covWitP ω p.2) μ : ℂ)) = 1 := by
    have hcov_p : ∀ p : ℝ × ℝ, ProbabilityTheory.covariance
        (fun ω ↦ covWitP ω p.1) (fun ω ↦ covWitP ω p.2) μ = p.1 * p.2 := fun p ↦ by
      have hm1 : MemLp (fun ω ↦ covWitSign ω * p.1) 2 μ :=
        MemLp.of_bound (Measurable.aestronglyMeasurable (by measurability)) |p.1|
          (.of_forall fun ω ↦ by cases ω <;> simp [covWitSign])
      have hm2 : MemLp (fun ω ↦ covWitSign ω * p.2) 2 μ :=
        MemLp.of_bound (Measurable.aestronglyMeasurable (by measurability)) |p.2|
          (.of_forall fun ω ↦ by cases ω <;> simp [covWitSign])
      rw [show (fun ω ↦ covWitP ω p.1) = fun ω ↦ covWitS0 p.1 + covWitSign ω * p.1 from rfl,
        show (fun ω ↦ covWitP ω p.2) = fun ω ↦ covWitS0 p.2 + covWitSign ω * p.2 from rfl,
        ProbabilityTheory.covariance_const_add_left (hm1.integrable one_le_two),
        ProbabilityTheory.covariance_const_add_right (hm2.integrable one_le_two),
        ProbabilityTheory.covariance_eq_sub hm1 hm2,
        show ∫ ω, covWitSign ω * p.1 ∂μ = 0 by rw [hint_bool]; simp [covWitSign],
        zero_mul, sub_zero, hint_bool]
      simp [covWitSign]; ring
    have heq_int : (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
        Complex.exp (-(1 : ℂ) * (p.1 : ℂ) - (1 : ℂ) * (p.2 : ℂ)) *
          (ProbabilityTheory.covariance (fun ω ↦ covWitP ω p.1)
            (fun ω ↦ covWitP ω p.2) μ : ℂ)) =
        (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(1 : ℂ) * (t : ℂ)) * (t : ℂ)) *
          (∫ t' in Set.Ioi (0 : ℝ), Complex.exp (-(1 : ℂ) * (t' : ℂ)) * (t' : ℂ)) := by
      rw [← setIntegral_prod_mul (μ := volume) (ν := volume)]
      exact setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun p _ ↦ by
        rw [hcov_p p]; push_cast; rw [mul_mul_mul_comm, ← Complex.exp_add]; congr 2; ring
    have h1d : (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(1 : ℂ) * (t : ℂ)) * (t : ℂ)) = 1 := by
      have hreal := TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 one_pos
      simp only [pow_one, one_mul, Nat.factorial_one, Nat.cast_one, one_pow, div_one] at hreal
      rw [show (fun t : ℝ ↦ Complex.exp (-(1 : ℂ) * (t : ℂ)) * (t : ℂ)) =
          fun t : ℝ ↦ ((t * Real.exp (-t) : ℝ) : ℂ) from funext fun t ↦ by
            rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]; ring,
        integral_complex_ofReal, hreal, Complex.ofReal_one]
    rw [heq_int, h1d, one_mul]
  refine ⟨μ, hμ, covWitP, covWitEta, covWitS0, hP_0, hS_0, hP_mean, fun ω ↦ ?_, hLHS,
    hcov_eq.symm.trans hLHS⟩
  simpa only [hP_0 ω, Complex.ofReal_one] using pathwise_master_laplace_expCorrelator
    (P := covWitP ω) (γ := γ) (τ := τ) one_pos (s := (1 : ℂ)) (by norm_num)
    (hP_cont ω).continuousOn (hP_deriv ω) (hP_int ω) (hη_int ω) (hP_lim ω) hden

end Papers.arxiv_2205_13889
