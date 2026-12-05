module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Li, Hao Cheng, Xiaoxiao Geng, "An
   inverse random source problem for the Helium production-diffusion equation driven by a
   fractional Brownian motion", arXiv:2206.02359, https://arxiv.org/abs/2206.02359. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2206_02359.DirectProblem

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Inverse Random Source Problem: Uniqueness and Spectral Instability

This module formalizes Section 4 of Jing Li, Hao Cheng, and Xiaoxiao Geng, *"An inverse random
source problem for the Helium production-diffusion equation driven by a fractional Brownian
motion"* (`arXiv:2206.02359v1`), establishing uniqueness and ill-posedness for the simultaneous
reconstruction of the deterministic source factor `f` and stochastic source amplitude `|g|` from
final-time modal expectations and cross-covariances:

1. **Final-time statistical identities (Equations (4.1)–(4.3))**:
   `expectation_modalCoeff_final`, `variance_modalCoeff_final`, and
   `covariance_modalCoeff_final` specialize the modal moments of `uₙ(T)` at `t = T`.
2. **Forward-operator positivity and Theorem 4.1 (`theorem_4_1_uniqueness`)**:
   under Assumption 1, `integral_mul_modeKernel_pos` (Equation (4.4)) and
   `covariance_modeKernel_pos` (Equation (4.5)) establish strict positivity of the deterministic
   and stochastic modal forward factors for every `H ∈ (0, 1)`, yielding unique recovery of `f`
   and `±g` (hence `|g|` almost everywhere) from `{𝔼[uₙ(T)], Cov[uₘ(T), uₙ(T)] : m, n ∈ ℕ}`.
3. **Spectral decay and Theorem 4.2 (`theorem_4_2_instability`)**:
   for `h ∈ L^∞(0, T)` nonnegative with positive-measure support,
   `abs_integral_mul_modeKernel_le` (Equation (4.6)) proves `O(λₙ⁻¹)` decay of the
   deterministic modal forward factor, while `variance_wienerIntegralFbm_modeKernel_decay`
   (Equation (4.7)) gives `O(λₙ⁻¹ + λₙ⁻²ᴴ) = O(λₙ⁻ᵐⁱⁿ⁽²ᴴ, ¹⁾)` variance decay across all
   `H ∈ (0, 1)`, demonstrating severe ill-posedness of recovering `f` and `|g|` from noisy
   final-time observations.
4. **Joint inverse-problem non-vacuity (`theorem_4_1_nonvacuous`)**:
   exhibits a concrete fractional Brownian motion and nontrivial source profiles `(f, g)` on
   `(0, π) × [0, 1]` satisfying Assumption 1 where Theorem 4.1 applies.

## Main declarations

* `Papers.arxiv_2206_02359.expectation_modalCoeff_final`,
  `Papers.arxiv_2206_02359.variance_modalCoeff_final`,
  `Papers.arxiv_2206_02359.covariance_modalCoeff_final`: final-time modal moment formulas.
* `Papers.arxiv_2206_02359.integral_mul_modeKernel_pos`,
  `Papers.arxiv_2206_02359.covariance_modeKernel_pos`: strict positivity of forward factors.
* `Papers.arxiv_2206_02359.theorem_4_1_uniqueness`: Theorem 4.1 uniqueness of `f` and `±g`.
* `Papers.arxiv_2206_02359.abs_integral_mul_modeKernel_le`,
  `Papers.arxiv_2206_02359.abs_expectation_modalCoeff_final_le`,
  `Papers.arxiv_2206_02359.variance_modalCoeff_final_le`,
  `Papers.arxiv_2206_02359.theorem_4_2_instability`: Theorem 4.2 spectral decay and
  instability.
* `Papers.arxiv_2206_02359.theorem_4_1_nonvacuous`: nontrivial intended-domain witness.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2206_02359

/-! ### Final-time statistical identities (Equations (4.1)–(4.3)) -/

section FinalTimeMoments

/-- Final-time expectation of the `n`-th modal coefficient:
`𝔼[uₙ(T)] = fₙ ∫₀ᵀ h(τ) exp (-λₙ ∫_τᵀ a(s) ds) dτ`. -/
public theorem expectation_modalCoeff_final {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P) (hH0 : 0 < H)
    {a : ℝ → ℝ} {a₀ a₁ T R₀ : ℝ}
    (ha : IsDiffusionCoeff a a₀ a₁ T) (hR₀ : 0 < R₀) (hT : 0 < T)
    (h : ℝ → ℝ) (f g : RadialL2 R₀) (n : ℕ) :
    ∫ ω, modalCoeff hX hH0 a h R₀ hR₀ T hT.le f g n ω ∂P =
      radialCoeff hR₀ f n * ∫ τ in (0 : ℝ)..T, h τ * modeKernel a R₀ T n τ :=
  expectation_modalCoeff hX hH0 ha hR₀ hT.le le_rfl h f g n

/-- Final-time variance of the `n`-th modal coefficient:
`Var[uₙ(T); P] = gₙ² Var[I_T(φₙ); P]`. -/
public theorem variance_modalCoeff_final {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P) (hH0 : 0 < H)
    (a h : ℝ → ℝ) (R₀ : ℝ) (hR₀ : 0 < R₀) (T : ℝ) (hT : 0 < T)
    (f g : RadialL2 R₀) (n : ℕ) :
    Var[modalCoeff hX hH0 a h R₀ hR₀ T hT.le f g n; P] =
      (radialCoeff hR₀ g n) ^ 2 *
        Var[wienerIntegralFbm hX hH0 ⟨T, hT.le⟩
          (modeKernel a R₀ T n) (modeKernelDeriv a R₀ T n); P] :=
  variance_modalCoeff hX hH0 a h R₀ hR₀ T hT.le f g n

/-- Final-time cross-covariance of the `m`-th and `n`-th modal coefficients:
`Cov[uₘ(T), uₙ(T); P] = gₘ gₙ Cov[I_T(φₘ), I_T(φₙ); P]`. -/
public theorem covariance_modalCoeff_final {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P) (hH0 : 0 < H)
    (a h : ℝ → ℝ) (R₀ : ℝ) (hR₀ : 0 < R₀) (T : ℝ) (hT : 0 < T)
    (f g : RadialL2 R₀) (m n : ℕ) :
    cov[modalCoeff hX hH0 a h R₀ hR₀ T hT.le f g m,
        modalCoeff hX hH0 a h R₀ hR₀ T hT.le f g n; P] =
      radialCoeff hR₀ g m * radialCoeff hR₀ g n *
        cov[wienerIntegralFbm hX hH0 ⟨T, hT.le⟩
            (modeKernel a R₀ T m) (modeKernelDeriv a R₀ T m),
          wienerIntegralFbm hX hH0 ⟨T, hT.le⟩
            (modeKernel a R₀ T n) (modeKernelDeriv a R₀ T n); P] :=
  covariance_modalCoeff hX hH0 a h R₀ hR₀ T hT.le f g m n

end FinalTimeMoments

/-! ### Forward-operator strict positivity and Theorem 4.1 uniqueness -/

section Uniqueness

private lemma integral_exp_neg_mul_sub_eq {c T : ℝ} (hc : 0 < c) :
    ∫ τ in (0 : ℝ)..T, Real.exp (-c * (T - τ)) = (1 - Real.exp (-c * T)) / c := by
  have hshift := intervalIntegral.integral_comp_sub_left (a := 0) (b := T)
    (fun s ↦ Real.exp (-c * s)) T
  simp only [sub_self, sub_zero] at hshift
  rw [hshift]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun x : ℝ ↦ Real.exp (-c * x) / (-c)) (Real.exp (-c * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ ↦ -c * x) (-c) s := by
      simpa using (hasDerivAt_id' s).const_mul (-c)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-c * x)) (Real.exp (-c * s) * (-c)) s :=
      h1.exp
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp (-c * x) / (-c))
        ((Real.exp (-c * s) * (-c)) / (-c)) s :=
      h2.div_const (-c)
    rwa [mul_div_cancel_right₀ _ (neg_ne_zero.mpr hc.ne')] at h3
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-c * s)) volume 0 T :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_zero, Real.exp_zero]
  field_simp [hc.ne']
  ring

private lemma ae_abs_le_eLpNorm_top {h : ℝ → ℝ} {T : ℝ}
    (hh_memLp : MemLp h ⊤ (volume.restrict (Ioc 0 T))) :
    ∀ᵐ τ ∂volume.restrict (Ioc 0 T),
      |h τ| ≤ (eLpNorm h ⊤ (volume.restrict (Ioc 0 T))).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := volume.restrict (Ioc 0 T))] with τ hτ
  have htop := hτ.trans eLpNormEssSup_le_eLpNorm_top
  have hreal := ENNReal.toReal_mono hh_memLp.eLpNorm_ne_top htop
  simpa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using hreal

private lemma integrableOn_mul_modeKernel {a h : ℝ → ℝ} {a₀ a₁ T R₀ : ℝ}
    (ha : IsDiffusionCoeff a a₀ a₁ T) (hR₀ : 0 < R₀) (hT : 0 < T)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioc 0 T)))
    (hh_memLp : MemLp h ⊤ (volume.restrict (Ioc 0 T))) (n : ℕ) :
    IntegrableOn (fun τ ↦ h τ * modeKernel a R₀ T n τ) (Ioc 0 T) := by
  let Mh : ℝ := (eLpNorm h ⊤ (volume.restrict (Ioc 0 T))).toReal
  have hMh_nonneg : 0 ≤ Mh := ENNReal.toReal_nonneg
  have hae_prod : ∀ᵐ τ ∂volume.restrict (Ioc 0 T),
      ‖h τ * modeKernel a R₀ T n τ‖ ≤ Mh := by
    filter_upwards [ae_abs_le_eLpNorm_top hh_memLp, ae_restrict_mem measurableSet_Ioc] with
      τ hτ hmem
    have hpos := (modeKernel_pos a R₀ T n τ).le
    have hle1 := modeKernel_le_one ha hR₀ hmem.1.le hmem.2 le_rfl n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
    calc |h τ| * modeKernel a R₀ T n τ ≤ Mh * 1 := mul_le_mul hτ hle1 hpos hMh_nonneg
      _ = Mh := mul_one _
  have hint_dom : IntegrableOn (fun _ : ℝ ↦ Mh) (Ioc 0 T) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hmeas_prod :
      AEStronglyMeasurable (fun τ ↦ h τ * modeKernel a R₀ T n τ) (volume.restrict (Ioc 0 T)) :=
    hh_meas.mul
      ((continuousOn_modeKernel ha hT.le le_rfl n).mono Ioc_subset_Icc_self
        |>.aestronglyMeasurable measurableSet_Ioc)
  exact hint_dom.mono' hmeas_prod hae_prod

/-- Strict positivity and explicit exponential lower bound for the deterministic modal forward
factor `∫₀ᵀ h(τ) φₙ(τ) dτ` under Assumption 1. -/
public theorem integral_mul_modeKernel_pos
    {H a₀ a₁ C_h R₀ T : ℝ} {a h : ℝ → ℝ} {f g : RadialL2 R₀}
    (hA : Assumption1 (T := T) H a h a₀ a₁ C_h f g) (n : ℕ) :
    C_h * (1 - Real.exp (-eigenvalue R₀ n * a₁ * T)) / (eigenvalue R₀ n * a₁) ≤
      ∫ τ in (0 : ℝ)..T, h τ * modeKernel a R₀ T n τ ∧
    0 < ∫ τ in (0 : ℝ)..T, h τ * modeKernel a R₀ T n τ := by
  have ha₁ : 0 < a₁ := lt_of_lt_of_le hA.ha.1 hA.ha.2.1
  have hlam : 0 < eigenvalue R₀ n := eigenvalue_pos hA.hR₀ n
  have hc : 0 < eigenvalue R₀ n * a₁ := mul_pos hlam ha₁
  have hlower_eq :
      (∫ τ in (0 : ℝ)..T, C_h * Real.exp (-eigenvalue R₀ n * a₁ * (T - τ))) =
        C_h * (1 - Real.exp (-eigenvalue R₀ n * a₁ * T)) / (eigenvalue R₀ n * a₁) := by
    have hrew : (fun τ : ℝ ↦ C_h * Real.exp (-eigenvalue R₀ n * a₁ * (T - τ))) =
        fun τ ↦ C_h * Real.exp (-(eigenvalue R₀ n * a₁) * (T - τ)) := by
      ext τ; ring_nf
    rw [hrew, intervalIntegral.integral_const_mul, integral_exp_neg_mul_sub_eq hc]
    ring_nf
  have hint_lhs :
      IntegrableOn (fun τ : ℝ ↦ C_h * Real.exp (-eigenvalue R₀ n * a₁ * (T - τ))) (Ioc 0 T) :=
    (continuousOn_const.mul
      (Real.continuous_exp.comp
        (continuous_const.mul
          (continuous_const.sub continuous_id))).continuousOn).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hint_rhs : IntegrableOn (fun τ ↦ h τ * modeKernel a R₀ T n τ) (Ioc 0 T) :=
    integrableOn_mul_modeKernel hA.ha hA.hR₀ hA.hT hA.hh_meas hA.hh_memLp n
  have hae_le : ∀ᵐ τ ∂volume.restrict (Ioc 0 T),
      C_h * Real.exp (-eigenvalue R₀ n * a₁ * (T - τ)) ≤ h τ * modeKernel a R₀ T n τ := by
    filter_upwards [hA.hh_lower, ae_restrict_mem measurableSet_Ioc] with τ hτ hmem
    exact mul_le_mul hτ
      (modeKernel_ge_exp_upper hA.ha hA.hR₀ hmem.1.le hmem.2 le_rfl n)
      (Real.exp_nonneg _) (hA.hCh_pos.le.trans hτ)
  have hle : C_h * (1 - Real.exp (-eigenvalue R₀ n * a₁ * T)) / (eigenvalue R₀ n * a₁) ≤
      ∫ τ in (0 : ℝ)..T, h τ * modeKernel a R₀ T n τ := by
    rw [← hlower_eq, intervalIntegral.integral_of_le hA.hT.le,
      intervalIntegral.integral_of_le hA.hT.le]
    exact integral_mono_ae hint_lhs hint_rhs hae_le
  have hexp_lt : Real.exp (-eigenvalue R₀ n * a₁ * T) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hpos : 0 < eigenvalue R₀ n * a₁ * T := mul_pos hc hA.hT
    linarith
  have hpos_bound :
      0 < C_h * (1 - Real.exp (-eigenvalue R₀ n * a₁ * T)) / (eigenvalue R₀ n * a₁) :=
    div_pos (mul_pos hA.hCh_pos (sub_pos.mpr hexp_lt)) hc
  exact ⟨hle, lt_of_lt_of_le hpos_bound hle⟩

/-- Strict positivity and exponential lower bound for the stochastic modal forward covariance
`E_{mn} = Cov[I_T(φₘ), I_T(φₙ); P]` under Assumption 1 across all `H ∈ (0, 1)`. -/
public theorem covariance_modeKernel_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P)
    {a₀ a₁ C_h R₀ T : ℝ} {a h : ℝ → ℝ} {f g : RadialL2 R₀}
    (hA : Assumption1 (T := T) H a h a₀ a₁ C_h f g) (m n : ℕ) :
    Real.exp (-(eigenvalue R₀ m + eigenvalue R₀ n) * a₁ * T) * T ^ (2 * H) ≤
      cov[wienerIntegralFbm hX hA.hH0 ⟨T, hA.hT.le⟩
          (modeKernel a R₀ T m) (modeKernelDeriv a R₀ T m),
        wienerIntegralFbm hX hA.hH0 ⟨T, hA.hT.le⟩
          (modeKernel a R₀ T n) (modeKernelDeriv a R₀ T n); P] ∧
    0 < cov[wienerIntegralFbm hX hA.hH0 ⟨T, hA.hT.le⟩
        (modeKernel a R₀ T m) (modeKernelDeriv a R₀ T m),
      wienerIntegralFbm hX hA.hH0 ⟨T, hA.hT.le⟩
        (modeKernel a R₀ T n) (modeKernelDeriv a R₀ T n); P] :=
  covariance_wienerIntegralFbm_modeKernel_pos hX hA.hH0 hA.ha hA.hT hA.hR₀ m n

/-- **Theorem 4.1 (Uniqueness of the inverse random source problem)**:
under Assumption 1, the final-time modal expectations `{𝔼[uₙ(T)] : n ∈ ℕ}` and pairwise modal
covariances `{Cov[uₘ(T), uₙ(T)] : m, n ∈ ℕ}` uniquely determine the deterministic source `f` in
`RadialL2 R₀` and the stochastic source amplitude `g` up to a global sign `±g` (hence `|g|`
almost everywhere with respect to `radialMeasure R₀`). -/
public theorem theorem_4_1_uniqueness {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P)
    {a₀ a₁ C_h R₀ T : ℝ} {a h : ℝ → ℝ} {f₁ g₁ f₂ g₂ : RadialL2 R₀}
    (hA₁ : Assumption1 (T := T) H a h a₀ a₁ C_h f₁ g₁)
    (hA₂ : Assumption1 (T := T) H a h a₀ a₁ C_h f₂ g₂)
    (hexp : ∀ n : ℕ,
      ∫ ω, modalCoeff hX hA₁.hH0 a h R₀ hA₁.hR₀ T hA₁.hT.le f₁ g₁ n ω ∂P =
        ∫ ω, modalCoeff hX hA₂.hH0 a h R₀ hA₂.hR₀ T hA₂.hT.le f₂ g₂ n ω ∂P)
    (hcov : ∀ m n : ℕ,
      cov[modalCoeff hX hA₁.hH0 a h R₀ hA₁.hR₀ T hA₁.hT.le f₁ g₁ m,
          modalCoeff hX hA₁.hH0 a h R₀ hA₁.hR₀ T hA₁.hT.le f₁ g₁ n; P] =
        cov[modalCoeff hX hA₂.hH0 a h R₀ hA₂.hR₀ T hA₂.hT.le f₂ g₂ m,
            modalCoeff hX hA₂.hH0 a h R₀ hA₂.hR₀ T hA₂.hT.le f₂ g₂ n; P]) :
    f₁ = f₂ ∧ (g₁ = g₂ ∨ g₁ = -g₂) ∧ (∀ᵐ r ∂radialMeasure R₀, |g₁ r| = |g₂ r|) := by
  have hf_coeff : ∀ n : ℕ, radialCoeff hA₁.hR₀ f₁ n = radialCoeff hA₁.hR₀ f₂ n := by
    intro n
    have hn := hexp n
    rw [expectation_modalCoeff_final hX hA₁.hH0 hA₁.ha hA₁.hR₀ hA₁.hT h f₁ g₁ n,
      expectation_modalCoeff_final hX hA₂.hH0 hA₂.ha hA₂.hR₀ hA₂.hT h f₂ g₂ n] at hn
    exact mul_right_cancel₀ (integral_mul_modeKernel_pos hA₁ n).2.ne' hn
  have hg_prod : ∀ m n : ℕ,
      radialCoeff hA₁.hR₀ g₁ m * radialCoeff hA₁.hR₀ g₁ n =
        radialCoeff hA₁.hR₀ g₂ m * radialCoeff hA₁.hR₀ g₂ n := by
    intro m n
    have hmn := hcov m n
    rw [covariance_modalCoeff_final hX hA₁.hH0 a h R₀ hA₁.hR₀ T hA₁.hT f₁ g₁ m n,
      covariance_modalCoeff_final hX hA₂.hH0 a h R₀ hA₂.hR₀ T hA₂.hT f₂ g₂ m n] at hmn
    exact mul_right_cancel₀ (covariance_modeKernel_pos hX hA₁ m n).2.ne' hmn
  exact ⟨radialL2_ext_of_radialCoeff hA₁.hR₀ hf_coeff,
    ae_eq_or_neg_of_radialCoeff_mul_eq hA₁.hR₀ hg_prod,
    ae_abs_eq_of_radialCoeff_mul_eq hA₁.hR₀ hg_prod⟩

end Uniqueness

/-! ### Theorem 4.2: Spectral decay and ill-posedness -/

section Instability

/-- Spectral `O(λₙ⁻¹)` upper bound on the deterministic modal forward factor
`∫₀ᵀ h(τ) φₙ(τ) dτ` for `h ∈ L^∞(0, T)` (Equation (4.6)). -/
public theorem abs_integral_mul_modeKernel_le
    {a h : ℝ → ℝ} {a₀ a₁ T R₀ : ℝ}
    (ha : IsDiffusionCoeff a a₀ a₁ T) (hR₀ : 0 < R₀) (hT : 0 < T)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioc 0 T)))
    (hh_memLp : MemLp h ⊤ (volume.restrict (Ioc 0 T))) (n : ℕ) :
    |∫ τ in (0 : ℝ)..T, h τ * modeKernel a R₀ T n τ| ≤
      ((eLpNorm h ⊤ (volume.restrict (Ioc 0 T))).toReal / a₀) / eigenvalue R₀ n := by
  let Mh : ℝ := (eLpNorm h ⊤ (volume.restrict (Ioc 0 T))).toReal
  have hMh_nonneg : 0 ≤ Mh := ENNReal.toReal_nonneg
  have hlam : 0 < eigenvalue R₀ n := eigenvalue_pos hR₀ n
  have hc : 0 < eigenvalue R₀ n * a₀ := mul_pos hlam ha.1
  have hae_le : ∀ᵐ τ ∂volume.restrict (Ioc 0 T),
      ‖h τ * modeKernel a R₀ T n τ‖ ≤ Mh * Real.exp (-eigenvalue R₀ n * a₀ * (T - τ)) := by
    filter_upwards [ae_abs_le_eLpNorm_top hh_memLp, ae_restrict_mem measurableSet_Ioc] with
      τ hτ hmem
    have hpos := (modeKernel_pos a R₀ T n τ).le
    have hker := modeKernel_le_exp_lower ha hR₀ hmem.1.le hmem.2 le_rfl n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
    exact mul_le_mul hτ hker hpos hMh_nonneg
  have hint_lhs : IntegrableOn (fun τ ↦ h τ * modeKernel a R₀ T n τ) (Ioc 0 T) :=
    integrableOn_mul_modeKernel ha hR₀ hT hh_meas hh_memLp n
  have hint_rhs :
      IntegrableOn (fun τ : ℝ ↦ Mh * Real.exp (-eigenvalue R₀ n * a₀ * (T - τ))) (Ioc 0 T) :=
    (continuousOn_const.mul
      (Real.continuous_exp.comp
        (continuous_const.mul
          (continuous_const.sub continuous_id))).continuousOn).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hdom : (∫ τ in (0 : ℝ)..T, Mh * Real.exp (-eigenvalue R₀ n * a₀ * (T - τ))) ≤
      (Mh / a₀) / eigenvalue R₀ n := by
    have hrew : (fun τ : ℝ ↦ Mh * Real.exp (-eigenvalue R₀ n * a₀ * (T - τ))) =
        fun τ ↦ Mh * Real.exp (-(eigenvalue R₀ n * a₀) * (T - τ)) := by
      ext τ; ring_nf
    rw [hrew, intervalIntegral.integral_const_mul, integral_exp_neg_mul_sub_eq hc]
    have hnum_le : (1 - Real.exp (-(eigenvalue R₀ n * a₀) * T)) / (eigenvalue R₀ n * a₀) ≤
        1 / (eigenvalue R₀ n * a₀) := by
      refine div_le_div_of_nonneg_right ?_ hc.le
      linarith [Real.exp_pos (-(eigenvalue R₀ n * a₀) * T)]
    calc Mh * ((1 - Real.exp (-(eigenvalue R₀ n * a₀) * T)) / (eigenvalue R₀ n * a₀))
      _ ≤ Mh * (1 / (eigenvalue R₀ n * a₀)) := mul_le_mul_of_nonneg_left hnum_le hMh_nonneg
      _ = (Mh / a₀) / eigenvalue R₀ n := by
          field_simp [ha.1.ne', hlam.ne']
  rw [intervalIntegral.integral_of_le hT.le, ← Real.norm_eq_abs]
  calc ‖∫ τ in Ioc 0 T, h τ * modeKernel a R₀ T n τ‖
    _ ≤ ∫ τ in Ioc 0 T, ‖h τ * modeKernel a R₀ T n τ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ τ in Ioc 0 T, Mh * Real.exp (-eigenvalue R₀ n * a₀ * (T - τ)) :=
        integral_mono_ae hint_lhs.norm hint_rhs hae_le
    _ ≤ (Mh / a₀) / eigenvalue R₀ n := by
        rwa [← intervalIntegral.integral_of_le hT.le]

/-- Spectral `O(λₙ⁻¹)` decay of the final-time modal expectation `|𝔼[uₙ(T)]|`. -/
public theorem abs_expectation_modalCoeff_final_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P) (hH0 : 0 < H)
    {a h : ℝ → ℝ} {a₀ a₁ T R₀ : ℝ}
    (ha : IsDiffusionCoeff a a₀ a₁ T) (hR₀ : 0 < R₀) (hT : 0 < T)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioc 0 T)))
    (hh_memLp : MemLp h ⊤ (volume.restrict (Ioc 0 T)))
    (f g : RadialL2 R₀) (n : ℕ) :
    |∫ ω, modalCoeff hX hH0 a h R₀ hR₀ T hT.le f g n ω ∂P| ≤
      |radialCoeff hR₀ f n| *
        (((eLpNorm h ⊤ (volume.restrict (Ioc 0 T))).toReal / a₀) / eigenvalue R₀ n) := by
  rw [expectation_modalCoeff_final hX hH0 ha hR₀ hT h f g n, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (abs_integral_mul_modeKernel_le ha hR₀ hT hh_meas hh_memLp n) (abs_nonneg _)

/-- Spectral `O(λₙ⁻ᵐⁱⁿ⁽²ᴴ, ¹⁾)` decay of the final-time modal variance `Var[uₙ(T); P]`. -/
public theorem variance_modalCoeff_final_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P) (hH0 : 0 < H) (hH1 : H < 1)
    {a : ℝ → ℝ} {a₀ a₁ T R₀ : ℝ}
    (ha : IsDiffusionCoeff a a₀ a₁ T) (hT : 0 < T) (hR₀ : 0 < R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ → ℝ) (f g : RadialL2 R₀) (n : ℕ),
      Var[modalCoeff hX hH0 a h R₀ hR₀ T hT.le f g n; P] ≤
        (radialCoeff hR₀ g n) ^ 2 * (C / (eigenvalue R₀ n) ^ min (2 * H) 1) := by
  obtain ⟨_, _, C, _, _, hC, hdecay⟩ :=
    variance_wienerIntegralFbm_modeKernel_decay hX hH0 hH1 ha hT hR₀
  refine ⟨C, hC, fun h f g n ↦ ?_⟩
  rw [variance_modalCoeff_final hX hH0 a h R₀ hR₀ T hT f g n]
  exact mul_le_mul_of_nonneg_left (hdecay n).2 (sq_nonneg _)

/-- **Theorem 4.2 (Ill-posedness and high-frequency spectral decay)**:
for every `H ∈ (0, 1)`, uniformly elliptic diffusion coefficient `a` on `[0, T]`, and nonnegative
`h ∈ L^∞(0, T)` supported on a set of positive Lebesgue measure:
1. the deterministic modal forward factor decays at rate `O(λₙ⁻¹)` and tends to `0` as `n → ∞`;
2. the stochastic modal variance factor decays at rate `O(λₙ⁻¹ + λₙ⁻²ᴴ) = O(λₙ⁻ᵐⁱⁿ⁽²ᴴ, ¹⁾)`
   and tends to `0` as `n → ∞`;
3. the deterministic forward map remains strictly positive for every mode `n : ℕ`. -/
public theorem theorem_4_2_instability {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P) (hH0 : 0 < H) (hH1 : H < 1)
    {a h : ℝ → ℝ} {a₀ a₁ T R₀ : ℝ}
    (ha : IsDiffusionCoeff a a₀ a₁ T) (hR₀ : 0 < R₀) (hT : 0 < T)
    (hh_nonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] h)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioc 0 T)))
    (hh_memLp : MemLp h ⊤ (volume.restrict (Ioc 0 T)))
    (hh_supp : 0 < volume {τ ∈ Set.Ioc 0 T | 0 < h τ}) :
    (∃ C_f > 0,
      (∀ n : ℕ, |∫ τ in (0 : ℝ)..T, h τ * modeKernel a R₀ T n τ| ≤ C_f / eigenvalue R₀ n) ∧
      Filter.Tendsto (fun n ↦ ∫ τ in (0 : ℝ)..T, h τ * modeKernel a R₀ T n τ)
        Filter.atTop (nhds 0)) ∧
    (∃ C₁ C₂ C : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C ∧
      (∀ n : ℕ,
        Var[wienerIntegralFbm hX hH0 ⟨T, hT.le⟩
            (modeKernel a R₀ T n) (modeKernelDeriv a R₀ T n); P] ≤
          C₁ / eigenvalue R₀ n + C₂ / (eigenvalue R₀ n) ^ (2 * H) ∧
        Var[wienerIntegralFbm hX hH0 ⟨T, hT.le⟩
            (modeKernel a R₀ T n) (modeKernelDeriv a R₀ T n); P] ≤
          C / (eigenvalue R₀ n) ^ min (2 * H) 1) ∧
      Filter.Tendsto (fun n ↦
        Var[wienerIntegralFbm hX hH0 ⟨T, hT.le⟩
          (modeKernel a R₀ T n) (modeKernelDeriv a R₀ T n); P]) Filter.atTop (nhds 0)) ∧
    (∀ n : ℕ, 0 < ∫ τ in (0 : ℝ)..T, h τ * modeKernel a R₀ T n τ) := by
  have heig_tendsto : Filter.Tendsto (eigenvalue R₀) Filter.atTop Filter.atTop :=
    tendsto_eigenvalue_atTop hR₀
  refine ⟨?_, ?_, ?_⟩
  · let C_f : ℝ := (eLpNorm h ⊤ (volume.restrict (Ioc 0 T))).toReal / a₀ + 1
    have hCf_pos : 0 < C_f := by
      have : 0 ≤ (eLpNorm h ⊤ (volume.restrict (Ioc 0 T))).toReal / a₀ :=
        div_nonneg ENNReal.toReal_nonneg ha.1.le
      linarith
    have hbound : ∀ n : ℕ,
        |∫ τ in (0 : ℝ)..T, h τ * modeKernel a R₀ T n τ| ≤ C_f / eigenvalue R₀ n := by
      intro n
      refine (abs_integral_mul_modeKernel_le ha hR₀ hT hh_meas hh_memLp n).trans ?_
      exact div_le_div_of_nonneg_right (by dsimp only [C_f]; linarith)
        (eigenvalue_pos hR₀ n).le
    have htend_rhs : Filter.Tendsto (fun n : ℕ ↦ C_f / eigenvalue R₀ n) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop heig_tendsto
    have htend :
        Filter.Tendsto (fun n ↦ ∫ τ in (0 : ℝ)..T, h τ * modeKernel a R₀ T n τ)
          Filter.atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ by rw [Real.norm_eq_abs]; exact hbound n) htend_rhs)
    exact ⟨C_f, hCf_pos, hbound, htend⟩
  · obtain ⟨C₁, C₂, C, hC₁, hC₂, hC, hdecay⟩ :=
      variance_wienerIntegralFbm_modeKernel_decay hX hH0 hH1 ha hT hR₀
    have hp_pos : 0 < min (2 * H) 1 := lt_min (by positivity) zero_lt_one
    have hpow_tendsto :
        Filter.Tendsto (fun n : ℕ ↦ (eigenvalue R₀ n) ^ min (2 * H) 1)
          Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hp_pos).comp heig_tendsto
    have htend_var :
        Filter.Tendsto (fun n ↦
          Var[wienerIntegralFbm hX hH0 ⟨T, hT.le⟩
            (modeKernel a R₀ T n) (modeKernelDeriv a R₀ T n); P]) Filter.atTop (nhds 0) :=
      squeeze_zero (fun _ ↦ variance_nonneg _ _) (fun n ↦ (hdecay n).2)
        (tendsto_const_nhds.div_atTop hpow_tendsto)
    exact ⟨C₁, C₂, C, hC₁, hC₂, hC, hdecay, htend_var⟩
  · intro n
    let μ : Measure ℝ := volume.restrict (Ioc 0 T)
    let fn : ℝ → ℝ := fun τ ↦ h τ * modeKernel a R₀ T n τ
    have hfn_nonneg : 0 ≤ᵐ[μ] fn := by
      filter_upwards [hh_nonneg] with τ hτ
      exact mul_nonneg hτ (modeKernel_pos a R₀ T n τ).le
    have hfn_int : Integrable fn μ :=
      integrableOn_mul_modeKernel ha hR₀ hT hh_meas hh_memLp n
    rw [intervalIntegral.integral_of_le hT.le,
      MeasureTheory.integral_pos_iff_support_of_nonneg_ae hfn_nonneg hfn_int]
    have hsub : {τ ∈ Set.Ioc 0 T | 0 < h τ} ⊆ Function.support fn ∩ Set.Ioc 0 T := by
      intro τ hτ
      refine ⟨?_, hτ.1⟩
      rw [Function.mem_support]
      exact (mul_pos hτ.2 (modeKernel_pos a R₀ T n τ)).ne'
    have hmeas_le : volume {τ ∈ Set.Ioc 0 T | 0 < h τ} ≤ μ (Function.support fn) := by
      dsimp only [μ]
      rw [Measure.restrict_apply' measurableSet_Ioc]
      exact measure_mono hsub
    exact lt_of_lt_of_le hh_supp hmeas_le

end Instability

/-! ### Joint inverse-problem non-vacuity witness -/

section NonVacuity

/-- **Joint inverse-problem non-vacuity witness**: for every Hurst exponent `H ∈ (0, 1)`, there
exist a probability space `(Ω, mΩ, P)`, a fractional Brownian motion `X` with Hurst exponent `H`,
elliptic diffusion coefficient `a(t) = 1`, temporal intensity `h(t) = 1`, and non-degenerate
radial source profiles `f(r) = sin(3r)` and `g(r) = sin(2r)` on `(0, π) × [0, 1]` satisfying
`Assumption1` with `f ≠ 0`, `g ≠ 0`, and `g ≠ -g`, so that `theorem_4_1_uniqueness` applies
nontrivially. -/
public theorem theorem_4_1_nonvacuous {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℝ≥0 → Ω → ℝ) (a h : ℝ → ℝ) (a₀ a₁ C_h : ℝ) (f g : RadialL2 Real.pi),
      IsFractionalBrownianMotion H X P ∧
        Assumption1 (R₀ := Real.pi) (T := 1) H a h a₀ a₁ C_h f g ∧
        f ≠ 0 ∧ g ≠ 0 ∧ g ≠ -g := by
  have ha : IsDiffusionCoeff (fun _ : ℝ ↦ (1 : ℝ)) 1 1 1 :=
    ⟨zero_lt_one, le_rfl, continuousOn_const, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  obtain ⟨Ω, mΩ, P, hP, X, h, C_h, _, g, hX, hA⟩ :=
    exists_intended_domain_instance hH0 hH1 ha
  let fFun : ℝ → ℝ := fun r ↦ Real.sin (3 * r)
  have hf_mem : MemLp fFun 2 (radialMeasure Real.pi) :=
    MemLp.of_bound
      (Real.measurable_sin.comp (measurable_const.mul measurable_id)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun r ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  let f : RadialL2 Real.pi := hf_mem.toLp fFun
  have hf_ne : f ≠ 0 := by
    intro hf0
    dsimp only [f] at hf0
    have hae_rad : fFun =ᵐ[radialMeasure Real.pi] 0 := by
      filter_upwards [hf_mem.coeFn_toLp, Lp.coeFn_zero ℝ 2 (radialMeasure Real.pi)] with r h1 h2
      rw [← h1, hf0, h2, Pi.zero_apply]
    have hac_vol : volume.restrict (Set.Ioc 0 Real.pi) ≪ radialMeasure Real.pi := by
      refine absolutelyContinuous_withDensity_ofReal (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact sq_pos_of_pos hr.1
    have hae_ioo : ∀ᵐ r ∂volume, r ∈ Set.Ioo 0 (Real.pi / 3) → fFun r = 0 := by
      have hae_ioc := hae_rad.filter_mono hac_vol.ae_le
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae_ioc
      filter_upwards [hae_ioc] with r hr hmem
      exact hr ⟨hmem.1, hmem.2.le.trans (div_le_self Real.pi_nonneg (by norm_num))⟩
    have hcont : ContinuousOn fFun (Set.Ioo 0 (Real.pi / 3)) := by
      dsimp only [fFun]; fun_prop
    have hopen : IsOpen (Set.Ioo 0 (Real.pi / 3) ∩ fFun ⁻¹' {0}ᶜ) :=
      hcont.isOpen_inter_preimage isOpen_Ioo isOpen_ne
    have hmid : (0 + Real.pi / 3) / 2 ∈ Set.Ioo 0 (Real.pi / 3) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hmid_pos : 0 < fFun ((0 + Real.pi / 3) / 2) := by
      dsimp only [fFun]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hmeas_pos : 0 < volume (Set.Ioo 0 (Real.pi / 3) ∩ fFun ⁻¹' {0}ᶜ) :=
      hopen.measure_pos volume ⟨(0 + Real.pi / 3) / 2, hmid, hmid_pos.ne'⟩
    have hmeas_zero : volume (Set.Ioo 0 (Real.pi / 3) ∩ fFun ⁻¹' {0}ᶜ) = 0 := by
      refine measure_mono_null (s := Set.Ioo 0 (Real.pi / 3) ∩ fFun ⁻¹' {0}ᶜ) ?_
        (ae_iff.mp hae_ioo)
      intro _ hr himp
      exact hr.2 (himp hr.1)
    exact hmeas_pos.ne' hmeas_zero
  have hg_ne : g ≠ 0 := norm_ne_zero_iff.mp hA.hg_ne
  have hg_neg : g ≠ -g := by
    intro heq
    have h2 : (2 : ℝ) • g = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr heq
    exact hg_ne ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
  refine ⟨Ω, mΩ, P, hP, X, fun _ ↦ 1, h, 1, 1, C_h, f, g, hX, ?_, hf_ne, hg_ne, hg_neg⟩
  exact
    { hH0 := hA.hH0
      hH1 := hA.hH1
      hR₀ := hA.hR₀
      hT := hA.hT
      ha := hA.ha
      hg_ne := hA.hg_ne
      hh_meas := hA.hh_meas
      hh_memLp := hA.hh_memLp
      hCh_pos := hA.hCh_pos
      hh_lower := hA.hh_lower }

end NonVacuity

end Papers.arxiv_2206_02359
