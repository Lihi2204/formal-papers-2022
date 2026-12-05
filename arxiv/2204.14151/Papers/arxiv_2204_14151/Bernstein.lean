/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinlu Li, Min Li, Weipeng Zhu,
   "Ill-posedness for the two component Degasperis-Procesi equation in critical Besov space",
   arXiv:2204.14151, https://arxiv.org/abs/2204.14151, DOI:
   https://doi.org/10.1007/s00605-023-01882-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14151.BesovOperators
public import Papers.arxiv_2204_14151.EquationsAndFlow
public import Papers.arxiv_2204_14151.InitialData

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# 1D Bernstein Inequalities, Annular Inversion, and Paraproduct Prerequisites

This module formalizes Lemma 2.1 of `arXiv:2204.14151` together with the
1D Fourier-analytic tools needed to establish Lemma 2.2 and the nonlocal
Helmholtz–Besov estimates in `Commutator.lean`:

1. **1D Bernstein inequalities**: uniform ball and annulus inequalities for
   arbitrary derivative order `k : ℕ`, scale `λ > 0`, and exponents `1 ≤ p ≤ q ≤ ∞`.
2. **1D annular antiderivative in `L^p`**: `exists_lp_eq_and_norm_le_of_lineDerivOp_annulus`,
   inverting `∂_x` on distributions with spectrum in `[R, B R]`.
3. **Distributional convergence of low-pass approximations**:
   `tendsto_holderL_sum_littlewoodPaleyBlock`, showing `g · S_N h → g · h` in `𝓢'(ℝ, ℂ)` for
   all `g ∈ L^∞` and `h ∈ L^{p₂}` (`1 ≤ p₂ ≤ ∞`).
4. **High-pass lifting and annular paraproduct synthesis**:
   `exists_highPass_besov_and_tail_of_deriv_distr`, `exists_highPass_besov_and_tail_of_deriv`,
   and `exists_paraproduct_lp_besov_one`.

## Main declarations

* `Papers.arxiv_2204_14151.bernstein_ball`, `Papers.arxiv_2204_14151.bernstein_annulus`
* `Papers.arxiv_2204_14151.exists_lp_eq_and_norm_le_of_lineDerivOp_annulus`
* `Papers.arxiv_2204_14151.tendsto_holderL_sum_littlewoodPaleyBlock`
* `Papers.arxiv_2204_14151.exists_highPass_besov_and_tail_of_deriv_distr`
* `Papers.arxiv_2204_14151.exists_highPass_besov_and_tail_of_deriv`
* `Papers.arxiv_2204_14151.exists_paraproduct_lp_besov_one`

## Source correspondence

* `arXiv:2204.14151` (`main.tex`, Section 2 `\label{lem2.1}`
  and Fourier-analytic prerequisites for `\label{lem2.2}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_14151

open Distribution Filter FourierTransform MeasureTheory Metric Module Set TemperedDistribution
  Topology
open scoped ContDiff Convolution ENNReal LineDeriv NNReal Pointwise Real RealInnerProductSpace
  SchwartzMap

/-! ### 1. 1D Bernstein Inequalities (Lemma 2.1) -/

private lemma lp_ae_eq_of_toDistr_eq {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (f : Lp ℂ p₁ (volume : Measure ℝ)) (g : Lp ℂ p₂ (volume : Measure ℝ))
    (h : (f : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ))) :
    (f : ℝ → ℂ) =ᵐ[volume] (g : ℝ → ℂ) :=
  Lp.ae_eq_of_toTemperedDistribution_apply_eq f ((Lp.memLp g).locallyIntegrable Fact.out)
    fun ψ ↦ by rw [h, Lp.toTemperedDistribution_apply]

private lemma lp_eq_of_toDistr_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : Lp ℂ p (volume : Measure ℝ)} (h : (f : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ))) : f = g :=
  LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot h

private lemma eLpNorm_schwartz_le_max_one_top (K : 𝓢(ℝ, ℂ)) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    (eLpNorm (K : ℝ → ℂ) r volume).toReal ≤
      max (eLpNorm (K : ℝ → ℂ) 1 volume).toReal (eLpNorm (K : ℝ → ℂ) (∞ : ℝ≥0∞) volume).toReal := by
  by_cases htop : r = (∞ : ℝ≥0∞)
  · subst htop; exact le_max_right _ _
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  set M₁ : ℝ≥0∞ := eLpNorm (K : ℝ → ℂ) 1 volume
  set Mtop : ℝ≥0∞ := eLpNorm (K : ℝ → ℂ) (∞ : ℝ≥0∞) volume
  set M : ℝ≥0∞ := max M₁ Mtop
  have hM₁_lt : M₁ < (∞ : ℝ≥0∞) := K.eLpNorm_lt_top 1 volume
  have hMtop_lt : Mtop < (∞ : ℝ≥0∞) := K.eLpNorm_lt_top (∞ : ℝ≥0∞) volume
  have hM_ne : M ≠ (∞ : ℝ≥0∞) := max_lt hM₁_lt hMtop_lt |>.ne
  have hr_ge : (1 : ℝ) ≤ r.toReal := by
    simpa [ENNReal.toReal_one] using ENNReal.toReal_mono htop hr
  have hr_pos : 0 < r.toReal := by linarith
  have hpt : ∀ᵐ x ∂(volume : Measure ℝ), ‖K x‖ₑ ≤ Mtop := by
    rw [show Mtop = eLpNormEssSup (K : ℝ → ℂ) volume from
      eLpNorm_exponent_top K.continuous.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  have hlint : ∫⁻ x : ℝ, ‖K x‖ₑ ^ r.toReal ∂volume ≤ Mtop ^ (r.toReal - 1) * M₁ := by
    calc ∫⁻ x : ℝ, ‖K x‖ₑ ^ r.toReal ∂volume
        ≤ ∫⁻ x : ℝ, Mtop ^ (r.toReal - 1) * ‖K x‖ₑ ∂volume := by
          refine lintegral_mono_ae (hpt.mono fun x hx ↦ ?_)
          have h1 : ‖K x‖ₑ ^ r.toReal = ‖K x‖ₑ ^ (r.toReal - 1) * ‖K x‖ₑ := by
            conv_rhs => rhs; rw [← ENNReal.rpow_one ‖K x‖ₑ]
            rw [← ENNReal.rpow_add_of_nonneg (r.toReal - 1) 1 (sub_nonneg.2 hr_ge) zero_le_one,
              sub_add_cancel]
          rw [h1]
          exact mul_le_mul_of_nonneg_right
            (ENNReal.rpow_le_rpow hx (sub_nonneg.2 hr_ge)) bot_le
      _ = Mtop ^ (r.toReal - 1) * ∫⁻ x : ℝ, ‖K x‖ₑ ∂volume := lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hr_ge) hMtop_lt.ne)
      _ = Mtop ^ (r.toReal - 1) * M₁ := by
            rw [show M₁ = ∫⁻ x : ℝ, ‖K x‖ₑ ∂volume from
              eLpNorm_one_eq_lintegral_eNorm K.continuous.aestronglyMeasurable]
  have heLp_le : eLpNorm (K : ℝ → ℂ) r volume ≤ M := by
    rw [eLpNorm_eq_eLpNorm' hr0 htop K.continuous.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm,
      one_div]
    calc (∫⁻ x : ℝ, ‖K x‖ₑ ^ r.toReal ∂volume) ^ r.toReal⁻¹
        ≤ (Mtop ^ (r.toReal - 1) * M₁) ^ r.toReal⁻¹ :=
          ENNReal.rpow_le_rpow hlint (by positivity)
      _ ≤ (M ^ (r.toReal - 1) * M ^ (1 : ℝ)) ^ r.toReal⁻¹ := by
          refine ENNReal.rpow_le_rpow (mul_le_mul' (ENNReal.rpow_le_rpow (le_max_right _ _)
            (sub_nonneg.2 hr_ge)) (by rw [ENNReal.rpow_one]; exact le_max_left _ _)) (by positivity)
      _ = (M ^ r.toReal) ^ r.toReal⁻¹ := by
          rw [← ENNReal.rpow_add_of_nonneg (r.toReal - 1) 1 (sub_nonneg.2 hr_ge) zero_le_one,
            sub_add_cancel]
      _ = M := by rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr_pos.ne', ENNReal.rpow_one]
  refine (ENNReal.toReal_mono hM_ne heLp_le).trans ?_
  rw [ENNReal.toReal_max hM₁_lt.ne hMtop_lt.ne]

private def ballCutoffBump : ContDiffBump (0 : ℝ) := ⟨2, 3, two_pos, by norm_num⟩

private def ballCutoffSchwartz {R : ℝ} (hR : 0 < R) : 𝓢(ℝ, ℂ) :=
  ((ballCutoffBump.hasCompactSupport.comp_smul (inv_ne_zero hR.ne')).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (ballCutoffBump.contDiff.comp (contDiff_const_smul R⁻¹)))

private lemma coe_ballCutoffSchwartz {R : ℝ} (hR : 0 < R) (ξ : ℝ) :
    ballCutoffSchwartz hR ξ = (ballCutoffBump (R⁻¹ * ξ) : ℂ) := rfl

private lemma tsupport_ballCutoffSchwartz_sub_one {R : ℝ} (hR : 0 < R) :
    tsupport (⇑(ballCutoffSchwartz hR) - 1) ⊆ (closedBall (0 : ℝ) R)ᶜ := by
  have hsupp : Function.support (⇑(ballCutoffSchwartz hR) - 1) ⊆ (ball (0 : ℝ) (2 * R))ᶜ := by
    intro ξ hξ hball; apply hξ
    have hmem : R⁻¹ * ξ ∈ closedBall (0 : ℝ) 2 := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hball
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hR,
        inv_mul_le_iff₀ hR]
      linarith
    simp [coe_ballCutoffSchwartz, ballCutoffBump.one_of_mem_closedBall hmem]
  exact (closure_minimal hsupp isOpen_ball.isClosed_compl).trans
    (Set.compl_subset_compl.2 (closedBall_subset_ball (by linarith)))

private lemma exists_bernstein_gain_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)], p ≤ q →
      ∀ {R : ℝ}, 0 < R → ∀ f : Lp ℂ p (volume : Measure ℝ),
        IsVanishingOn (𝓕 (f : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) (closedBall (0 : ℝ) R)ᶜ →
        ∃ g : Lp ℂ q (volume : Measure ℝ), (f : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ)) ∧
          ‖g‖ ≤ C * R ^ (p.toReal⁻¹ - q.toReal⁻¹) * ‖f‖ := by
  set K : 𝓢(ℝ, ℂ) := 𝓕⁻ (ballCutoffSchwartz one_pos)
  set C : ℝ := max (eLpNorm (K : ℝ → ℂ) 1 volume).toReal
    (eLpNorm (K : ℝ → ℂ) (∞ : ℝ≥0∞) volume).toReal
  refine ⟨C, le_max_of_le_left ENNReal.toReal_nonneg,
    fun {p q} hp hq hpq {R} hR f hf ↦ ?_⟩
  set r : ℝ≥0∞ := (1 + q⁻¹ - p⁻¹)⁻¹
  have hqp : q⁻¹ ≤ p⁻¹ := ENNReal.inv_le_inv.2 hpq
  have hp1 : p⁻¹ ≤ 1 + q⁻¹ := (ENNReal.inv_le_one.2 hp.out).trans le_self_add
  have hq1 : q⁻¹ ≠ (∞ : ℝ≥0∞) := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hq.out).ne'
  have hr : 1 ≤ r := ENNReal.one_le_inv.2 (tsub_le_iff_right.2 (by gcongr))
  have hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹ := by rw [inv_inv, add_tsub_cancel_of_le hp1]
  have hrexp : (finrank ℝ ℝ : ℝ) - (finrank ℝ ℝ : ℝ) / r.toReal = p.toReal⁻¹ - q.toReal⁻¹ := by
    have : r.toReal⁻¹ = 1 + q.toReal⁻¹ - p.toReal⁻¹ := by
      rw [← ENNReal.toReal_inv, inv_inv, ENNReal.toReal_sub_of_le hp1
        (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hq1⟩),
        ENNReal.toReal_add ENNReal.one_ne_top hq1, ENNReal.toReal_inv, ENNReal.toReal_inv,
        ENNReal.toReal_one]
    rw [Module.finrank_self, Nat.cast_one, div_eq_mul_inv, one_mul, this]; ring
  obtain ⟨g, hg, -, hgf⟩ :=
    exists_fourierMultiplierCLM_toTemperedDistribution_eq (ballCutoffSchwartz hR) f hr hpqr
  refine ⟨g, ?_, ?_⟩
  · rw [← hg, fourierMultiplierCLM_eq_self_of_isVanishingOn hf
      (ballCutoffSchwartz hR).hasTemperateGrowth (tsupport_ballCutoffSchwartz_sub_one hR)]
  · have hscale : (ballCutoffSchwartz hR : ℝ → ℂ) =
        fun ξ ↦ (ballCutoffSchwartz one_pos : ℝ → ℂ) (R⁻¹ • ξ) := by
      ext ξ; simp [coe_ballCutoffSchwartz]
    rw [hscale, TauCeti.eLpNorm_fourierInv_comp_inv_smul _ hR, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), hrexp, ← SchwartzMap.fourierInv_coe] at hgf
    refine hgf.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (eLpNorm_schwartz_le_max_one_top K hr) (by positivity)

private lemma exists_bernstein_deriv_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {R : ℝ}, 0 < R →
      ∀ f : Lp ℂ p (volume : Measure ℝ),
        IsVanishingOn (𝓕 (f : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) (closedBall (0 : ℝ) R)ᶜ →
        ∀ k : ℕ, ∃ g : Lp ℂ p (volume : Measure ℝ),
          ∂^{fun _ : Fin k ↦ (1 : ℝ)} (f : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ)) ∧
          ‖g‖ ≤ (C * R) ^ k * ‖f‖ := by
  set K : 𝓢(ℝ, ℂ) := 𝓕⁻ (ballCutoffSchwartz one_pos)
  set C : ℝ := ∫ x : ℝ, ‖(∂_{(1 : ℝ)} K : 𝓢(ℝ, ℂ)) x‖
  refine ⟨C, integral_nonneg fun _ ↦ norm_nonneg _, fun {p} hp {R} hR f hf k ↦ ?_⟩
  have hstep : ∀ {R : ℝ}, 0 < R → ∀ u : Lp ℂ p (volume : Measure ℝ),
      IsVanishingOn (𝓕 (u : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) (closedBall (0 : ℝ) R)ᶜ →
      ∃ g : Lp ℂ p (volume : Measure ℝ),
        ∂_{(1 : ℝ)} (u : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ)) ∧ ‖g‖ ≤ C * R * ‖u‖ := by
    intro R hR u hu
    let σ : 𝓢(ℝ, ℂ) := (2 * Real.pi * Complex.I) •
      SchwartzMap.smulLeftCLM ℂ (inner ℝ · (1 : ℝ)) (ballCutoffSchwartz hR)
    have hσ_coe : (σ : ℝ → ℂ) =
        (2 * Real.pi * Complex.I) • ((ballCutoffSchwartz hR : ℝ → ℂ) *
          fun ξ : ℝ ↦ ((inner ℝ ξ (1 : ℝ) : ℝ) : ℂ)) := by
      ext ξ
      dsimp only [σ]
      rw [smul_apply, Pi.smul_apply, Pi.mul_apply,
        SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), Complex.real_smul, smul_eq_mul,
        smul_eq_mul]
      ring
    have hdist : ∂_{(1 : ℝ)} (u : 𝓢'(ℝ, ℂ)) =
        fourierMultiplierCLM ℂ (σ : ℝ → ℂ) (u : 𝓢'(ℝ, ℂ)) := by
      have hinner : (fun ξ : ℝ ↦ ((inner ℝ ξ (1 : ℝ) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
      have hbc := (ballCutoffSchwartz hR).hasTemperateGrowth
      conv_lhs => rw [← fourierMultiplierCLM_eq_self_of_isVanishingOn hu hbc
        (tsupport_ballCutoffSchwartz_sub_one hR)]
      rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
        TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply hbc hinner,
        hσ_coe, TemperedDistribution.fourierMultiplierCLM_smul (hbc.mul hinner), smul_apply]
    obtain ⟨g, hg, hgn⟩ := exists_fourierMultiplierCLM_eq_and_norm_le σ u
    have hscale : (σ : ℝ → ℂ) = fun ξ ↦ (((R : ℂ) •
        ((2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · (1 : ℝ))
          (ballCutoffSchwartz one_pos)) : 𝓢(ℝ, ℂ)) (R⁻¹ • ξ)) := by
      ext ξ
      rw [hσ_coe, Pi.smul_apply, Pi.mul_apply, smul_apply, smul_apply,
        SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), coe_ballCutoffSchwartz,
        coe_ballCutoffSchwartz, real_inner_smul_left, inv_one, one_mul, Complex.real_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
      push_cast; field_simp
    have hK_eq : 𝓕⁻ (((2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · (1 : ℝ))
        (ballCutoffSchwartz one_pos)) : 𝓢(ℝ, ℂ)) = ∂_{(1 : ℝ)} K :=
      (SchwartzMap.lineDerivOp_fourierInv_eq (ballCutoffSchwartz one_pos) 1).symm
    have hint_eq : ∫ x : ℝ, ‖𝓕⁻ (σ : ℝ → ℂ) x‖ = C * R := by
      rw [hscale, TauCeti.integral_norm_fourierInv_comp_smul _ (inv_ne_zero hR.ne'),
        ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_smul, hK_eq]
      simp_rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hR.le]
      rw [integral_const_mul, mul_comm]
    exact ⟨g, hdist.trans hg, hgn.trans_eq (by rw [hint_eq])⟩
  induction k with
  | zero => exact ⟨f, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨g', hg', hg'n⟩ := ih
    have hg'f : IsVanishingOn (𝓕 (g' : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) (closedBall (0 : ℝ) R)ᶜ := by
      rw [← hg']; exact isVanishingOn_fourier_iteratedLineDerivOp hf _
    obtain ⟨g, hg, hgn⟩ := hstep hR g' hg'f
    refine ⟨g, ?_, ?_⟩
    · rw [LineDeriv.iteratedLineDerivOp_succ_left]; exact (congrArg (∂_{(1 : ℝ)}) hg').trans hg
    · calc ‖g‖ ≤ C * R * ‖g'‖ := hgn
        _ ≤ C * R * ((C * R) ^ k * ‖f‖) := mul_le_mul_of_nonneg_left hg'n (by positivity)
        _ = (C * R) ^ (k + 1) * ‖f‖ := by rw [pow_succ']; ring

private lemma smul_paperBall_compl_eq {lam : ℝ} (hlam : 0 < lam) :
    (lam • paperBall)ᶜ = (closedBall (0 : ℝ) ((4 / 3) * lam))ᶜ := by
  ext ξ
  simp only [Set.mem_compl_iff, Set.mem_smul_set, mem_paperBall, mem_closedBall_zero_iff,
    Real.norm_eq_abs]
  constructor <;> intro h h' <;> apply h
  · refine ⟨lam⁻¹ * ξ, ?_, by simp [smul_eq_mul, mul_inv_cancel_left₀ hlam.ne']⟩
    rw [abs_mul, abs_inv, abs_of_pos hlam, inv_mul_le_iff₀ hlam]; linarith
  · rcases h' with ⟨η, hη, rfl⟩
    rw [smul_eq_mul, abs_mul, abs_of_pos hlam]; nlinarith

private lemma smul_paperAnnulus_compl_eq {lam : ℝ} (hlam : 0 < lam) :
    (lam • paperAnnulus)ᶜ =
      ball (0 : ℝ) ((3 / 4) * lam) ∪ (closedBall (0 : ℝ) ((8 / 3) * lam))ᶜ := by
  ext ξ
  simp only [Set.mem_compl_iff, Set.mem_smul_set, mem_paperAnnulus, Set.mem_union,
    mem_ball_zero_iff, mem_closedBall_zero_iff, Real.norm_eq_abs]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    apply h
    refine ⟨lam⁻¹ * ξ, ?_, by simp [smul_eq_mul, mul_inv_cancel_left₀ hlam.ne']⟩
    rw [abs_mul, abs_inv, abs_of_pos hlam, le_inv_mul_iff₀ hlam, inv_mul_le_iff₀ hlam]
    exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
  · rintro (h | h) ⟨η, ⟨h1, h2⟩, rfl⟩ <;> rw [smul_eq_mul, abs_mul, abs_of_pos hlam] at h
    · nlinarith
    · exact h (by nlinarith)

/-- **Ball Bernstein inequality**:
if `supp f̂ ⊆ λ ℬ` (`λ > 0`) and `1 ≤ p ≤ q ≤ ∞`, then
`‖∂_x^k f‖_{L^q} ≤ C^{k + 1} λ^{k + (1/p - 1/q)} ‖f‖_{L^p}`. -/
theorem bernstein_ball :
    ∃ C : ℝ, 0 < C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)], p ≤ q →
      ∀ (k : ℕ) {lam : ℝ}, 0 < lam → ∀ f : Lp ℂ p (volume : Measure ℝ),
        IsVanishingOn (𝓕 (f : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) (lam • paperBall)ᶜ →
        ∃ g : Lp ℂ q (volume : Measure ℝ),
          ∂^{fun _ : Fin k ↦ (1 : ℝ)} (f : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ)) ∧
          ‖g‖ ≤ C ^ (k + 1) * lam ^ ((k : ℝ) + (p.toReal⁻¹ - q.toReal⁻¹)) * ‖f‖ := by
  obtain ⟨C₀, hC₀, hgain⟩ := exists_bernstein_gain_uniform
  obtain ⟨C₁, hC₁, hder⟩ := exists_bernstein_deriv_uniform
  set C : ℝ := (4 / 3 : ℝ) * max (max C₀ C₁) 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {p q} hp hq hpq k {lam} hlam f hf ↦ ?_⟩
  rw [smul_paperBall_compl_eq hlam] at hf
  have hR : 0 < (4 / 3 : ℝ) * lam := by positivity
  obtain ⟨h, hh, hhn⟩ := hder hR f hf k
  have hhf : IsVanishingOn (𝓕 (h : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) (closedBall (0 : ℝ) ((4 / 3) * lam))ᶜ := by
    rw [← hh]; exact isVanishingOn_fourier_iteratedLineDerivOp hf _
  obtain ⟨g, hg, hgn⟩ := hgain hpq hR h hhf
  refine ⟨g, hh.trans hg, ?_⟩
  set d : ℝ := p.toReal⁻¹ - q.toReal⁻¹
  have hd_le : d ≤ 1 := by
    have hq_nn : 0 ≤ q.toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
    have hp_le : p.toReal⁻¹ ≤ 1 := by
      by_cases hp_top : p = (∞ : ℝ≥0∞)
      · simp [hp_top]
      · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp_top hp.out)
    linarith
  have h43 : (4 / 3 : ℝ) ^ d ≤ 4 / 3 := by
    calc (4 / 3 : ℝ) ^ d ≤ (4 / 3 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hd_le
      _ = 4 / 3 := Real.rpow_one _
  have hM : C₀ * C₁ ^ k ≤ (max (max C₀ C₁) 1) ^ (k + 1) := by
    rw [pow_succ']
    exact mul_le_mul ((le_max_left C₀ C₁).trans (le_max_left _ _))
      (pow_le_pow_left₀ hC₁ ((le_max_right C₀ C₁).trans (le_max_left _ _)) k)
      (by positivity) (by positivity)
  calc ‖g‖ ≤ C₀ * ((4 / 3 : ℝ) * lam) ^ d * ‖h‖ := hgn
    _ ≤ C₀ * ((4 / 3 : ℝ) * lam) ^ d * ((C₁ * ((4 / 3 : ℝ) * lam)) ^ k * ‖f‖) :=
        mul_le_mul_of_nonneg_left hhn (by positivity)
    _ = C₀ * C₁ ^ k * (4 / 3 : ℝ) ^ k * (4 / 3 : ℝ) ^ d *
          lam ^ ((k : ℝ) + d) * ‖f‖ := by
        rw [Real.mul_rpow (by norm_num) hlam.le, Real.rpow_add hlam, Real.rpow_natCast,
          mul_pow, mul_pow]
        ring
    _ ≤ (max (max C₀ C₁) 1) ^ (k + 1) * (4 / 3 : ℝ) ^ k * (4 / 3 : ℝ) *
          lam ^ ((k : ℝ) + d) * ‖f‖ := by gcongr
    _ = C ^ (k + 1) * lam ^ ((k : ℝ) + d) * ‖f‖ := by
        dsimp only [C]; rw [mul_pow, pow_succ]; ring

/-- **Annulus Bernstein inequalities**:
if `supp f̂ ⊆ λ 𝒞` (`λ > 0`) and `1 ≤ p ≤ ∞`, then
`C^{-(k + 1)} λ^k ‖f‖_{L^p} ≤ ‖∂_x^k f‖_{L^p} ≤ C^{k + 1} λ^k ‖f‖_{L^p}`. -/
theorem bernstein_annulus :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) {lam : ℝ}, 0 < lam →
      ∀ f : Lp ℂ p (volume : Measure ℝ),
        IsVanishingOn (𝓕 (f : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) (lam • paperAnnulus)ᶜ →
        ∃ g : Lp ℂ p (volume : Measure ℝ),
          ∂^{fun _ : Fin k ↦ (1 : ℝ)} (f : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ)) ∧
          C ^ (-(k + 1 : ℤ)) * lam ^ k * ‖f‖ ≤ ‖g‖ ∧
          ‖g‖ ≤ C ^ (k + 1) * lam ^ k * ‖f‖ := by
  obtain ⟨C₁, hC₁, hder⟩ := exists_bernstein_deriv_uniform
  let b : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ
  obtain ⟨C₂, hC₂, hrev⟩ :=
    b.exists_norm_le_div_pow_mul_sum_norm_of_iteratedLineDerivOp_eq (F := ℂ) (32 / 9 : ℝ)
  set C : ℝ := max (max ((8 / 3 : ℝ) * C₁) ((4 / 3 : ℝ) * C₂)) 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {p} hp k {lam} hlam f hf ↦ ?_⟩
  rw [smul_paperAnnulus_compl_eq hlam] at hf
  have hball : IsVanishingOn (𝓕 (f : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) (closedBall (0 : ℝ) ((8 / 3) * lam))ᶜ :=
    hf.mono Set.subset_union_right
  obtain ⟨g, hg, hgn⟩ := hder (by positivity : 0 < (8 / 3 : ℝ) * lam) f hball k
  refine ⟨g, hg, ?_, ?_⟩
  · have hBR : (32 / 9 : ℝ) * ((3 / 4 : ℝ) * lam) = (8 / 3 : ℝ) * lam := by ring
    have hf_rev : ‖f‖ ≤ (C₂ / ((3 / 4 : ℝ) * lam)) ^ k * ‖g‖ := by
      have h0 := hrev (p := p) k (by positivity : 0 < (3 / 4 : ℝ) * lam) f (fun _ ↦ g)
        (by rwa [hBR]) fun i ↦ by
          have hb_eq : (⇑b ∘ i) = fun _ : Fin k ↦ (1 : ℝ) := by ext m; simp [b]
          rwa [hb_eq]
      simpa using h0
    have hC2_le : C₂ / ((3 / 4 : ℝ) * lam) ≤ C / lam := by
      rw [div_le_div_iff₀ (by positivity) hlam]
      have hle : (4 / 3 : ℝ) * C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
      nlinarith
    have hCk_le : ‖f‖ ≤ C ^ (k + 1) / lam ^ k * ‖g‖ := by
      calc ‖f‖ ≤ (C₂ / ((3 / 4 : ℝ) * lam)) ^ k * ‖g‖ := hf_rev
        _ ≤ (C / lam) ^ k * ‖g‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hC2_le k) (norm_nonneg g)
        _ = C ^ k / lam ^ k * ‖g‖ := by rw [div_pow]
        _ ≤ C ^ (k + 1) / lam ^ k * ‖g‖ := by gcongr; exact Nat.le_succ k
    have hpos : 0 < C ^ (k + 1) := pow_pos hC_pos (k + 1)
    have hpow_neg : C ^ (-(k + 1 : ℤ)) = (C ^ (k + 1))⁻¹ := by
      rw [zpow_neg, show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    rw [hpow_neg, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hpos]
    have hlamk : 0 < lam ^ k := pow_pos hlam k
    calc lam ^ k * ‖f‖ ≤ lam ^ k * (C ^ (k + 1) / lam ^ k * ‖g‖) :=
          mul_le_mul_of_nonneg_left hCk_le hlamk.le
      _ = ‖g‖ * C ^ (k + 1) := by field_simp [hlamk.ne']
  · have hC1_le : (8 / 3 : ℝ) * C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    calc ‖g‖ ≤ (C₁ * ((8 / 3 : ℝ) * lam)) ^ k * ‖f‖ := hgn
      _ = ((8 / 3 : ℝ) * C₁) ^ k * lam ^ k * ‖f‖ := by rw [← mul_pow]; congr 2; ring
      _ ≤ C ^ k * lam ^ k * ‖f‖ := by gcongr
      _ ≤ C ^ (k + 1) * lam ^ k * ‖f‖ := by gcongr; exact Nat.le_succ k

/-! ### 2. 1D Annular Inversion, Approximate Identity, and Lemma 2.2 -/

private def annularCutoff1D (B : ℝ) : ℝ → ℝ :=
  (TauCeti.exists_contDiff_cutoff_annulus (E := ℝ) (r := 1 / 2) (by norm_num) (2 * B)).choose

private lemma contDiff_annularCutoff1D (B : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (annularCutoff1D B) :=
  (TauCeti.exists_contDiff_cutoff_annulus (E := ℝ) (r := 1 / 2) (by norm_num) (2 * B)).choose_spec.1

private lemma hasCompactSupport_annularCutoff1D (B : ℝ) :
    HasCompactSupport (annularCutoff1D B) :=
  (TauCeti.exists_contDiff_cutoff_annulus (E := ℝ) (r := 1 / 2) (by norm_num)
    (2 * B)).choose_spec.2.1

private lemma annularCutoff1D_eq_zero (B : ℝ) {ξ : ℝ} (hξ : |ξ| < 1 / 4) :
    annularCutoff1D B ξ = 0 :=
  (TauCeti.exists_contDiff_cutoff_annulus (E := ℝ) (r := 1 / 2) (by norm_num)
    (2 * B)).choose_spec.2.2.1 ξ (by rw [Real.norm_eq_abs]; linarith)

private lemma annularCutoff1D_eq_one (B : ℝ) {ξ : ℝ} (h1 : 1 / 2 ≤ |ξ|) (h2 : |ξ| ≤ 2 * B) :
    annularCutoff1D B ξ = 1 :=
  (TauCeti.exists_contDiff_cutoff_annulus (E := ℝ) (r := 1 / 2) (by norm_num)
    (2 * B)).choose_spec.2.2.2.2 ξ (by simpa [Real.norm_eq_abs] using h1)
    (by simpa [Real.norm_eq_abs] using h2)

private def invDerivAnnularFun (B R : ℝ) (ξ : ℝ) : ℂ :=
  ((annularCutoff1D B (R⁻¹ * ξ) / (2 * Real.pi * ξ) : ℝ) : ℂ) * (-Complex.I)

private lemma contDiff_invDerivAnnularFun (B : ℝ) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (invDerivAnnularFun B R) := by
  refine (Complex.ofRealCLM.contDiff.comp (contDiff_iff_contDiffAt.2 fun ξ ↦ ?_)).mul contDiff_const
  rcases eq_or_ne ξ 0 with rfl | hξ
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℝ) (by positivity : 0 < R / 4)] with η hη
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hη
    change annularCutoff1D B (R⁻¹ * η) / (2 * Real.pi * η) = 0
    rw [annularCutoff1D_eq_zero B
      (by rw [abs_mul, abs_inv, abs_of_pos hR, inv_mul_lt_iff₀ hR]; linarith), zero_div]
  · exact ((contDiff_annularCutoff1D B).comp (contDiff_const.mul contDiff_id)).contDiffAt.div
      (contDiff_const.mul contDiff_id).contDiffAt
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hξ)

private lemma hasCompactSupport_invDerivAnnularFun (B : ℝ) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (invDerivAnnularFun B R) := by
  have h0 : HasCompactSupport (fun ξ : ℝ ↦ annularCutoff1D B (R⁻¹ * ξ)) :=
    (hasCompactSupport_annularCutoff1D B).comp_smul (inv_ne_zero hR.ne')
  have h1 : HasCompactSupport (fun ξ : ℝ ↦ annularCutoff1D B (R⁻¹ * ξ) / (2 * Real.pi * ξ)) := by
    have hm : HasCompactSupport
        ((fun ξ : ℝ ↦ annularCutoff1D B (R⁻¹ * ξ)) * fun ξ : ℝ ↦ (2 * Real.pi * ξ)⁻¹) :=
      h0.mul_right
    simpa only [Pi.mul_def, div_eq_mul_inv] using hm
  exact (h1.comp_left Complex.ofReal_zero).mul_right

private def invDerivAnnularSchwartz (B : ℝ) {R : ℝ} (hR : 0 < R) : 𝓢(ℝ, ℂ) :=
  (hasCompactSupport_invDerivAnnularFun B hR).toSchwartzMap (contDiff_invDerivAnnularFun B hR)

/-- **1D annular antiderivative in `L^p`**: if `u ∈ 𝓢'(ℝ, ℂ)` has spectrum in `[R, B R]`
(`1 ≤ B`, `R > 0`) and `∂_1 u = g ∈ L^p(ℝ, ℂ)`, then `u ∈ L^p(ℝ, ℂ)` with
`‖u‖_{L^p} ≤ (C / R) ‖g‖_{L^p}` for a constant `C` depending only on `B`. -/
theorem exists_lp_eq_and_norm_le_of_lineDerivOp_annulus {B : ℝ} (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {R : ℝ}, 0 < R →
      ∀ (u : 𝓢'(ℝ, ℂ)) (g : Lp ℂ p (volume : Measure ℝ)),
        IsVanishingOn (𝓕 u : 𝓢'(ℝ, ℂ)) (ball (0 : ℝ) R ∪ (closedBall (0 : ℝ) (B * R))ᶜ) →
        ∂_{(1 : ℝ)} u = (g : 𝓢'(ℝ, ℂ)) →
        ∃ f : Lp ℂ p (volume : Measure ℝ), u = (f : 𝓢'(ℝ, ℂ)) ∧ ‖f‖ ≤ (C / R) * ‖g‖ := by
  set S₁ : 𝓢(ℝ, ℂ) := invDerivAnnularSchwartz B one_pos
  set C : ℝ := ∫ x : ℝ, ‖𝓕⁻ (S₁ : ℝ → ℂ) x‖
  refine ⟨C, integral_nonneg fun _ ↦ norm_nonneg _, fun {p} hp {R} hR u g hvan hder ↦ ?_⟩
  set S_R : 𝓢(ℝ, ℂ) := invDerivAnnularSchwartz B hR
  obtain ⟨f, hf_dist, hf_norm⟩ := exists_fourierMultiplierCLM_eq_and_norm_le S_R g
  have hmul_sym : (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I) * ((inner ℝ ξ (1 : ℝ) : ℝ) : ℂ) *
      (S_R : ℝ → ℂ) ξ) = fun ξ : ℝ ↦ ((annularCutoff1D B (R⁻¹ * ξ) : ℝ) : ℂ) := by
    ext ξ
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [S_R, invDerivAnnularSchwartz, invDerivAnnularFun,
        annularCutoff1D_eq_zero B (ξ := 0) (by norm_num)]
    · have hinner : inner ℝ ξ (1 : ℝ) = ξ := by simp
      rw [hinner]
      set a : ℝ := annularCutoff1D B (R⁻¹ * ξ)
      change (2 * Real.pi * Complex.I) * (ξ : ℂ) *
        (((a / (2 * Real.pi * ξ) : ℝ) : ℂ) * (-Complex.I)) = (a : ℂ)
      have hξc : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
      have hπc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast; field_simp [hξc, hπc]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(a : ℂ) * hI
  have hφ_tg : (fun ξ : ℝ ↦ ((annularCutoff1D B (R⁻¹ * ξ) : ℝ) : ℂ)).HasTemperateGrowth :=
    (((hasCompactSupport_annularCutoff1D B).comp_smul (inv_ne_zero hR.ne')).comp_left
      Complex.ofReal_zero).hasTemperateGrowth
      (Complex.ofRealCLM.contDiff.comp ((contDiff_annularCutoff1D B).comp
        (contDiff_const_smul R⁻¹)))
  have hts : tsupport ((fun ξ : ℝ ↦ ((annularCutoff1D B (R⁻¹ * ξ) : ℝ) : ℂ)) - 1) ⊆
      ball (0 : ℝ) R ∪ (closedBall (0 : ℝ) (B * R))ᶜ := by
    have hsupp : Function.support ((fun ξ : ℝ ↦ ((annularCutoff1D B (R⁻¹ * ξ) : ℝ) : ℂ)) - 1) ⊆
        closedBall (0 : ℝ) (R / 2) ∪ (ball (0 : ℝ) (2 * B * R))ᶜ := by
      intro ξ hξ; by_contra h
      simp only [Set.mem_union, mem_closedBall_zero_iff, Set.mem_compl_iff, mem_ball_zero_iff,
        Real.norm_eq_abs, not_or, not_le, not_not] at h
      apply hξ
      rw [Pi.sub_apply, annularCutoff1D_eq_one B
        (by rw [abs_mul, abs_inv, abs_of_pos hR, le_inv_mul_iff₀ hR]; linarith)
        (by rw [abs_mul, abs_inv, abs_of_pos hR, inv_mul_le_iff₀ hR]; linarith),
        Complex.ofReal_one, Pi.one_apply, sub_self]
    exact (closure_minimal hsupp (isClosed_closedBall.union isOpen_ball.isClosed_compl)).trans
      (Set.union_subset_union (closedBall_subset_ball (by linarith))
        (Set.compl_subset_compl.2 (closedBall_subset_ball (by nlinarith))))
  have hu_eq : u = (f : 𝓢'(ℝ, ℂ)) := by
    have hinner : (fun ξ : ℝ ↦ ((inner ℝ ξ (1 : ℝ) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
    have h1 : fourierMultiplierCLM ℂ (S_R : ℝ → ℂ) (g : 𝓢'(ℝ, ℂ)) = u := by
      rw [← hder, TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM, map_smul,
        TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply hinner
          S_R.hasTemperateGrowth, ← smul_apply,
        ← TemperedDistribution.fourierMultiplierCLM_smul (hinner.mul S_R.hasTemperateGrowth)]
      have hsym_eq : (2 * Real.pi * Complex.I) •
          ((fun ξ : ℝ ↦ ((inner ℝ ξ (1 : ℝ) : ℝ) : ℂ)) * (S_R : ℝ → ℂ)) =
          fun ξ : ℝ ↦ ((annularCutoff1D B (R⁻¹ * ξ) : ℝ) : ℂ) := by
        ext ξ; simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, ← mul_assoc]
        exact congrFun hmul_sym ξ
      rw [hsym_eq]
      exact fourierMultiplierCLM_eq_self_of_isVanishingOn hvan hφ_tg hts
    exact h1.symm.trans hf_dist
  have hscale : (S_R : ℝ → ℂ) = fun ξ ↦ (((R⁻¹ : ℝ) : ℂ) • S₁) (R⁻¹ • ξ) := by
    ext ξ
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [S_R, S₁, invDerivAnnularSchwartz, invDerivAnnularFun]
    · change (((annularCutoff1D B (R⁻¹ * ξ) / (2 * Real.pi * ξ) : ℝ) : ℂ) * (-Complex.I)) =
        ((R⁻¹ : ℝ) : ℂ) * (((annularCutoff1D B (1⁻¹ * (R⁻¹ * ξ)) /
          (2 * Real.pi * (R⁻¹ * ξ)) : ℝ) : ℂ) * (-Complex.I))
      have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
      have hξc : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
      have hπc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp only [inv_one, one_mul]; push_cast; field_simp
  have hint : ∫ x : ℝ, ‖𝓕⁻ (S_R : ℝ → ℂ) x‖ = C / R := by
    rw [hscale, TauCeti.integral_norm_fourierInv_comp_smul _ (inv_ne_zero hR.ne'),
      ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_smul]
    simp_rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
    rw [integral_const_mul, div_eq_inv_mul, SchwartzMap.fourierInv_coe]
  exact ⟨f, hu_eq, hf_norm.trans_eq (by rw [hint])⟩

/-- Real-valued even kernel `K₀(x) = Re(𝓕⁻ paperChi (x))` of the zeroth Littlewood–Paley block. -/
private def chiKernel0 : ℝ → ℝ := fun x ↦ (𝓕⁻ (fun ξ : ℝ ↦ (paperChi ξ : ℂ)) x).re

private def chiSchwartz : 𝓢(ℝ, ℂ) :=
  (paperChi.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp paperChi.contDiff)

private lemma coe_chiSchwartz : (chiSchwartz : ℝ → ℂ) = fun ξ : ℝ ↦ (paperChi ξ : ℂ) := rfl

private lemma fourierInv_chi_im (x : ℝ) : (𝓕⁻ (fun ξ : ℝ ↦ (paperChi ξ : ℂ)) x).im = 0 := by
  have hconj : star (𝓕⁻ (fun ξ : ℝ ↦ (paperChi ξ : ℂ)) x) =
      𝓕⁻ (fun ξ : ℝ ↦ (paperChi ξ : ℂ)) x := by
    rw [Real.fourierInv_eq, Complex.star_def, ← integral_conj]
    calc ∫ ξ : ℝ, (starRingEnd ℂ) (Real.fourierChar (inner ℝ ξ x) • (paperChi ξ : ℂ))
        = ∫ ξ : ℝ, Real.fourierChar (inner ℝ (-ξ) x) • (paperChi (-ξ) : ℂ) := by
          refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
          dsimp only
          rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, map_mul,
            Complex.conj_ofReal, paperChi_even, inner_neg_left, ← Circle.coe_inv_eq_conj,
            AddChar.map_neg_eq_inv]
      _ = ∫ ξ : ℝ, Real.fourierChar (inner ℝ ξ x) • (paperChi ξ : ℂ) :=
          integral_neg_eq_self (fun ξ : ℝ ↦ Real.fourierChar (inner ℝ ξ x) • (paperChi ξ : ℂ))
            volume
  have := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at this
  linarith

private lemma fourierInv_chi_eq_ofReal (x : ℝ) :
    𝓕⁻ (fun ξ : ℝ ↦ (paperChi ξ : ℂ)) x = ((chiKernel0 x : ℝ) : ℂ) :=
  Complex.ext rfl (fourierInv_chi_im x)

private lemma chiKernel0_even (x : ℝ) : chiKernel0 (-x) = chiKernel0 x := by
  have h1 : 𝓕⁻ (fun ξ : ℝ ↦ (paperChi ξ : ℂ)) (-x) = 𝓕⁻ (fun ξ : ℝ ↦ (paperChi ξ : ℂ)) x := by
    rw [Real.fourierInv_eq, Real.fourierInv_eq]
    calc ∫ ξ : ℝ, Real.fourierChar (inner ℝ ξ (-x)) • (paperChi ξ : ℂ)
        = ∫ ξ : ℝ, Real.fourierChar (inner ℝ (-ξ) x) • (paperChi (-ξ) : ℂ) := by
          refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
          dsimp only
          rw [inner_neg_right, inner_neg_left, paperChi_even]
      _ = ∫ ξ : ℝ, Real.fourierChar (inner ℝ ξ x) • (paperChi ξ : ℂ) :=
          integral_neg_eq_self (fun ξ : ℝ ↦ Real.fourierChar (inner ℝ ξ x) • (paperChi ξ : ℂ))
            volume
  exact congrArg Complex.re h1

private lemma integrable_chiKernel0 : Integrable chiKernel0 volume := by
  have hK : Integrable (⇑(𝓕⁻ chiSchwartz : 𝓢(ℝ, ℂ))) volume := (𝓕⁻ chiSchwartz).integrable
  refine hK.re.congr (.of_forall fun x ↦ ?_)
  simp only [chiKernel0, SchwartzMap.fourierInv_coe, coe_chiSchwartz]
  rfl

private lemma integral_chiKernel0 : ∫ x : ℝ, chiKernel0 x = 1 := by
  have hc : (∫ x : ℝ, 𝓕⁻ (fun ξ : ℝ ↦ (paperChi ξ : ℂ)) x) = (1 : ℂ) := by
    have h0 := congrFun (SchwartzMap.fourier_coe (𝓕⁻ chiSchwartz)) 0
    rw [FourierTransform.fourier_fourierInv_eq, coe_chiSchwartz] at h0
    have hchi0 : paperChi 0 = 1 := paperChi_eq_one_of_abs_le (by norm_num)
    rw [Real.fourier_eq] at h0
    simpa [hchi0, SchwartzMap.fourierInv_coe, coe_chiSchwartz] using h0.symm
  have hint : Integrable (fun x : ℝ ↦ 𝓕⁻ (fun ξ : ℝ ↦ (paperChi ξ : ℂ)) x) volume :=
    ((𝓕⁻ chiSchwartz).integrable (μ := volume)).congr
      (.of_forall fun x ↦ congrFun (SchwartzMap.fourierInv_coe chiSchwartz) x)
  have hre := congrArg Complex.re hc
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint] at hre
  simpa [chiKernel0] using hre

/-- Approximate identity convergence of the dyadic low-pass partial sums in `L^q`
for `1 ≤ q < ∞`. -/
private theorem tendsto_sum_littlewoodPaleyBlock_lp {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : q ≠ (∞ : ℝ≥0∞)) (h : Lp ℂ q (volume : Measure ℝ)) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (lpToBesov0CLM q h).block k)
      atTop (𝓝 h) := by
  suffices hsuff : Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.range (N + 1), (lpToBesov0CLM q h).block k) atTop (𝓝 h) by
    rw [← tendsto_add_atTop_iff_nat 1]; exact hsuff
  let K : ℕ → ℝ → ℝ := fun N x ↦ (2 : ℝ) ^ N * chiKernel0 ((2 : ℝ) ^ N * x)
  have hK_int (N : ℕ) : Integrable (K N) volume := by
    have h1 := integrable_chiKernel0.comp_mul_left' (pow_ne_zero N (two_ne_zero (α := ℝ)))
    exact h1.const_mul ((2 : ℝ) ^ N)
  have hsum_eq (N : ℕ) :
      ∑ k ∈ Finset.range (N + 1), (lpToBesov0CLM q h).block k =
        TauCeti.convolutionLp hq (K N) volume h := by
    have hc_ne : ((2 : ℝ) ^ N)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero N two_ne_zero)
    let σ : 𝓢(ℝ, ℂ) :=
      ((paperChi.hasCompactSupport.comp_smul hc_ne).comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp (paperChi.contDiff.comp (contDiff_const_smul _)))
    have hσ_coe : (σ : ℝ → ℂ) = fun ξ ↦ (paperChi (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ) := rfl
    obtain ⟨g, hg_dist, hg_ae, -⟩ :=
      exists_fourierMultiplierCLM_toTemperedDistribution_eq σ h (q := q) (r := 1) le_rfl
        (by rw [inv_one, add_comm])
    have h1 : ∑ k ∈ Finset.range (N + 1), (lpToBesov0CLM q h).block k = g :=
      lp_eq_of_toDistr_eq <| by
        rw [Lp.toTemperedDistribution_sum]
        simp_rw [coe_block_lpToBesov0CLM]
        rw [← _root_.sum_apply, sum_littlewoodPaleyBlock_range, ← hσ_coe, hg_dist]
    have hK_fourier (x : ℝ) : 𝓕⁻ (σ : ℝ → ℂ) x = ((K N x : ℝ) : ℂ) := by
      rw [hσ_coe, TauCeti.fourierInv_comp_smul (fun ξ : ℝ ↦ (paperChi ξ : ℂ)) ((2 : ℝ) ^ N)⁻¹ x,
        Module.finrank_self, pow_one, abs_inv, abs_of_pos (pow_pos two_pos N), inv_inv,
        smul_eq_mul, fourierInv_chi_eq_ofReal, Complex.real_smul]
      simp [K]
    rw [h1]
    have hconv_ae := TauCeti.convolutionLp_ae_eq_convolution hq (hK_int N) (Lp.memLp h)
    rw [Lp.toLp_coeFn h] at hconv_ae
    refine Lp.ext (hg_ae.trans ?_)
    filter_upwards [hconv_ae] with x hx
    rw [hx, convolution_def, convolution_def]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp [hK_fourier y, Complex.real_smul]
  simp_rw [hsum_eq]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_le (N : ℕ) : ‖TauCeti.convolutionLp hq (K N) volume h - h‖ ≤
      ∫ z : ℝ, ‖chiKernel0 z‖ * ‖volume.translateLp q (-(((2 : ℝ) ^ N)⁻¹ * z)) h - h‖ := by
    have hsub_eq : TauCeti.convolutionLp hq (K N) volume h - h =
        ∫ z : ℝ, chiKernel0 z • (volume.translateLp q (-(((2 : ℝ) ^ N)⁻¹ * z)) h - h) := by
      rw [TauCeti.convolutionLp_apply hq (hK_int N) h]
      have hch : ∫ y : ℝ, K N y • volume.translateLp q (-y) h =
          ∫ z : ℝ, chiKernel0 z • volume.translateLp q (-(((2 : ℝ) ^ N)⁻¹ * z)) h := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ N := pow_pos two_pos N
        have hmeas := Measure.integral_comp_mul_left
          (fun z : ℝ ↦ chiKernel0 z • volume.translateLp q (-(((2 : ℝ) ^ N)⁻¹ * z)) h)
          ((2 : ℝ) ^ N)
        rw [abs_inv, abs_of_pos hpos] at hmeas
        have hmul := congrArg (((2 : ℝ) ^ N) • ·) hmeas
        rw [← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hpos.ne', one_smul, ← integral_smul] at hmul
        refine (integral_congr_ae (.of_forall fun y ↦ ?_)).trans hmul
        dsimp only [K]; rw [mul_smul, inv_mul_cancel_left₀ hpos.ne']
      have hconst : h = ∫ z : ℝ, chiKernel0 z • h := by
        rw [integral_smul_const, integral_chiKernel0, one_smul]
      rw [hch]
      conv_lhs => rhs; rw [hconst]
      rw [← integral_sub]
      · refine integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [smul_sub])
      · refine integrable_chiKernel0.smul_of_top_left (memLp_top_of_bound ?_ ‖h‖ (.of_forall fun _ ↦
          (LinearIsometryEquiv.norm_map _ h).le))
        exact ((Measure.continuous_translateLp hq h).comp
          (continuous_const.mul continuous_id).neg).aestronglyMeasurable
      · exact integrable_chiKernel0.smul_const h
    rw [hsub_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    exact integral_congr_ae (.of_forall fun z ↦ norm_smul _ _)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le ?_
  have hlim_zero : Tendsto (fun N : ℕ ↦ ∫ z : ℝ, ‖chiKernel0 z‖ *
      ‖volume.translateLp q (-(((2 : ℝ) ^ N)⁻¹ * z)) h - h‖) atTop (𝓝 (∫ _z : ℝ, (0 : ℝ))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun z ↦ ‖chiKernel0 z‖ * (2 * ‖h‖)) ?_ (integrable_chiKernel0.norm.mul_const _) ?_ ?_
    · intro N
      exact integrable_chiKernel0.norm.aestronglyMeasurable.mul
        ((((Measure.continuous_translateLp hq h).comp
          (continuous_const.mul continuous_id).neg).sub continuous_const).norm.aestronglyMeasurable)
    · intro N
      refine .of_forall fun z ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      rw [LinearIsometryEquiv.norm_map]; linarith
    · refine .of_forall fun z ↦ ?_
      have harg : Tendsto (fun N : ℕ ↦ -(((2 : ℝ) ^ N)⁻¹ * z)) atTop (𝓝 0) := by
        have hpow : Tendsto (fun N : ℕ ↦ ((2 : ℝ) ^ N)⁻¹) atTop (𝓝 0) := by
          simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
            (by positivity) (by norm_num)
        simpa using (hpow.mul_const z).neg
      have htr : Tendsto (fun N : ℕ ↦
          ‖volume.translateLp q (-(((2 : ℝ) ^ N)⁻¹ * z)) h - h‖) atTop (𝓝 0) := by
        have h0 := ((Measure.continuous_translateLp hq h).tendsto 0).comp harg
        rw [Measure.translateLp_zero] at h0
        exact tendsto_iff_norm_sub_tendsto_zero.1 h0
      simpa using htr.const_mul ‖chiKernel0 z‖
  simpa using hlim_zero

/-- **Distributional convergence of `g · S_N h → g · h`** for all `g ∈ L^∞(ℝ, ℂ)` and
`h ∈ L^{p₂}(ℝ, ℂ)` (`1 ≤ p₂ ≤ ∞`). -/
theorem tendsto_holderL_sum_littlewoodPaleyBlock {p₂ : ℝ≥0∞} [Fact (1 ≤ p₂)]
    (g : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ)) (h : Lp ℂ p₂ (volume : Measure ℝ)) :
    Tendsto (fun N : ℕ ↦
      (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p₂ p₂ g
        (∑ k ∈ Finset.range N, (lpToBesov0CLM p₂ h).block k) :
        Lp ℂ p₂ (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)))
      atTop
      (𝓝 (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p₂ p₂ g h :
        Lp ℂ p₂ (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ))) := by
  by_cases hp₂ : p₂ = (∞ : ℝ≥0∞)
  · subst hp₂
    rw [← tendsto_add_atTop_iff_nat 1]
    rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
    intro ψ
    have hη_mem : MemLp (fun x : ℝ ↦ ψ x * (g : ℝ → ℂ) x) 1 volume :=
      (ψ.memLp 1 volume).fun_mul (Lp.memLp g)
    set η : Lp ℂ 1 (volume : Measure ℝ) := hη_mem.toLp (fun x : ℝ ↦ ψ x * (g : ℝ → ℂ) x)
    have hη_lim := tendsto_sum_littlewoodPaleyBlock_lp (q := 1) ENNReal.one_ne_top η
    let S_η : ℕ → Lp ℂ 1 (volume : Measure ℝ) := fun N ↦
      ∑ k ∈ Finset.range (N + 1), (lpToBesov0CLM 1 η).block k
    let S_h : ℕ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ) := fun N ↦
      ∑ k ∈ Finset.range (N + 1), (lpToBesov0CLM (∞ : ℝ≥0∞) h).block k
    have hpair_eq (N : ℕ) :
        (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) g
            (S_h N) : Lp ℂ (∞ : ℝ≥0∞) volume) : 𝓢'(ℝ, ℂ)) ψ =
          ∫ y : ℝ, (S_η N : ℝ → ℂ) y * (h : ℝ → ℂ) y := by
      have hc_ne : ((2 : ℝ) ^ N)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero N two_ne_zero)
      let σ : 𝓢(ℝ, ℂ) :=
        ((paperChi.hasCompactSupport.comp_smul hc_ne).comp_left Complex.ofReal_zero).toSchwartzMap
          (Complex.ofRealCLM.contDiff.comp (paperChi.contDiff.comp (contDiff_const_smul _)))
      have hσ_coe : (σ : ℝ → ℂ) = fun ξ ↦ (paperChi (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ) := rfl
      let K : 𝓢(ℝ, ℂ) := 𝓕⁻ σ
      have hK_even (z : ℝ) : K (-z) = K z := by
        rw [show K (-z) = 𝓕⁻ (σ : ℝ → ℂ) (-z) from congrFun (SchwartzMap.fourierInv_coe σ) (-z),
          show K z = 𝓕⁻ (σ : ℝ → ℂ) z from congrFun (SchwartzMap.fourierInv_coe σ) z,
          hσ_coe, TauCeti.fourierInv_comp_smul (fun ξ : ℝ ↦ (paperChi ξ : ℂ)) ((2 : ℝ) ^ N)⁻¹,
          TauCeti.fourierInv_comp_smul (fun ξ : ℝ ↦ (paperChi ξ : ℂ)) ((2 : ℝ) ^ N)⁻¹,
          smul_eq_mul, smul_eq_mul, mul_neg, fourierInv_chi_eq_ofReal, fourierInv_chi_eq_ofReal,
          chiKernel0_even]
      obtain ⟨gh, hgh_d, hgh_ae, -⟩ :=
        exists_fourierMultiplierCLM_toTemperedDistribution_eq σ h (q := (∞ : ℝ≥0∞)) (r := 1) le_rfl
          (by rw [inv_one, add_comm])
      obtain ⟨gη, hgη_d, hgη_ae, -⟩ :=
        exists_fourierMultiplierCLM_toTemperedDistribution_eq σ η (q := 1) (r := 1) le_rfl
          (by rw [inv_one, add_comm])
      have hSh_eq : S_h N = gh := lp_eq_of_toDistr_eq <| by
        dsimp only [S_h]; rw [Lp.toTemperedDistribution_sum]
        simp_rw [coe_block_lpToBesov0CLM]
        rw [← _root_.sum_apply, sum_littlewoodPaleyBlock_range, ← hσ_coe, hgh_d]
      have hSη_eq : S_η N = gη := lp_eq_of_toDistr_eq <| by
        dsimp only [S_η]; rw [Lp.toTemperedDistribution_sum]
        simp_rw [coe_block_lpToBesov0CLM]
        rw [← _root_.sum_apply, sum_littlewoodPaleyBlock_range, ← hσ_coe, hgη_d]
      have hK_mul_int (x : ℝ) : Integrable (fun y : ℝ ↦ K (x - y) * (h : ℝ → ℂ) y) volume :=
        (memLp_one_iff_integrable.2 ((K.integrable (μ := volume)).comp_sub_left x)).integrable_mul
          (Lp.memLp h)
      have hprod_int : Integrable (Function.uncurry fun x y : ℝ ↦
          (η : ℝ → ℂ) x * K (x - y) * (h : ℝ → ℂ) y) (volume.prod volume) := by
        have hmeas : AEStronglyMeasurable
            (Function.uncurry fun x y : ℝ ↦ (η : ℝ → ℂ) x * K (x - y) * (h : ℝ → ℂ) y)
            (volume.prod volume) :=
          ((Lp.aestronglyMeasurable η).comp_fst.mul
            (K.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul
            (Lp.aestronglyMeasurable h).comp_snd
        rw [integrable_prod_iff hmeas]
        refine ⟨.of_forall fun x ↦ ?_, ?_⟩
        · refine ((hK_mul_int x).const_mul ((η : ℝ → ℂ) x)).congr (.of_forall fun y ↦ ?_)
          simp [mul_assoc]
        · have hdom : Integrable (fun x : ℝ ↦ ‖(η : ℝ → ℂ) x‖ * (∫ u : ℝ, ‖K u‖) * ‖h‖) volume :=
            (((memLp_one_iff_integrable.1 (Lp.memLp η)).norm).mul_const _).mul_const _
          refine hdom.mono' hmeas.norm.integral_prod_right' (.of_forall fun x ↦ ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          calc ∫ y : ℝ, ‖(η : ℝ → ℂ) x * K (x - y) * (h : ℝ → ℂ) y‖
              ≤ ∫ y : ℝ, ‖(η : ℝ → ℂ) x‖ * ‖K (x - y)‖ * ‖h‖ := by
                refine integral_mono_ae
                  ((((hK_mul_int x).const_mul ((η : ℝ → ℂ) x)).congr
                    (.of_forall fun y ↦ by simp [mul_assoc])).norm)
                  ((((K.integrable (μ := volume)).norm.comp_sub_left x).const_mul _).mul_const _) ?_
                filter_upwards [Lp.ae_norm_le_norm_top h] with y hy
                rw [norm_mul, norm_mul]
                exact mul_le_mul_of_nonneg_left hy (by positivity)
            _ = ‖(η : ℝ → ℂ) x‖ * (∫ u : ℝ, ‖K u‖) * ‖h‖ := by
                rw [integral_mul_const, integral_const_mul,
                  integral_sub_left_eq_self (fun u : ℝ ↦ ‖K u‖) volume x]
      rw [Lp.toTemperedDistribution_apply]
      calc ∫ x : ℝ, ψ x • (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume
              (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) g (S_h N) : Lp ℂ (∞ : ℝ≥0∞) volume) : ℝ → ℂ) x
          = ∫ x : ℝ, (η : ℝ → ℂ) x * ∫ y : ℝ, K (x - y) * (h : ℝ → ℂ) y := by
            refine integral_congr_ae ?_
            rw [ContinuousLinearMap.holderL_apply_apply]
            filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (p := (∞ : ℝ≥0∞))
                (q := (∞ : ℝ≥0∞)) (r := (∞ : ℝ≥0∞)) (μ := volume) g (S_h N),
              hη_mem.coeFn_toLp, hSh_eq ▸ hgh_ae] with x h1 h2 h3
            change (η : ℝ → ℂ) x = ψ x * (g : ℝ → ℂ) x at h2
            rw [h1, h3, convolution_eq_swap]
            simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, ← SchwartzMap.fourierInv_coe]
            rw [← mul_assoc, ← h2]
        _ = ∫ x : ℝ, ∫ y : ℝ, (η : ℝ → ℂ) x * K (x - y) * (h : ℝ → ℂ) y := by
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            dsimp only
            rw [← integral_const_mul]
            refine integral_congr_ae (.of_forall fun y ↦ by dsimp only; ring)
        _ = ∫ y : ℝ, ∫ x : ℝ, (η : ℝ → ℂ) x * K (x - y) * (h : ℝ → ℂ) y :=
            integral_integral_swap hprod_int
        _ = ∫ y : ℝ, (S_η N : ℝ → ℂ) y * (h : ℝ → ℂ) y := by
            refine integral_congr_ae ?_
            filter_upwards [hSη_eq ▸ hgη_ae] with y hy
            rw [hy, convolution_eq_swap, ← integral_mul_const]
            simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, ← SchwartzMap.fourierInv_coe]
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            dsimp only
            change (η : ℝ → ℂ) x * K (x - y) * (h : ℝ → ℂ) y =
              K (y - x) * (η : ℝ → ℂ) x * (h : ℝ → ℂ) y
            rw [show K (y - x) = K (x - y) by rw [← neg_sub x y, hK_even]]
            ring
    have hrhs_eq : (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume
        (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) g h : Lp ℂ (∞ : ℝ≥0∞) volume) : 𝓢'(ℝ, ℂ)) ψ =
        ∫ y : ℝ, (η : ℝ → ℂ) y * (h : ℝ → ℂ) y := by
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      rw [ContinuousLinearMap.holderL_apply_apply]
      filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (p := (∞ : ℝ≥0∞))
          (q := (∞ : ℝ≥0∞)) (r := (∞ : ℝ≥0∞)) (μ := volume) g h,
        hη_mem.coeFn_toLp] with x h1 h2
      change (η : ℝ → ℂ) x = ψ x * (g : ℝ → ℂ) x at h2
      rw [h1]; simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]; rw [← mul_assoc, ← h2]
    refine (tendsto_congr hpair_eq).2 ?_
    rw [hrhs_eq, tendsto_iff_norm_sub_tendsto_zero]
    have hbd (N : ℕ) : ‖(∫ y : ℝ, (S_η N : ℝ → ℂ) y * (h : ℝ → ℂ) y) -
        ∫ y : ℝ, (η : ℝ → ℂ) y * (h : ℝ → ℂ) y‖ ≤ ‖S_η N - η‖ * ‖h‖ := by
      have hint1 : Integrable (fun y : ℝ ↦ (S_η N : ℝ → ℂ) y * (h : ℝ → ℂ) y) volume :=
        (Lp.memLp (S_η N)).integrable_mul (Lp.memLp h)
      have hint2 : Integrable (fun y : ℝ ↦ (η : ℝ → ℂ) y * (h : ℝ → ℂ) y) volume :=
        (Lp.memLp η).integrable_mul (Lp.memLp h)
      rw [← integral_sub hint1 hint2]
      calc ‖∫ y : ℝ, ((S_η N : ℝ → ℂ) y * (h : ℝ → ℂ) y - (η : ℝ → ℂ) y * (h : ℝ → ℂ) y)‖
          ≤ ∫ y : ℝ, ‖(S_η N : ℝ → ℂ) y * (h : ℝ → ℂ) y - (η : ℝ → ℂ) y * (h : ℝ → ℂ) y‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y : ℝ, ‖((S_η N - η : Lp ℂ 1 volume) : ℝ → ℂ) y‖ * ‖h‖ := by
            refine integral_mono_ae (hint1.sub hint2).norm
              ((memLp_one_iff_integrable.1 (Lp.memLp (S_η N - η))).norm.mul_const _) ?_
            filter_upwards [Lp.coeFn_sub (S_η N) η, Lp.ae_norm_le_norm_top h] with y hsub hh
            rw [hsub, Pi.sub_apply, ← sub_mul, norm_mul]
            exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)
        _ = ‖S_η N - η‖ * ‖h‖ := by
            rw [integral_mul_const]
            congr 1
            rw [Lp.norm_def,
              eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (S_η N - η)),
              integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable (S_η N - η))]
    have hSη_lim : Tendsto (fun N : ℕ ↦ ‖S_η N - η‖ * ‖h‖) atTop (𝓝 0) := by
      have h1 := tendsto_iff_norm_sub_tendsto_zero.1 ((tendsto_add_atTop_iff_nat 1).2 hη_lim)
      simpa using h1.mul_const ‖h‖
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd hSη_lim
  · have hlim := tendsto_sum_littlewoodPaleyBlock_lp hp₂ h
    have hmul := (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume
      (∞ : ℝ≥0∞) p₂ p₂ g).continuous.tendsto h).comp hlim
    exact ((Lp.toTemperedDistributionCLM ℂ volume p₂).continuous.tendsto _).comp hmul

/-- **High-pass lifting of `v' = v - Δ_0 v`** for a tempered distribution `v ∈ 𝓢'(ℝ, ℂ)` into
`L^∞(ℝ) ∩ B^1_{p₁, r}(ℝ)` and `L^∞` tail decay from `∂_x v ∈ L^∞ ∩ B^0_{p₁, r}`. -/
theorem exists_highPass_besov_and_tail_of_deriv_distr :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {p₁ r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ r)]
        (v : 𝓢'(ℝ, ℂ)) (dvInf : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ))
        (dvB : TauCeti.BesovSpace ℂ paperChi 0 p₁ r),
        ∂_{(1 : ℝ)} v = (dvInf : 𝓢'(ℝ, ℂ)) →
        dvB.toDistr = (dvInf : 𝓢'(ℝ, ℂ)) →
        let v' : 𝓢'(ℝ, ℂ) := v - littlewoodPaleyBlock ℂ paperChi 0 v
        ∃ (v'Lp : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ))
          (v'B : TauCeti.BesovSpace ℂ paperChi 1 p₁ r),
          (v'Lp : 𝓢'(ℝ, ℂ)) = v' ∧
          v'B.toDistr = v' ∧
          ‖v'B‖ ≤ C₁ * ‖dvB‖ ∧
          (∀ m : ℕ, ‖(lpToBesov0CLM (∞ : ℝ≥0∞) v'Lp).block m‖ ≤
            C₂ * (2 : ℝ) ^ (-(m : ℝ)) * ‖dvInf‖) ∧
          (∀ N : ℕ, ‖v'Lp - ∑ m ∈ Finset.range N,
              (lpToBesov0CLM (∞ : ℝ≥0∞) v'Lp).block m‖ ≤
            2 * C₂ * (2 : ℝ) ^ (-(N : ℝ)) * ‖dvInf‖) := by
  have hrIn : 0 < paperChi.rIn := paperChi.rIn_pos
  set B : ℝ := 2 * paperChi.rOut / paperChi.rIn
  have hB : 1 ≤ B := by
    dsimp only [B]; rw [paperChi_rIn, paperChi_rOut]; norm_num
  obtain ⟨Crev, hCrev, hrev⟩ := exists_lp_eq_and_norm_le_of_lineDerivOp_annulus hB
  obtain ⟨Ctr, hCtr, htr⟩ := exists_norm_besovTruncZeroCLM_le
  obtain ⟨K_lp, hK_lp, hlp⟩ := exists_norm_block_lpToBesov0CLM_le
  set C₁ : ℝ := (2 * Crev / paperChi.rIn) * (1 + Ctr)
  set C₂ : ℝ := (2 * Crev / paperChi.rIn) * (K_lp * (1 + K_lp))
  refine ⟨C₁, C₂, by positivity, by positivity,
    fun {p₁ r} hp₁ hr v dvInf dvB hdv hdvB ↦ ?_⟩
  dsimp only
  set v' : 𝓢'(ℝ, ℂ) := v - littlewoodPaleyBlock ℂ paperChi 0 v
  set dv'B : TauCeti.BesovSpace ℂ paperChi 0 p₁ r := dvB - besovTruncZeroCLM p₁ r dvB
  have hdv'_distr : ∂_{(1 : ℝ)} v' = dv'B.toDistr := by
    dsimp only [v', dv'B]
    rw [sub_eq_add_neg, LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_neg,
      ← sub_eq_add_neg, TauCeti.BesovSpace.toDistr_sub, toDistr_besovTruncZeroCLM,
      TauCeti.BesovSpace.coe_block, ← TemperedDistribution.littlewoodPaleyBlock_lineDerivOp,
      hdv, hdvB]
  have hdv'_inf : ∃ g : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ),
      (g : 𝓢'(ℝ, ℂ)) = dv'B.toDistr ∧ ‖g‖ ≤ (1 + K_lp) * ‖dvInf‖ := by
    refine ⟨dvInf - (lpToBesov0CLM (∞ : ℝ≥0∞) dvInf).block 0, ?_, ?_⟩
    · rw [Lp.toTemperedDistribution_sub, coe_block_lpToBesov0CLM]
      dsimp only [dv'B]
      rw [TauCeti.BesovSpace.toDistr_sub, toDistr_besovTruncZeroCLM,
        TauCeti.BesovSpace.coe_block, hdvB]
    · calc ‖dvInf - (lpToBesov0CLM (∞ : ℝ≥0∞) dvInf).block 0‖
          ≤ ‖dvInf‖ + ‖(lpToBesov0CLM (∞ : ℝ≥0∞) dvInf).block 0‖ := norm_sub_le _ _
        _ ≤ ‖dvInf‖ + K_lp * ‖dvInf‖ := add_le_add le_rfl (hlp 0 dvInf)
        _ = (1 + K_lp) * ‖dvInf‖ := by ring
  obtain ⟨dv'Inf, hdv'Inf_d, hdv'Inf_n⟩ := hdv'_inf
  have hvan_zero : IsVanishingOn (𝓕 (littlewoodPaleyBlock ℂ paperChi 0 v') : 𝓢'(ℝ, ℂ))
      (ball (0 : ℝ) paperChi.rIn ∪ (closedBall (0 : ℝ) (B * paperChi.rIn))ᶜ) := by
    have hv'0 : littlewoodPaleyBlock ℂ paperChi 0 v' =
        fourierMultiplierCLM ℂ
          (fun ξ : ℝ ↦ (paperChi.inhomogeneousLittlewoodPaley 0 ξ : ℂ) *
            (1 - (paperChi.inhomogeneousLittlewoodPaley 0 ξ : ℂ))) v := by
      dsimp only [v']
      rw [map_sub, littlewoodPaleyBlock_apply, littlewoodPaleyBlock_apply,
        fourierMultiplierCLM_fourierMultiplierCLM_apply
          (paperChi.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley 0)
          (paperChi.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley 0)]
      have htg := paperChi.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley 0
      have htg1 : (fun ξ : ℝ ↦ (1 : ℂ) -
          (paperChi.inhomogeneousLittlewoodPaley 0 ξ : ℂ)).HasTemperateGrowth :=
        (Function.HasTemperateGrowth.const (1 : ℂ)).sub htg
      have h1 : (fun ξ : ℝ ↦ (paperChi.inhomogeneousLittlewoodPaley 0 ξ : ℂ)) =
          (fun ξ ↦ (paperChi.inhomogeneousLittlewoodPaley 0 ξ : ℂ)) *
            (fun ξ ↦ (1 : ℂ) - (paperChi.inhomogeneousLittlewoodPaley 0 ξ : ℂ)) +
          (fun ξ ↦ (paperChi.inhomogeneousLittlewoodPaley 0 ξ : ℂ)) *
            (fun ξ ↦ (paperChi.inhomogeneousLittlewoodPaley 0 ξ : ℂ)) := by
        ext ξ; simp only [Pi.add_apply, Pi.mul_apply]; ring
      have happ := congrArg (fun T : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) ↦ T v)
        (fourierMultiplierCLM_add (F := ℂ) (htg.mul htg1) (htg.mul htg))
      change (fourierMultiplierCLM ℂ (_ + _) v) = _ at happ
      rw [← h1, _root_.add_apply] at happ
      exact sub_eq_of_eq_add happ
    rw [hv'0]
    refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) v
    rcases hξ with hξ | hξ
    · have h1 : paperChi.inhomogeneousLittlewoodPaley 0 ξ = 1 := by
        simpa using paperChi.one_of_mem_closedBall (ball_subset_closedBall hξ)
      simp [h1]
    · have hBφ : B * paperChi.rIn = 2 * paperChi.rOut := by dsimp only [B]; field_simp [hrIn.ne']
      rw [hBφ] at hξ
      have hlt : 2 * paperChi.rOut < ‖ξ‖ := not_le.1 (mt mem_closedBall_zero_iff.2 hξ)
      have h0 : paperChi.inhomogeneousLittlewoodPaley 0 ξ = 0 :=
        paperChi.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (by linarith [paperChi.rOut_pos])
      simp [h0]
  have hblk_p1 (m : ℕ) : ∃ f : Lp ℂ p₁ (volume : Measure ℝ),
      littlewoodPaleyBlock ℂ paperChi m v' = (f : 𝓢'(ℝ, ℂ)) ∧
      (2 : ℝ) ^ ((1 : ℝ) * m) * ‖f‖ ≤ (2 * Crev / paperChi.rIn) * ‖dv'B.block m‖ := by
    have hder_m : ∂_{(1 : ℝ)} (littlewoodPaleyBlock ℂ paperChi m v') =
        (dv'B.block m : 𝓢'(ℝ, ℂ)) := by
      rw [← TemperedDistribution.littlewoodPaleyBlock_lineDerivOp, hdv'_distr,
        TauCeti.BesovSpace.coe_block]
    rcases m with _ | m
    · obtain ⟨f, hf_d, hf_n⟩ := hrev hrIn _ (dv'B.block 0) hvan_zero hder_m
      refine ⟨f, hf_d, ?_⟩
      simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul]
      refine hf_n.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [div_le_div_iff_of_pos_right hrIn]; linarith
    · set R : ℝ := (2 : ℝ) ^ m * paperChi.rIn
      have hBR : B * R = (2 : ℝ) ^ (m + 1) * paperChi.rOut := by
        simp only [B, R, pow_succ]; field_simp [hrIn.ne']
      have hvan_m : IsVanishingOn
          (𝓕 (littlewoodPaleyBlock ℂ paperChi (m + 1) v') : 𝓢'(ℝ, ℂ))
          (ball (0 : ℝ) R ∪ (closedBall (0 : ℝ) (B * R))ᶜ) := by
        rw [hBR]; exact isVanishingOn_fourier_lpBlock_succ_union paperChi m v'
      obtain ⟨f, hf_d, hf_n⟩ := hrev (mul_pos (pow_pos two_pos m) hrIn) _ (dv'B.block (m + 1))
        hvan_m hder_m
      refine ⟨f, hf_d, ?_⟩
      have h2m : (2 : ℝ) ^ ((1 : ℝ) * (m + 1 : ℕ)) = 2 * (2 : ℝ) ^ m := by
        rw [one_mul, Real.rpow_natCast, pow_succ']
      rw [h2m]
      refine (mul_le_mul_of_nonneg_left hf_n (by positivity)).trans_eq ?_
      have h2m0 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
      field_simp [hrIn.ne', h2m0]
  choose f_p1 hf_p1_d hf_p1_n using hblk_p1
  let ad : lp (fun _ : ℕ ↦ ℝ) r := ⟨fun m ↦ ‖dv'B.weightedBlocks m‖, (lp.memℓp _).norm⟩
  have hmem_v' : v'.MemBesov paperChi 1 p₁ r := by
    refine TemperedDistribution.memBesov_iff.2 ⟨f_p1, hf_p1_d, ?_⟩
    refine (lp.memℓp ((2 * Crev / paperChi.rIn) • ad)).mono fun m ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    change (2 : ℝ) ^ ((1 : ℝ) * m) * ‖f_p1 m‖ ≤ (2 * Crev / paperChi.rIn) * ‖dv'B.weightedBlocks m‖
    rw [TauCeti.BesovSpace.norm_weightedBlocks_apply]
    simpa only [zero_mul, Real.rpow_zero, one_mul] using hf_p1_n m
  set v'B : TauCeti.BesovSpace ℂ paperChi 1 p₁ r := hmem_v'.toBesovSpace
  have hv'B_blk (m : ℕ) : v'B.block m = f_p1 m := lp_eq_of_toDistr_eq <| by
    rw [TauCeti.BesovSpace.coe_block, TemperedDistribution.MemBesov.toDistr_toBesovSpace, hf_p1_d]
  have hv'B_norm : ‖v'B‖ ≤ C₁ * ‖dvB‖ := by
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr.out).ne'
    have hdv'_le : ‖dv'B‖ ≤ (1 + Ctr) * ‖dvB‖ := by
      calc ‖dv'B‖ ≤ ‖dvB‖ + ‖besovTruncZeroCLM p₁ r dvB‖ := norm_sub_le _ _
        _ ≤ ‖dvB‖ + Ctr * ‖dvB‖ := add_le_add le_rfl (htr dvB)
        _ = (1 + Ctr) * ‖dvB‖ := by ring
    rw [← TauCeti.BesovSpace.norm_weightedBlocks]
    calc ‖v'B.weightedBlocks‖
        ≤ ‖(2 * Crev / paperChi.rIn) • ad‖ := lp.norm_mono hr0 fun m ↦ by
          rw [TauCeti.BesovSpace.norm_weightedBlocks_apply, hv'B_blk m, lp.coeFn_smul,
            Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (by change 0 ≤ ‖dv'B.weightedBlocks m‖; positivity)]
          change (2 : ℝ) ^ ((1 : ℝ) * m) * ‖f_p1 m‖ ≤
            (2 * Crev / paperChi.rIn) * ‖dv'B.weightedBlocks m‖
          rw [TauCeti.BesovSpace.norm_weightedBlocks_apply]
          simpa only [zero_mul, Real.rpow_zero, one_mul] using hf_p1_n m
      _ = (2 * Crev / paperChi.rIn) * ‖ad‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ (2 * Crev / paperChi.rIn) * ‖dv'B‖ :=
          mul_le_mul_of_nonneg_left (norm_abs_weightedBlocks_le dv'B) (by positivity)
      _ ≤ (2 * Crev / paperChi.rIn) * ((1 + Ctr) * ‖dvB‖) :=
          mul_le_mul_of_nonneg_left hdv'_le (by positivity)
      _ = C₁ * ‖dvB‖ := by dsimp only [C₁]; ring
  have hblk_inf_ex (m : ℕ) : ∃ f : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ),
      littlewoodPaleyBlock ℂ paperChi m v' = (f : 𝓢'(ℝ, ℂ)) ∧
      ‖f‖ ≤ C₂ * (2 : ℝ) ^ (-(m : ℝ)) * ‖dvInf‖ := by
    let g_m : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ) := (lpToBesov0CLM (∞ : ℝ≥0∞) dv'Inf).block m
    have hg_m_d : littlewoodPaleyBlock ℂ paperChi m (dv'Inf : 𝓢'(ℝ, ℂ)) = (g_m : 𝓢'(ℝ, ℂ)) :=
      (coe_block_lpToBesov0CLM dv'Inf m).symm
    have hg_m_n : ‖g_m‖ ≤ K_lp * ‖dv'Inf‖ := hlp m dv'Inf
    have hder_m : ∂_{(1 : ℝ)} (littlewoodPaleyBlock ℂ paperChi m v') =
        (g_m : 𝓢'(ℝ, ℂ)) := by
      rw [← TemperedDistribution.littlewoodPaleyBlock_lineDerivOp, hdv'_distr, ← hdv'Inf_d,
        hg_m_d]
    have hgm_le : ‖g_m‖ ≤ K_lp * (1 + K_lp) * ‖dvInf‖ :=
      (hg_m_n.trans (mul_le_mul_of_nonneg_left hdv'Inf_n hK_lp)).trans_eq (by ring)
    rcases m with _ | m
    · obtain ⟨f, hf_d, hf_n⟩ := hrev hrIn _ g_m hvan_zero hder_m
      refine ⟨f, hf_d, ?_⟩
      rw [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
      calc ‖f‖ ≤ Crev / paperChi.rIn * ‖g_m‖ := hf_n
        _ ≤ (2 * Crev / paperChi.rIn) * (K_lp * (1 + K_lp) * ‖dvInf‖) := by
            refine mul_le_mul ?_ hgm_le (norm_nonneg _) (by positivity)
            rw [div_le_div_iff_of_pos_right hrIn]; linarith
        _ = C₂ * ‖dvInf‖ := by dsimp only [C₂]; ring
    · set R : ℝ := (2 : ℝ) ^ m * paperChi.rIn
      have hBR : B * R = (2 : ℝ) ^ (m + 1) * paperChi.rOut := by
        simp only [B, R, pow_succ]; field_simp [hrIn.ne']
      have hvan_m : IsVanishingOn
          (𝓕 (littlewoodPaleyBlock ℂ paperChi (m + 1) v') : 𝓢'(ℝ, ℂ))
          (ball (0 : ℝ) R ∪ (closedBall (0 : ℝ) (B * R))ᶜ) := by
        rw [hBR]; exact isVanishingOn_fourier_lpBlock_succ_union paperChi m v'
      obtain ⟨f, hf_d, hf_n⟩ := hrev (mul_pos (pow_pos two_pos m) hrIn) _ g_m hvan_m hder_m
      refine ⟨f, hf_d, ?_⟩
      have hpow : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) = ((2 : ℝ) * (2 : ℝ) ^ m)⁻¹ := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, pow_succ']
      calc ‖f‖ ≤ Crev / R * ‖g_m‖ := hf_n
        _ ≤ Crev / R * (K_lp * (1 + K_lp) * ‖dvInf‖) :=
            mul_le_mul_of_nonneg_left hgm_le (by positivity)
        _ = C₂ * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) * ‖dvInf‖ := by
            dsimp only [C₂, R]; rw [hpow]
            have h2m0 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
            field_simp [hrIn.ne', h2m0]
  choose f_inf hf_inf_d hf_inf_n using hblk_inf_ex
  have hsum_inf : Summable (fun m : ℕ ↦ ‖f_inf m‖) := by
    have hgeom : Summable (fun m : ℕ ↦ (C₂ * ‖dvInf‖) * (1 / 2 : ℝ) ^ m) :=
      summable_geometric_two.mul_left (C₂ * ‖dvInf‖)
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    refine (hf_inf_n m).trans_eq ?_
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]; ring
  let v'Lp : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ) := ∑' m : ℕ, f_inf m
  have hv'Lp_distr : (v'Lp : 𝓢'(ℝ, ℂ)) = v' := by
    have hlim := (hsum_inf.of_norm.hasSum.map (Lp.toTemperedDistributionCLM ℂ volume (∞ : ℝ≥0∞))
      (Lp.toTemperedDistributionCLM ℂ volume (∞ : ℝ≥0∞)).continuous).tendsto_sum_nat
    rw [Lp.toTemperedDistributionCLM_apply] at hlim
    have hlim' : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range M, littlewoodPaleyBlock ℂ paperChi m v')
        atTop (𝓝 (v'Lp : 𝓢'(ℝ, ℂ))) := by
      refine hlim.congr fun M ↦ ?_
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [Function.comp_apply, Lp.toTemperedDistributionCLM_apply, hf_inf_d]
    exact tendsto_nhds_unique hlim' (tendsto_sum_littlewoodPaleyBlock paperChi v')
  have hv'Lp_blk (m : ℕ) :
      (lpToBesov0CLM (∞ : ℝ≥0∞) v'Lp).block m = f_inf m :=
    lp_eq_of_toDistr_eq (by rw [coe_block_lpToBesov0CLM, hv'Lp_distr, hf_inf_d])
  have hblk_inf (m : ℕ) :
      ‖(lpToBesov0CLM (∞ : ℝ≥0∞) v'Lp).block m‖ ≤
        C₂ * (2 : ℝ) ^ (-(m : ℝ)) * ‖dvInf‖ := by
    rw [hv'Lp_blk]; exact hf_inf_n m
  have hsum_blk : Summable (fun m : ℕ ↦
      ‖(lpToBesov0CLM (∞ : ℝ≥0∞) v'Lp).block m‖) := by
    simpa only [hv'Lp_blk] using hsum_inf
  have hv'Lp_tsum : v'Lp = ∑' m : ℕ, (lpToBesov0CLM (∞ : ℝ≥0∞) v'Lp).block m :=
    (tsum_congr hv'Lp_blk).symm
  have htail (N : ℕ) :
      ‖v'Lp - ∑ m ∈ Finset.range N, (lpToBesov0CLM (∞ : ℝ≥0∞) v'Lp).block m‖ ≤
        2 * C₂ * (2 : ℝ) ^ (-(N : ℝ)) * ‖dvInf‖ := by
    have hsub : v'Lp - ∑ m ∈ Finset.range N,
        (lpToBesov0CLM (∞ : ℝ≥0∞) v'Lp).block m =
        ∑' m : ℕ, (lpToBesov0CLM (∞ : ℝ≥0∞) v'Lp).block (m + N) := by
      conv_lhs => lhs; rw [hv'Lp_tsum]
      exact (eq_sub_of_add_eq' (hsum_blk.of_norm.sum_add_tsum_nat_add N)).symm
    rw [hsub]
    have hshift : Summable (fun m : ℕ ↦
        ‖(lpToBesov0CLM (∞ : ℝ≥0∞) v'Lp).block (m + N)‖) :=
      hsum_blk.comp_injective (add_left_injective N)
    calc ‖∑' m : ℕ, (lpToBesov0CLM (∞ : ℝ≥0∞) v'Lp).block (m + N)‖
        ≤ ∑' m : ℕ, ‖(lpToBesov0CLM (∞ : ℝ≥0∞) v'Lp).block (m + N)‖ :=
          norm_tsum_le_tsum_norm hshift
      _ ≤ ∑' m : ℕ, (C₂ * (2 : ℝ) ^ (-(N : ℝ)) * ‖dvInf‖) * (1 / 2 : ℝ) ^ m := by
          refine hshift.tsum_le_tsum (fun m ↦ (hblk_inf (m + N)).trans_eq ?_)
            (summable_geometric_two.mul_left _)
          rw [Nat.cast_add, neg_add, Real.rpow_add two_pos, Real.rpow_neg zero_le_two,
            Real.rpow_natCast, one_div, inv_pow]; ring
      _ = 2 * C₂ * (2 : ℝ) ^ (-(N : ℝ)) * ‖dvInf‖ := by
          rw [tsum_mul_left, tsum_geometric_two]; ring
  exact ⟨v'Lp, v'B, hv'Lp_distr, TemperedDistribution.MemBesov.toDistr_toBesovSpace hmem_v',
    hv'B_norm, hblk_inf, htail⟩

/-- **High-pass lifting of `v' = v - Δ_0 v`** into `B^1_{p₁, r}(ℝ)` and `L^∞` tail decay from
`∂_x v ∈ L^∞ ∩ B^0_{p₁, r}`. -/
theorem exists_highPass_besov_and_tail_of_deriv :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {p₁ r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ r)]
        (v dvInf : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ))
        (dvB : TauCeti.BesovSpace ℂ paperChi 0 p₁ r),
        ∂_{(1 : ℝ)} (v : 𝓢'(ℝ, ℂ)) = (dvInf : 𝓢'(ℝ, ℂ)) →
        dvB.toDistr = (dvInf : 𝓢'(ℝ, ℂ)) →
        let v' : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ) :=
          v - (lpToBesov0CLM (∞ : ℝ≥0∞) v).block 0
        ∃ v'B : TauCeti.BesovSpace ℂ paperChi 1 p₁ r,
          v'B.toDistr = (v' : 𝓢'(ℝ, ℂ)) ∧
          ‖v'B‖ ≤ C₁ * ‖dvB‖ ∧
          (∀ m : ℕ, ‖(lpToBesov0CLM (∞ : ℝ≥0∞) v').block m‖ ≤
            C₂ * (2 : ℝ) ^ (-(m : ℝ)) * ‖dvInf‖) ∧
          (∀ N : ℕ, ‖v' - ∑ m ∈ Finset.range N,
              (lpToBesov0CLM (∞ : ℝ≥0∞) v').block m‖ ≤
            2 * C₂ * (2 : ℝ) ^ (-(N : ℝ)) * ‖dvInf‖) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hmain⟩ := exists_highPass_besov_and_tail_of_deriv_distr
  refine ⟨C₁, C₂, hC₁, hC₂, fun {p₁ r} _ _ v dvInf dvB hdv hdvB ↦ ?_⟩
  obtain ⟨v'Lp, v'B, hv'Lp_d, hv'B_d, hv'B_n, hblk, htail⟩ :=
    hmain (v : 𝓢'(ℝ, ℂ)) dvInf dvB hdv hdvB
  have hv'_eq : v'Lp = v - (lpToBesov0CLM (∞ : ℝ≥0∞) v).block 0 :=
    lp_eq_of_toDistr_eq (by rw [hv'Lp_d, Lp.toTemperedDistribution_sub,
      coe_block_lpToBesov0CLM])
  rw [← coe_block_lpToBesov0CLM, ← Lp.toTemperedDistribution_sub] at hv'B_d
  subst hv'_eq
  exact ⟨v'B, hv'B_d, hv'B_n, hblk, htail⟩

/-- Annular Besov synthesis on `ℝ` for general Hölder exponents `(p₂, p₁, p)`. -/
theorem exists_paraproduct_lp_besov_one :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {p₁ p₂ p r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)] [Fact (1 ≤ r)]
        [p₁.HolderTriple p₂ p]
        (a : Lp ℂ p₂ (volume : Measure ℝ)) (b : TauCeti.BesovSpace ℂ paperChi 1 p₁ r),
        ∃ U : TauCeti.BesovSpace ℂ paperChi 1 p r,
          Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
            ((b.block k • (lpToBesov0CLM p₂ a).lowPass (k - 1) :
              Lp ℂ p (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)))
            atTop (𝓝 U.toDistr) ∧
          ‖U‖ ≤ C * ‖a‖ * ‖b‖ := by
  obtain ⟨C, hC, hmain⟩ :=
    TauCeti.BesovSpace.exists_hasSum_block_smul_lowPass_and_norm_le_of_toDistr_eq (F := ℂ)
      paperChi (1 : ℝ) (N := 1) paperChi_rOut_lt_two_mul_rIn
  refine ⟨C, hC, fun {p₁ p₂ p r} _ _ _ _ _ a b ↦ ?_⟩
  obtain ⟨U, hU_sum, hU_norm⟩ :=
    hmain (p₁ := p₁) (p₂ := p₂) (r := p) (q := r) b (lpToBesov0CLM p₂ a) (toDistr_lpToBesov0CLM a)
  exact ⟨U, hU_sum.tendsto_sum_nat, hU_norm.trans_eq (by ring)⟩

end Papers.arxiv_2204_14151
