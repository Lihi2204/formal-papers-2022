module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lautzenheiser, "A Note on Fourier
   Eigenfunctions in Four Dimensions", arXiv:2208.14534, https://arxiv.org/abs/2208.14534.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2208_14534.QuasiModularMinus

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Papers.arxiv_2208_14534.QuasiModularContour
import TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Tempered-Distribution Pairings and Gaussian Pairing Estimates for $b$ and $f_-$

This module constructs the canonical tempered distributions on $\mathbb{R}^4$ associated with the
weight-2 quasi-modular Eisenstein series kernel $b(\|x\|)$ and its real counterpart
$f_-(\|x\|) = \mathrm{Re}(i b(\|x\|))$, develops the Gaussian Schwartz pairing
$\tau \mapsto \int_{\mathbb{R}^4} \psi(y) e^{\pi i \|y\|^2 \tau}\,dy$ together with upper-half-plane
estimates for $E_2$, and establishes the Fubini representation of `bDist` via `gaussPairing`, under
standard Lean axioms.

## Main declarations

* `bDist`, `bDist_def`: Schwartz pairing $\psi \mapsto \int_{\mathbb{R}^4} b(\|x\|) \psi(x)\,dx$.
* `bTemperedDist`, `bTemperedDist_apply`: canonical tempered distribution in
  $\mathcal{S}'(\mathbb{R}^4, \mathbb{C})$ represented by $x \mapsto b(\|x\|)$.
* `fMinusTemperedDist`, `fMinusTemperedDist_def`, `fMinusTemperedDist_apply`: canonical tempered
  distribution represented by $x \mapsto f_-(\|x\|) = i b(\|x\|)$.
* `gaussPairing`, `gaussPairing_def`: holomorphic Gaussian Schwartz pairing on the upper half-plane.
* `E2InvExt`, `E2InvExt_def`: continuous extension of $z \mapsto E_2(-1/(z - p_0))$ to $p_0$.
* `bDist_eq_integral_gaussPairing`: Fubini representation of `bDist` as a Laplace-type integral of
  $E_2(-1/(it))$ against `gaussPairing`.

## Source correspondence

Formalizes the tempered-distribution pairing and Gaussian Laplace representation underpinning the
$-1$ Fourier eigenfunction identity $\widehat{b} = -b$ of Section 3 (`modularv4.tex`,
`arXiv:2208.14534`) for $d = 4$ and $\phi = E_2$.

## Formalization notes

See `README.md#formalization-notes` (Section 3 discrepancies: missing factor of $i$ in $b(r)$
and the $r^{-2}$ origin singularity preventing Schwartz/$L^1$ regularity, repaired here via
canonical tempered distributions in $\mathcal{S}'(\mathbb{R}^4, \mathbb{C})$).
-/

public section

namespace Papers.arxiv_2208_14534

open Complex MeasureTheory Metric Set UpperHalfPlane
open scoped ArithmeticFunction.sigma Real Topology

/-! ### Part 1: Tempered distribution pairing for $b$ and $f_-$ -/

/-- Schwartz-space pairing `ψ ↦ ∫ x, bFun ‖x‖ * ψ x` on `ℝ⁴`. -/
noncomputable def bDist (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin 4), bFun ‖x‖ * ψ x

/-- Definitional unfolding of `bDist`. -/
lemma bDist_def (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ) :
    bDist ψ = ∫ x : EuclideanSpace ℝ (Fin 4), bFun ‖x‖ * ψ x := by rfl

private lemma bDist_add (ψ₁ ψ₂ : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ) :
    bDist (ψ₁ + ψ₂) = bDist ψ₁ + bDist ψ₂ := by
  simp only [bDist_def, add_apply, mul_add]
  exact integral_add (bFun_norm_mul_schwartz_integrable ψ₁) (bFun_norm_mul_schwartz_integrable ψ₂)

private lemma bDist_smul (a : ℂ) (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ) :
    bDist (a • ψ) = a • bDist ψ := by
  simp only [bDist_def, smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

private lemma bDist_seminorm_bound :
    ∃ (s : Finset (ℕ × ℕ)) (M : ℝ), 0 ≤ M ∧
      ∀ ψ : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ,
        ‖bDist ψ‖ ≤ M * s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 4)) ℂ) ψ := by
  obtain ⟨C, hC, hb⟩ := norm_bFun_le
  let s : Finset (ℕ × ℕ) := {(0, 0), (5, 0)}
  have hdim : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ) < -2 := by simp; norm_num
  have hball_rpow : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 4) ↦ ‖x‖ ^ (-2 : ℝ))
      (Metric.ball 0 1) volume := TauCeti.integrableOn_norm_rpow_ball hdim
  have hball_one : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 4) ↦ (1 : ℝ))
      (Metric.ball 0 1) volume := integrableOn_const (by simp [measure_ball_lt_top.ne])
  have hball_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 4) ↦ ‖x‖ ^ (-2 : ℝ) + 1)
      (Metric.ball 0 1) volume := hball_rpow.add hball_one
  have hout_int : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ (1 + ‖x‖) ^ (-5 : ℝ)) volume :=
    integrable_one_add_norm (by simp; norm_num)
  let I₁ : ℝ := ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1, (‖x‖ ^ (-2 : ℝ) + 1)
  let I₂ : ℝ := ∫ x : EuclideanSpace ℝ (Fin 4), (1 + ‖x‖) ^ (-5 : ℝ)
  have hI₁ : 0 ≤ I₁ := setIntegral_nonneg measurableSet_ball fun x _ ↦ by positivity
  have hI₂ : 0 ≤ I₂ := integral_nonneg fun x ↦ by positivity
  let M : ℝ := C * I₁ + 64 * C * I₂
  refine ⟨s, M, by positivity, fun ψ ↦ ?_⟩
  let S : ℝ := s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 4)) ℂ) ψ
  have hS0 : SchwartzMap.seminorm ℂ 0 0 ψ ≤ S :=
    Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 4)) ℂ)
      (by simp [s] : (0, 0) ∈ s)) ψ
  have hS5 : SchwartzMap.seminorm ℂ 5 0 ψ ≤ S :=
    Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 4)) ℂ)
      (by simp [s] : (5, 0) ∈ s)) ψ
  have hS_nonneg : 0 ≤ S := apply_nonneg _ _
  have hint_norm : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ ‖bFun ‖x‖ * ψ x‖) volume :=
    (bFun_norm_mul_schwartz_integrable ψ).norm
  have hsplit : ∫ x : EuclideanSpace ℝ (Fin 4), ‖bFun ‖x‖ * ψ x‖ =
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1, ‖bFun ‖x‖ * ψ x‖) +
      (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)ᶜ, ‖bFun ‖x‖ * ψ x‖) :=
    (integral_add_compl measurableSet_ball hint_norm).symm
  have hle_ball : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1, ‖bFun ‖x‖ * ψ x‖) ≤
      C * I₁ * S := by
    have hle := setIntegral_mono_on hint_norm.integrableOn
      ((hball_int.const_mul C).mul_const S) measurableSet_ball fun x _ ↦ by
      rw [norm_mul]
      have hψx : ‖ψ x‖ ≤ S := (SchwartzMap.norm_le_seminorm ℂ ψ x).trans hS0
      calc ‖bFun ‖x‖‖ * ‖ψ x‖
          ≤ (C * (‖x‖ ^ (-2 : ℝ) + 1)) * S :=
            mul_le_mul (hb ‖x‖ (norm_nonneg x)) hψx (norm_nonneg _) (by positivity)
        _ = C * (‖x‖ ^ (-2 : ℝ) + 1) * S := by ring
    refine hle.trans_eq ?_
    rw [integral_mul_const, integral_const_mul]
  have hle_compl : (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)ᶜ, ‖bFun ‖x‖ * ψ x‖) ≤
      64 * C * I₂ * S := by
    have hle1 : (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)ᶜ, ‖bFun ‖x‖ * ψ x‖) ≤
        ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)ᶜ,
          (64 * C * S) * (1 + ‖x‖) ^ (-5 : ℝ) := by
      refine setIntegral_mono_on hint_norm.integrableOn
        (hout_int.const_mul (64 * C * S)).integrableOn measurableSet_ball.compl fun x hx ↦ ?_
      rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
      have hx_pos : 0 < 1 + ‖x‖ := by positivity
      have hb_le : ‖bFun ‖x‖‖ ≤ 2 * C := by
        have hrpow : ‖x‖ ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
        calc ‖bFun ‖x‖‖ ≤ C * (‖x‖ ^ (-2 : ℝ) + 1) := hb ‖x‖ (norm_nonneg x)
          _ ≤ C * (1 + 1) := by gcongr
          _ = 2 * C := by ring
      have hpow5 : (1 + ‖x‖) ^ 5 ≤ 32 * ‖x‖ ^ 5 := by
        calc (1 + ‖x‖) ^ 5 ≤ (2 * ‖x‖) ^ 5 := by gcongr; linarith
          _ = 32 * ‖x‖ ^ 5 := by ring
      have hψ5 : (1 + ‖x‖) ^ 5 * ‖ψ x‖ ≤ 32 * S := by
        have hsem := (SchwartzMap.norm_pow_mul_le_seminorm ℂ ψ 5 x).trans hS5
        calc (1 + ‖x‖) ^ 5 * ‖ψ x‖ ≤ (32 * ‖x‖ ^ 5) * ‖ψ x‖ := by gcongr
          _ = 32 * (‖x‖ ^ 5 * ‖ψ x‖) := by ring
          _ ≤ 32 * S := by gcongr
      have hψx : ‖ψ x‖ ≤ 32 * S * (1 + ‖x‖) ^ (-5 : ℝ) := by
        rw [Real.rpow_neg hx_pos.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        linarith
      rw [norm_mul]
      calc ‖bFun ‖x‖‖ * ‖ψ x‖
          ≤ (2 * C) * (32 * S * (1 + ‖x‖) ^ (-5 : ℝ)) :=
            mul_le_mul hb_le hψx (norm_nonneg _) (by positivity)
        _ = (64 * C * S) * (1 + ‖x‖) ^ (-5 : ℝ) := by ring
    have hle2 : (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)ᶜ,
          (64 * C * S) * (1 + ‖x‖) ^ (-5 : ℝ)) ≤
        ∫ x : EuclideanSpace ℝ (Fin 4), (64 * C * S) * (1 + ‖x‖) ^ (-5 : ℝ) :=
      setIntegral_le_integral (hout_int.const_mul (64 * C * S))
        (Filter.Eventually.of_forall fun x ↦ by positivity)
    refine (hle1.trans hle2).trans_eq ?_
    rw [integral_const_mul]; ring
  calc ‖bDist ψ‖ ≤ ∫ x : EuclideanSpace ℝ (Fin 4), ‖bFun ‖x‖ * ψ x‖ :=
        norm_integral_le_integral_norm _
    _ = (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1, ‖bFun ‖x‖ * ψ x‖) +
        (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)ᶜ, ‖bFun ‖x‖ * ψ x‖) := hsplit
    _ ≤ C * I₁ * S + 64 * C * I₂ * S := add_le_add hle_ball hle_compl
    _ = M * S := by simp only [M]; ring

/-- Canonical tempered distribution in `𝓢'(ℝ⁴, ℂ)` represented by `x ↦ b(‖x‖)`. -/
noncomputable def bTemperedDist : TemperedDistribution (EuclideanSpace ℝ (Fin 4)) ℂ :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
    (SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ) ℂ
    (SchwartzMap.mkCLMtoNormedSpace bDist bDist_add bDist_smul bDist_seminorm_bound)

/-- Evaluation of `bTemperedDist` on a Schwartz function `ψ`. -/
@[simp]
theorem bTemperedDist_apply (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ) :
    bTemperedDist ψ = ∫ x : EuclideanSpace ℝ (Fin 4), bFun ‖x‖ * ψ x := by rfl

/-- Canonical tempered distribution in `𝓢'(ℝ⁴, ℂ)` represented by `x ↦ f_-(‖x‖) = i b(‖x‖)`. -/
noncomputable def fMinusTemperedDist : TemperedDistribution (EuclideanSpace ℝ (Fin 4)) ℂ :=
  Complex.I • bTemperedDist

/-- Definitional unfolding of `fMinusTemperedDist`. -/
lemma fMinusTemperedDist_def : fMinusTemperedDist = Complex.I • bTemperedDist := by rfl

/-- Evaluation of `fMinusTemperedDist` on a Schwartz function `ψ`. -/
@[simp]
theorem fMinusTemperedDist_apply (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ) :
    fMinusTemperedDist ψ = ∫ x : EuclideanSpace ℝ (Fin 4), (fMinusVec x : ℂ) * ψ x := by
  rw [fMinusTemperedDist_def, smul_apply, bTemperedDist_apply, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [fMinusVec_def, ← mul_assoc]
  congr 1
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
  · simp [← hx0]
  · rw [bFun_eq_neg_I_mul_fMinus hxpos]
    calc Complex.I * (-Complex.I * (fMinus ‖x‖ : ℂ))
        = -(Complex.I * Complex.I) * (fMinus ‖x‖ : ℂ) := by ring
      _ = (fMinus ‖x‖ : ℂ) := by rw [Complex.I_mul_I]; ring

/-! ### Part 2: Gaussian Schwartz pairings and $E_2$ upper-half-plane estimates -/

/-- Gaussian pairing `w ↦ ∫ y, ψ y * exp (π i ‖y‖² w)` of a Schwartz function on `ℝ⁴`. -/
noncomputable def gaussPairing
    (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ) (w : ℂ) : ℂ :=
  ∫ y : EuclideanSpace ℝ (Fin 4), ψ y * Complex.exp (Real.pi * Complex.I * (‖y‖ ^ 2 : ℝ) * w)

/-- Definitional unfolding of `gaussPairing`. -/
lemma gaussPairing_def (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ) (w : ℂ) :
    gaussPairing ψ w =
      ∫ y : EuclideanSpace ℝ (Fin 4),
        ψ y * Complex.exp (Real.pi * Complex.I * (‖y‖ ^ 2 : ℝ) * w) := by rfl

private lemma norm_cexp_pi_I_mul_sq (r : ℝ) (w : ℂ) :
    ‖Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * w)‖ =
      Real.exp (-Real.pi * r ^ 2 * w.im) := by
  rw [Complex.norm_exp]; congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Uniform L¹ bound on `gaussPairing ψ w` in the closed upper half-plane. -/
lemma norm_gaussPairing_le (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ)
    {w : ℂ} (hw : 0 ≤ w.im) :
    ‖gaussPairing ψ w‖ ≤ ∫ y : EuclideanSpace ℝ (Fin 4), ‖ψ y‖ := by
  refine norm_integral_le_of_norm_le ψ.integrable.norm ?_
  filter_upwards with y; rw [norm_mul, norm_cexp_pi_I_mul_sq]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul, neg_nonpos]; positivity))

/-- Continuity of `gaussPairing ψ` on the closed upper half-plane `{w | 0 ≤ w.im}`. -/
lemma continuousOn_gaussPairing (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ) :
    ContinuousOn (gaussPairing ψ) {w : ℂ | 0 ≤ w.im} := by
  refine continuousOn_of_dominated (fun w _ ↦ ?_) (fun w hw ↦ ?_) ψ.integrable.norm ?_
  · fun_prop
  · have hw' : 0 ≤ w.im := hw
    filter_upwards with y; rw [norm_mul, norm_cexp_pi_I_mul_sq]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul, neg_nonpos]; positivity))
  · filter_upwards with y; exact Continuous.continuousOn (by fun_prop)

/-- Complex differentiability of `gaussPairing ψ` on the open upper half-plane. -/
lemma differentiableAt_gaussPairing (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ)
    {w₀ : ℂ} (hw₀ : 0 < w₀.im) :
    DifferentiableAt ℂ (gaussPairing ψ) w₀ := by
  let s : Set ℂ := Metric.ball w₀ (w₀.im / 2)
  let F : ℂ → EuclideanSpace ℝ (Fin 4) → ℂ := fun w y ↦
    ψ y * Complex.exp (Real.pi * Complex.I * (‖y‖ ^ 2 : ℝ) * w)
  let F' : ℂ → EuclideanSpace ℝ (Fin 4) → ℂ := fun w y ↦
    ψ y * (Real.pi * Complex.I * (‖y‖ ^ 2 : ℝ)) *
      Complex.exp (Real.pi * Complex.I * (‖y‖ ^ 2 : ℝ) * w)
  let bound : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ Real.pi * (‖y‖ ^ 2 * ‖ψ y‖)
  have hF_int : Integrable (F w₀) volume := by
    refine ψ.integrable.norm.mono' (by fun_prop) ?_
    filter_upwards with y; rw [norm_mul, norm_cexp_pi_I_mul_sq]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul, neg_nonpos]; positivity))
  have h_bound : ∀ᵐ y ∂volume, ∀ w ∈ s, ‖F' w y‖ ≤ bound y := by
    refine Filter.Eventually.of_forall fun y w hw ↦ ?_
    have hw_im : 0 ≤ w.im := by
      have habs := Complex.abs_im_le_norm (w - w₀)
      have hdist : ‖w - w₀‖ ≤ w₀.im / 2 := by
        simpa [dist_eq_norm] using (Metric.mem_ball.mp hw).le
      have hsub : -(w₀.im / 2) ≤ w.im - w₀.im := by
        simpa [Complex.sub_im] using (abs_le.mp (habs.trans hdist)).1
      linarith
    rw [norm_mul, norm_mul, norm_cexp_pi_I_mul_sq]
    have hcoeff : ‖(Real.pi : ℂ) * Complex.I * (‖y‖ ^ 2 : ℝ)‖ = Real.pi * ‖y‖ ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (sq_nonneg _)]
    rw [hcoeff]
    have hexp : Real.exp (-Real.pi * ‖y‖ ^ 2 * w.im) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul, neg_nonpos]; positivity)
    calc ‖ψ y‖ * (Real.pi * ‖y‖ ^ 2) * Real.exp (-Real.pi * ‖y‖ ^ 2 * w.im)
        ≤ ‖ψ y‖ * (Real.pi * ‖y‖ ^ 2) * 1 := by gcongr
      _ = bound y := by simp [bound]; ring
  have h_diff : ∀ᵐ y ∂volume, ∀ w ∈ s, HasDerivAt (F · y) (F' w y) w := by
    refine Filter.Eventually.of_forall fun y w _ ↦ ?_
    simpa [F, F', ← Complex.ofReal_pow, mul_assoc, mul_left_comm, mul_comm] using
      ((hasDerivAt_id w |>.const_mul (Real.pi * Complex.I * (‖y‖ ^ 2 : ℝ))).cexp).const_mul (ψ y)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ (half_pos hw₀))
    (Filter.Eventually.of_forall fun w ↦ by fun_prop) hF_int (by fun_prop) h_bound
    ((ψ.integrable_pow_mul volume 2).const_mul Real.pi) h_diff).2.differentiableAt

/-- Modular inversion identity for `gaussPairing` under the 4-dimensional Fourier transform. -/
lemma gaussPairing_fourier_eq (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ)
    {τ : ℂ} (hτ : 0 < τ.im) :
    gaussPairing (FourierTransform.fourier ψ) τ = -(1 / τ ^ 2) * gaussPairing ψ (-1 / τ) := by
  let gτ : EuclideanSpace ℝ (Fin 4) → ℂ :=
    fun x ↦ Complex.exp (Real.pi * Complex.I * (‖x‖ ^ 2 : ℝ) * τ)
  have hb : 0 < (-(Real.pi * Complex.I * τ)).re := by
    simpa [Complex.mul_re] using mul_pos Real.pi_pos hτ
  have hgτ : Integrable gτ volume := by
    refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0
      (0 : EuclideanSpace ℝ (Fin 4))).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [gτ, zero_mul, add_zero]; congr 1; push_cast; ring
  have hL : Continuous fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      (innerₗ (EuclideanSpace ℝ (Fin 4))) p.1 p.2 := by simp only [innerₗ_apply_apply]; fun_prop
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
    Real.continuous_fourierChar hL (ψ.integrable (μ := volume)) hgτ
  rw [flip_innerₗ] at hflip
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 2 * 2 := by simp
  calc gaussPairing (FourierTransform.fourier ψ) τ
      = ∫ x : EuclideanSpace ℝ (Fin 4), VectorFourier.fourierIntegral Real.fourierChar volume
          (innerₗ (EuclideanSpace ℝ (Fin 4))) ψ x • gτ x := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [SchwartzMap.fourier_coe, smul_eq_mul]
          rfl
    _ = ∫ y : EuclideanSpace ℝ (Fin 4), ψ y • VectorFourier.fourierIntegral Real.fourierChar volume
          (innerₗ (EuclideanSpace ℝ (Fin 4))) gτ y := hflip
    _ = ∫ y : EuclideanSpace ℝ (Fin 4),
          -(1 / τ ^ 2) * (ψ y * Complex.exp (Real.pi * Complex.I * (‖y‖ ^ 2 : ℝ) * (-1 / τ))) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          have hf := TauCeti.fourier_cexp_pi_mul_I_mul_norm_sq_mul_of_finrank_eq hfin hτ y
          dsimp only
          change ψ y • (FourierTransform.fourier gτ y) = _
          rw [hf, smul_eq_mul, show ((-Complex.I) ^ 2 * τ ^ 2)⁻¹ = -(1 / τ ^ 2) by
            rw [show (-Complex.I : ℂ) ^ 2 = -1 by ring_nf; exact Complex.I_sq]; ring]; ring
    _ = -(1 / τ ^ 2) * gaussPairing ψ (-1 / τ) := integral_const_mul _ _

/-- Inverse modular inversion identity expressing `gaussPairing ψ τ` via `𝓕 ψ`. -/
lemma gaussPairing_inv_fourier_eq (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ)
    {τ : ℂ} (hτ : 0 < τ.im) :
    gaussPairing ψ τ = -(1 / τ ^ 2) * gaussPairing (FourierTransform.fourier ψ) (-1 / τ) := by
  have hτ_ne : τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ
  have hinv_im : 0 < (-1 / τ).im := by
    rw [show -1 / τ = (-τ⁻¹ : ℂ) by ring, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hτ (Complex.normSq_pos.mpr hτ_ne)
  have h := gaussPairing_fourier_eq ψ hinv_im
  rw [show -1 / (-1 / τ) = τ by field_simp] at h
  rw [h]
  field_simp

private lemma gaussPairing_expansion (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ) :
    ∃ c₀ c₁ : ℂ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ w : ℂ, 0 ≤ w.im → ‖gaussPairing ψ w - c₀ - c₁ * w‖ ≤ C * ‖w‖ ^ 2 := by
  let c₀ : ℂ := ∫ y : EuclideanSpace ℝ (Fin 4), ψ y
  let c₁ : ℂ := Real.pi * Complex.I * ∫ y : EuclideanSpace ℝ (Fin 4), (‖y‖ ^ 2 : ℝ) * ψ y
  let C : ℝ := (Real.pi ^ 2 / 2) * ∫ y : EuclideanSpace ℝ (Fin 4), ‖y‖ ^ 4 * ‖ψ y‖
  refine ⟨c₀, c₁, C, mul_nonneg (by positivity) (integral_nonneg fun y ↦ by positivity),
    fun w hw ↦ ?_⟩
  have h2 : Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦ (‖y‖ ^ 2 : ℝ) * ψ y) volume := by
    refine (ψ.integrable_pow_mul volume 2).mono' (by fun_prop) ?_
    filter_upwards with y; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
      ψ y * (Complex.I * (Real.pi * (‖y‖ ^ 2 : ℝ) * w))) volume := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 4) ↦
        ψ y * (Complex.I * (Real.pi * (‖y‖ ^ 2 : ℝ) * w))) =
      fun y ↦ (Complex.I * Real.pi * w) * ((‖y‖ ^ 2 : ℝ) * ψ y) by ext y; ring]
    exact h2.const_mul _
  have hintw : Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
      ψ y * Complex.exp (Real.pi * Complex.I * (‖y‖ ^ 2 : ℝ) * w)) volume := by
    refine ψ.integrable.norm.mono' (by fun_prop) ?_
    filter_upwards with y; rw [norm_mul, norm_cexp_pi_I_mul_sq]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul, neg_nonpos]; positivity))
  have hc₁_eq : c₁ * w = ∫ y : EuclideanSpace ℝ (Fin 4),
      ψ y * (Complex.I * (Real.pi * (‖y‖ ^ 2 : ℝ) * w)) := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 4) ↦
        ψ y * (Complex.I * (Real.pi * (‖y‖ ^ 2 : ℝ) * w))) =
      fun y ↦ (Real.pi * Complex.I * w) * ((‖y‖ ^ 2 : ℝ) * ψ y) by ext y; ring, integral_const_mul]
    simp only [c₁]; ring
  have hdiff_eq : gaussPairing ψ w - c₀ - c₁ * w = ∫ y : EuclideanSpace ℝ (Fin 4),
      ψ y * (Complex.exp (Complex.I * (Real.pi * (‖y‖ ^ 2 : ℝ) * w)) -
        1 - Complex.I * (Real.pi * (‖y‖ ^ 2 : ℝ) * w)) := by
    have hsub : Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
        ψ y * Complex.exp (Real.pi * Complex.I * (‖y‖ ^ 2 : ℝ) * w) - ψ y) volume :=
      hintw.sub ψ.integrable
    rw [gaussPairing_def, hc₁_eq, ← integral_sub hintw ψ.integrable, ← integral_sub hsub hint1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [show Complex.exp (Real.pi * Complex.I * (‖y‖ ^ 2 : ℝ) * w) =
      Complex.exp (Complex.I * (Real.pi * (‖y‖ ^ 2 : ℝ) * w)) by congr 1; ring]; ring
  rw [hdiff_eq]
  refine (norm_integral_le_of_norm_le
    ((ψ.integrable_pow_mul volume 4).const_mul (Real.pi ^ 2 / 2 * ‖w‖ ^ 2)) ?_).trans_eq ?_
  · filter_upwards with y; rw [norm_mul]
    have ha_im : 0 ≤ (Real.pi * (‖y‖ ^ 2 : ℝ) * w).im := by
      have h1 : (Real.pi * (‖y‖ ^ 2 : ℝ) * w) = (((Real.pi * ‖y‖ ^ 2 : ℝ) : ℂ)) * w := by
        push_cast; ring
      rw [h1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_nonneg (by positivity) hw
    have hrem := norm_cexp_I_mul_sub_one_sub_le ha_im
    have hna : ‖Real.pi * (‖y‖ ^ 2 : ℝ) * w‖ ^ 2 = Real.pi ^ 2 * ‖y‖ ^ 4 * ‖w‖ ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (sq_nonneg _)]; ring
    rw [hna] at hrem
    calc ‖ψ y‖ * ‖Complex.exp (Complex.I * (Real.pi * (‖y‖ ^ 2 : ℝ) * w)) -
          1 - Complex.I * (Real.pi * (‖y‖ ^ 2 : ℝ) * w)‖
        ≤ ‖ψ y‖ * (Real.pi ^ 2 * ‖y‖ ^ 4 * ‖w‖ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hrem (norm_nonneg _)
      _ = (Real.pi ^ 2 / 2 * ‖w‖ ^ 2) * (‖y‖ ^ 4 * ‖ψ y‖) := by ring
  · rw [integral_const_mul]; simp only [C]; ring

/-- Asymptotic expansion of `gaussPairing ψ z` as `z.im → ∞` under an inversion relation. -/
lemma gaussPairing_inv_expansion
    (ψ ψ' : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ)
    (hinv : ∀ z : ℂ, 0 < z.im → gaussPairing ψ z = -(1 / z ^ 2) * gaussPairing ψ' (-1 / z)) :
    ∃ c₀ c₁ : ℂ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : ℂ, 1 ≤ z.im → ‖gaussPairing ψ z + c₀ / z ^ 2 - c₁ / z ^ 3‖ ≤ C / z.im ^ 4 := by
  obtain ⟨c₀, c₁, C, hC, hexp⟩ := gaussPairing_expansion ψ'
  refine ⟨c₀, c₁, C, hC, fun z hz ↦ ?_⟩
  have hz_pos : 0 < z.im := by linarith
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_pos
  have hinv_im : 0 ≤ (-1 / z).im := by
    rw [show -1 / z = (-z⁻¹ : ℂ) by ring, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_nonneg hz_pos.le (Complex.normSq_nonneg z)
  have hrem := hexp (-1 / z) hinv_im
  rw [hinv z hz_pos]
  have hid : -(1 / z ^ 2) * gaussPairing ψ' (-1 / z) + c₀ / z ^ 2 - c₁ / z ^ 3 =
      -(1 / z ^ 2) * (gaussPairing ψ' (-1 / z) - c₀ - c₁ * (-1 / z)) := by field_simp; ring
  rw [hid, norm_mul, norm_neg, norm_div, norm_one, norm_pow]
  rw [show ‖-1 / z‖ ^ 2 = 1 / ‖z‖ ^ 2 by
    rw [norm_div, norm_neg, norm_one, one_div, inv_pow, one_div]] at hrem
  have hz4 : z.im ^ 4 ≤ ‖z‖ ^ 4 :=
    pow_le_pow_left₀ hz_pos.le (le_trans (le_abs_self z.im) (Complex.abs_im_le_norm z)) 4
  calc (1 / ‖z‖ ^ 2) * ‖gaussPairing ψ' (-1 / z) - c₀ - c₁ * (-1 / z)‖
      ≤ (1 / ‖z‖ ^ 2) * (C * (1 / ‖z‖ ^ 2)) := by gcongr
    _ = C / ‖z‖ ^ 4 := by ring
    _ ≤ C / z.im ^ 4 := by gcongr

/-- Exponential decay of `E2C z - 1` on any upper half-plane `{z | y₀ ≤ z.im}` with `y₀ > 0`. -/
lemma norm_E2C_sub_one_le {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, y₀ ≤ z.im → ‖E2C z - 1‖ ≤ C * Real.exp (-2 * Real.pi * z.im) := by
  set r₀ : ℝ := Real.exp (-2 * Real.pi * y₀)
  have hr₀_nonneg : 0 ≤ r₀ := (Real.exp_pos _).le
  have hr₀_lt_one : r₀ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hr₀_norm : ‖r₀‖ < 1 := by rwa [Real.norm_of_nonneg hr₀_nonneg]
  have hsum_geom : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * r₀ ^ k) := by
    have h0 := summable_pow_mul_geometric_of_norm_lt_one 0 hr₀_norm
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr₀_norm
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hr₀_norm
    refine ((h2.add (h1.mul_left 2)).add h0).congr fun k ↦ ?_
    change ((k : ℝ) ^ 2 * r₀ ^ k + 2 * ((k : ℝ) ^ 1 * r₀ ^ k)) + (k : ℝ) ^ 0 * r₀ ^ k = _
    ring
  have hpnat_sum : Summable (fun n : ℕ+ ↦ (((n : ℕ) : ℝ) ^ 2 * r₀ ^ ((n : ℕ) - 1))) := by
    refine (summable_pnat_iff_summable_succ (f := fun m : ℕ ↦
      ((m : ℝ) ^ 2 * r₀ ^ (m - 1)))).mpr ?_
    refine hsum_geom.congr fun k ↦ ?_
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  refine ⟨24 * ∑' k : ℕ, ((k + 1 : ℝ) ^ 2) * r₀ ^ k,
    mul_nonneg (by norm_num) (tsum_nonneg fun k ↦ by positivity), fun z hz ↦ ?_⟩
  have hz_pos : 0 < z.im := lt_of_lt_of_le hy₀ hz
  rw [E2C_of_im_pos hz_pos]
  let τ : ℍ := ⟨z, hz_pos⟩
  rw [EisensteinSeries.E2_eq_tsum_cexp τ]
  set f : ℕ+ → ℂ := fun n ↦
    (ArithmeticFunction.sigma 1 n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (n : ℕ)
  have hsub_eq : (1 - 24 * ∑' n : ℕ+, f n) - 1 = -(24 * ∑' n : ℕ+, f n) := by ring
  rw [hsub_eq, norm_neg, norm_mul, show ‖(24 : ℂ)‖ = 24 by norm_num]
  have hterm_le : ∀ n : ℕ+, ‖f n‖ ≤
      Real.exp (-2 * Real.pi * z.im) * (((n : ℕ) : ℝ) ^ 2 * r₀ ^ ((n : ℕ) - 1)) := by
    intro n
    dsimp only [f]
    rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_exp,
      show (2 * Real.pi * Complex.I * (τ : ℂ)).re = -2 * Real.pi * z.im by
        simp [τ, Complex.mul_re, Complex.mul_im]]
    have hsig_le : (ArithmeticFunction.sigma 1 n : ℝ) ≤ ((n : ℕ) : ℝ) ^ 2 := by
      have hnat : ArithmeticFunction.sigma 1 n ≤ (n : ℕ) * (n : ℕ) := by
        rw [ArithmeticFunction.sigma_one_apply]
        calc ∑ d ∈ (n : ℕ).divisors, d ≤ ∑ _d ∈ (n : ℕ).divisors, (n : ℕ) :=
              Finset.sum_le_sum fun d hd ↦ Nat.le_of_dvd n.pos (Nat.dvd_of_mem_divisors hd)
          _ = (n : ℕ).divisors.card * (n : ℕ) := by simp
          _ ≤ (n : ℕ) * (n : ℕ) := by gcongr; exact Nat.card_divisors_le_self n
      exact_mod_cast (by simpa [sq] using hnat : ArithmeticFunction.sigma 1 n ≤ (n : ℕ) ^ 2)
    have hexp_split : Real.exp (-2 * Real.pi * z.im) ^ (n : ℕ) =
        Real.exp (-2 * Real.pi * z.im) * Real.exp (-2 * Real.pi * z.im) ^ ((n : ℕ) - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel n.pos, pow_add, pow_one, mul_comm]
    have hexp_le : Real.exp (-2 * Real.pi * z.im) ≤ r₀ :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    rw [hexp_split]
    calc (ArithmeticFunction.sigma 1 n : ℝ) *
          (Real.exp (-2 * Real.pi * z.im) * Real.exp (-2 * Real.pi * z.im) ^ ((n : ℕ) - 1))
        ≤ ((n : ℕ) : ℝ) ^ 2 * (Real.exp (-2 * Real.pi * z.im) * r₀ ^ ((n : ℕ) - 1)) := by gcongr
      _ = Real.exp (-2 * Real.pi * z.im) * (((n : ℕ) : ℝ) ^ 2 * r₀ ^ ((n : ℕ) - 1)) := by ring
  have hsum_norm : Summable (fun n : ℕ+ ↦ ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hpnat_sum.mul_left _)
  have htsum_eq : ∑' n : ℕ+, (((n : ℕ) : ℝ) ^ 2 * r₀ ^ ((n : ℕ) - 1)) =
      ∑' k : ℕ, ((k + 1 : ℝ) ^ 2) * r₀ ^ k := by
    rw [tsum_pnat_eq_tsum_succ (f := fun m : ℕ ↦ ((m : ℝ) ^ 2 * r₀ ^ (m - 1)))]
    exact tsum_congr fun k ↦ by simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  have htsum_le : ∑' n : ℕ+, ‖f n‖ ≤
      Real.exp (-2 * Real.pi * z.im) * ∑' k : ℕ, ((k + 1 : ℝ) ^ 2) * r₀ ^ k := by
    rw [← htsum_eq, ← Summable.tsum_mul_left _ hpnat_sum]
    exact Summable.tsum_le_tsum hterm_le hsum_norm (hpnat_sum.mul_left _)
  have hmain := (norm_tsum_le_tsum_norm hsum_norm).trans htsum_le
  calc 24 * ‖∑' n : ℕ+, f n‖
      ≤ 24 * (Real.exp (-2 * Real.pi * z.im) * ∑' k : ℕ, ((k + 1 : ℝ) ^ 2) * r₀ ^ k) :=
          mul_le_mul_of_nonneg_left hmain (by norm_num)
    _ = (24 * ∑' k : ℕ, ((k + 1 : ℝ) ^ 2) * r₀ ^ k) * Real.exp (-2 * Real.pi * z.im) := by ring

/-- Extension of `z ↦ E2C (-1 / (z - p₀))` by `1` at the real cusp `p₀`. -/
noncomputable def E2InvExt (p₀ z : ℂ) : ℂ :=
  if z = p₀ then 1 else E2C (-1 / (z - p₀))

/-- Definitional unfolding of `E2InvExt`. -/
lemma E2InvExt_def (p₀ z : ℂ) :
    E2InvExt p₀ z = if z = p₀ then 1 else E2C (-1 / (z - p₀)) := by rfl

/-- Continuity of `E2InvExt p₀` on any Stolz-sector subset `K` based at a real cusp `p₀`. -/
lemma continuousOn_E2Inv (p₀ : ℂ) (hp₀ : p₀.im = 0) (K : Set ℂ)
    (hK_sec : ∀ z ∈ K, z ≠ p₀ → ‖z - p₀‖ ≤ 2 * z.im) :
    ContinuousOn (E2InvExt p₀) K := by
  intro z hz
  rcases eq_or_ne z p₀ with hz_eq | hne
  · subst z
    rw [ContinuousWithinAt, show E2InvExt p₀ p₀ = 1 by simp [E2InvExt_def]]
    refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨C, hC, hE2⟩ := norm_E2C_sub_one_le zero_lt_one
    have hlim : Filter.Tendsto (fun M : ℝ ↦ C * Real.exp (-2 * Real.pi * M))
        Filter.atTop (𝓝 0) := by
      have hlin : Filter.Tendsto (fun M : ℝ ↦ (-2 * Real.pi) * M) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]) Filter.tendsto_id
      simpa [mul_assoc] using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlim ε hε
    let M : ℝ := max 1 M₀
    refine ⟨1 / (2 * M), by positivity, fun w hwK hdist ↦ ?_⟩
    rcases eq_or_ne w p₀ with rfl | hwne
    · simpa [E2InvExt_def] using hε
    · rw [show E2InvExt p₀ w = E2C (-1 / (w - p₀)) by simp [E2InvExt_def, hwne], dist_eq_norm]
      have hw_sec : ‖w - p₀‖ ≤ 2 * w.im := hK_sec w hwK hwne
      have hw_pos : 0 < ‖w - p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwne)
      have hinv_im : M ≤ (-1 / (w - p₀)).im := by
        rw [show -1 / (w - p₀) = (-(w - p₀)⁻¹ : ℂ) by ring, Complex.neg_im, Complex.inv_im,
          Complex.sub_im, hp₀, sub_zero, Complex.normSq_eq_norm_sq]
        have h2M : 2 * M * ‖w - p₀‖ < 1 := by
          rw [dist_eq_norm] at hdist
          have := (lt_div_iff₀ (by positivity : 0 < 2 * M)).mp hdist
          linarith
        have hinv1 : 2 * M ≤ 1 / ‖w - p₀‖ := (le_div_iff₀ hw_pos).mpr (by linarith)
        calc M = (2 * M) / 2 := by ring
          _ ≤ (1 / ‖w - p₀‖) / 2 := by gcongr
          _ = (‖w - p₀‖ / 2) / ‖w - p₀‖ ^ 2 := by field_simp
          _ ≤ w.im / ‖w - p₀‖ ^ 2 :=
              div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
          _ = -(-w.im / ‖w - p₀‖ ^ 2) := by ring
      have hbound := hE2 (-1 / (w - p₀)) (le_trans (le_max_left _ _) hinv_im)
      have hexp_le : Real.exp (-2 * Real.pi * (-1 / (w - p₀)).im) ≤
          Real.exp (-2 * Real.pi * M) := Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      have hM_lt : C * Real.exp (-2 * Real.pi * M) < ε := by
        have h := hM₀ M (le_max_right _ _)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact lt_of_le_of_lt (hbound.trans (mul_le_mul_of_nonneg_left hexp_le hC)) hM_lt
  · have hz_sec : ‖z - p₀‖ ≤ 2 * z.im := hK_sec z hz hne
    have hz_pos : 0 < z.im := by linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hne)]
    have hinv_pos : 0 < (-1 / (z - p₀)).im := by
      rw [show -1 / (z - p₀) = (-(z - p₀)⁻¹ : ℂ) by ring, Complex.neg_im, Complex.inv_im,
        neg_div, neg_neg, Complex.sub_im, hp₀, sub_zero]
      exact div_pos hz_pos (Complex.normSq_pos.mpr (sub_ne_zero.mpr hne))
    have hU_open : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    have hE2_diff : DifferentiableOn ℂ (EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex)
        {w : ℂ | 0 < w.im} :=
      UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
    have hdiffAt : DifferentiableAt ℂ (EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex)
        (-1 / (z - p₀)) := hE2_diff.differentiableAt (hU_open.mem_nhds hinv_pos)
    have hcomp_diff : DifferentiableAt ℂ
        (fun w : ℂ ↦ (EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex) (-1 / (w - p₀))) z :=
      DifferentiableAt.comp (g := EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex) z hdiffAt
        (DifferentiableAt.div (differentiableAt_const (-1))
          (differentiableAt_id.sub (differentiableAt_const p₀)) (sub_ne_zero.mpr hne))
    have hpre_open : IsOpen {w : ℂ | w ≠ p₀ ∧ 0 < (-1 / (w - p₀)).im} := by
      rw [isOpen_iff_mem_nhds]
      intro w ⟨hwne, hwim⟩
      have hc : ContinuousAt (fun u : ℂ ↦ -1 / (u - p₀)) w :=
        continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hwne)
      exact Filter.inter_mem (isOpen_ne.mem_nhds hwne)
        (hc.preimage_mem_nhds (hU_open.mem_nhds hwim))
    have hev : (fun w : ℂ ↦ (EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex) (-1 / (w - p₀)))
        =ᶠ[𝓝 z] E2InvExt p₀ := by
      filter_upwards [hpre_open.mem_nhds ⟨hne, hinv_pos⟩] with w hw
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw.2,
        E2InvExt_def, hw.1, ↓reduceIte, E2C_of_im_pos hw.2]
    exact (hcomp_diff.continuousAt.congr hev).continuousWithinAt

/-- Complex differentiability of `w ↦ E2C (-1 / (w - p₀))` away from `p₀` in the upper
half-plane. -/
lemma differentiableAt_E2C_neg_one_div_sub {p₀ z : ℂ} (hne : z ≠ p₀)
    (him : 0 < (-1 / (z - p₀)).im) :
    DifferentiableAt ℂ (fun w : ℂ ↦ E2C (-1 / (w - p₀))) z := by
  have hU_open : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hE2_diff : DifferentiableOn ℂ (EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex)
      {w : ℂ | 0 < w.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  have hdiffAt : DifferentiableAt ℂ (EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex)
      (-1 / (z - p₀)) := hE2_diff.differentiableAt (hU_open.mem_nhds him)
  have hcomp_diff : DifferentiableAt ℂ
      (fun w : ℂ ↦ (EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex) (-1 / (w - p₀))) z :=
    DifferentiableAt.comp (g := EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex) z hdiffAt
      (DifferentiableAt.div (differentiableAt_const (-1))
        (differentiableAt_id.sub (differentiableAt_const p₀)) (sub_ne_zero.mpr hne))
  have hpre_open : IsOpen {w : ℂ | w ≠ p₀ ∧ 0 < (-1 / (w - p₀)).im} := by
    rw [isOpen_iff_mem_nhds]
    intro w ⟨hwne, hwim⟩
    have hc : ContinuousAt (fun u : ℂ ↦ -1 / (u - p₀)) w :=
      continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hwne)
    exact Filter.inter_mem (isOpen_ne.mem_nhds hwne) (hc.preimage_mem_nhds (hU_open.mem_nhds hwim))
  refine hcomp_diff.congr_of_eventuallyEq ?_
  filter_upwards [hpre_open.mem_nhds ⟨hne, him⟩] with w hw
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw.2, E2C_of_im_pos hw.2]

/-- Complex differentiability of `E2InvExt p₀` away from `p₀` where `Im(-1/(z - p₀)) > 0`. -/
lemma differentiableAt_E2InvExt {p₀ z : ℂ} (hne : z ≠ p₀)
    (him : 0 < (-1 / (z - p₀)).im) :
    DifferentiableAt ℂ (E2InvExt p₀) z := by
  refine (differentiableAt_E2C_neg_one_div_sub hne him).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hne] with w hw
  simp [E2InvExt_def, hw]

/-! ### Part 3: Fubini representation of `bDist` via `gaussPairing` -/

private lemma norm_E2C_neg_one_div_I_mul_le :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 0 < t → ‖E2C (-1 / (Complex.I * t))‖ ≤ M * (1 + t ^ 2) := by
  obtain ⟨C, hC, hE2⟩ := norm_E2C_sub_one_le zero_lt_one
  let M : ℝ := 1 + C + 6 / Real.pi
  refine ⟨M, by positivity, fun t ht ↦ ?_⟩
  rcases le_or_gt t 1 with ht1 | ht1
  · have him : 1 ≤ (-1 / (Complex.I * (t : ℂ))).im := by
      rw [show -1 / (Complex.I * (t : ℂ)) = ((t⁻¹ : ℝ) : ℂ) * Complex.I by
        have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        push_cast; field_simp; rw [Complex.I_sq]]
      simpa using one_le_inv₀ ht |>.mpr ht1
    have hsub := hE2 (-1 / (Complex.I * (t : ℂ))) him
    have hexp : Real.exp (-2 * Real.pi * (-1 / (Complex.I * (t : ℂ))).im) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
    have h1 : ‖E2C (-1 / (Complex.I * (t : ℂ)))‖ ≤ 1 + C := by
      have htri := norm_le_insert' (E2C (-1 / (Complex.I * (t : ℂ)))) 1
      rw [norm_one] at htri
      linarith [hsub.trans (mul_le_of_le_one_right hC hexp)]
    calc ‖E2C (-1 / (Complex.I * (t : ℂ)))‖ ≤ 1 + C := h1
      _ ≤ M := by simp only [M]; linarith [div_pos (by norm_num : (0 : ℝ) < 6) Real.pi_pos]
      _ ≤ M * (1 + t ^ 2) := le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg t])
  · have him : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht
    rw [E2C_neg_one_div him]
    have hE2_le : ‖E2C (Complex.I * (t : ℂ))‖ ≤ 1 + C := by
      have hsub := hE2 (Complex.I * (t : ℂ)) (by simpa using ht1.le)
      have hexp : Real.exp (-2 * Real.pi * (Complex.I * (t : ℂ)).im) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, him])
      have htri := norm_le_insert' (E2C (Complex.I * (t : ℂ))) 1
      rw [norm_one] at htri
      linarith [hsub.trans (mul_le_of_le_one_right hC hexp)]
    have h6 : ‖6 * (Complex.I * (t : ℂ)) / (Real.pi * Complex.I)‖ = (6 / Real.pi) * t := by
      rw [show 6 * (Complex.I * (t : ℂ)) / (Real.pi * Complex.I) =
        (((6 / Real.pi) * t : ℝ) : ℂ) by
        have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnorm_sq : ‖(Complex.I * (t : ℂ)) ^ 2 * E2C (Complex.I * (t : ℂ))‖ ≤
        (1 + C) * t ^ 2 := by
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.le]
      nlinarith [sq_nonneg t]
    have ht_le : t ≤ t ^ 2 := le_self_pow₀ ht1.le (by norm_num)
    calc ‖(Complex.I * (t : ℂ)) ^ 2 * E2C (Complex.I * (t : ℂ)) +
          6 * (Complex.I * (t : ℂ)) / (Real.pi * Complex.I)‖
        ≤ ‖(Complex.I * (t : ℂ)) ^ 2 * E2C (Complex.I * (t : ℂ))‖ +
          ‖6 * (Complex.I * (t : ℂ)) / (Real.pi * Complex.I)‖ := norm_add_le _ _
      _ ≤ (1 + C) * t ^ 2 + (6 / Real.pi) * t := by rw [h6]; linarith
      _ ≤ (1 + C) * t ^ 2 + (6 / Real.pi) * t ^ 2 := by gcongr
      _ = M * t ^ 2 := by simp only [M]; ring
      _ ≤ M * (1 + t ^ 2) := by gcongr; linarith

private lemma neg_four_sin_sq_eq (r : ℝ) :
    -4 * (Real.sin (Real.pi * r ^ 2 / 2) ^ 2 : ℂ) =
      Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ)) +
        Complex.exp (-(Real.pi * Complex.I * (r ^ 2 : ℝ))) - 2 := by
  have hcos : Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ)) +
      Complex.exp (-(Real.pi * Complex.I * (r ^ 2 : ℝ))) =
      2 * Complex.cos (Real.pi * (r ^ 2 : ℝ)) := by
    rw [Complex.cos]
    have h1 : Real.pi * (r ^ 2 : ℝ) * Complex.I = Real.pi * Complex.I * (r ^ 2 : ℝ) := by ring
    rw [h1]
    have h2 : -(Real.pi * (r ^ 2 : ℝ)) * Complex.I = -(Real.pi * Complex.I * (r ^ 2 : ℝ)) := by ring
    rw [h2]; ring
  rw [hcos, show (Real.pi : ℂ) * (r ^ 2 : ℝ) = ((Real.pi * r ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cos]
  have hr : -4 * Real.sin (Real.pi * r ^ 2 / 2) ^ 2 = 2 * Real.cos (Real.pi * r ^ 2) - 2 := by
    conv_rhs => rw [show Real.pi * r ^ 2 = 2 * (Real.pi * r ^ 2 / 2) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi * r ^ 2 / 2)]
  exact_mod_cast hr

/-- Fubini representation of `bDist ψ` as an integral of `E2C (-1 / (i t))` against the
second-difference combination of `gaussPairing ψ`. -/
lemma bDist_eq_integral_gaussPairing
    (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ) :
    IntegrableOn (fun t : ℝ ↦ E2C (-1 / (Complex.I * t)) *
      (gaussPairing ψ (Complex.I * t + 1) + gaussPairing ψ (Complex.I * t - 1) -
        2 * gaussPairing ψ (Complex.I * t))) (Set.Ioi 0) ∧
    bDist ψ = Complex.I * ∫ t in Set.Ioi (0 : ℝ), E2C (-1 / (Complex.I * t)) *
      (gaussPairing ψ (Complex.I * t + 1) + gaussPairing ψ (Complex.I * t - 1) -
        2 * gaussPairing ψ (Complex.I * t)) := by
  let K : EuclideanSpace ℝ (Fin 4) → ℝ → ℂ := fun x t ↦
    -4 * Complex.I * (Real.sin (Real.pi * ‖x‖ ^ 2 / 2) ^ 2 : ℂ) *
      E2C (-1 / (Complex.I * t)) * Complex.exp (-Real.pi * (‖x‖ : ℂ) ^ 2 * t) * ψ x
  have hE2_cont : ContinuousOn (fun t : ℝ ↦ E2C (-1 / (Complex.I * t))) (Set.Ioi 0) := by
    intro t (ht : 0 < t)
    have hne : Complex.I * (t : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ht.ne')
    have him : 0 < (-1 / (Complex.I * (t : ℂ) - 0)).im := by
      rw [sub_zero, show -1 / (Complex.I * (t : ℂ)) = ((t⁻¹ : ℝ) : ℂ) * Complex.I by
        have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        push_cast; field_simp; rw [Complex.I_sq]]
      simpa using inv_pos.mpr ht
    have hdiff := (differentiableAt_E2C_neg_one_div_sub hne him).continuousAt
    have hcomp : ContinuousAt (fun s : ℝ ↦ E2C (-1 / (Complex.I * (s : ℂ) - 0))) t :=
      ContinuousAt.comp (g := fun w : ℂ ↦ E2C (-1 / (w - 0))) hdiff
        (continuous_const.mul Complex.continuous_ofReal).continuousAt
    have hcomp' : ContinuousAt (fun s : ℝ ↦ E2C (-1 / (Complex.I * (s : ℂ)))) t := by
      simpa only [sub_zero] using hcomp
    exact hcomp'.continuousWithinAt
  have hK_meas : AEStronglyMeasurable (Function.uncurry K)
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure (EuclideanSpace ℝ (Fin 4)))),
      Measure.prod_restrict]
    have hcont : ContinuousOn (Function.uncurry K) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
      have hE2_prod : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦
          E2C (-1 / (Complex.I * p.2))) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
        hE2_cont.comp continuous_snd.continuousOn (fun p hp ↦ hp.2)
      have h1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦
          -4 * Complex.I * (Real.sin (Real.pi * ‖p.1‖ ^ 2 / 2) ^ 2 : ℂ))
          (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := (by fun_prop : Continuous _).continuousOn
      have h2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦
          Complex.exp (-Real.pi * (‖p.1‖ : ℂ) ^ 2 * p.2) * ψ p.1)
          (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := (by fun_prop : Continuous _).continuousOn
      exact (h1.mul (hE2_prod.mul h2)).congr fun p _ ↦ by
        simp only [Function.uncurry, K, Pi.mul_apply]; ring
    exact hcont.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioi)
  obtain ⟨M, hM, hE2_bound⟩ := norm_E2C_neg_one_div_I_mul_le
  have hprod_int : Integrable (Function.uncurry K)
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    rw [MeasureTheory.integrable_prod_iff hK_meas]
    have hae_ne : ∀ᵐ x : EuclideanSpace ℝ (Fin 4) ∂volume, x ≠ 0 := by
      rw [ae_iff]; simp
    have hinner : ∀ x : EuclideanSpace ℝ (Fin 4), x ≠ 0 →
        IntegrableOn (K x) (Set.Ioi 0) ∧
        (∫ t in Set.Ioi (0 : ℝ), ‖K x t‖) ≤
          4 * M * (Real.pi + 2 / Real.pi + 8 / Real.pi ^ 3) * (‖x‖ ^ (-2 : ℝ) + 1) * ‖ψ x‖ := by
      intro x hx
      have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have ha : 0 < Real.pi * ‖x‖ ^ 2 := by positivity
      have hint0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(Real.pi * ‖x‖ ^ 2) * t)) (Set.Ioi 0) :=
        Integrable.of_integral_ne_zero (by rw [integral_Ioi_exp_neg_mul ha]; positivity)
      have hint2 : IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-(Real.pi * ‖x‖ ^ 2) * t))
          (Set.Ioi 0) :=
        Integrable.of_integral_ne_zero (by rw [integral_Ioi_sq_mul_exp_neg_mul ha]; positivity)
      let c_x : ℝ := 4 * M * Real.sin (Real.pi * ‖x‖ ^ 2 / 2) ^ 2 * ‖ψ x‖
      have hdom : IntegrableOn (fun t : ℝ ↦ c_x * (Real.exp (-(Real.pi * ‖x‖ ^ 2) * t) +
          t ^ 2 * Real.exp (-(Real.pi * ‖x‖ ^ 2) * t))) (Set.Ioi 0) :=
        (hint0.add hint2).const_mul c_x
      have hmeas_x : AEStronglyMeasurable (K x) (volume.restrict (Set.Ioi 0)) := by
        have h1 : ContinuousOn (fun t : ℝ ↦ -4 * Complex.I *
            (Real.sin (Real.pi * ‖x‖ ^ 2 / 2) ^ 2 : ℂ)) (Set.Ioi 0) := continuousOn_const
        have h2 : ContinuousOn (fun t : ℝ ↦ Complex.exp (-Real.pi * (‖x‖ : ℂ) ^ 2 * t) * ψ x)
            (Set.Ioi 0) := (by fun_prop : Continuous _).continuousOn
        have hcont_x : ContinuousOn (K x) (Set.Ioi 0) :=
          (h1.mul (hE2_cont.mul h2)).congr fun t _ ↦ by simp only [K, Pi.mul_apply]; ring
        exact hcont_x.aestronglyMeasurable measurableSet_Ioi
      have hpw : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
          ‖K x t‖ ≤ c_x * (Real.exp (-(Real.pi * ‖x‖ ^ 2) * t) +
            t ^ 2 * Real.exp (-(Real.pi * ‖x‖ ^ 2) * t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        have hexp_norm : ‖Complex.exp (-Real.pi * (‖x‖ : ℂ) ^ 2 * (t : ℂ))‖ =
            Real.exp (-(Real.pi * ‖x‖ ^ 2) * t) := by
          rw [← Complex.ofReal_pow, Complex.norm_exp]; congr 1
          simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.neg_im, neg_zero, mul_zero, sub_zero]; ring
        simp only [K, norm_mul, norm_neg, norm_pow, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, hexp_norm]
        have hEb := hE2_bound t ht
        calc 4 * Real.sin (Real.pi * ‖x‖ ^ 2 / 2) ^ 2 * ‖E2C (-1 / (Complex.I * t))‖ *
              Real.exp (-(Real.pi * ‖x‖ ^ 2) * t) * ‖ψ x‖
            ≤ 4 * Real.sin (Real.pi * ‖x‖ ^ 2 / 2) ^ 2 * (M * (1 + t ^ 2)) *
              Real.exp (-(Real.pi * ‖x‖ ^ 2) * t) * ‖ψ x‖ := by gcongr
          _ = c_x * (Real.exp (-(Real.pi * ‖x‖ ^ 2) * t) +
              t ^ 2 * Real.exp (-(Real.pi * ‖x‖ ^ 2) * t)) := by simp only [c_x]; ring
      have hint_x : IntegrableOn (K x) (Set.Ioi 0) := hdom.mono' hmeas_x hpw
      refine ⟨hint_x, ?_⟩
      have hle_int := integral_mono_ae hint_x.norm hdom hpw
      rw [integral_const_mul, integral_add hint0 hint2,
        integral_Ioi_exp_neg_mul ha, integral_Ioi_sq_mul_exp_neg_mul ha] at hle_int
      have hsin1 : Real.sin (Real.pi * ‖x‖ ^ 2 / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have hsin2 : Real.sin (Real.pi * ‖x‖ ^ 2 / 2) ^ 2 ≤ Real.pi ^ 2 * ‖x‖ ^ 4 / 4 := by
        have habs : |Real.sin (Real.pi * ‖x‖ ^ 2 / 2)| ≤ |Real.pi * ‖x‖ ^ 2 / 2| :=
          Real.abs_sin_le_abs
        simpa [sq_abs, show (Real.pi * ‖x‖ ^ 2 / 2) ^ 2 = Real.pi ^ 2 * ‖x‖ ^ 4 / 4 by ring] using
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hr_inv2 : (1 / ‖x‖ ^ 2 : ℝ) = ‖x‖ ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hr.le, one_div]; norm_num
      have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hb1 : Real.sin (Real.pi * ‖x‖ ^ 2 / 2) ^ 2 * (1 / (Real.pi * ‖x‖ ^ 2)) ≤ Real.pi := by
        rcases le_or_gt ‖x‖ 1 with h1 | h1
        · calc Real.sin (Real.pi * ‖x‖ ^ 2 / 2) ^ 2 * (1 / (Real.pi * ‖x‖ ^ 2))
              ≤ (Real.pi ^ 2 * ‖x‖ ^ 4 / 4) * (1 / (Real.pi * ‖x‖ ^ 2)) := by gcongr
            _ = Real.pi * ‖x‖ ^ 2 / 4 := by field_simp
            _ ≤ Real.pi * 1 ^ 2 / 4 := by gcongr
            _ ≤ Real.pi := by linarith
        · calc Real.sin (Real.pi * ‖x‖ ^ 2 / 2) ^ 2 * (1 / (Real.pi * ‖x‖ ^ 2))
              ≤ 1 * (1 / (Real.pi * 1 ^ 2)) := by gcongr
            _ = 1 / Real.pi := by ring
            _ ≤ Real.pi := by rw [div_le_iff₀ Real.pi_pos]; nlinarith
      have hb2 : Real.sin (Real.pi * ‖x‖ ^ 2 / 2) ^ 2 * (2 / (Real.pi * ‖x‖ ^ 2) ^ 3) ≤
          (2 / Real.pi) * ‖x‖ ^ (-2 : ℝ) + 8 / Real.pi ^ 3 := by
        rw [← hr_inv2]
        rcases le_or_gt ‖x‖ 1 with h1 | h1
        · calc Real.sin (Real.pi * ‖x‖ ^ 2 / 2) ^ 2 * (2 / (Real.pi * ‖x‖ ^ 2) ^ 3)
              ≤ (Real.pi ^ 2 * ‖x‖ ^ 4 / 4) * (2 / (Real.pi * ‖x‖ ^ 2) ^ 3) := by gcongr
            _ = (1 / (2 * Real.pi)) * (1 / ‖x‖ ^ 2) := by field_simp; ring
            _ ≤ (2 / Real.pi) * (1 / ‖x‖ ^ 2) := by gcongr <;> linarith
            _ ≤ (2 / Real.pi) * (1 / ‖x‖ ^ 2) + 8 / Real.pi ^ 3 :=
              le_add_of_nonneg_right (by positivity)
        · calc Real.sin (Real.pi * ‖x‖ ^ 2 / 2) ^ 2 * (2 / (Real.pi * ‖x‖ ^ 2) ^ 3)
              ≤ 1 * (2 / (Real.pi * 1 ^ 2) ^ 3) := by gcongr
            _ = 2 / Real.pi ^ 3 := by ring
            _ ≤ 8 / Real.pi ^ 3 := by gcongr; norm_num
            _ ≤ (2 / Real.pi) * (1 / ‖x‖ ^ 2) + 8 / Real.pi ^ 3 :=
              le_add_of_nonneg_left (by positivity)
      have hcomb : Real.sin (Real.pi * ‖x‖ ^ 2 / 2) ^ 2 *
          (1 / (Real.pi * ‖x‖ ^ 2) + 2 / (Real.pi * ‖x‖ ^ 2) ^ 3) ≤
          (Real.pi + 2 / Real.pi + 8 / Real.pi ^ 3) * (‖x‖ ^ (-2 : ℝ) + 1) := by
        rw [mul_add]
        have hr_nonneg : 0 ≤ ‖x‖ ^ (-2 : ℝ) := Real.rpow_nonneg hr.le _
        have h1 : Real.pi + 8 / Real.pi ^ 3 ≤
            (Real.pi + 2 / Real.pi + 8 / Real.pi ^ 3) * 1 := by
          linarith [div_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos]
        have h2 : (2 / Real.pi) * ‖x‖ ^ (-2 : ℝ) ≤
            (Real.pi + 2 / Real.pi + 8 / Real.pi ^ 3) * ‖x‖ ^ (-2 : ℝ) := by
          gcongr
          linarith [Real.pi_pos, div_pos (by norm_num : (0 : ℝ) < 8) (pow_pos Real.pi_pos 3)]
        linarith
      refine hle_int.trans ?_
      calc c_x * (1 / (Real.pi * ‖x‖ ^ 2) + 2 / (Real.pi * ‖x‖ ^ 2) ^ 3)
          = 4 * M * (Real.sin (Real.pi * ‖x‖ ^ 2 / 2) ^ 2 *
              (1 / (Real.pi * ‖x‖ ^ 2) + 2 / (Real.pi * ‖x‖ ^ 2) ^ 3)) * ‖ψ x‖ := by
            simp only [c_x]; ring
        _ ≤ 4 * M * ((Real.pi + 2 / Real.pi + 8 / Real.pi ^ 3) * (‖x‖ ^ (-2 : ℝ) + 1)) *
            ‖ψ x‖ := by gcongr
        _ = 4 * M * (Real.pi + 2 / Real.pi + 8 / Real.pi ^ 3) * (‖x‖ ^ (-2 : ℝ) + 1) *
            ‖ψ x‖ := by ring
    refine ⟨?_, ?_⟩
    · filter_upwards [hae_ne] with x hx
      exact (hinner x hx).1
    · have hdom_x : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
          4 * M * (Real.pi + 2 / Real.pi + 8 / Real.pi ^ 3) *
            (‖x‖ ^ (-2 : ℝ) + 1) * ‖ψ x‖) volume := by
        have hrpow_sch : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
            ‖x‖ ^ (-2 : ℝ) * ‖ψ x‖) volume := by
          have hm : AEStronglyMeasurable
              (fun x : EuclideanSpace ℝ (Fin 4) ↦ ‖x‖ ^ (-2 : ℝ) * ‖ψ x‖) volume :=
            ((continuous_norm.measurable.pow_const _).mul
              ψ.continuous.measurable.norm).aestronglyMeasurable
          obtain ⟨M₀, _, hψ₀⟩ := ψ.decay 0 0
          have hψb : ∀ x : EuclideanSpace ℝ (Fin 4), ‖ψ x‖ ≤ M₀ := fun x ↦ by
            simpa [norm_iteratedFDeriv_zero] using hψ₀ x
          rw [← integrableOn_univ, ← Set.union_compl_self
            (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1), integrableOn_union]
          refine ⟨?_, ?_⟩
          · have hdim : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ) < -2 := by simp; norm_num
            refine ((TauCeti.integrableOn_norm_rpow_ball hdim).const_mul M₀).mono' hm.restrict ?_
            filter_upwards with x
            rw [Real.norm_of_nonneg (by positivity), mul_comm M₀]
            exact mul_le_mul_of_nonneg_left (hψb x) (by positivity)
          · refine ψ.integrable.norm.integrableOn.mono' hm.restrict ?_
            filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
            rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
            have hle1 : ‖x‖ ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
            rw [Real.norm_of_nonneg (by positivity)]
            exact (mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)).trans_eq (one_mul _)
        refine ((hrpow_sch.add ψ.integrable.norm).const_mul
          (4 * M * (Real.pi + 2 / Real.pi + 8 / Real.pi ^ 3))).congr
          (Filter.Eventually.of_forall fun x ↦ by dsimp only [Pi.add_apply]; ring)
      refine hdom_x.mono' hK_meas.norm.integral_prod_right' ?_
      filter_upwards [hae_ne] with x hx
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact (hinner x hx).2
  have houter_eq : ∀ t : ℝ, 0 < t →
      (∫ x : EuclideanSpace ℝ (Fin 4), K x t) =
        Complex.I * (E2C (-1 / (Complex.I * t)) *
          (gaussPairing ψ (Complex.I * t + 1) + gaussPairing ψ (Complex.I * t - 1) -
            2 * gaussPairing ψ (Complex.I * t))) := by
    intro t ht
    have hint_w : ∀ w : ℂ, 0 ≤ w.im → Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
        ψ y * Complex.exp (Real.pi * Complex.I * (‖y‖ ^ 2 : ℝ) * w)) volume := fun w hw ↦ by
      refine ψ.integrable.norm.mono' (by fun_prop) ?_
      filter_upwards with y; rw [norm_mul, norm_cexp_pi_I_mul_sq]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul, neg_nonpos]; positivity))
    have h1 := hint_w (Complex.I * t + 1) (by simpa using ht.le)
    have h2 := hint_w (Complex.I * t - 1) (by simpa using ht.le)
    have h3 := hint_w (Complex.I * t) (by simpa using ht.le)
    have h12 : Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
        ψ y * Complex.exp (Real.pi * Complex.I * (‖y‖ ^ 2 : ℝ) * (Complex.I * t + 1)) +
        ψ y * Complex.exp (Real.pi * Complex.I * (‖y‖ ^ 2 : ℝ) * (Complex.I * t - 1))) volume :=
      h1.add h2
    have h3' : Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
        2 * (ψ y * Complex.exp (Real.pi * Complex.I * (‖y‖ ^ 2 : ℝ) * (Complex.I * t)))) volume :=
      h3.const_mul 2
    rw [gaussPairing_def, gaussPairing_def, gaussPairing_def, ← integral_const_mul (2 : ℂ),
      ← integral_add h1 h2, ← integral_sub h12 h3', ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hexp_p : Complex.exp (Real.pi * Complex.I * (‖x‖ ^ 2 : ℝ) * (Complex.I * t + 1)) =
        Complex.exp (-Real.pi * (‖x‖ : ℂ) ^ 2 * t) *
          Complex.exp (Real.pi * Complex.I * (‖x‖ ^ 2 : ℝ)) := by
      rw [← Complex.exp_add]; congr 1
      calc Real.pi * Complex.I * (‖x‖ ^ 2 : ℝ) * (Complex.I * t + 1)
          = Real.pi * (Complex.I * Complex.I) * (‖x‖ : ℂ) ^ 2 * t +
            Real.pi * Complex.I * (‖x‖ ^ 2 : ℝ) := by push_cast; ring
        _ = -Real.pi * (‖x‖ : ℂ) ^ 2 * t + Real.pi * Complex.I * (‖x‖ ^ 2 : ℝ) := by
            rw [Complex.I_mul_I]; ring
    have hexp_m : Complex.exp (Real.pi * Complex.I * (‖x‖ ^ 2 : ℝ) * (Complex.I * t - 1)) =
        Complex.exp (-Real.pi * (‖x‖ : ℂ) ^ 2 * t) *
          Complex.exp (-(Real.pi * Complex.I * (‖x‖ ^ 2 : ℝ))) := by
      rw [← Complex.exp_add]; congr 1
      calc Real.pi * Complex.I * (‖x‖ ^ 2 : ℝ) * (Complex.I * t - 1)
          = Real.pi * (Complex.I * Complex.I) * (‖x‖ : ℂ) ^ 2 * t +
            -(Real.pi * Complex.I * (‖x‖ ^ 2 : ℝ)) := by push_cast; ring
        _ = -Real.pi * (‖x‖ : ℂ) ^ 2 * t + -(Real.pi * Complex.I * (‖x‖ ^ 2 : ℝ)) := by
            rw [Complex.I_mul_I]; ring
    have hexp_0 : Complex.exp (Real.pi * Complex.I * (‖x‖ ^ 2 : ℝ) * (Complex.I * t)) =
        Complex.exp (-Real.pi * (‖x‖ : ℂ) ^ 2 * t) := by
      congr 1
      calc Real.pi * Complex.I * (‖x‖ ^ 2 : ℝ) * (Complex.I * t)
          = Real.pi * (Complex.I * Complex.I) * (‖x‖ : ℂ) ^ 2 * t := by push_cast; ring
        _ = -Real.pi * (‖x‖ : ℂ) ^ 2 * t := by rw [Complex.I_mul_I]; ring
    dsimp only
    rw [hexp_p, hexp_m, hexp_0]
    have hsin := neg_four_sin_sq_eq ‖x‖
    simp only [K]
    linear_combination Complex.I * E2C (-1 / (Complex.I * t)) *
      Complex.exp (-Real.pi * (‖x‖ : ℂ) ^ 2 * t) * ψ x * hsin
  have houter_int : IntegrableOn (fun t : ℝ ↦ E2C (-1 / (Complex.I * t)) *
      (gaussPairing ψ (Complex.I * t + 1) + gaussPairing ψ (Complex.I * t - 1) -
        2 * gaussPairing ψ (Complex.I * t))) (Set.Ioi 0) := by
    have h1 := hprod_int.integral_prod_right
    have h2 : IntegrableOn (fun t : ℝ ↦ (-Complex.I) * (∫ x : EuclideanSpace ℝ (Fin 4), K x t))
        (Set.Ioi 0) := h1.const_mul (-Complex.I)
    refine h2.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [houter_eq t ht, ← mul_assoc, show (-Complex.I) * Complex.I = 1 by
      rw [neg_mul, Complex.I_mul_I, neg_neg], one_mul]
  refine ⟨houter_int, ?_⟩
  have hleft : bDist ψ = ∫ x : EuclideanSpace ℝ (Fin 4), ∫ t in Set.Ioi (0 : ℝ), K x t := by
    rw [bDist_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [bFun_def]
    have heq : (fun t : ℝ ↦ K x t) = fun t ↦
        (-4 * Complex.I * (Real.sin (Real.pi * ‖x‖ ^ 2 / 2) ^ 2 : ℂ) * ψ x) *
          minusIntegrand ‖x‖ t := by
      ext t; simp only [K, minusIntegrand_def]; ring
    rw [heq, integral_const_mul]; ring
  rw [hleft, MeasureTheory.integral_integral_swap hprod_int, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ houter_eq t ht

end Papers.arxiv_2208_14534
