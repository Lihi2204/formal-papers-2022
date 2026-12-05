module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manfred Marvin Marchione and Enzo Orsingher, "Pseudoprocesses related to higher-order equations
of vibrations of rods", arXiv:2212.06913 (v1), https://arxiv.org/abs/2212.06913. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator
public import Papers.arxiv_2212_06913.FresnelVariation

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Subordinated Fresnel Pseudoprocesses: Series and Weibull Expectation Representations

Formalizes the analytic representations of the subordinated symmetric fractional Fresnel
pseudoprocess $F_{2\alpha}(S_\theta(t))$ from Section 4 of Marchione and Orsingher
(`arXiv:2212.06913v1`):
- the characteristic function $\mathbb{E}[e^{\mathrm{i}\gamma S_\theta(t)}] =
  \exp(-t|\gamma|^\theta e^{-\mathrm{i}\frac{\pi\theta}{2}\mathrm{sgn}(\gamma)})$ of the
  $\theta$-stable subordinator (Section 4 Eq. (34)),
- the power series representation of the subordinated symmetric Fresnel pseudo-density for
  $\alpha > 1$, $\theta \in (0, 1)$, $\alpha\theta > 1$ (Section 4 Theorem 4), and
- its Weibull expectation representation in terms of amplified oscillations (Section 4 Theorem 5).

## Main declarations

- `Papers.arxiv_2212_06913.charFun_stableSubMeasure_two_mul`: characteristic function of the
  $\theta$-stable subordinator (Section 4 Eq. (34)).
- `Papers.arxiv_2212_06913.subordinatedSymmetricFresnelDensity`,
  `Papers.arxiv_2212_06913.subordinatedSymmetricFresnelDensity_def`,
  `Papers.arxiv_2212_06913.subordinatedSymmetricFresnelDensity_neg`,
  `Papers.arxiv_2212_06913.subordinatedSymmetricFresnelDensity_eq_tsum`: subordinated
  symmetric Fresnel pseudo-density and its power series expansion (Section 4 Theorem 4).
- `Papers.arxiv_2212_06913.subordinatedSymmetricFresnelDensity_eq_weibull_expectation`:
  Weibull expectation representation of the subordinated symmetric Fresnel pseudo-density
  (Section 4 Theorem 5).

## Source correspondence

* `MarchioneOrsingherManuscript.tex` (`arXiv:2212.06913v1`,
  compiled text before `\end{document}`):
  - Section 4, Eq. (34): `charFun_stableSubMeasure_two_mul`.
  - Section 4, Theorem 4 (`\label{finalsectionthm1thesis}`, Eq. (35)):
    `subordinatedSymmetricFresnelDensity`, `subordinatedSymmetricFresnelDensity_neg`,
    `subordinatedSymmetricFresnelDensity_eq_tsum`.
  - Section 4, Theorem 5 (`\label{frac_weibullthm}`, Eq. (37)):
    `subordinatedSymmetricFresnelDensity_eq_weibull_expectation`.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2212_06913

public section

/-! ### 1. Stable Subordinator Characteristic Function (Section 4 Eq. (34)) -/

/-- Characteristic function of the $\theta$-stable subordinator $S_\theta(t)$ for
$\theta \in (0, 1)$ and $t \ge 0$:
$$\mathbb{E}\!\left[e^{\mathrm{i}\gamma S_\theta(t)}\right] =
  \exp\!\left(-t |\gamma|^\theta e^{-\mathrm{i}\frac{\pi\theta}{2}\mathrm{sgn}(\gamma)}\right).$$ -/
theorem charFun_stableSubMeasure_two_mul
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {t : ℝ} (ht : 0 ≤ t) (γ : ℝ) :
    charFun (ProbabilityTheory.stableSubMeasure (2 * θ) t) γ =
      Complex.exp (-((t : ℂ) * ((|γ| ^ θ : ℝ) : ℂ) *
        Complex.exp (-((Real.pi * θ / 2 * Real.sign γ : ℝ) : ℂ) * Complex.I))) := by
  have h2θ0 : 0 < 2 * θ := by linarith
  have h2θ2 : 2 * θ < 2 := by linarith
  rw [ProbabilityTheory.charFun_stableSubMeasure_eq_exp h2θ0 h2θ2 ht γ]
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp [ProbabilityTheory.stableSubCharExp_zero h2θ0, Real.zero_rpow hθ0.ne']
  congr 1
  have hcexp :
      ProbabilityTheory.stableSubCharExp (2 * θ) γ =
        ((-(Real.cos (Real.pi * (2 * θ / 2) / 2) * |γ| ^ (2 * θ / 2)) : ℝ) : ℂ) +
          (((Real.sign γ * (Real.cos (Real.pi * (2 * θ / 2) / 2) * |γ| ^ (2 * θ / 2)) *
            Real.tan (Real.pi * (2 * θ / 2) / 2) : ℝ) : ℂ) * Complex.I) :=
    rfl
  rw [hcexp]
  have hhalf : 2 * θ / 2 = θ := by ring
  rw [hhalf]
  have hcos_ne : Real.cos (Real.pi * θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩).ne'
  have htan : Real.cos (Real.pi * θ / 2) * Real.tan (Real.pi * θ / 2) =
      Real.sin (Real.pi * θ / 2) := by
    rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos_ne]
  have hexp_sgn :
      Complex.exp (-((Real.pi * θ / 2 * Real.sign γ : ℝ) : ℂ) * Complex.I) =
        (Real.cos (Real.pi * θ / 2) : ℂ) -
          Complex.I * (Real.sign γ : ℂ) * (Real.sin (Real.pi * θ / 2) : ℂ) := by
    rcases lt_or_gt_of_ne hγ with hlt | hgt
    · rw [Real.sign_of_neg hlt]
      have harg : -((Real.pi * θ / 2 * (-1 : ℝ) : ℝ) : ℂ) * Complex.I =
          ((Real.pi * θ / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      push_cast; ring
    · rw [Real.sign_of_pos hgt]
      have harg : -((Real.pi * θ / 2 * (1 : ℝ) : ℝ) : ℂ) * Complex.I =
          ((-(Real.pi * θ / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
        Complex.ofReal_cos, Complex.ofReal_sin]
      push_cast; ring
  rw [hexp_sgn]
  have h1 :
      Real.sign γ * (Real.cos (Real.pi * θ / 2) * |γ| ^ θ) * Real.tan (Real.pi * θ / 2) =
        Real.sign γ * |γ| ^ θ * Real.sin (Real.pi * θ / 2) := by
    calc Real.sign γ * (Real.cos (Real.pi * θ / 2) * |γ| ^ θ) * Real.tan (Real.pi * θ / 2)
        = Real.sign γ * |γ| ^ θ * (Real.cos (Real.pi * θ / 2) * Real.tan (Real.pi * θ / 2)) := by
          ring
      _ = Real.sign γ * |γ| ^ θ * Real.sin (Real.pi * θ / 2) := by rw [htan]
  rw [h1]
  push_cast
  ring

/-! ### 2. Subordinated Symmetric Fresnel Pseudo-Density & Power Series (Theorem 4) -/

/-- Pseudo-density of the symmetric fractional Fresnel pseudoprocess $F_{2\alpha}$ subordinated
by an independent $\theta$-stable subordinator $S_\theta(t)$:
$$p_{2\alpha, \theta}(x, t) = \int_0^{+\infty} u_{2\alpha}(x, s)\,h_\theta(s, t)\,\mathrm{d}s.$$ -/
noncomputable def subordinatedSymmetricFresnelDensity (α θ t x : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ),
    symmetricFractionalAiryKernel α x s * ProbabilityTheory.stableSubDensity (2 * θ) t s

/-- Definitional unfolding of `subordinatedSymmetricFresnelDensity`. -/
theorem subordinatedSymmetricFresnelDensity_def (α θ t x : ℝ) :
    subordinatedSymmetricFresnelDensity α θ t x =
      ∫ s in Ioi (0 : ℝ),
        symmetricFractionalAiryKernel α x s * ProbabilityTheory.stableSubDensity (2 * θ) t s := by
  unfold subordinatedSymmetricFresnelDensity
  rfl

/-- Spatial symmetry of `subordinatedSymmetricFresnelDensity`: $p_{2\alpha, \theta}(-x, t) =
p_{2\alpha, \theta}(x, t)$. -/
theorem subordinatedSymmetricFresnelDensity_neg (α θ t x : ℝ) :
    subordinatedSymmetricFresnelDensity α θ t (-x) =
      subordinatedSymmetricFresnelDensity α θ t x := by
  simp only [subordinatedSymmetricFresnelDensity_def, symmetricFractionalAiryKernel_neg]

private lemma gamma_add_le_rpow_mul_gamma_local {y δ : ℝ} (hy : 0 < y) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Real.Gamma (y + δ) ≤ y ^ δ * Real.Gamma y := by
  have hy1 : 0 < y + 1 := by linarith
  have hyδ : 0 < y + δ := by linarith
  have hconv := Real.convexOn_log_Gamma.2 hy hy1 (sub_nonneg.mpr hδ1) hδ0 (sub_add_cancel 1 δ)
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  have hlin : (1 - δ) * y + δ * (y + 1) = y + δ := by ring
  rw [hlin, Real.Gamma_add_one hy.ne', Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne'] at hconv
  have hlog : Real.log (Real.Gamma (y + δ)) ≤ Real.log (y ^ δ * Real.Gamma y) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hy δ).ne' (Real.Gamma_pos_of_pos hy).ne',
      Real.log_rpow hy]
    linarith
  exact (Real.log_le_log_iff (Real.Gamma_pos_of_pos hyδ)
    (mul_pos (Real.rpow_pos_of_pos hy δ) (Real.Gamma_pos_of_pos hy))).mp hlog

private lemma summable_rpow_div_factorial_mul_gamma_local {β C : ℝ} (hβ : 1 < β) (hC : 0 ≤ C) :
    Summable fun m : ℕ ↦ (C ^ m / (m.factorial : ℝ)) * Real.Gamma (((m : ℝ) + 1) / β) := by
  rcases hC.eq_or_lt with rfl | hC_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
    simp only [Finset.mem_singleton] at hm
    simp [zero_pow hm]
  · have hβ_pos : 0 < β := by linarith
    have hpos (m : ℕ) : 0 < (C ^ m / (m.factorial : ℝ)) * Real.Gamma (((m : ℝ) + 1) / β) :=
      mul_pos (div_pos (pow_pos hC_pos m) (Nat.cast_pos.mpr (Nat.factorial_pos m)))
        (Real.Gamma_pos_of_pos (by positivity))
    refine summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one
      (Eventually.of_forall fun m ↦ (hpos m).ne') ?_
    refine squeeze_zero
      (f := fun m : ℕ ↦
        ‖(C ^ (m + 1) / ((m + 1).factorial : ℝ)) * Real.Gamma ((((m + 1 : ℕ) : ℝ) + 1) / β)‖ /
          ‖(C ^ m / (m.factorial : ℝ)) * Real.Gamma (((m : ℝ) + 1) / β)‖)
      (g := fun m : ℕ ↦ (C / β ^ (1 / β)) * ((m : ℝ) + 1) ^ (1 / β - 1))
      (fun m ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) (fun m ↦ ?_) ?_
    · have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hy : (0 : ℝ) < ((m : ℝ) + 1) / β := div_pos hm1 hβ_pos
      have hwend := gamma_add_le_rpow_mul_gamma_local hy (by positivity)
        ((div_le_one hβ_pos).mpr hβ.le)
      have harg : ((m : ℝ) + 1) / β + 1 / β = (((m + 1 : ℕ) : ℝ) + 1) / β := by
        push_cast; ring
      rw [harg] at hwend
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hpos (m + 1)), abs_of_pos (hpos m)]
      have hrat :
          ((C ^ (m + 1) / ((m + 1).factorial : ℝ)) * Real.Gamma ((((m + 1 : ℕ) : ℝ) + 1) / β)) /
            ((C ^ m / (m.factorial : ℝ)) * Real.Gamma (((m : ℝ) + 1) / β)) =
          (C / ((m : ℝ) + 1)) *
            (Real.Gamma ((((m + 1 : ℕ) : ℝ) + 1) / β) / Real.Gamma (((m : ℝ) + 1) / β)) := by
        rw [pow_succ, Nat.factorial_succ]
        push_cast
        have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hG : Real.Gamma (((m : ℝ) + 1) / β) ≠ 0 := (Real.Gamma_pos_of_pos hy).ne'
        field_simp [hfac, hm1.ne', hG]
      rw [hrat]
      calc (C / ((m : ℝ) + 1)) *
            (Real.Gamma ((((m + 1 : ℕ) : ℝ) + 1) / β) / Real.Gamma (((m : ℝ) + 1) / β))
          ≤ (C / ((m : ℝ) + 1)) * (((m : ℝ) + 1) / β) ^ (1 / β) := by
            gcongr
            exact (div_le_iff₀ (Real.Gamma_pos_of_pos hy)).mpr hwend
        _ = (C / β ^ (1 / β)) * ((m : ℝ) + 1) ^ (1 / β - 1) := by
            rw [Real.div_rpow hm1.le hβ_pos.le, Real.rpow_sub hm1, Real.rpow_one]
            ring
    · have hexp : 1 / β - 1 < 0 := sub_neg.mpr ((div_lt_one hβ_pos).mpr hβ)
      have hadd : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have ht := (tendsto_rpow_neg_atTop (neg_pos.mpr hexp)).comp hadd
      simpa [sub_eq_add_neg, add_comm] using ht.const_mul (C / β ^ (1 / β))

private lemma gamma_mul_rpow_neg_eq_laplace {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Real.Gamma r * s ^ (-r) = ∫ u in Ioi (0 : ℝ), u ^ (r - 1) * Real.exp (-(s * u)) := by
  have hgam_eq : Real.Gamma r = ∫ v in Ioi (0 : ℝ), Real.exp (-v) * v ^ (r - 1) :=
    Real.Gamma_eq_integral hr
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi (fun v : ℝ ↦ Real.exp (-v) * v ^ (r - 1))
    0 hs
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hrew : (∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * (s * u) ^ (r - 1)) =
      s ^ (r - 1) * ∫ u in Ioi (0 : ℝ), u ^ (r - 1) * Real.exp (-(s * u)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [Real.mul_rpow hs.le (le_of_lt hu)]
    ring
  rw [hrew] at hcomp
  have hcomp' : (∫ v in Ioi (0 : ℝ), Real.exp (-v) * v ^ (r - 1)) =
      s * (s ^ (r - 1) * ∫ u in Ioi (0 : ℝ), u ^ (r - 1) * Real.exp (-(s * u))) := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  calc Real.Gamma r * s ^ (-r)
      = (s ^ (r - 1) * ∫ u in Ioi (0 : ℝ), u ^ (r - 1) * Real.exp (-(s * u))) *
          (s * s ^ (-r)) := by rw [hgam_eq, hcomp']; ring
    _ = (s ^ (r - 1) * s ^ (1 - r)) *
          ∫ u in Ioi (0 : ℝ), u ^ (r - 1) * Real.exp (-(s * u)) := by
        have h1 : s * s ^ (-r) = s ^ (1 - r) := by
          calc s * s ^ (-r) = s ^ (1 : ℝ) * s ^ (-r) := by rw [Real.rpow_one]
            _ = s ^ (1 - r) := by rw [← Real.rpow_add hs, ← sub_eq_add_neg]
        rw [h1]; ring
    _ = ∫ u in Ioi (0 : ℝ), u ^ (r - 1) * Real.exp (-(s * u)) := by
        rw [← Real.rpow_add hs, show r - 1 + (1 - r) = 0 by ring, Real.rpow_zero, one_mul]

private lemma gamma_mul_integral_rpow_neg_stableSubDensity
    {θ t r : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ht : 0 < t) (hr : 0 < r) :
    Real.Gamma r *
      (∫ s in Ioi (0 : ℝ), s ^ (-r) * ProbabilityTheory.stableSubDensity (2 * θ) t s) =
      θ⁻¹ * Real.Gamma (r / θ) * t ^ (-(r / θ)) := by
  have h2θ0 : 0 < 2 * θ := by linarith
  have h2θ2 : 2 * θ < 2 := by linarith
  have hhalf : 2 * θ / 2 = θ := by ring
  have h_s_int : IntegrableOn
      (fun s : ℝ ↦ s ^ (-r) * ProbabilityTheory.stableSubDensity (2 * θ) t s) (Ioi 0) volume :=
    ProbabilityTheory.integrableOn_rpow_neg_mul_stableSubDensity h2θ0 h2θ2 ht hr
  have h_s_nonneg : 0 ≤ᶠ[ae (volume.restrict (Ioi 0))]
      fun s : ℝ ↦ s ^ (-r) * ProbabilityTheory.stableSubDensity (2 * θ) t s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact mul_nonneg (Real.rpow_nonneg hs.le _) (ProbabilityTheory.stableSubDensity_nonneg _ _ _)
  have h_eval_u :
      (∫ u in Ioi (0 : ℝ), u ^ (r - 1) * Real.exp (-(t * u ^ θ))) =
        θ⁻¹ * Real.Gamma (r / θ) * t ^ (-(r / θ)) := by
    have hcomp := MeasureTheory.integral_comp_rpow_Ioi
      (fun y : ℝ ↦ y ^ (r / θ - 1) * Real.exp (-(t * y))) hθ0.ne'
    have hcongr :
        (∫ u in Ioi (0 : ℝ),
            (|θ| * u ^ (θ - 1)) • ((u ^ θ) ^ (r / θ - 1) * Real.exp (-(t * u ^ θ)))) =
          θ * ∫ u in Ioi (0 : ℝ), u ^ (r - 1) * Real.exp (-(t * u ^ θ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      rw [smul_eq_mul, abs_of_pos hθ0, ← Real.rpow_mul hu.le,
        show θ * (r / θ - 1) = r - θ by field_simp [hθ0.ne']]
      calc θ * u ^ (θ - 1) * (u ^ (r - θ) * Real.exp (-(t * u ^ θ)))
          = θ * ((u ^ (θ - 1) * u ^ (r - θ)) * Real.exp (-(t * u ^ θ))) := by ring
        _ = θ * (u ^ (r - 1) * Real.exp (-(t * u ^ θ))) := by
            rw [← Real.rpow_add hu, show θ - 1 + (r - θ) = r - 1 by ring]
    rw [hcongr, ← gamma_mul_rpow_neg_eq_laplace (div_pos hr hθ0) ht] at hcomp
    rw [mul_assoc, ← hcomp, inv_mul_cancel_left₀ hθ0.ne']
  have h_u_int :
      IntegrableOn (fun u : ℝ ↦ u ^ (r - 1) * Real.exp (-(t * u ^ θ))) (Ioi 0) volume := by
    by_contra hnot
    rw [integral_undef hnot] at h_eval_u
    exact (by positivity : 0 < θ⁻¹ * Real.Gamma (r / θ) * t ^ (-(r / θ))).ne' h_eval_u.symm
  have h_u_nonneg : 0 ≤ᶠ[ae (volume.restrict (Ioi 0))]
      fun u : ℝ ↦ u ^ (r - 1) * Real.exp (-(t * u ^ θ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le
  have h_inner_eq : ∀ s : ℝ, 0 < s →
      ENNReal.ofReal (Real.Gamma r * s ^ (-r) * ProbabilityTheory.stableSubDensity (2 * θ) t s) =
        ∫⁻ u in Ioi (0 : ℝ),
          ENNReal.ofReal (u ^ (r - 1) * Real.exp (-(s * u)) *
            ProbabilityTheory.stableSubDensity (2 * θ) t s) := by
    intro s hs
    have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (r - 1) * Real.exp (-(s * u))) (Ioi 0) volume := by
      have heval := gamma_mul_rpow_neg_eq_laplace hr hs
      by_contra hnot
      rw [integral_undef hnot] at heval
      exact (by positivity : 0 < Real.Gamma r * s ^ (-r)).ne' heval
    have hnn_u : 0 ≤ᶠ[ae (volume.restrict (Ioi 0))]
        fun u : ℝ ↦ u ^ (r - 1) * Real.exp (-(s * u)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      exact mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le
    rw [gamma_mul_rpow_neg_eq_laplace hr hs,
      ENNReal.ofReal_mul (integral_nonneg_of_ae hnn_u),
      ofReal_integral_eq_lintegral_ofReal hint_u hnn_u,
      ← lintegral_mul_const'' _ hint_u.aemeasurable.ennreal_ofReal]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le)]
  have h_outer_eq : ∀ u : ℝ, 0 < u →
      (∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (u ^ (r - 1) * Real.exp (-(s * u)) *
            ProbabilityTheory.stableSubDensity (2 * θ) t s)) =
        ENNReal.ofReal (u ^ (r - 1) * Real.exp (-(t * u ^ θ))) := by
    intro u hu
    have hm_s : AEStronglyMeasurable
        (fun s : ℝ ↦ Real.exp (-(u * s)) * ProbabilityTheory.stableSubDensity (2 * θ) t s)
        (volume.restrict (Ioi 0)) := by
      have hm1 : Measurable fun s : ℝ ↦ Real.exp (-(u * s)) :=
        Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg
      exact (hm1.mul (ProbabilityTheory.measurable_stableSubDensity (2 * θ) t)).aestronglyMeasurable
    have hint_s : IntegrableOn
        (fun s : ℝ ↦ Real.exp (-(u * s)) * ProbabilityTheory.stableSubDensity (2 * θ) t s)
        (Ioi 0) volume := by
      refine (ProbabilityTheory.integrableOn_stableSubDensity (2 * θ) t).mono' hm_s ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (ProbabilityTheory.stableSubDensity_nonneg _ _ _))]
      exact mul_le_of_le_one_left (ProbabilityTheory.stableSubDensity_nonneg _ _ _)
        (Real.exp_le_one_iff.mpr (by nlinarith))
    have hnn_s : 0 ≤ᶠ[ae (volume.restrict (Ioi 0))]
        fun s : ℝ ↦ Real.exp (-(u * s)) * ProbabilityTheory.stableSubDensity (2 * θ) t s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      exact mul_nonneg (Real.exp_pos _).le (ProbabilityTheory.stableSubDensity_nonneg _ _ _)
    have hlap := ProbabilityTheory.laplace_stableSubDensity h2θ0 h2θ2 ht hu.le
    rw [hhalf] at hlap
    have hcongr :
        (∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (u ^ (r - 1) * Real.exp (-(s * u)) *
              ProbabilityTheory.stableSubDensity (2 * θ) t s)) =
          ENNReal.ofReal (u ^ (r - 1)) *
            ∫⁻ s in Ioi (0 : ℝ),
              ENNReal.ofReal (Real.exp (-(u * s)) *
                ProbabilityTheory.stableSubDensity (2 * θ) t s) := by
      rw [← lintegral_const_mul'' _ hint_s.aemeasurable.ennreal_ofReal]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
      congr 1; ring
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_s hnn_s, hlap,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
  have hmeas_prod :
      AEMeasurable
        (fun q : ℝ × ℝ ↦
          ENNReal.ofReal (q.2 ^ (r - 1) * Real.exp (-(q.1 * q.2)) *
            ProbabilityTheory.stableSubDensity (2 * θ) t q.1))
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have m1 : Measurable fun q : ℝ × ℝ ↦ q.2 ^ (r - 1) :=
      (measurable_id.pow_const (r - 1)).comp measurable_snd
    have m2 : Measurable fun q : ℝ × ℝ ↦ Real.exp (-(q.1 * q.2)) :=
      Real.continuous_exp.measurable.comp (measurable_fst.mul measurable_snd).neg
    have m3 : Measurable fun q : ℝ × ℝ ↦ ProbabilityTheory.stableSubDensity (2 * θ) t q.1 :=
      (ProbabilityTheory.measurable_stableSubDensity (2 * θ) t).comp measurable_fst
    exact ((m1.mul m2).mul m3).ennreal_ofReal.aemeasurable
  have htonelli :
      ENNReal.ofReal (Real.Gamma r *
          ∫ s in Ioi (0 : ℝ), s ^ (-r) * ProbabilityTheory.stableSubDensity (2 * θ) t s) =
        ENNReal.ofReal (∫ u in Ioi (0 : ℝ), u ^ (r - 1) * Real.exp (-(t * u ^ θ))) := by
    rw [ENNReal.ofReal_mul (Real.Gamma_pos_of_pos hr).le,
      ofReal_integral_eq_lintegral_ofReal h_s_int h_s_nonneg,
      ← lintegral_const_mul'' _ h_s_int.aemeasurable.ennreal_ofReal,
      ofReal_integral_eq_lintegral_ofReal h_u_int h_u_nonneg]
    have hL :
        (∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (Real.Gamma r) *
              ENNReal.ofReal (s ^ (-r) * ProbabilityTheory.stableSubDensity (2 * θ) t s)) =
          ∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
            ENNReal.ofReal (u ^ (r - 1) * Real.exp (-(s * u)) *
              ProbabilityTheory.stableSubDensity (2 * θ) t s) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      rw [← ENNReal.ofReal_mul (Real.Gamma_pos_of_pos hr).le, ← mul_assoc, h_inner_eq s hs]
    have hR :
        (∫⁻ u in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (u ^ (r - 1) * Real.exp (-(s * u)) *
              ProbabilityTheory.stableSubDensity (2 * θ) t s)) =
          ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (r - 1) * Real.exp (-(t * u ^ θ))) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      exact h_outer_eq u hu
    rw [hL, MeasureTheory.lintegral_lintegral_swap hmeas_prod, hR]
  have h_lhs_nn : 0 ≤ Real.Gamma r *
      ∫ s in Ioi (0 : ℝ), s ^ (-r) * ProbabilityTheory.stableSubDensity (2 * θ) t s :=
    mul_nonneg (Real.Gamma_pos_of_pos hr).le (integral_nonneg_of_ae h_s_nonneg)
  have h_rhs_nn : 0 ≤ θ⁻¹ * Real.Gamma (r / θ) * t ^ (-(r / θ)) :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hθ0.le)
      (Real.Gamma_pos_of_pos (div_pos hr hθ0)).le) (Real.rpow_nonneg ht.le _)
  rw [h_eval_u] at htonelli
  exact (ENNReal.ofReal_eq_ofReal_iff h_lhs_nn h_rhs_nn).mp htonelli

/-- Power series representation of the subordinated symmetric Fresnel pseudo-density for
$\alpha > 1$, $\theta \in (0, 1)$ with $\alpha \theta > 1$, $t > 0$, and $x \in \mathbb{R}$:
$$\mathbb{P}\!\left(F_{2\alpha}(S_\theta(t)) \in \mathrm{d}x\right)/\mathrm{d}x =
  \frac{1}{\alpha \theta \pi t^{\frac{1}{\alpha\theta}}}
  \sum_{k=0}^\infty \left(\frac{x}{t^{\frac{1}{\alpha\theta}}}\right)^{2k}
  \frac{\Gamma\!\left(\frac{2k+1}{\alpha\theta}\right)}{(2k)!}
  \sin\!\left(\pi\frac{(2k+1)(\alpha+1)}{2\alpha}\right).$$ -/
theorem subordinatedSymmetricFresnelDensity_eq_tsum
    {α θ t : ℝ} (hα : 1 < α) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hαθ : 1 < α * θ)
    (ht : 0 < t) (x : ℝ) :
    subordinatedSymmetricFresnelDensity α θ t x =
      (α * θ * Real.pi * t ^ (1 / (α * θ)))⁻¹ *
        ∑' k : ℕ,
          (x / t ^ (1 / (α * θ))) ^ (2 * k) *
            (Real.Gamma ((2 * (k : ℝ) + 1) / (α * θ)) / ((2 * k).factorial : ℝ)) *
            Real.sin (Real.pi * ((2 * (k : ℝ) + 1) * (α + 1)) / (2 * α)) := by
  have hα_pos : 0 < α := by linarith
  have hαθ_pos : 0 < α * θ := by linarith
  let r : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + 1) / α
  let c : ℕ → ℝ := fun k ↦
    (α * Real.pi)⁻¹ * (x ^ (2 * k) / ((2 * k).factorial : ℝ)) *
      Real.sin (Real.pi * ((2 * (k : ℝ) + 1) * (α + 1)) / (2 * α))
  let F : ℕ → ℝ → ℝ := fun k s ↦
    c k * Real.Gamma (r k) * s ^ (-r k) * ProbabilityTheory.stableSubDensity (2 * θ) t s
  have hterm_eq : ∀ k : ℕ, ∀ s : ℝ, 0 < s →
      (α * Real.pi * s ^ (1 / α))⁻¹ *
        ((x / s ^ (1 / α)) ^ (2 * k) *
          (Real.Gamma ((2 * (k : ℝ) + 1) / α) / ((2 * k).factorial : ℝ)) *
          Real.sin (Real.pi * ((2 * (k : ℝ) + 1) * (α + 1)) / (2 * α))) *
        ProbabilityTheory.stableSubDensity (2 * θ) t s = F k s := by
    intro k s hs
    have hs_rpow : (s ^ (1 / α))⁻¹ * ((s ^ (1 / α))⁻¹) ^ (2 * k) = s ^ (-r k) := by
      have h1 : (s ^ (1 / α))⁻¹ = s ^ (-(1 / α)) := (Real.rpow_neg hs.le _).symm
      rw [h1, ← Real.rpow_natCast (s ^ (-(1 / α))) (2 * k), ← Real.rpow_mul hs.le,
        ← Real.rpow_add hs]
      congr 1
      dsimp [r]; push_cast; field_simp [hα_pos.ne']; ring
    dsimp [F, c, r]
    rw [div_pow, div_eq_mul_inv (x ^ (2 * k))]
    calc (α * Real.pi * s ^ (1 / α))⁻¹ *
          ((x ^ (2 * k) * ((s ^ (1 / α)) ^ (2 * k))⁻¹) *
            (Real.Gamma ((2 * (k : ℝ) + 1) / α) / ((2 * k).factorial : ℝ)) *
            Real.sin (Real.pi * ((2 * (k : ℝ) + 1) * (α + 1)) / (2 * α))) *
          ProbabilityTheory.stableSubDensity (2 * θ) t s
        = (α * Real.pi)⁻¹ * (x ^ (2 * k) / ((2 * k).factorial : ℝ)) *
            Real.sin (Real.pi * ((2 * (k : ℝ) + 1) * (α + 1)) / (2 * α)) *
            Real.Gamma ((2 * (k : ℝ) + 1) / α) *
            ((s ^ (1 / α))⁻¹ * ((s ^ (1 / α))⁻¹) ^ (2 * k)) *
            ProbabilityTheory.stableSubDensity (2 * θ) t s := by
          rw [mul_inv, mul_inv, inv_pow]; ring
      _ = _ := by rw [hs_rpow]
  have h2θ0 : 0 < 2 * θ := by linarith
  have h2θ2 : 2 * θ < 2 := by linarith
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioi 0) volume := by
    intro k
    have hr_pos : 0 < r k := by dsimp [r]; positivity
    exact IntegrableOn.congr_fun
      ((ProbabilityTheory.integrableOn_rpow_neg_mul_stableSubDensity h2θ0 h2θ2 ht hr_pos).const_mul
        (c k * Real.Gamma (r k)))
      (fun s _ ↦ by dsimp [F]; ring) measurableSet_Ioi
  have hF_int_eval : ∀ k : ℕ,
      (∫ s in Ioi (0 : ℝ), F k s) =
        (α * θ * Real.pi * t ^ (1 / (α * θ)))⁻¹ *
          ((x / t ^ (1 / (α * θ))) ^ (2 * k) *
            (Real.Gamma ((2 * (k : ℝ) + 1) / (α * θ)) / ((2 * k).factorial : ℝ)) *
            Real.sin (Real.pi * ((2 * (k : ℝ) + 1) * (α + 1)) / (2 * α))) := by
    intro k
    have hr_pos : 0 < r k := by dsimp [r]; positivity
    have hgam := gamma_mul_integral_rpow_neg_stableSubDensity hθ0 hθ1 ht hr_pos
    have hr_div : r k / θ = (2 * (k : ℝ) + 1) / (α * θ) := by dsimp [r]; rw [div_div]
    rw [hr_div] at hgam
    have ht_split : t ^ (-((2 * (k : ℝ) + 1) / (α * θ))) =
        (t ^ (1 / (α * θ)))⁻¹ * ((t ^ (1 / (α * θ)))⁻¹) ^ (2 * k) := by
      have h1 : (t ^ (1 / (α * θ)))⁻¹ = t ^ (-(1 / (α * θ))) := (Real.rpow_neg ht.le _).symm
      rw [h1, ← Real.rpow_natCast (t ^ (-(1 / (α * θ)))) (2 * k), ← Real.rpow_mul ht.le,
        ← Real.rpow_add ht]
      congr 1; push_cast; field_simp [hαθ_pos.ne']; ring
    have hint_rew : (∫ s in Ioi (0 : ℝ), F k s) =
        c k * (Real.Gamma (r k) *
          ∫ s in Ioi (0 : ℝ), s ^ (-r k) * ProbabilityTheory.stableSubDensity (2 * θ) t s) := by
      have hcongr : EqOn (F k) (fun s : ℝ ↦ (c k * Real.Gamma (r k)) *
          (s ^ (-r k) * ProbabilityTheory.stableSubDensity (2 * θ) t s)) (Ioi 0) :=
        fun s _ ↦ by dsimp [F]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, mul_assoc]
    rw [hint_rew, hgam, ht_split]
    dsimp [c]
    rw [div_pow, div_eq_mul_inv (x ^ (2 * k)), inv_pow, mul_inv, mul_inv, mul_inv]
    ring
  have hF_norm_sum : Summable (fun k : ℕ ↦ ∫ s in Ioi (0 : ℝ), ‖F k s‖) := by
    let B : ℕ → ℝ := fun k ↦
      (α * θ * Real.pi * t ^ (1 / (α * θ)))⁻¹ *
        ((|x| / t ^ (1 / (α * θ))) ^ (2 * k) *
          (Real.Gamma ((2 * (k : ℝ) + 1) / (α * θ)) / ((2 * k).factorial : ℝ)))
    have hB_sum : Summable B := by
      have h0 := ((summable_rpow_div_factorial_mul_gamma_local hαθ
        (div_nonneg (abs_nonneg x) (Real.rpow_nonneg ht.le (1 / (α * θ))))).comp_injective
        (mul_right_injective₀ (by norm_num : 2 ≠ 0))).mul_left
        (α * θ * Real.pi * t ^ (1 / (α * θ)))⁻¹
      refine h0.congr fun k ↦ ?_
      dsimp only [B, Function.comp_apply]
      push_cast; ring
    refine Summable.of_nonneg_of_le
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hB_sum
    have hr_pos : 0 < r k := by dsimp [r]; positivity
    have hnorm_eq :
        (∫ s in Ioi (0 : ℝ), ‖F k s‖) =
          |c k| * (Real.Gamma (r k) *
            ∫ s in Ioi (0 : ℝ), s ^ (-r k) * ProbabilityTheory.stableSubDensity (2 * θ) t s) := by
      have hcongr : EqOn (fun s ↦ ‖F k s‖)
          (fun s ↦ (|c k| * Real.Gamma (r k)) *
            (s ^ (-r k) * ProbabilityTheory.stableSubDensity (2 * θ) t s)) (Ioi 0) := by
        intro s (hs : 0 < s)
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (Real.Gamma_pos_of_pos hr_pos),
          abs_of_pos (Real.rpow_pos_of_pos hs _),
          abs_of_nonneg (ProbabilityTheory.stableSubDensity_nonneg _ _ _)]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, mul_assoc]
    have hgam := gamma_mul_integral_rpow_neg_stableSubDensity hθ0 hθ1 ht hr_pos
    have hr_div : r k / θ = (2 * (k : ℝ) + 1) / (α * θ) := by dsimp [r]; rw [div_div]
    rw [hr_div] at hgam
    have ht_split : t ^ (-((2 * (k : ℝ) + 1) / (α * θ))) =
        (t ^ (1 / (α * θ)))⁻¹ * ((t ^ (1 / (α * θ)))⁻¹) ^ (2 * k) := by
      have h1 : (t ^ (1 / (α * θ)))⁻¹ = t ^ (-(1 / (α * θ))) := (Real.rpow_neg ht.le _).symm
      rw [h1, ← Real.rpow_natCast (t ^ (-(1 / (α * θ)))) (2 * k), ← Real.rpow_mul ht.le,
        ← Real.rpow_add ht]
      congr 1; push_cast; field_simp [hαθ_pos.ne']; ring
    have hc_le : |c k| ≤ (α * Real.pi)⁻¹ * (|x| ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
      dsimp [c]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (α * Real.pi)⁻¹),
        abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2 * k).factorial)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    rw [hnorm_eq, hgam]
    calc |c k| * (θ⁻¹ * Real.Gamma ((2 * (k : ℝ) + 1) / (α * θ)) *
          t ^ (-((2 * (k : ℝ) + 1) / (α * θ))))
        ≤ ((α * Real.pi)⁻¹ * (|x| ^ (2 * k) / ((2 * k).factorial : ℝ))) *
            (θ⁻¹ * Real.Gamma ((2 * (k : ℝ) + 1) / (α * θ)) *
              t ^ (-((2 * (k : ℝ) + 1) / (α * θ)))) :=
          mul_le_mul_of_nonneg_right hc_le (by positivity)
      _ = B k := by
          dsimp [B]
          rw [ht_split, div_pow, div_eq_mul_inv (|x| ^ (2 * k)), inv_pow, mul_inv, mul_inv, mul_inv]
          ring
  have hsum_swap := integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  have hptwise : EqOn
      (fun s : ℝ ↦ symmetricFractionalAiryKernel α x s *
        ProbabilityTheory.stableSubDensity (2 * θ) t s)
      (fun s : ℝ ↦ ∑' k : ℕ, F k s) (Ioi 0) := by
    intro s (hs : 0 < s)
    dsimp only
    rw [symmetricFractionalAiryKernel_eq_tsum hα hs x, ← tsum_mul_left, ← tsum_mul_right]
    exact tsum_congr fun k ↦ hterm_eq k s hs
  rw [subordinatedSymmetricFresnelDensity_def, setIntegral_congr_fun measurableSet_Ioi hptwise,
    ← hsum_swap, ← tsum_mul_left]
  exact tsum_congr hF_int_eval

/-! ### 3. Subordinated Weibull Expectation Representation (Theorem 5) -/

/-- Weibull expectation representation of the subordinated symmetric Fresnel pseudo-density for
$\alpha > 1$, $\theta \in (0, 1)$ with $\alpha \theta > 1$, $t > 0$, and $x \ne 0$:
$$\mathbb{P}\!\left(F_{2\alpha}(S_\theta(t)) \in \mathrm{d}x\right)/\mathrm{d}x =
  \frac{1}{\pi x} \mathbb{E}\!\left[
    \sin\!\left(\cos\!\left(\frac{\pi}{2\alpha}\right) x G_{\alpha\theta}(1/t)\right)
    \cosh\!\left(\sin\!\left(\frac{\pi}{2\alpha}\right) x G_{\alpha\theta}(1/t)\right)\right].$$ -/
theorem subordinatedSymmetricFresnelDensity_eq_weibull_expectation
    {α θ t x : ℝ} (hα : 1 < α) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hαθ : 1 < α * θ)
    (ht : 0 < t) (hx : x ≠ 0) :
    subordinatedSymmetricFresnelDensity α θ t x =
      (Real.pi * x)⁻¹ *
        ∫ y : ℝ,
          Real.sin (Real.cos (Real.pi / (2 * α)) * x * y) *
            Real.cosh (Real.sin (Real.pi / (2 * α)) * x * y)
          ∂(weibullRateMeasure (α * θ) t) := by
  have hα_pos : 0 < α := by linarith
  have hαθ_pos : 0 < α * θ := by linarith
  let β : ℝ := α * θ
  let μ : Measure ℝ := weibullRateMeasure β t
  let w : ℂ := Complex.exp (((Real.pi * (α + 1) / (2 * α) : ℝ) : ℂ) * Complex.I)
  let wx : ℂ := (x : ℂ) * w
  have hw_eq : w = ((-Real.sin (Real.pi / (2 * α)) : ℝ) : ℂ) +
      ((Real.cos (Real.pi / (2 * α)) : ℝ) : ℂ) * Complex.I := by
    dsimp [w]
    have h1 : (((Real.pi * (α + 1) / (2 * α) : ℝ) : ℂ) * Complex.I) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + ((Real.pi / (2 * α) : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [hα_pos.ne']
    rw [h1, Complex.exp_add, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hwx_norm : ‖wx‖ = |x| := by
    dsimp [wx, w]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
  let F : ℕ → ℝ → ℝ := fun m y ↦
    ((1 / 2 : ℝ) * (((wx ^ m - (-wx) ^ m) / (m.factorial : ℂ)).im)) * y ^ m
  have hptwise : ∀ y : ℝ,
      Real.sin (Real.cos (Real.pi / (2 * α)) * x * y) *
        Real.cosh (Real.sin (Real.pi / (2 * α)) * x * y) =
      ∑' m : ℕ, F m y := by
    intro y
    have hexp_pos :
        (Complex.exp (wx * (y : ℂ))).im =
          Real.sin (Real.cos (Real.pi / (2 * α)) * x * y) *
            Real.exp (-(Real.sin (Real.pi / (2 * α)) * x * y)) := by
      have harg : wx * (y : ℂ) =
          ((-(Real.sin (Real.pi / (2 * α)) * x * y) : ℝ) : ℂ) +
            ((Real.cos (Real.pi / (2 * α)) * x * y : ℝ) : ℂ) * Complex.I := by
        dsimp [wx]; rw [hw_eq]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_mul, zero_add,
        mul_one]
      ring
    have hexp_neg :
        (Complex.exp ((-wx) * (y : ℂ))).im =
          -(Real.sin (Real.cos (Real.pi / (2 * α)) * x * y) *
            Real.exp (Real.sin (Real.pi / (2 * α)) * x * y)) := by
      have harg : (-wx) * (y : ℂ) =
          ((Real.sin (Real.pi / (2 * α)) * x * y : ℝ) : ℂ) +
            ((-(Real.cos (Real.pi / (2 * α)) * x * y) : ℝ) : ℂ) * Complex.I := by
        dsimp [wx]; rw [hw_eq]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp, Real.sin_neg]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_mul, zero_add,
        mul_one]
      ring
    have hsum1 : Summable fun m : ℕ ↦ (wx * (y : ℂ)) ^ m / (m.factorial : ℂ) :=
      NormedSpace.expSeries_div_summable (wx * (y : ℂ))
    have hsum2 : Summable fun m : ℕ ↦ ((-wx) * (y : ℂ)) ^ m / (m.factorial : ℂ) :=
      NormedSpace.expSeries_div_summable ((-wx) * (y : ℂ))
    have hexp1 : Complex.exp (wx * (y : ℂ)) =
        ∑' m : ℕ, (wx * (y : ℂ)) ^ m / (m.factorial : ℂ) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    have hexp2 : Complex.exp ((-wx) * (y : ℂ)) =
        ∑' m : ℕ, ((-wx) * (y : ℂ)) ^ m / (m.factorial : ℂ) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    have hdiff_im :
        ((1 / 2 : ℝ) * (Complex.exp (wx * (y : ℂ)) - Complex.exp ((-wx) * (y : ℂ))).im) =
          Real.sin (Real.cos (Real.pi / (2 * α)) * x * y) *
            Real.cosh (Real.sin (Real.pi / (2 * α)) * x * y) := by
      rw [Complex.sub_im, hexp_pos, hexp_neg, Real.cosh_eq]
      ring
    rw [← hdiff_im, hexp1, hexp2, ← hsum1.tsum_sub hsum2, Complex.im_tsum (hsum1.sub hsum2),
      ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    dsimp only [F]
    have hrew :
        ((wx * (y : ℂ)) ^ m / (m.factorial : ℂ) - ((-wx) * (y : ℂ)) ^ m / (m.factorial : ℂ)) =
          ((y ^ m : ℝ) : ℂ) * ((wx ^ m - (-wx) ^ m) / (m.factorial : ℂ)) := by
      rw [mul_pow, mul_pow, Complex.ofReal_pow, sub_div]
      ring
    rw [hrew, Complex.im_ofReal_mul, mul_comm (y ^ m)]
    ring
  have hF_int (m : ℕ) : Integrable (F m) μ :=
    (TauCeti.Probability.integrable_pow_weibullMeasure β (t ^ (-(1 / β))) m).const_mul _
  have hF_norm_le (m : ℕ) :
      ∫ y, ‖F m y‖ ∂μ ≤ ((|x| * t ^ (-(1 / β))) ^ m / (m.factorial : ℝ)) *
        Real.Gamma (1 + (m : ℝ) / β) := by
    have hae : ∀ᵐ y ∂μ, ‖F m y‖ =
        |(1 / 2 : ℝ) * (((wx ^ m - (-wx) ^ m) / (m.factorial : ℂ)).im)| * y ^ m := by
      filter_upwards [TauCeti.Probability.ae_pos_weibullMeasure β (t ^ (-(1 / β)))] with y hy
      dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hy]
    rw [integral_congr_ae hae, integral_const_mul, integral_pow_weibullRateMeasure hαθ_pos ht m]
    have hcoeff_le :
        |(1 / 2 : ℝ) * (((wx ^ m - (-wx) ^ m) / (m.factorial : ℂ)).im)| ≤
          |x| ^ m / (m.factorial : ℝ) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) * |((wx ^ m - (-wx) ^ m) / (m.factorial : ℂ)).im|
          ≤ (1 / 2 : ℝ) * ‖(wx ^ m - (-wx) ^ m) / (m.factorial : ℂ)‖ :=
            mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ((‖wx ^ m‖ + ‖(-wx) ^ m‖) / (m.factorial : ℝ)) := by
            rw [norm_div, Complex.norm_natCast]
            gcongr
            exact norm_sub_le _ _
        _ = |x| ^ m / (m.factorial : ℝ) := by
            rw [norm_pow, norm_pow, norm_neg, hwx_norm]; ring
    calc |(1 / 2 : ℝ) * (((wx ^ m - (-wx) ^ m) / (m.factorial : ℂ)).im)| *
          ((t ^ (-(1 / β))) ^ m * Real.Gamma (1 + (m : ℝ) / β))
        ≤ (|x| ^ m / (m.factorial : ℝ)) *
            ((t ^ (-(1 / β))) ^ m * Real.Gamma (1 + (m : ℝ) / β)) := by gcongr
      _ = ((|x| * t ^ (-(1 / β))) ^ m / (m.factorial : ℝ)) *
            Real.Gamma (1 + (m : ℝ) / β) := by rw [mul_pow]; ring
  have hF_sum_norm : Summable fun m : ℕ ↦ ∫ y, ‖F m y‖ ∂μ := by
    let C0 : ℝ := 2 * (|x| * t ^ (-(1 / β)))
    have hdom : Summable fun m : ℕ ↦
        (C0 ^ m / (m.factorial : ℝ)) * Real.Gamma (((m : ℝ) + 1) / β) :=
      summable_rpow_div_factorial_mul_gamma_local hαθ (by positivity)
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ (hF_norm_le m).trans ?_) hdom
    have hy_pos : 0 < ((m : ℝ) + 1) / β := by dsimp [β]; positivity
    have hδ0 : 0 ≤ 1 - 1 / β := sub_nonneg.mpr ((div_le_one hαθ_pos).mpr hαθ.le)
    have hδ1 : 1 - 1 / β ≤ 1 := sub_le_self 1 (by dsimp [β]; positivity)
    have hgam : Real.Gamma (1 + (m : ℝ) / β) ≤
        (((m : ℝ) + 1) / β) ^ (1 - 1 / β) * Real.Gamma (((m : ℝ) + 1) / β) := by
      have harg : ((m : ℝ) + 1) / β + (1 - 1 / β) = 1 + (m : ℝ) / β := by ring
      rw [← harg]
      exact gamma_add_le_rpow_mul_gamma_local hy_pos hδ0 hδ1
    have hy_le_two : ((m : ℝ) + 1) / β ≤ (2 : ℝ) ^ m := by
      have hm2 : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m))
      calc ((m : ℝ) + 1) / β ≤ ((m : ℝ) + 1) / 1 := by gcongr
        _ = (m : ℝ) + 1 := div_one _
        _ ≤ (2 : ℝ) ^ m := hm2
    have hpow_le : (((m : ℝ) + 1) / β) ^ (1 - 1 / β) ≤ (2 : ℝ) ^ m := by
      have h2m_ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      calc (((m : ℝ) + 1) / β) ^ (1 - 1 / β)
          ≤ ((2 : ℝ) ^ m) ^ (1 - 1 / β) :=
            Real.rpow_le_rpow hy_pos.le hy_le_two hδ0
        _ ≤ ((2 : ℝ) ^ m) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h2m_ge hδ1
        _ = (2 : ℝ) ^ m := Real.rpow_one _
    calc ((|x| * t ^ (-(1 / β))) ^ m / (m.factorial : ℝ)) * Real.Gamma (1 + (m : ℝ) / β)
        ≤ ((|x| * t ^ (-(1 / β))) ^ m / (m.factorial : ℝ)) *
            ((((m : ℝ) + 1) / β) ^ (1 - 1 / β) * Real.Gamma (((m : ℝ) + 1) / β)) := by gcongr
      _ ≤ ((|x| * t ^ (-(1 / β))) ^ m / (m.factorial : ℝ)) *
            ((2 : ℝ) ^ m * Real.Gamma (((m : ℝ) + 1) / β)) := by gcongr
      _ = (C0 ^ m / (m.factorial : ℝ)) * Real.Gamma (((m : ℝ) + 1) / β) := by
          dsimp [C0]; rw [mul_pow]; ring
  have hint_tsum :
      (∫ y : ℝ,
          Real.sin (Real.cos (Real.pi / (2 * α)) * x * y) *
            Real.cosh (Real.sin (Real.pi / (2 * α)) * x * y) ∂μ) =
        ∑' m : ℕ, ((1 / 2 : ℝ) * (((wx ^ m - (-wx) ^ m) / (m.factorial : ℂ)).im)) *
          ((t ^ (-(1 / β))) ^ m * Real.Gamma (1 + (m : ℝ) / β)) := by
    rw [integral_congr_ae (Eventually.of_forall hptwise),
      ← integral_tsum_of_summable_integral_norm hF_int hF_sum_norm]
    refine tsum_congr fun m ↦ ?_
    dsimp only [F]; rw [integral_const_mul, integral_pow_weibullRateMeasure hαθ_pos ht m]
  have hterm_sum : Summable fun m : ℕ ↦
      ((1 / 2 : ℝ) * (((wx ^ m - (-wx) ^ m) / (m.factorial : ℂ)).im)) *
        ((t ^ (-(1 / β))) ^ m * Real.Gamma (1 + (m : ℝ) / β)) := by
    refine (Summable.of_norm_bounded hF_sum_norm fun _ ↦ norm_integral_le_integral_norm _).congr
      fun m ↦ ?_
    dsimp only [F]; rw [integral_const_mul, integral_pow_weibullRateMeasure hαθ_pos ht m]
  let natProdFinTwoEquiv : ℕ × Fin 2 ≃ ℕ :=
    { toFun := fun p ↦ 2 * p.1 + p.2.1
      invFun := fun m ↦ ⟨m / 2, ⟨m % 2, Nat.mod_lt m (by norm_num)⟩⟩
      left_inv := fun ⟨k, ⟨i, hi⟩⟩ ↦ by ext <;> dsimp <;> omega
      right_inv := fun m ↦ Nat.div_add_mod m 2 }
  have hprod_sum : Summable fun c : ℕ × Fin 2 ↦
      ((1 / 2 : ℝ) * (((wx ^ natProdFinTwoEquiv c - (-wx) ^ natProdFinTwoEquiv c) /
        ((natProdFinTwoEquiv c).factorial : ℂ)).im)) *
      ((t ^ (-(1 / β))) ^ natProdFinTwoEquiv c *
        Real.Gamma (1 + ((natProdFinTwoEquiv c : ℕ) : ℝ) / β)) :=
    natProdFinTwoEquiv.summable_iff.mpr hterm_sum
  have hodd_sum :
      (∑' m : ℕ, ((1 / 2 : ℝ) * (((wx ^ m - (-wx) ^ m) / (m.factorial : ℂ)).im)) *
        ((t ^ (-(1 / β))) ^ m * Real.Gamma (1 + (m : ℝ) / β))) =
      ∑' k : ℕ, ((wx ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)).im) *
        ((t ^ (-(1 / β))) ^ (2 * k + 1) * Real.Gamma (1 + ((2 * k + 1 : ℕ) : ℝ) / β)) := by
    rw [← natProdFinTwoEquiv.tsum_eq, hprod_sum.tsum_prod]
    refine tsum_congr fun k ↦ ?_
    rw [tsum_fintype, Fin.sum_univ_two]
    dsimp only [natProdFinTwoEquiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one]
    rw [add_zero, Even.neg_pow (even_two_mul k), Odd.neg_pow ⟨k, rfl⟩, sub_self, zero_div,
      Complex.zero_im]
    have h2wx : wx ^ (2 * k + 1) - -wx ^ (2 * k + 1) = ((2 : ℝ) : ℂ) * wx ^ (2 * k + 1) := by
      push_cast; ring
    rw [h2wx, mul_div_assoc, Complex.im_ofReal_mul]
    ring
  rw [hint_tsum, hodd_sum, subordinatedSymmetricFresnelDensity_eq_tsum hα hθ0 hθ1 hαθ ht x,
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hwx_pow :
      (wx ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)).im =
        (x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
          Real.sin (Real.pi * ((2 * (k : ℝ) + 1) * (α + 1)) / (2 * α)) := by
    have hpow : wx ^ (2 * k + 1) = ((x ^ (2 * k + 1) : ℝ) : ℂ) *
        Complex.exp (((Real.pi * ((2 * (k : ℝ) + 1) * (α + 1)) / (2 * α) : ℝ) : ℂ) *
          Complex.I) := by
      dsimp only [wx]
      rw [mul_pow]
      dsimp only [w]
      rw [← Complex.exp_nat_mul, ← Complex.ofReal_pow]
      congr 2; push_cast; ring
    have heq_div : wx ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ) =
        (((x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) : ℝ) : ℂ)) *
          Complex.exp (((Real.pi * ((2 * (k : ℝ) + 1) * (α + 1)) / (2 * α) : ℝ) : ℂ) *
            Complex.I) := by
      rw [hpow]; push_cast; ring
    rw [heq_div, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
  have hgamma_step : Real.Gamma (1 + ((2 * k + 1 : ℕ) : ℝ) / β) =
      ((2 * (k : ℝ) + 1) / β) * Real.Gamma ((2 * (k : ℝ) + 1) / β) := by
    rw [show 1 + ((2 * k + 1 : ℕ) : ℝ) / β = ((2 * (k : ℝ) + 1) / β) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
  rw [hwx_pow, hgamma_step, Nat.factorial_succ, div_pow, Real.rpow_neg ht.le, inv_pow,
    pow_succ x (2 * k), pow_succ (t ^ (1 / β)) (2 * k)]
  push_cast
  have hk1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have ht1 : t ^ (1 / β) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have hfac : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  dsimp [β] at hk1 ht1 ⊢
  simp only [div_eq_mul_inv, mul_inv]
  field_simp [Real.pi_ne_zero, hx, hk1, hαθ_pos.ne', ht1, hfac]

end

end Papers.arxiv_2212_06913
