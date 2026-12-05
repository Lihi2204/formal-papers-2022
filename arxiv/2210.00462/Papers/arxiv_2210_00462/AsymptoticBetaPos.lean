module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, Peter Richtárik, "Improved
   Stein Variational Gradient Descent with Importance Weights", arXiv:2210.00462 (v1),
   https://arxiv.org/abs/2210.00462. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00462.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2210_00462.DescentLemma
import Papers.arxiv_2210_00462.PopulationCalculus
import Papers.arxiv_2210_00462.RKHSBounds
import Papers.arxiv_2210_00462.TruncatedSteinIBP

/-!
# Repaired $\beta > 0$ Asymptotic Descent and Complexity (Appendix C)

Repaired discrete-time asymptotic descent bound (Proposition 2, `\label{thm:main}`,
`\label{eq:main}`) and iteration complexity (Corollary 3, `\label{cor:descentlemmacor2}`) for
population-limit $\beta$-SVGD in the $\beta > 0$ regime, from Appendix C of *Improved Stein
Variational Gradient Descent with Importance Weights* (`arXiv:2210.00462v1`, Lukang Sun and Peter
Richtárik), proved under standard Lean axioms.

## Main declarations

* `exp_sub_one_le_add_sq`: elementary quadratic bound $e^u - 1 \le u + u^2$ for all $u \le 1$.
* `betaSVGDPop_asymptotic_beta_pos_repaired`: repaired Proposition 2 (`\label{thm:main}`),
  proving
  $e^{\beta D_{\beta+1}(\rho_{n+1} \mid \pi)} - e^{\beta D_{\beta+1}(\rho_n \mid \pi)} \le
  -\beta(\beta+1)\gamma (I_{\mathrm{Stein}}(\rho_n \mid \pi) - \delta -
  K_0 \gamma e^{\beta D_{\beta+1}(\rho_n \mid \pi)})$
  for $\beta > 0$ with explicit $K_0 = (K_2 + \beta (C_3 + 1)^2) / (\beta + 1)$.
* `betaSVGDPop_iter_complexity_beta_pos`: repaired Corollary 3 (`\label{cor:descentlemmacor2}`),
  yielding $\min_{0 \le i \le N} I_{\mathrm{Stein}}(\rho_i \mid \pi) \le 2\varepsilon$ when
  $K_{0,\max}\gamma e^{\beta D_{\beta+1}(\rho_0 \mid \pi)} \le \varepsilon/2$ and
  $N + 1 \ge \frac{2 e^{\beta D_{\beta+1}(\rho_0 \mid \pi)}}{\beta(\beta+1)\varepsilon\gamma}$.

## Source correspondence

* `iclr2023_conference.tex:854-941` (`\label{thm:main}`, `\label{eq:main}`): Proposition 2 and
  proof.
* `iclr2023_conference.tex:942-974` (`\label{cor:descentlemmacor2}`): Corollary 3 and proof.
* See `README.md#formalization-notes`, `Papers/arxiv-2210.00462/DiscreteErrata.lean`, and
  `Papers/arxiv-2210.00462/TermThreeErratum.lean` for compiling counterexamples refuting the
  un-repaired statement `\label{eq:main}` (both `=` and missing $-\delta$), the source sign typo
  `+\langle \nabla V, g_n \rangle` (`iclr2023_conference.tex:857, 930`), and line 943
  (`\Cref{thm:main1}`).
-/

public section

namespace Papers.arxiv_2210_00462

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix InnerProductSpace

/-! ### Elementary Exponential Bound -/

/-- Elementary quadratic upper bound for the exponential remainder: for all $u \le 1$,
$e^u - 1 \le u + u^2$. -/
theorem exp_sub_one_le_add_sq {u : ℝ} (hu : u ≤ 1) : Real.exp u - 1 ≤ u + u ^ 2 := by
  rcases le_or_gt u 0 with hu0 | hu0
  · have hden : 0 < 1 - u := by linarith
    have hexp_inv : 1 - u ≤ (Real.exp u)⁻¹ := by
      simpa [Real.exp_neg, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-u)
    have hexp_le : Real.exp u ≤ (1 - u)⁻¹ := by
      rw [← inv_inv (Real.exp u)]
      exact inv_anti₀ hden hexp_inv
    have hdiff : (1 - u)⁻¹ - 1 ≤ u + u ^ 2 := by
      rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ hden]
      have hu3 : 0 ≤ (-u) * u ^ 2 := mul_nonneg (by linarith) (sq_nonneg u)
      nlinarith
    linarith
  · let g : ℝ → ℝ := fun t ↦ Real.exp (-t) * (1 + t + t ^ 2)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.exp (-t) * (t * (1 - t))) t := fun t ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      have hd2 : HasDerivAt (fun s : ℝ ↦ 1 + s + s ^ 2) (1 + 2 * t) t := by
        exact (((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).fun_add
          (hasDerivAt_pow 2 t)).congr_deriv (by ring)
      refine (hd1.mul hd2).congr_deriv ?_
      ring
    have hg_mono : MonotoneOn g (Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      simp only [interior_Icc, mem_Ioo] at ht
      rw [(hg_deriv t).deriv]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg ht.1.le (by linarith [ht.2]))
    have h1_le : (1 : ℝ) ≤ Real.exp (-u) * (1 + u + u ^ 2) := by
      have hg0 : g 0 = 1 := by simp [g]
      exact hg0.symm.trans_le (hg_mono ⟨le_rfl, zero_le_one⟩ ⟨hu0.le, hu⟩ hu0.le)
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have hmul := mul_le_mul_of_nonneg_left h1_le hexp_pos.le
    rw [mul_one, ← mul_assoc, Real.exp_neg, mul_inv_cancel₀ hexp_pos.ne', one_mul] at hmul
    linarith

/-! ### Proposition 2 (`\label{thm:main}`, Repaired) and Corollary 3 -/

section AsymptoticBetaPos

/-- **Proposition 2 (repaired)** (`\label{thm:main}`, `\label{eq:main}`,
`iclr2023_conference.tex:855-941`): for $\beta > 0$ under Assumptions 1, 2, 4, and 5, uniform
score-divergence bound $|-\langle \nabla V(x), g_n(x)\rangle + \mathrm{div}(g_n)(x)| \le C_3$,
and step-size thresholds ensuring contraction and $|\beta(I + II)| \le 1$, the population-limit
$\beta$-SVGD step satisfies
$$e^{\beta D_{\beta+1}(\rho_{n+1} \mid \pi)} - e^{\beta D_{\beta+1}(\rho_n \mid \pi)} \le
-\beta(\beta + 1)\gamma \left(I_{\mathrm{Stein}}(\rho_n \mid \pi) - \delta -
K_0 \gamma e^{\beta D_{\beta+1}(\rho_n \mid \pi)}\right),$$
where $K_0 = \frac{K_2 + \beta(C_3 + 1)^2}{\beta + 1}$ and
$K_2 = \left(\frac{L}{2} M^2 + 5(C_5 + M)^2\right) B^2 I_{\mathrm{Stein}}(\rho_n \mid \pi)$
(the paper states $0 < \delta \le I_{\mathrm{Stein}}(\rho_n \mid \pi)$ so Assumption 4 applies and
$I_{\mathrm{Stein}} - \delta \ge 0$, which the bound does not require). -/
theorem betaSVGDPop_asymptotic_beta_pos_repaired {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π V : EuclideanSpace ℝ (Fin d) → ℝ} {c L β M B C5 C3 δ γ : ℝ}
    (hβ_pos : 0 < β)
    (hc : 0 < c) (hV : IsPotentialLSmooth V L) (hπ_eq : ∀ x, π x = c * Real.exp (-V x))
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (htrunc : HasTruncationApprox (rkhsKernel H₀) ρ π β δ M)
    (hw : HasTruncatedWeightGradBound ρ π β M C5)
    (hC3 : ∀ x, |-⟪gradient V x, popLimitVecField (rkhsKernel H₀) ρ π β M x⟫_ℝ +
      eucDiv (popLimitVecField (rkhsKernel H₀) ρ π β M) x| ≤ C3)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hint_old : Integrable (fun x ↦ (ρ x / π x) ^ β * ρ x))
    (hint_wV : Integrable (fun x ↦ (ρ x / π x) ^ β * ρ x * ‖gradient V x‖))
    (hγ_nn : 0 ≤ γ)
    (hγ1 : 6 * γ * (C5 + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π) ≤ 1)
    (hγK₂ : γ * (((L / 2) * M ^ 2 + 5 * (C5 + M) ^ 2) * B ^ 2 *
      steinFisherInfo (rkhsKernel H₀) ρ π) ≤ 1)
    (hβγ_le1 : β * (γ * C3 + γ ^ 2 * (((L / 2) * M ^ 2 + 5 * (C5 + M) ^ 2) * B ^ 2 *
      steinFisherInfo (rkhsKernel H₀) ρ π)) ≤ 1) :
    let μ_next := popLimitPushforward (rkhsKernel H₀) ρ π β M γ
    let I_S := steinFisherInfo (rkhsKernel H₀) ρ π
    let K₂ := ((L / 2) * M ^ 2 + 5 * (C5 + M) ^ 2) * B ^ 2 * I_S
    let K₀ := (K₂ + β * (C3 + 1) ^ 2) / (β + 1)
    Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
        μ_next (densityMeasure π)).toReal) -
      Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
        (densityMeasure ρ) (densityMeasure π)).toReal) ≤
      -β * (β + 1) * γ * (I_S - δ - K₀ * γ *
        Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
          (densityMeasure ρ) (densityMeasure π)).toReal)) := by
  intro μ_next I_S K₂ K₀
  obtain ⟨hB0, _, _, _⟩ := (isKernelBoundedDeriv_def H₀ B).mp hH
  obtain ⟨hM, _⟩ := (hasTruncationApprox_def (rkhsKernel H₀) ρ π β δ M).mp htrunc
  obtain ⟨hC5, _⟩ := (hasTruncatedWeightGradBound_def ρ π β M C5).mp hw
  have hL0 : 0 ≤ L := ((isPotentialLSmooth_def V L).mp hV).1
  have hV_c1 : ContDiff ℝ 1 V := ((isPotentialLSmooth_def V L).mp hV).2.1.of_le (by norm_num)
  have hC3_nn : 0 ≤ C3 := (abs_nonneg _).trans (hC3 0)
  have hI_nn : 0 ≤ I_S := steinFisherInfo_nonneg hρ hH hlog
  have hK₂_nn : 0 ≤ K₂ := by dsimp [K₂]; positivity
  have hcontr : γ * ((C5 + M) * B * Real.sqrt I_S) < 1 := by
    have hnonneg : 0 ≤ γ * ((C5 + M) * B * Real.sqrt I_S) := by positivity
    linarith [hγ1]
  let φ := popLimitMap (rkhsKernel H₀) ρ π β M γ
  let g := popLimitVecField (rkhsKernel H₀) ρ π β M
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (ρ x / π x) ^ β * ρ x
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦
    mul_nonneg (Real.rpow_nonneg (div_pos (hρ.pos x) (hπ.pos x)).le _) (hρ.pos x).le
  have hw_meas : Measurable w :=
    ((hρ.measurable.div hπ.measurable).pow_const β).mul hρ.measurable
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ β * (Real.log (π x / π (φ x)) - Real.log |(fderiv ℝ φ x).det|)
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -⟪gradient V x, g x⟫_ℝ + eucDiv g x
  have hf_meas : Measurable f := by
    let he := popLimitMapHomeomorph hρ hπ hH hlog hw hM hγ_nn hcontr
    have he_eq : (he : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = φ :=
      funext fun x ↦ popLimitMapHomeomorph_apply hρ hπ hH hlog hw hM hγ_nn hcontr x
    exact measurable_const.mul (((hπ.measurable.div (hπ.measurable.comp
      (he_eq ▸ he.continuous.measurable))).log).sub
        ((continuous_abs.measurable.comp (ContinuousLinearMap.continuous_det.measurable.comp
          (measurable_fderiv ℝ φ))).log))
  have hae_step := ae_step_log_ratio_bounds hc hV hπ_eq hρ hπ hH hlog hw hM hγ_nn hγ1
  let U : ℝ := β * (γ * C3 + γ ^ 2 * K₂)
  have hU_nn : 0 ≤ U := by dsimp [U]; positivity
  have hU_le1 : U ≤ 1 := hβγ_le1
  have hae_f_abs : ∀ᵐ x ∂volume, |f x| ≤ U := by
    filter_upwards [hae_step] with x hx
    have ⟨hx1, hx2⟩ := hx
    change γ * G x - γ ^ 2 * K₂ ≤
        Real.log (π x / π (φ x)) - Real.log |(fderiv ℝ φ x).det| at hx1
    change Real.log (π x / π (φ x)) - Real.log |(fderiv ℝ φ x).det| ≤
        γ * G x + γ ^ 2 * K₂ at hx2
    have hGx : |G x| ≤ C3 := hC3 x
    have hlo : -(γ * C3 + γ ^ 2 * K₂) ≤
        Real.log (π x / π (φ x)) - Real.log |(fderiv ℝ φ x).det| := by
      have h1 := (abs_le.mp hGx).1
      nlinarith [hx1, hγ_nn]
    have hhi : Real.log (π x / π (φ x)) - Real.log |(fderiv ℝ φ x).det| ≤
        γ * C3 + γ ^ 2 * K₂ := by
      have h2 := (abs_le.mp hGx).2
      nlinarith [hx2, hγ_nn]
    have habs_l : abs (Real.log (π x / π (φ x)) - Real.log |(fderiv ℝ φ x).det|) ≤
        γ * C3 + γ ^ 2 * K₂ := abs_le.mpr ⟨hlo, hhi⟩
    dsimp only [f, U]
    rw [abs_mul, abs_of_pos hβ_pos]
    exact mul_le_mul_of_nonneg_left habs_l hβ_pos.le
  have hwexp_eq : (fun x ↦ w x * Real.exp (f x)) =ᵐ[volume]
      fun x ↦ (ρ x / (π (φ x) * |(fderiv ℝ φ x).det|)) ^ β * ρ x := by
    filter_upwards [det_fderiv_popLimitMap_pos_ae hρ hπ hH hlog hw hM hγ_nn hcontr] with x hx
    have hdet_pos : 0 < |(fderiv ℝ φ x).det| := abs_pos.2 hx.2.ne'
    have hr1 : ρ x / (π (φ x) * |(fderiv ℝ φ x).det|) =
        (ρ x / π x) * (π x / (π (φ x) * |(fderiv ℝ φ x).det|)) := by
      field_simp [(hπ.pos x).ne', (hπ.pos (φ x)).ne', hdet_pos.ne']
    rw [hr1, Real.mul_rpow (div_pos (hρ.pos x) (hπ.pos x)).le
      (div_pos (hπ.pos x) (mul_pos (hπ.pos (φ x)) hdet_pos)).le,
      Real.rpow_def_of_pos (div_pos (hπ.pos x) (mul_pos (hπ.pos (φ x)) hdet_pos)), mul_comm]
    have hlog_eq : Real.log (π x / (π (φ x) * |(fderiv ℝ φ x).det|)) =
        Real.log (π x / π (φ x)) - Real.log |(fderiv ℝ φ x).det| := by
      rw [Real.log_div (hπ.pos x).ne' (mul_pos (hπ.pos (φ x)) hdet_pos).ne',
        Real.log_mul (hπ.pos (φ x)).ne' hdet_pos.ne',
        Real.log_div (hπ.pos x).ne' (hπ.pos (φ x)).ne']
      ring
    dsimp only [w, f]
    rw [hlog_eq, mul_comm _ β]; ring
  have hwexp_int : Integrable (fun x ↦ w x * Real.exp (f x)) := by
    refine (hint_old.const_mul (Real.exp 1)).mono'
      (hw_meas.mul (Real.continuous_exp.measurable.comp hf_meas)).aestronglyMeasurable ?_
    filter_upwards [hae_f_abs] with x hx
    have hle1 : f x ≤ 1 := (le_abs_self (f x)).trans (hx.trans hU_le1)
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nn x) (Real.exp_pos _).le), mul_comm (Real.exp 1)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle1) (hw_nn x)
  have hπ_int : Integrable (fun x ↦ (ρ x / (π (φ x) * |(fderiv ℝ φ x).det|)) ^ β * ρ x) :=
    hwexp_int.congr hwexp_eq
  have hcov := exp_mul_renyiDiv_popLimitMap_eq hρ hπ hH hlog hw hM hγ_nn hcontr
    (by linarith) hβ_pos.ne' hint_old hπ_int
  have hμ_eq : μ_next = (densityMeasure ρ).map φ := popLimitPushforward_def _ _ _ _ _ _
  have hexp_old : Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
      (densityMeasure ρ) (densityMeasure π)).toReal) = ∫ x, w x :=
    exp_mul_renyiDiv_densityMeasure hρ hπ (by linarith) hβ_pos.ne' hint_old
  have hwf_int : Integrable (fun x ↦ w x * f x) := by
    refine (hint_old.const_mul U).mono' (hw_meas.mul hf_meas).aestronglyMeasurable ?_
    filter_upwards [hae_f_abs] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn x), mul_comm U]
    exact mul_le_mul_of_nonneg_left hx (hw_nn x)
  have hmain_eq :
      ∫ x, (ρ x / π x) ^ β * (Real.exp (β * (Real.log (π x / π (φ x)) -
        Real.log |(fderiv ℝ φ x).det|)) - 1) ∂(densityMeasure ρ) =
      (∫ x, w x * Real.exp (f x)) - ∫ x, w x := by
    rw [integral_densityMeasure hρ.measurable (fun x ↦ (hρ.pos x).le),
      ← integral_sub hwexp_int hint_old]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [w, f]; rw [smul_eq_mul]; ring
  have hibp := truncated_stein_ibp hc hV_c1 hπ_eq hρ hπ hH hw hM hlog hint_old hint_wV
  have hibp_le := truncated_stein_ibp_le hc hV_c1 hπ_eq hρ hπ hH hw htrunc (by linarith)
    hlog hint_old hint_wV
  have hG_w_int : Integrable (fun x ↦ w x * G x) := by
    have hi := (integrable_densityMeasure_iff hρ.measurable (fun x ↦ (hρ.pos x).le)).1 hibp.1
    refine hi.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [w, G]; rw [smul_eq_mul]; ring
  have hG_w_eq : ∫ x, w x * G x = ∫ x, (ρ x / π x) ^ β * G x ∂(densityMeasure ρ) := by
    rw [integral_densityMeasure hρ.measurable (fun x ↦ (hρ.pos x).le)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [w, G]; rw [smul_eq_mul]; ring
  have hU_sq_bd : U ^ 2 ≤ (β * γ * (C3 + 1)) ^ 2 := by
    have hU_le_bd : U ≤ β * γ * (C3 + 1) := by
      dsimp [U]
      calc β * (γ * C3 + γ ^ 2 * K₂)
          = β * (γ * C3 + γ * (γ * K₂)) := by ring
        _ ≤ β * (γ * C3 + γ * 1) := by
            refine mul_le_mul_of_nonneg_left ?_ hβ_pos.le
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hγK₂ hγ_nn)
        _ = β * γ * (C3 + 1) := by ring
    exact pow_le_pow_left₀ hU_nn hU_le_bd 2
  have hexp_sub_le : (∫ x, w x * Real.exp (f x)) - ∫ x, w x ≤
      (∫ x, w x * f x) + (β * γ * (C3 + 1)) ^ 2 * ∫ x, w x := by
    have hint_rhs : Integrable (fun x ↦ w x * f x + (β * γ * (C3 + 1)) ^ 2 * w x) :=
      hwf_int.add (hint_old.const_mul _)
    calc (∫ x, w x * Real.exp (f x)) - ∫ x, w x
        = ∫ x, (w x * Real.exp (f x) - w x) := (integral_sub hwexp_int hint_old).symm
      _ ≤ ∫ x, (w x * f x + (β * γ * (C3 + 1)) ^ 2 * w x) := by
          refine integral_mono_ae (hwexp_int.sub hint_old) hint_rhs ?_
          filter_upwards [hae_f_abs] with x hx
          have hfx_le1 : f x ≤ 1 := (le_abs_self _).trans (hx.trans hU_le1)
          have hsq_le : f x ^ 2 ≤ (β * γ * (C3 + 1)) ^ 2 := by
            have h1 : f x ^ 2 ≤ U ^ 2 := by
              rw [← sq_abs (f x)]
              exact pow_le_pow_left₀ (abs_nonneg _) hx 2
            exact h1.trans hU_sq_bd
          have hexp_f := exp_sub_one_le_add_sq hfx_le1
          calc w x * Real.exp (f x) - w x
              = w x * (Real.exp (f x) - 1) := by ring
            _ ≤ w x * (f x + f x ^ 2) := mul_le_mul_of_nonneg_left hexp_f (hw_nn x)
            _ ≤ w x * (f x + (β * γ * (C3 + 1)) ^ 2) :=
                mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq_le) (hw_nn x)
            _ = w x * f x + (β * γ * (C3 + 1)) ^ 2 * w x := by ring
      _ = (∫ x, w x * f x) + (β * γ * (C3 + 1)) ^ 2 * ∫ x, w x := by
          rw [integral_add hwf_int (hint_old.const_mul _), integral_const_mul]
  have hwf_le : ∫ x, w x * f x ≤
      (β * γ) * (∫ x, w x * G x) + (β * γ ^ 2 * K₂) * ∫ x, w x := by
    have hint_rhs : Integrable (fun x ↦ (β * γ) * (w x * G x) + (β * γ ^ 2 * K₂) * w x) :=
      (hG_w_int.const_mul (β * γ)).add (hint_old.const_mul (β * γ ^ 2 * K₂))
    calc ∫ x, w x * f x
        ≤ ∫ x, ((β * γ) * (w x * G x) + (β * γ ^ 2 * K₂) * w x) := by
          refine integral_mono_ae hwf_int hint_rhs ?_
          filter_upwards [hae_step] with x hx
          have h1 : f x ≤ β * (γ * G x + γ ^ 2 * K₂) :=
            mul_le_mul_of_nonneg_left hx.2 hβ_pos.le
          have h2 := mul_le_mul_of_nonneg_left h1 (hw_nn x)
          exact h2.trans_eq (by ring)
      _ = (β * γ) * (∫ x, w x * G x) + (β * γ ^ 2 * K₂) * ∫ x, w x := by
          rw [integral_add (hG_w_int.const_mul _) (hint_old.const_mul _),
            integral_const_mul, integral_const_mul]
  have hibp_scaled : (β * γ) * (∫ x, w x * G x) ≤ -β * (β + 1) * γ * (I_S - δ) := by
    rw [hG_w_eq]
    exact (mul_le_mul_of_nonneg_left hibp_le (mul_nonneg hβ_pos.le hγ_nn)).trans_eq (by ring)
  have hrhs_eq :
      -β * (β + 1) * γ * (I_S - δ) +
          ((β * γ ^ 2 * K₂) + (β * γ * (C3 + 1)) ^ 2) * ∫ x, w x =
        -β * (β + 1) * γ * (I_S - δ - K₀ * γ * ∫ x, w x) := by
    dsimp [K₀]
    have hβ1_ne : β + 1 ≠ 0 := by linarith
    field_simp [hβ1_ne]
    ring
  rw [hμ_eq, hcov, hmain_eq, hexp_old]
  calc (∫ x, w x * Real.exp (f x)) - ∫ x, w x
      ≤ (∫ x, w x * f x) + (β * γ * (C3 + 1)) ^ 2 * ∫ x, w x := hexp_sub_le
    _ ≤ ((β * γ) * (∫ x, w x * G x) + (β * γ ^ 2 * K₂) * ∫ x, w x) +
          (β * γ * (C3 + 1)) ^ 2 * ∫ x, w x := add_le_add hwf_le le_rfl
    _ ≤ -β * (β + 1) * γ * (I_S - δ) +
          ((β * γ ^ 2 * K₂) + (β * γ * (C3 + 1)) ^ 2) * ∫ x, w x := by
          linarith [hibp_scaled]
    _ = -β * (β + 1) * γ * (I_S - δ - K₀ * γ * ∫ x, w x) := hrhs_eq

/-- **Corollary 3 (repaired)** (`\label{cor:descentlemmacor2}`,
`iclr2023_conference.tex:942-974`): under Assumptions 1–5 with $\beta > 0$, uniform bounds
`M, C5, C, C3`, and uniform step size $\gamma > 0$ satisfying $K_{0,\max} \gamma D_0 \le
\varepsilon / 2$, after `N + 1` iterations with
$(N : \mathbb{R}) + 1 \ge \frac{2 D_0}{\beta(\beta + 1)\varepsilon\gamma}$, at least one
iterate satisfies $I_{\mathrm{Stein}}(\rho_i \mid \pi) \le 2\varepsilon$. -/
theorem betaSVGDPop_iter_complexity_beta_pos {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρs : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {π V : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ms C5s : ℕ → ℝ} {c L β M B C C5 C3 ε γ : ℝ} {N : ℕ}
    (hβ_pos : 0 < β) (hε : 0 < ε)
    (hc : 0 < c) (hV : IsPotentialLSmooth V L) (hπ_eq : ∀ x, π x = c * Real.exp (-V x))
    (hρs : ∀ i ≤ N, IsSmoothProbDensity (ρs i)) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (hC : HasUniformSteinFisherBound (rkhsKernel H₀) ρs π N C)
    (hM_pos : 0 < M) (hC5_nn : 0 ≤ C5)
    (hMs_le : ∀ i ≤ N, Ms i ≤ M) (hC5s_le : ∀ i ≤ N, C5s i ≤ C5)
    (htrunc : ∀ i ≤ N, HasTruncationApprox (rkhsKernel H₀) (ρs i) π β ε (Ms i))
    (hw : ∀ i ≤ N, HasTruncatedWeightGradBound (ρs i) π β (Ms i) (C5s i))
    (hC3 : ∀ i ≤ N, ∀ x, |-⟪gradient V x,
        popLimitVecField (rkhsKernel H₀) (ρs i) π β (Ms i) x⟫_ℝ +
      eucDiv (popLimitVecField (rkhsKernel H₀) (ρs i) π β (Ms i)) x| ≤ C3)
    (hlog : ∀ i ≤ N, Integrable (logRatioGrad (ρs i) π) (densityMeasure (ρs i)))
    (hint_old : ∀ i ≤ N, Integrable (fun x ↦ (ρs i x / π x) ^ β * ρs i x))
    (hint_wV : ∀ i ≤ N, Integrable (fun x ↦ (ρs i x / π x) ^ β * ρs i x * ‖gradient V x‖))
    (hstep : ∀ i ≤ N, densityMeasure (ρs (i + 1)) =
      popLimitPushforward (rkhsKernel H₀) (ρs i) π β (Ms i) γ)
    (hγ_pos : 0 < γ)
    (hγ1 : 6 * γ * (C5 + M) * B * C ≤ 1)
    (hγK₂ : γ * (((L / 2) * M ^ 2 + 5 * (C5 + M) ^ 2) * B ^ 2 * C ^ 2) ≤ 1)
    (hβγ_le1 : β * (γ * C3 + γ ^ 2 * (((L / 2) * M ^ 2 + 5 * (C5 + M) ^ 2) * B ^ 2 *
      C ^ 2)) ≤ 1)
    (hγD0 : (((((L / 2) * M ^ 2 + 5 * (C5 + M) ^ 2) * B ^ 2 * C ^ 2) + β * (C3 + 1) ^ 2) /
      (β + 1)) * γ * Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
        (densityMeasure (ρs 0)) (densityMeasure π)).toReal) ≤ ε / 2)
    (hN : 2 * Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
        (densityMeasure (ρs 0)) (densityMeasure π)).toReal) / (β * (β + 1) * ε * γ) ≤
      (N : ℝ) + 1) :
    ∃ i ≤ N, steinFisherInfo (rkhsKernel H₀) (ρs i) π ≤ 2 * ε := by
  by_contra hnone
  push Not at hnone
  obtain ⟨hB0, _, _, _⟩ := (isKernelBoundedDeriv_def H₀ B).mp hH
  obtain ⟨hC0, hC_bd⟩ := (hasUniformSteinFisherBound_def (rkhsKernel H₀) ρs π N C).mp hC
  have hL0 : 0 ≤ L := ((isPotentialLSmooth_def V L).mp hV).1
  have hC3_nn : 0 ≤ C3 := (abs_nonneg _).trans (hC3 0 (Nat.zero_le N) 0)
  have hβ1_pos : 0 < β + 1 := by linarith
  let K₂_max : ℝ := ((L / 2) * M ^ 2 + 5 * (C5 + M) ^ 2) * B ^ 2 * C ^ 2
  let K₀_max : ℝ := (K₂_max + β * (C3 + 1) ^ 2) / (β + 1)
  have hK₂_max_nn : 0 ≤ K₂_max := by dsimp [K₂_max]; positivity
  have hK₀_max_nn : 0 ≤ K₀_max := by dsimp [K₀_max]; positivity
  let D : ℕ → ℝ := fun i ↦
    Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
      (densityMeasure (ρs i)) (densityMeasure π)).toReal)
  have hstep_bound : ∀ i ≤ N, D (i + 1) - D i ≤
      -β * (β + 1) * γ * (steinFisherInfo (rkhsKernel H₀) (ρs i) π - ε - K₀_max * γ * D i) := by
    intro i hi
    have hMi_pos : 0 < Ms i := ((hasTruncationApprox_def _ _ _ _ _ _).mp (htrunc i hi)).1
    have hC5i_nn : 0 ≤ C5s i := ((hasTruncatedWeightGradBound_def _ _ _ _ _).mp (hw i hi)).1
    let I_i := steinFisherInfo (rkhsKernel H₀) (ρs i) π
    have hIi_nn : 0 ≤ I_i := by
      change 0 ≤ steinFisherInfo (rkhsKernel H₀) (ρs i) π
      linarith [hnone i hi]
    have hsqrt_le : Real.sqrt I_i ≤ C := hC_bd i hi
    have hIi_le : I_i ≤ C ^ 2 := by
      simpa [Real.sq_sqrt hIi_nn] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    have hC5M_le : C5s i + Ms i ≤ C5 + M := add_le_add (hC5s_le i hi) (hMs_le i hi)
    have hMi_le : Ms i ≤ M := hMs_le i hi
    let K₂_i := ((L / 2) * (Ms i) ^ 2 + 5 * (C5s i + Ms i) ^ 2) * B ^ 2 * I_i
    have hK₂_le : K₂_i ≤ K₂_max := by
      dsimp [K₂_i, K₂_max]
      have h1 : (Ms i) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hMi_pos.le hMi_le 2
      have h2 : (C5s i + Ms i) ^ 2 ≤ (C5 + M) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg hC5i_nn hMi_pos.le) hC5M_le 2
      gcongr
    have hγ1_i : 6 * γ * (C5s i + Ms i) * B * Real.sqrt I_i ≤ 1 :=
      (by gcongr : 6 * γ * (C5s i + Ms i) * B * Real.sqrt I_i ≤ 6 * γ * (C5 + M) * B * C).trans
        hγ1
    have hγK₂_i : γ * K₂_i ≤ 1 :=
      (mul_le_mul_of_nonneg_left hK₂_le hγ_pos.le).trans hγK₂
    have hβγ_i : β * (γ * C3 + γ ^ 2 * K₂_i) ≤ 1 := by
      have h1 : β * (γ * C3 + γ ^ 2 * K₂_i) ≤ β * (γ * C3 + γ ^ 2 * K₂_max) := by gcongr
      exact h1.trans hβγ_le1
    have hprop2 := betaSVGDPop_asymptotic_beta_pos_repaired hβ_pos hc hV hπ_eq
      (hρs i hi) hπ hH (htrunc i hi) (hw i hi) (hC3 i hi) (hlog i hi) (hint_old i hi)
      (hint_wV i hi) hγ_pos.le hγ1_i hγK₂_i hβγ_i
    change Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
        (popLimitPushforward (rkhsKernel H₀) (ρs i) π β (Ms i) γ) (densityMeasure π)).toReal) -
      D i ≤ -β * (β + 1) * γ * (I_i - ε - ((K₂_i + β * (C3 + 1) ^ 2) / (β + 1)) * γ * D i)
      at hprop2
    rw [← hstep i hi] at hprop2
    have hK₀_le : (K₂_i + β * (C3 + 1) ^ 2) / (β + 1) ≤ K₀_max := by
      dsimp [K₀_max]; gcongr
    have hDi_nn : 0 ≤ D i := (Real.exp_pos _).le
    have htail : ((K₂_i + β * (C3 + 1) ^ 2) / (β + 1)) * γ * D i ≤ K₀_max * γ * D i := by
      gcongr
    have hmul_nn : 0 ≤ β * (β + 1) * γ := by positivity
    calc D (i + 1) - D i
        ≤ -β * (β + 1) * γ *
            (I_i - ε - ((K₂_i + β * (C3 + 1) ^ 2) / (β + 1)) * γ * D i) := hprop2
      _ ≤ -β * (β + 1) * γ * (I_i - ε - K₀_max * γ * D i) := by
          have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left htail (I_i - ε)) hmul_nn
          linarith
  have hD_le : ∀ k : ℕ, k ≤ N + 1 → D k ≤ D 0 := by
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
        have hkN : k ≤ N := Nat.lt_succ_iff.mp hk
        have hDk : D k ≤ D 0 := ih (Nat.le_succ_of_le hkN)
        have hstep_k := hstep_bound k hkN
        have hK₀_bd : K₀_max * γ * D k ≤ ε / 2 := calc
          K₀_max * γ * D k ≤ K₀_max * γ * D 0 := by gcongr
          _ ≤ ε / 2 := hγD0
        have hgap_pos : 0 < steinFisherInfo (rkhsKernel H₀) (ρs k) π - ε - K₀_max * γ * D k := by
          linarith [hnone k hkN]
        have hmul_pos : 0 < β * (β + 1) * γ := by positivity
        have hdiff_neg : D (k + 1) - D k < 0 := by
          calc D (k + 1) - D k
              ≤ -(β * (β + 1) * γ *
                  (steinFisherInfo (rkhsKernel H₀) (ρs k) π - ε - K₀_max * γ * D k)) := by
                  linarith [hstep_k]
            _ < 0 := neg_lt_zero.mpr (mul_pos hmul_pos hgap_pos)
        linarith
  have hstep_lt : ∀ i ≤ N, D (i + 1) - D i < -(β * (β + 1) * γ * (ε / 2)) := by
    intro i hi
    have hDi : D i ≤ D 0 := hD_le i (Nat.le_succ_of_le hi)
    have hK₀_bd : K₀_max * γ * D i ≤ ε / 2 := calc
      K₀_max * γ * D i ≤ K₀_max * γ * D 0 := by gcongr
      _ ≤ ε / 2 := hγD0
    have hgap_lt : ε / 2 < steinFisherInfo (rkhsKernel H₀) (ρs i) π - ε - K₀_max * γ * D i := by
      linarith [hnone i hi]
    have hmul_pos : 0 < β * (β + 1) * γ := by positivity
    calc D (i + 1) - D i
        ≤ -(β * (β + 1) * γ *
            (steinFisherInfo (rkhsKernel H₀) (ρs i) π - ε - K₀_max * γ * D i)) := by
            linarith [hstep_bound i hi]
      _ < -(β * (β + 1) * γ * (ε / 2)) := by
          exact neg_lt_neg (mul_lt_mul_of_pos_left hgap_lt hmul_pos)
  have htele : ∑ i ∈ Finset.range (N + 1), (D (i + 1) - D i) = D (N + 1) - D 0 :=
    Finset.sum_range_sub D (N + 1)
  have hsum_lt : D (N + 1) - D 0 <
      ∑ _i ∈ Finset.range (N + 1), (-(β * (β + 1) * γ * (ε / 2))) := by
    rw [← htele]
    exact Finset.sum_lt_sum
      (fun i hi ↦ (hstep_lt i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).le)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos N), hstep_lt 0 (Nat.zero_le N)⟩
  have hsum_val : ∑ _i ∈ Finset.range (N + 1), (-(β * (β + 1) * γ * (ε / 2))) =
      -((N : ℝ) + 1) * (β * (β + 1) * γ * (ε / 2)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  have hD0_le : D 0 ≤ ((N : ℝ) + 1) * (β * (β + 1) * γ * (ε / 2)) := by
    have hpos : 0 < β * (β + 1) * γ * (ε / 2) := by positivity
    calc D 0
        = (2 * D 0 / (β * (β + 1) * ε * γ)) * (β * (β + 1) * γ * (ε / 2)) := by
            field_simp [hβ_pos.ne', hβ1_pos.ne', hε.ne', hγ_pos.ne']
      _ ≤ ((N : ℝ) + 1) * (β * (β + 1) * γ * (ε / 2)) := mul_le_mul_of_nonneg_right hN hpos.le
  have hDN_pos : 0 < D (N + 1) := Real.exp_pos _
  rw [hsum_val] at hsum_lt
  linarith

end AsymptoticBetaPos

end Papers.arxiv_2210_00462
