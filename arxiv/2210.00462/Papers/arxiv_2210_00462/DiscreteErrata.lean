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

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.NumericalAnalysis.ScatteredData.PowerFunctionBound
public import Papers.arxiv_2210_00462.Defs
public import Papers.arxiv_2210_00462.GaussianRBF1D
public import Papers.arxiv_2210_00462.GaussianWitnesses

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2210_00462.AsymptoticBetaPos
import Papers.arxiv_2210_00462.DescentLemma
import Papers.arxiv_2210_00462.PopulationCalculus
import Papers.arxiv_2210_00462.RKHSBounds
import Papers.arxiv_2210_00462.TruncatedSteinIBP

/-!
# Counterexamples for Discrete-Time $\beta > 0$ Descent and Asymptotics

Compiling counterexamples refuting the $\beta > 0$ claim for `\label{eq:descentlemma}` and the
un-repaired $\beta > 0$ asymptotic statement `\label{eq:main}` of *Improved Stein Variational
Gradient Descent with Importance Weights* (`arXiv:2210.00462v1`, Lukang Sun and Peter Richtárik),
proved under standard Lean axioms.

## Main declarations

* `errata_descentlemma_beta_pos`: compiling counterexample refuting the claim at
  `iclr2023_conference.tex:442` that `\Cref{eq:descentlemma}` holds for $\beta > 0$.
* `errata_asymptotic_eq_and_missing_delta`: compiling counterexample refuting `\label{eq:main}`
  (`iclr2023_conference.tex:864`) under both `=` and `≤` due to omitting the Assumption 4
  truncation error $-\delta$.

## Source correspondence

* `iclr2023_conference.tex:424-442` (`\label{thm:main1}`, `\label{eq:descentlemma}`): $\beta > 0$
  Proposition 1 counterexample.
* `iclr2023_conference.tex:854-941` (`\label{thm:main}`, `\label{eq:main}`): equality and
  missing-$\delta$ counterexample for $\beta > 0$.
-/

public section

namespace Papers.arxiv_2210_00462

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix InnerProductSpace

/-! ### Helper Lemma for $\beta > 0$ Step Lower Bound -/

section ErrataHelpers

private lemma betaPos_step_lower_bound {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π V : EuclideanSpace ℝ (Fin d) → ℝ} {c L β M B C5 C3 γ : ℝ}
    (hβ_pos : 0 < β) (hM : 0 < M)
    (hc : 0 < c) (hV : IsPotentialLSmooth V L) (hπ_eq : ∀ x, π x = c * Real.exp (-V x))
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (hw : HasTruncatedWeightGradBound ρ π β M C5)
    (hC3 : ∀ x, |-⟪gradient V x, popLimitVecField (rkhsKernel H₀) ρ π β M x⟫_ℝ +
      eucDiv (popLimitVecField (rkhsKernel H₀) ρ π β M) x| ≤ C3)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hint_old : Integrable (fun x ↦ (ρ x / π x) ^ β * ρ x))
    (hint_wV : Integrable (fun x ↦ (ρ x / π x) ^ β * ρ x * ‖gradient V x‖))
    (hγ_pos : 0 < γ)
    (hγ1 : 6 * γ * (C5 + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π) ≤ 1)
    (hβγ_le1 : β * (γ * C3 + γ ^ 2 * (((L / 2) * M ^ 2 + 5 * (C5 + M) ^ 2) * B ^ 2 *
      steinFisherInfo (rkhsKernel H₀) ρ π)) ≤ 1) :
    let I_S := steinFisherInfo (rkhsKernel H₀) ρ π
    let I_M := ∫ x, ∫ y, (ρ x / π x) ^ β * min ((π x / ρ x) ^ β) M *
      steinIntegrand (rkhsKernel H₀) ρ π x y ∂(densityMeasure ρ) ∂(densityMeasure ρ)
    let K₂ := ((L / 2) * M ^ 2 + 5 * (C5 + M) ^ 2) * B ^ 2 * I_S
    let D := Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
      (densityMeasure ρ) (densityMeasure π)).toReal);
    -β * (β + 1) * γ * (I_M + (K₂ / (β + 1)) * γ * D) ≤
      Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
        (popLimitPushforward (rkhsKernel H₀) ρ π β M γ) (densityMeasure π)).toReal) - D := by
  intro I_S I_M K₂ D
  obtain ⟨hB0, _, _, _⟩ := (isKernelBoundedDeriv_def H₀ B).mp hH
  obtain ⟨hC5, _⟩ := (hasTruncatedWeightGradBound_def ρ π β M C5).mp hw
  have hV_c1 : ContDiff ℝ 1 V := ((isPotentialLSmooth_def V L).mp hV).2.1.of_le (by norm_num)
  have hI_nn : 0 ≤ I_S := steinFisherInfo_nonneg hρ hH hlog
  have hcontr : γ * ((C5 + M) * B * Real.sqrt I_S) < 1 := by
    have : 0 ≤ γ * ((C5 + M) * B * Real.sqrt I_S) := by positivity
    linarith [hγ1]
  let φ := popLimitMap (rkhsKernel H₀) ρ π β M γ
  let g := popLimitVecField (rkhsKernel H₀) ρ π β M
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (ρ x / π x) ^ β * ρ x
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ β * (Real.log (π x / π (φ x)) - Real.log |(fderiv ℝ φ x).det|)
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -⟪gradient V x, g x⟫_ℝ + eucDiv g x
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦
    mul_nonneg (Real.rpow_nonneg (div_pos (hρ.pos x) (hπ.pos x)).le _) (hρ.pos x).le
  have hw_meas : Measurable w :=
    ((hρ.measurable.div hπ.measurable).pow_const β).mul hρ.measurable
  have hf_meas : Measurable f := by
    let he := popLimitMapHomeomorph hρ hπ hH hlog hw hM hγ_pos.le hcontr
    have he_eq : (he : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = φ :=
      funext fun x ↦ popLimitMapHomeomorph_apply hρ hπ hH hlog hw hM hγ_pos.le hcontr x
    exact measurable_const.mul (((hπ.measurable.div (hπ.measurable.comp
      (he_eq ▸ he.continuous.measurable))).log).sub
        ((continuous_abs.measurable.comp (ContinuousLinearMap.continuous_det.measurable.comp
          (measurable_fderiv ℝ φ))).log))
  have hae_step := ae_step_log_ratio_bounds hc hV hπ_eq hρ hπ hH hlog hw hM hγ_pos.le hγ1
  let U : ℝ := β * (γ * C3 + γ ^ 2 * K₂)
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
      nlinarith [hx1, hγ_pos]
    have hhi : Real.log (π x / π (φ x)) - Real.log |(fderiv ℝ φ x).det| ≤
        γ * C3 + γ ^ 2 * K₂ := by
      have h2 := (abs_le.mp hGx).2
      nlinarith [hx2, hγ_pos]
    dsimp only [f, U]
    rw [abs_mul, abs_of_pos hβ_pos]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hlo, hhi⟩) hβ_pos.le
  have hwexp_eq : (fun x ↦ w x * Real.exp (f x)) =ᵐ[volume]
      fun x ↦ (ρ x / (π (φ x) * |(fderiv ℝ φ x).det|)) ^ β * ρ x := by
    filter_upwards [det_fderiv_popLimitMap_pos_ae hρ hπ hH hlog hw hM hγ_pos.le hcontr] with x hx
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
    have hle1 : f x ≤ 1 := (le_abs_self (f x)).trans (hx.trans hβγ_le1)
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nn x) (Real.exp_pos _).le), mul_comm (Real.exp 1)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle1) (hw_nn x)
  have hπ_int := hwexp_int.congr hwexp_eq
  have hcov := exp_mul_renyiDiv_popLimitMap_eq hρ hπ hH hlog hw hM hγ_pos.le hcontr
    (by linarith) hβ_pos.ne' hint_old hπ_int
  have hexp_old : D = ∫ x, w x :=
    exp_mul_renyiDiv_densityMeasure hρ hπ (by linarith) hβ_pos.ne' hint_old
  have hwf_int : Integrable (fun x ↦ w x * f x) := by
    refine (hint_old.const_mul U).mono' (hw_meas.mul hf_meas).aestronglyMeasurable ?_
    filter_upwards [hae_f_abs] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn x), mul_comm U]
    exact mul_le_mul_of_nonneg_left hx (hw_nn x)
  have hibp := truncated_stein_ibp hc hV_c1 hπ_eq hρ hπ hH hw hM hlog hint_old hint_wV
  have hG_w_int : Integrable (fun x ↦ w x * G x) := by
    have hi := (integrable_densityMeasure_iff hρ.measurable (fun x ↦ (hρ.pos x).le)).1 hibp.1
    refine hi.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [w, G]; rw [smul_eq_mul]; ring
  have hG_w_eq : ∫ x, w x * G x = -(β + 1) * I_M := by
    have h1 : ∫ x, w x * G x =
        ∫ x, (ρ x / π x) ^ β * (-⟪gradient V x, g x⟫_ℝ + eucDiv g x) ∂(densityMeasure ρ) := by
      rw [integral_densityMeasure hρ.measurable (fun x ↦ (hρ.pos x).le)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [w, G]; rw [smul_eq_mul]; ring
    exact h1.trans hibp.2
  have hlhs_ge_f : ∫ x, w x * f x ≤ (∫ x, w x * Real.exp (f x)) - ∫ x, w x := by
    rw [← integral_sub hwexp_int hint_old]
    refine integral_mono hwf_int (hwexp_int.sub hint_old) fun x ↦ ?_
    have hexp := Real.add_one_le_exp (f x)
    nlinarith [hw_nn x]
  have hf_ge_G : (β * γ) * (∫ x, w x * G x) - (β * γ ^ 2 * K₂) * ∫ x, w x ≤ ∫ x, w x * f x := by
    have hint_lhs : Integrable (fun x ↦ (β * γ) * (w x * G x) - (β * γ ^ 2 * K₂) * w x) :=
      (hG_w_int.const_mul _).sub (hint_old.const_mul _)
    calc (β * γ) * (∫ x, w x * G x) - (β * γ ^ 2 * K₂) * ∫ x, w x
        = ∫ x, ((β * γ) * (w x * G x) - (β * γ ^ 2 * K₂) * w x) := by
          rw [integral_sub (hG_w_int.const_mul _) (hint_old.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ ∫ x, w x * f x := by
          refine integral_mono_ae hint_lhs hwf_int ?_
          filter_upwards [hae_step] with x hx
          have h1 : β * (γ * G x - γ ^ 2 * K₂) ≤ f x :=
            mul_le_mul_of_nonneg_left hx.1 hβ_pos.le
          have h2 := mul_le_mul_of_nonneg_left h1 (hw_nn x)
          exact h2.trans_eq' (by ring)
  dsimp only [D]
  rw [popLimitPushforward_def, hcov, show ∫ x, (ρ x / π x) ^ β * (Real.exp (β * (Real.log
      (π x / π (φ x)) - Real.log |(fderiv ℝ φ x).det|)) - 1) ∂(densityMeasure ρ) =
      (∫ x, w x * Real.exp (f x)) - ∫ x, w x by
    rw [integral_densityMeasure hρ.measurable (fun x ↦ (hρ.pos x).le),
      ← integral_sub hwexp_int hint_old]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [w, f]; rw [smul_eq_mul]; ring]
  rw [hG_w_eq, ← hexp_old] at hf_ge_G
  have hβ1_ne : β + 1 ≠ 0 := by linarith
  have heq : (β * γ) * (-(β + 1) * I_M) - (β * γ ^ 2 * K₂) * D =
      -β * (β + 1) * γ * (I_M + (K₂ / (β + 1)) * γ * D) := by
    field_simp [hβ1_ne]; ring
  have hgoal_eq : (∫ x, w x * Real.exp (f x)) - ∫ x, w x =
      (∫ x, w x * Real.exp (f x)) - D := by rw [← hexp_old]
  linarith [hlhs_ge_f, hf_ge_G, hgoal_eq, heq]

end ErrataHelpers

/-! ### $\beta > 0$ Descent and Asymptotic Equality / Missing-$\delta$ Counterexamples -/

section BetaPosAndAsymptoticErrata

/-- **Errata counterexample (`iclr2023_conference.tex:442`, `\Cref{eq:descentlemma}` for
$\beta > 0$)**: refutes the printed claim that Proposition 1's lower bound
`\Cref{eq:descentlemma}` also holds when $\beta > 0$ under the same assumptions and step-size
conditions (428)–(430). For `β = 1`, `ρ = gaussian1D 1 1`, `π = stdGaussian1D`,
`potentialQuad1D x = (x 0)^2 / 2`, `δ = I_S / 4`, and sufficiently small `γ > 0`, all
assumptions and (428)–(430) hold, yet the change
$e^{\beta D_{\beta+1}(\rho_{n+1}\mid\pi)} - e^{\beta D_{\beta+1}(\rho_n\mid\pi)}$ is strictly
less than $-\beta(\beta+1)\gamma(\frac{1}{2} I_{\mathrm{Stein}}(\rho_n\mid\pi) - \delta)$. -/
theorem errata_descentlemma_beta_pos :
    let hk := RadialBasis.posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin 1))
      (by norm_num : (0 : ℝ) < 1 / 2)
    let _ : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin 1)) ℝ := hk.rkhs
    let ρ := gaussian1D 1 1 one_pos
    let π := stdGaussian1D
    let β : ℝ := 1
    let I_S := steinFisherInfo (rkhsKernel hk.KolmogorovSpace) ρ π
    let δ := I_S / 4
    ∃ M C5 γ : ℝ, 0 < β ∧ 0 < M ∧ 0 ≤ C5 ∧ 0 < γ ∧ 0 < δ ∧ 2 * δ ≤ I_S ∧
      IsPotentialLSmooth potentialQuad1D 1 ∧
      (∀ x, π x = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-potentialQuad1D x)) ∧
      IsSmoothProbDensity ρ ∧ IsSmoothProbDensity π ∧
      IsKernelBoundedDeriv hk.KolmogorovSpace 1 ∧
      HasTruncationApprox (rkhsKernel hk.KolmogorovSpace) ρ π β δ M ∧
      HasTruncatedWeightGradBound ρ π β M C5 ∧
      Integrable (logRatioGrad ρ π) (densityMeasure ρ) ∧
      Integrable (fun x ↦ (ρ x / π x) ^ β * ρ x * ‖gradient potentialQuad1D x‖) ∧
      γ ≤ 1 / (6 * (C5 + M) * 1 * Real.sqrt I_S) ∧
      γ ≤ 2 * (β + 1) * (I_S - δ) /
        (1 ^ 2 * I_S * (1 * M ^ 2 + 10 * (C5 + M) ^ 2)) ∧
      γ ≤ (β + 1) / (1 ^ 2 * (1 * M ^ 2 + 10 * (C5 + M) ^ 2)) ∧
      Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
          (popLimitPushforward (rkhsKernel hk.KolmogorovSpace) ρ π β M γ)
          (densityMeasure π)).toReal) -
        Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
          (densityMeasure ρ) (densityMeasure π)).toReal) <
        -β * (β + 1) * γ * ((1 / 2 : ℝ) * I_S - δ) := by
  intro hk _ ρ π β I_S δ
  have hρ := isSmoothProbDensity_gaussian1D 1 1 one_pos
  have hπ := isSmoothProbDensity_stdGaussian1D
  have hH := isKernelBoundedDeriv_rbf_half
  have hlog := integrable_logRatioGrad_gaussian1D 1
  have hint_old := integrable_rpow_ratio_mul_gaussian1D 1 β
  have hint_wV := integrable_rpow_ratio_mul_norm_grad_potentialQuad1D 1 β
  have hI_eq : I_S = 1 / Real.sqrt 3 := by
    simpa [I_S] using steinFisherInfo_gaussian1D 1
  have hI_pos : 0 < I_S := by rw [hI_eq]; positivity
  have hδ_pos : 0 < δ := by positivity
  have hI_ge : 2 * δ ≤ I_S := by dsimp [δ]; linarith
  obtain ⟨M, hM, htrunc⟩ := exists_hasTruncationApprox_of_integrable hρ hπ
    (integrable_steinIntegrand_of_integrable_logRatioGrad hρ hH hlog) β hδ_pos
  let C5 : ℝ := |β| * |1| * M
  have hw := hasTruncatedWeightGradBound_gaussian1D 1 β M hM
  let C3 : ℝ := M * (|1| / Real.sqrt 2) * (1 + |1|) + (C5 + M) * 1 * Real.sqrt I_S
  have hC3 := global_C3_bound_gaussian1D 1 β M hM
  let K₂ : ℝ := ((1 / 2 : ℝ) * M ^ 2 + 5 * (C5 + M) ^ 2) * 1 ^ 2 * I_S
  let K₀ : ℝ := (K₂ + β * (C3 + 1) ^ 2) / (β + 1)
  have hK₂_nn : 0 ≤ K₂ := by dsimp [K₂, C5]; positivity
  have hC3_nn : 0 ≤ C3 := by dsimp [C3, C5]; positivity
  have hK₀_pos : 0 < K₀ := by dsimp [K₀, β]; positivity
  let b₁ : ℝ := 1 / (6 * (C5 + M) * 1 * Real.sqrt I_S)
  let b₂ : ℝ := 2 * (β + 1) * (I_S - δ) /
    (1 ^ 2 * I_S * (1 * M ^ 2 + 10 * (C5 + M) ^ 2))
  let b₃ : ℝ := (β + 1) / (1 ^ 2 * (1 * M ^ 2 + 10 * (C5 + M) ^ 2))
  let D : ℝ := Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
    (densityMeasure ρ) (densityMeasure π)).toReal)
  have hD_pos : 0 < D := Real.exp_pos _
  let b₄ : ℝ := 1 / (K₂ + 1)
  let b₅ : ℝ := 1 / (β * (C3 + K₂ + 1) + 1)
  let b₆ : ℝ := I_S / (4 * K₀ * D)
  have hb₁ : 0 < b₁ := by dsimp [b₁, C5]; positivity
  have hb₂ : 0 < b₂ := by
    dsimp [b₂, C5, β, δ]
    have hIS : 0 < I_S - I_S / 4 := by linarith
    have hβ1 : (0 : ℝ) < 1 + 1 := by norm_num
    positivity
  have hb₃ : 0 < b₃ := by
    dsimp [b₃, C5, β]
    have hβ1 : (0 : ℝ) < 1 + 1 := by norm_num
    positivity
  have hb₄ : 0 < b₄ := by dsimp [b₄]; positivity
  have hb₅ : 0 < b₅ := by dsimp [b₅, β]; positivity
  have hb₆ : 0 < b₆ := by dsimp [b₆]; positivity
  let γ : ℝ := min 1 (min b₁ (min b₂ (min b₃ (min b₄ (min b₅ b₆)))))
  have hγ_pos : 0 < γ := by positivity
  have hγ_le1 : γ ≤ 1 := min_le_left _ _
  have hγ1 : γ ≤ b₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hγ2 : γ ≤ b₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ3 : γ ≤ b₃ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hγ4 : γ ≤ b₄ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hγ5 : γ ≤ b₅ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hγ6 : γ ≤ b₆ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hγ_s1 : 6 * γ * (C5 + M) * 1 * Real.sqrt I_S ≤ 1 := by
    have hCM : C5 + M ≠ 0 := by dsimp [C5]; positivity
    have hden_pos : 0 < 6 * (C5 + M) * 1 * Real.sqrt I_S := by dsimp [C5]; positivity
    calc 6 * γ * (C5 + M) * 1 * Real.sqrt I_S
        = γ * (6 * (C5 + M) * 1 * Real.sqrt I_S) := by ring
      _ ≤ b₁ * (6 * (C5 + M) * 1 * Real.sqrt I_S) := mul_le_mul_of_nonneg_right hγ1 hden_pos.le
      _ = 1 := by dsimp [b₁]; field_simp [hden_pos.ne', hCM]
  have hγK₂ : γ * K₂ ≤ 1 := by
    calc γ * K₂ ≤ γ * (K₂ + 1) := mul_le_mul_of_nonneg_left (by linarith) hγ_pos.le
      _ ≤ b₄ * (K₂ + 1) := mul_le_mul_of_nonneg_right hγ4 (by linarith)
      _ = 1 := by dsimp [b₄]; field_simp [(by linarith : K₂ + 1 ≠ 0)]
  have hβγ_le1 : β * (γ * C3 + γ ^ 2 * K₂) ≤ 1 := by
    calc β * (γ * C3 + γ ^ 2 * K₂) ≤ β * (γ * C3 + γ * K₂) := by
          gcongr; nlinarith [hγ_pos, hγ_le1]
      _ = γ * (β * (C3 + K₂)) := by ring
      _ ≤ γ * (β * (C3 + K₂ + 1) + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ hγ_pos.le; dsimp [β]; linarith
      _ ≤ b₅ * (β * (C3 + K₂ + 1) + 1) := by
          refine mul_le_mul_of_nonneg_right hγ5 ?_; dsimp [β]; positivity
      _ = 1 := by
          dsimp [b₅]
          field_simp [(by dsimp [β]; positivity : β * (C3 + K₂ + 1) + 1 ≠ 0)]
  have hprop2 := betaSVGDPop_asymptotic_beta_pos_repaired (by norm_num : (0 : ℝ) < β)
    (by positivity : (0 : ℝ) < 1 / Real.sqrt (2 * Real.pi))
    isPotentialLSmooth_potentialQuad1D stdGaussian1D_eq_potential hρ hπ hH htrunc hw hC3 hlog
    hint_old hint_wV hγ_pos.le hγ_s1 hγK₂ hβγ_le1
  have hK₀_bd : K₀ * γ * D ≤ I_S / 4 := by
    calc K₀ * γ * D ≤ K₀ * b₆ * D := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hγ6 hK₀_pos.le) hD_pos.le
      _ = I_S / 4 := by dsimp [b₆]; field_simp [hK₀_pos.ne', hD_pos.ne']
  have hgap : (1 / 2 : ℝ) * I_S - δ < I_S - δ - K₀ * γ * D := by
    dsimp [δ]; linarith [hI_pos, hK₀_bd]
  have hmul_pos : 0 < β * (β + 1) * γ := by dsimp [β]; positivity
  have hstrict : -β * (β + 1) * γ * (I_S - δ - K₀ * γ * D) <
      -β * (β + 1) * γ * ((1 / 2 : ℝ) * I_S - δ) := by
    have := mul_lt_mul_of_pos_left hgap hmul_pos
    linarith
  exact ⟨M, C5, γ, by norm_num, hM, by dsimp [C5]; positivity, hγ_pos, hδ_pos, hI_ge,
    isPotentialLSmooth_potentialQuad1D, stdGaussian1D_eq_potential, hρ, hπ, hH, htrunc, hw, hlog,
    hint_wV, hγ1, hγ2, hγ3, hprop2.trans_lt hstrict⟩

/-- **Errata counterexample (`iclr2023_conference.tex:864`, `\label{eq:main}`)** refuting both
the printed equality `=` and the omission of the Assumption 4 truncation error $-\delta$: on
`EuclideanSpace ℝ (Fin 1)` with Gaussian RBF kernel (`t = 1/2, B = 1`), `π = stdGaussian1D`,
`ρ = gaussian1D 1 1`, `β = 1`, `M = 1`, `C5 = 1`, and `δ = I_S - I_M ∈ (0, I_S)`, for every
proposed `\mathcal{O}(\gamma)` constant `C_O : ℝ` and all sufficiently small `γ > 0`, all
assumptions and contraction bounds of Proposition 2 hold, yet
$-\beta(\beta+1)\gamma (I_{\mathrm{Stein}}(\rho \mid \pi) - C_{\mathcal{O}} \gamma e^{\beta
D_{\beta+1}(\rho\mid\pi)}) < e^{\beta D_{\beta+1}(\rho_{n+1}\mid\pi)} - e^{\beta
D_{\beta+1}(\rho_n\mid\pi)}$. -/
theorem errata_asymptotic_eq_and_missing_delta :
    let hk := RadialBasis.posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin 1))
      (by norm_num : (0 : ℝ) < 1 / 2)
    let _ : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin 1)) ℝ := hk.rkhs
    let ρ := gaussian1D 1 1 one_pos
    let π := stdGaussian1D
    let β : ℝ := 1
    let M : ℝ := 1
    let C5 : ℝ := 1
    let I_S := steinFisherInfo (rkhsKernel hk.KolmogorovSpace) ρ π
    let I_M := ∫ x, ∫ y, (ρ x / π x) ^ β * min ((π x / ρ x) ^ β) M *
      steinIntegrand (rkhsKernel hk.KolmogorovSpace) ρ π x y
      ∂(densityMeasure ρ) ∂(densityMeasure ρ)
    let δ := I_S - I_M
    let C3 := M * (|1| / Real.sqrt 2) * (1 + |1|) + (C5 + M) * 1 * Real.sqrt I_S
    0 < β ∧ 0 < δ ∧ δ ≤ I_S ∧
      IsPotentialLSmooth potentialQuad1D 1 ∧
      (∀ x, π x = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-potentialQuad1D x)) ∧
      IsSmoothProbDensity ρ ∧ IsSmoothProbDensity π ∧
      IsKernelBoundedDeriv hk.KolmogorovSpace 1 ∧
      HasTruncationApprox (rkhsKernel hk.KolmogorovSpace) ρ π β δ M ∧
      HasTruncatedWeightGradBound ρ π β M C5 ∧
      (∀ x, |-⟪gradient potentialQuad1D x,
          popLimitVecField (rkhsKernel hk.KolmogorovSpace) ρ π β M x⟫_ℝ +
        eucDiv (popLimitVecField (rkhsKernel hk.KolmogorovSpace) ρ π β M) x| ≤ C3) ∧
      Integrable (logRatioGrad ρ π) (densityMeasure ρ) ∧
      Integrable (fun x ↦ (ρ x / π x) ^ β * ρ x) ∧
      Integrable (fun x ↦ (ρ x / π x) ^ β * ρ x * ‖gradient potentialQuad1D x‖) ∧
      ∀ C_O : ℝ, ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ∈ Ioo 0 γ₀,
        6 * γ * (C5 + M) * 1 * Real.sqrt I_S ≤ 1 ∧
        γ * (((1 / 2 : ℝ) * M ^ 2 + 5 * (C5 + M) ^ 2) * 1 ^ 2 * I_S) ≤ 1 ∧
        β * (γ * C3 + γ ^ 2 *
          (((1 / 2 : ℝ) * M ^ 2 + 5 * (C5 + M) ^ 2) * 1 ^ 2 * I_S)) ≤ 1 ∧
        -β * (β + 1) * γ * (I_S - C_O * γ *
          Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
            (densityMeasure ρ) (densityMeasure π)).toReal)) <
          Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
            (popLimitPushforward (rkhsKernel hk.KolmogorovSpace) ρ π β M γ)
            (densityMeasure π)).toReal) -
          Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
            (densityMeasure ρ) (densityMeasure π)).toReal) := by
  intro hk _ ρ π β M C5 I_S I_M δ C3
  have hρ := isSmoothProbDensity_gaussian1D 1 1 one_pos
  have hπ := isSmoothProbDensity_stdGaussian1D
  have hH := isKernelBoundedDeriv_rbf_half
  have hlog := integrable_logRatioGrad_gaussian1D 1
  have hint_old := integrable_rpow_ratio_mul_gaussian1D 1 β
  have hint_wV := integrable_rpow_ratio_mul_norm_grad_potentialQuad1D 1 β
  have hw : HasTruncatedWeightGradBound ρ π β M C5 := by
    simpa [C5, β, M] using hasTruncatedWeightGradBound_gaussian1D 1 β M one_pos
  have hC3' := global_C3_bound_gaussian1D 1 β M one_pos
  have hC3 : ∀ x, |-⟪gradient potentialQuad1D x,
        popLimitVecField (rkhsKernel hk.KolmogorovSpace) ρ π β M x⟫_ℝ +
      eucDiv (popLimitVecField (rkhsKernel hk.KolmogorovSpace) ρ π β M) x| ≤ C3 := fun x ↦
    (hC3' x).trans_eq (by dsimp [C3, C5, β, M]; simp [abs_one]; rfl)
  have ht₀ : M * (ρ (lineToEuc1D (-1)) / π (lineToEuc1D (-1))) ^ β < 1 := by
    dsimp [M, β, ρ, π]
    rw [gaussian1D_div_stdGaussian1D, lineToEuc1D_apply, Real.rpow_one, one_mul,
      Real.exp_lt_one_iff]
    norm_num
  obtain ⟨hIM_nn, -, hδ_pos, -, -, htrunc⟩ :=
    truncation_gap_1d_properties 1 β M one_pos one_ne_zero (-1) ht₀
  have hδ_le : δ ≤ I_S := by dsimp [δ]; linarith
  refine ⟨one_pos, hδ_pos, hδ_le, isPotentialLSmooth_potentialQuad1D, stdGaussian1D_eq_potential,
    hρ, hπ, hH, htrunc, hw, hC3, hlog, hint_old, hint_wV, fun C_O ↦ ?_⟩
  let K₂ : ℝ := ((1 / 2 : ℝ) * M ^ 2 + 5 * (C5 + M) ^ 2) * 1 ^ 2 * I_S
  let D : ℝ := Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
    (densityMeasure ρ) (densityMeasure π)).toReal)
  have hD_pos : 0 < D := Real.exp_pos _
  have hI_nn : 0 ≤ I_S := steinFisherInfo_nonneg hρ hH hlog
  have hK₂_nn : 0 ≤ K₂ := by dsimp [K₂, C5, M]; positivity
  have hC3_nn : 0 ≤ C3 := by dsimp [C3, C5, M]; positivity
  let denom_gap : ℝ := (K₂ / 2 + |C_O| + 1) * D
  have hdenom_pos : 0 < denom_gap := by dsimp [denom_gap]; positivity
  let γ₀ : ℝ := min (1 / (6 * (C5 + M) * 1 * Real.sqrt I_S + 1))
    (min (1 / (K₂ + 1)) (min (1 / (β * (C3 + K₂ + 1) + 1)) (δ / denom_gap)))
  have hγ₀_pos : 0 < γ₀ := by
    have : 0 < β * (C3 + K₂ + 1) + 1 := by dsimp [β]; positivity
    positivity
  refine ⟨γ₀, hγ₀_pos, fun γ ⟨hγ_pos, hγ_lt⟩ ↦ ?_⟩
  have hγ1 : 6 * γ * (C5 + M) * 1 * Real.sqrt I_S ≤ 1 := by
    have h1 := hγ_lt.le.trans (min_le_left _ _)
    have hden : 0 < 6 * (C5 + M) * 1 * Real.sqrt I_S + 1 := by dsimp [C5]; positivity
    calc 6 * γ * (C5 + M) * 1 * Real.sqrt I_S
        ≤ γ * (6 * (C5 + M) * 1 * Real.sqrt I_S + 1) := by nlinarith [hγ_pos]
      _ ≤ (1 / (6 * (C5 + M) * 1 * Real.sqrt I_S + 1)) *
            (6 * (C5 + M) * 1 * Real.sqrt I_S + 1) := mul_le_mul_of_nonneg_right h1 hden.le
      _ = 1 := one_div_mul_cancel hden.ne'
  have hγK₂ : γ * K₂ ≤ 1 := by
    have h2 := hγ_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc γ * K₂ ≤ γ * (K₂ + 1) := mul_le_mul_of_nonneg_left (by linarith) hγ_pos.le
      _ ≤ (1 / (K₂ + 1)) * (K₂ + 1) := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = 1 := one_div_mul_cancel (by linarith)
  have hβγ_le1 : β * (γ * C3 + γ ^ 2 * K₂) ≤ 1 := by
    have h3 := hγ_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
    have hγ_le1 : γ ≤ 1 := by
      have : γ ≤ 1 / (K₂ + 1) := hγ_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      exact this.trans ((div_le_one (by linarith)).2 (by linarith))
    have hd3 : 0 < β * (C3 + K₂ + 1) + 1 := by dsimp [β]; positivity
    calc β * (γ * C3 + γ ^ 2 * K₂) ≤ β * (γ * C3 + γ * K₂) := by
          gcongr; nlinarith [hγ_pos, hγ_le1]
      _ = γ * (β * (C3 + K₂)) := by ring
      _ ≤ γ * (β * (C3 + K₂ + 1) + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ hγ_pos.le; dsimp [β]; linarith
      _ ≤ (1 / (β * (C3 + K₂ + 1) + 1)) * (β * (C3 + K₂ + 1) + 1) :=
          mul_le_mul_of_nonneg_right h3 hd3.le
      _ = 1 := one_div_mul_cancel hd3.ne'
  have hlhs_lb := betaPos_step_lower_bound (by norm_num : (0 : ℝ) < β) one_pos
    (by positivity : (0 : ℝ) < 1 / Real.sqrt (2 * Real.pi))
    isPotentialLSmooth_potentialQuad1D stdGaussian1D_eq_potential hρ hπ hH hw hC3 hlog
    hint_old hint_wV hγ_pos hγ1 hβγ_le1
  have hγ_tail : (K₂ / 2 + |C_O|) * γ * D < δ := by
    have h4 : γ < δ / denom_gap := lt_of_lt_of_le hγ_lt
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hmul : γ * denom_gap < δ := (lt_div_iff₀ hdenom_pos).1 h4
    calc (K₂ / 2 + |C_O|) * γ * D < (K₂ / 2 + |C_O| + 1) * γ * D := by
          have : 0 < γ * D := mul_pos hγ_pos hD_pos
          linarith
      _ = γ * denom_gap := by dsimp [denom_gap]; ring
      _ < δ := hmul
  have hstrict_gap : I_M + (K₂ / 2) * γ * D < I_S - C_O * γ * D := by
    have hC : C_O * γ * D ≤ |C_O| * γ * D :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self C_O) hγ_pos.le) hD_pos.le
    have hsplit : (K₂ / 2) * γ * D + |C_O| * γ * D = (K₂ / 2 + |C_O|) * γ * D := by ring
    dsimp [δ] at hγ_tail
    linarith [hγ_tail, hsplit, hC]
  have hmul_pos : 0 < β * (β + 1) * γ := by dsimp [β]; positivity
  have hrhs_lt : -β * (β + 1) * γ * (I_S - C_O * γ * D) <
      -β * (β + 1) * γ * (I_M + (K₂ / (β + 1)) * γ * D) := by
    have hβ_eq : (β + 1 : ℝ) = 2 := by dsimp [β]; norm_num
    rw [hβ_eq]
    have := mul_lt_mul_of_pos_left hstrict_gap hmul_pos
    linarith
  exact ⟨hγ1, hγK₂, hβγ_le1, hrhs_lt.trans_le hlhs_lb⟩

end BetaPosAndAsymptoticErrata

end Papers.arxiv_2210_00462
