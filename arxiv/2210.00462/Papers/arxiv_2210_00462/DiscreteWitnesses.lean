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

import Papers.arxiv_2210_00462.AsymptoticBetaPos
import Papers.arxiv_2210_00462.DescentLemma
import Papers.arxiv_2210_00462.RKHSBounds
import Papers.arxiv_2210_00462.TruncatedSteinIBP

/-!
# Discrete-Time Non-Vacuity Witnesses for Proposition 1 and Repaired Proposition 2

Joint non-vacuity witnesses on explicit 1D Gaussian densities (`gaussian1D 1 1`, `stdGaussian1D`)
and the Gaussian RBF RKHS (`RadialBasis.gaussianKernel (1 / 2)`) for Proposition 1
(`\label{thm:main1}`) and repaired Proposition 2 (`\label{thm:main}`) of *Improved Stein Variational
Gradient Descent with Importance Weights* (`arXiv:2210.00462v1`, Lukang Sun and Peter Richtárik),
proved under standard Lean axioms.

## Main declarations

* `betaSVGDPop_neg_witness`: joint non-vacuity witness for `betaSVGDPop_descent_lemma`
  (Proposition 1, `\label{thm:main1}`) at $\beta = -1/2$, $\rho = \mathcal{N}(1, 1)$,
  $\pi = \mathcal{N}(0, 1)$, verifying all standing assumptions and step-size bounds jointly.
* `betaSVGDPop_pos_witness`: joint non-vacuity witness for
  `betaSVGDPop_asymptotic_beta_pos_repaired` (repaired Proposition 2, `\label{thm:main}`) at
  $\beta = 1$, $\rho = \mathcal{N}(1, 1)$, $\pi = \mathcal{N}(0, 1)$.

## Source correspondence

* `iclr2023_conference.tex:424-440` (`\label{thm:main1}`, `\label{eq:descentlemma}`): Proposition 1
  non-vacuity witness.
* `iclr2023_conference.tex:854-941` (`\label{thm:main}`, `\label{eq:main}`): repaired Proposition 2
  non-vacuity witness.
-/

public section

namespace Papers.arxiv_2210_00462

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix InnerProductSpace

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

/-! ### Joint Non-Vacuity Witnesses for Proposition 1 and Repaired Proposition 2 -/

section NonVacuityWitnesses

private lemma gaussian1D_one_ne_stdGaussian1D : gaussian1D 1 1 one_pos ≠ stdGaussian1D := fun h ↦ by
  have h0 := congrFun h 0
  have hdiv := gaussian1D_div_stdGaussian1D 1 0
  have h0z : (0 : E1) 0 = 0 := rfl
  rw [h0, div_self (stdGaussian1D_pos 0).ne', h0z, mul_zero, zero_sub, one_pow] at hdiv
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 2 : ℝ) < 0)]

/-- **Joint non-vacuity witness for Proposition 1** (`betaSVGDPop_descent_lemma`):
on `EuclideanSpace ℝ (Fin 1)` with Gaussian RBF kernel (`t = 1/2, B = 1`), potential
`potentialQuad1D x = (x 0)^2 / 2` (`L = 1`), target `π = stdGaussian1D`, initial density
`ρ = gaussian1D 1 1` (`ρ ≠ π`), `β = -1/2`, and `δ = I_S / 4 > 0`, there exist `M > 0`,
`C5 ≥ 0`, and `γ > 0` simultaneously satisfying every hypothesis and the descent conclusion of
Proposition 1. -/
theorem betaSVGDPop_neg_witness :
    let hk := RadialBasis.posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin 1))
      (by norm_num : (0 : ℝ) < 1 / 2)
    let _ : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin 1)) ℝ := hk.rkhs
    let ρ := gaussian1D 1 1 one_pos
    let π := stdGaussian1D
    let β : ℝ := -1 / 2
    let I_S := steinFisherInfo (rkhsKernel hk.KolmogorovSpace) ρ π
    let δ := I_S / 4
    ρ ≠ π ∧ 0 < I_S ∧
      ∃ M C5 γ : ℝ, 0 < M ∧ 0 ≤ C5 ∧ 0 < γ ∧ 0 < δ ∧ 2 * δ ≤ I_S ∧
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
            (densityMeasure ρ) (densityMeasure π)).toReal) ≥
          -β * (β + 1) * γ * ((1 / 2 : ℝ) * I_S - δ) := by
  intro hk _ ρ π β I_S δ
  have hρ := isSmoothProbDensity_gaussian1D 1 1 one_pos
  have hπ := isSmoothProbDensity_stdGaussian1D
  have hH := isKernelBoundedDeriv_rbf_half
  have hlog := integrable_logRatioGrad_gaussian1D 1
  have hint_wV := integrable_rpow_ratio_mul_norm_grad_potentialQuad1D 1 β
  have hI_eq : I_S = 1 / Real.sqrt 3 := by
    simpa [I_S] using steinFisherInfo_gaussian1D 1
  have hI_pos : 0 < I_S := by rw [hI_eq]; positivity
  have hδ_pos : 0 < δ := by positivity
  have hI_ge : 2 * δ ≤ I_S := by dsimp [δ]; linarith
  have hne : ρ ≠ π := gaussian1D_one_ne_stdGaussian1D
  obtain ⟨M, hM, htrunc⟩ := exists_hasTruncationApprox_of_integrable hρ hπ
    (integrable_steinIntegrand_of_integrable_logRatioGrad hρ hH hlog) β hδ_pos
  let C5 : ℝ := |β| * |1| * M
  have hw := hasTruncatedWeightGradBound_gaussian1D 1 β M hM
  let b₁ : ℝ := 1 / (6 * (C5 + M) * 1 * Real.sqrt I_S)
  let b₂ : ℝ := 2 * (β + 1) * (I_S - δ) /
    (1 ^ 2 * I_S * (1 * M ^ 2 + 10 * (C5 + M) ^ 2))
  let b₃ : ℝ := (β + 1) / (1 ^ 2 * (1 * M ^ 2 + 10 * (C5 + M) ^ 2))
  have hb₁ : 0 < b₁ := by dsimp [b₁, C5]; positivity
  have hb₂ : 0 < b₂ := by
    dsimp [b₂, C5, β, δ]
    have hIS : 0 < I_S - I_S / 4 := by linarith
    have hβ1 : (0 : ℝ) < -1 / 2 + 1 := by norm_num
    positivity
  have hb₃ : 0 < b₃ := by
    dsimp [b₃, C5, β]
    have hβ1 : (0 : ℝ) < -1 / 2 + 1 := by norm_num
    positivity
  let γ : ℝ := min b₁ (min b₂ b₃)
  have hγ_pos : 0 < γ := lt_min hb₁ (lt_min hb₂ hb₃)
  have hγ1 : γ ≤ b₁ := min_le_left _ _
  have hγ2 : γ ≤ b₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hγ3 : γ ≤ b₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hconc := betaSVGDPop_descent_lemma (by norm_num : (-1 : ℝ) < β)
    (by norm_num : β < 0) hδ_pos hI_ge (by positivity : (0 : ℝ) < 1 / Real.sqrt (2 * Real.pi))
    isPotentialLSmooth_potentialQuad1D stdGaussian1D_eq_potential hρ hπ hH htrunc hw hlog hint_wV
    hγ_pos hγ1 hγ2 hγ3
  exact ⟨hne, hI_pos, M, C5, γ, hM, by dsimp [C5]; positivity, hγ_pos, hδ_pos, hI_ge,
    isPotentialLSmooth_potentialQuad1D, stdGaussian1D_eq_potential, hρ, hπ, hH, htrunc, hw, hlog,
    hint_wV, hγ1, hγ2, hγ3, hconc⟩

/-- **Joint non-vacuity witness for repaired Proposition 2**
(`betaSVGDPop_asymptotic_beta_pos_repaired`): on `EuclideanSpace ℝ (Fin 1)` with Gaussian RBF
kernel (`t = 1/2, B = 1`), potential `potentialQuad1D x = (x 0)^2 / 2` (`L = 1`), target
`π = stdGaussian1D`, initial density `ρ = gaussian1D 1 1` (`ρ ≠ π`), `β = 1`, and
`δ = I_S / 4 > 0`, there exist `M > 0`, `C5 ≥ 0`, `C3 ≥ 0`, and `γ > 0` jointly satisfying
every hypothesis and the conclusion of `betaSVGDPop_asymptotic_beta_pos_repaired`. -/
theorem betaSVGDPop_pos_witness :
    let hk := RadialBasis.posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin 1))
      (by norm_num : (0 : ℝ) < 1 / 2)
    let _ : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin 1)) ℝ := hk.rkhs
    let ρ := gaussian1D 1 1 one_pos
    let π := stdGaussian1D
    let β : ℝ := 1
    let I_S := steinFisherInfo (rkhsKernel hk.KolmogorovSpace) ρ π
    let δ := I_S / 4
    ρ ≠ π ∧ 0 < I_S ∧
      ∃ M C5 C3 γ : ℝ, 0 < M ∧ 0 ≤ C5 ∧ 0 ≤ C3 ∧ 0 < γ ∧ 0 < δ ∧ δ ≤ I_S ∧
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
        6 * γ * (C5 + M) * 1 * Real.sqrt I_S ≤ 1 ∧
        γ * (((1 / 2 : ℝ) * M ^ 2 + 5 * (C5 + M) ^ 2) * 1 ^ 2 * I_S) ≤ 1 ∧
        β * (γ * C3 + γ ^ 2 *
          (((1 / 2 : ℝ) * M ^ 2 + 5 * (C5 + M) ^ 2) * 1 ^ 2 * I_S)) ≤ 1 ∧
        Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
            (popLimitPushforward (rkhsKernel hk.KolmogorovSpace) ρ π β M γ)
            (densityMeasure π)).toReal) -
          Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
            (densityMeasure ρ) (densityMeasure π)).toReal) ≤
          -β * (β + 1) * γ * (I_S - δ -
            ((((1 / 2 : ℝ) * M ^ 2 + 5 * (C5 + M) ^ 2) * 1 ^ 2 * I_S + β * (C3 + 1) ^ 2) /
              (β + 1)) * γ *
            Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
              (densityMeasure ρ) (densityMeasure π)).toReal)) := by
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
  have hδ_le : δ ≤ I_S := by dsimp [δ]; linarith
  have hne : ρ ≠ π := gaussian1D_one_ne_stdGaussian1D
  obtain ⟨M, hM, htrunc⟩ := exists_hasTruncationApprox_of_integrable hρ hπ
    (integrable_steinIntegrand_of_integrable_logRatioGrad hρ hH hlog) β hδ_pos
  let C5 : ℝ := |β| * |1| * M
  have hw := hasTruncatedWeightGradBound_gaussian1D 1 β M hM
  let C3 : ℝ := M * (|1| / Real.sqrt 2) * (1 + |1|) + (C5 + M) * 1 * Real.sqrt I_S
  have hC3 := global_C3_bound_gaussian1D 1 β M hM
  have hC3_nn : 0 ≤ C3 := by dsimp [C3, C5]; positivity
  let K₂ : ℝ := ((1 / 2 : ℝ) * M ^ 2 + 5 * (C5 + M) ^ 2) * 1 ^ 2 * I_S
  have hK₂_nn : 0 ≤ K₂ := by dsimp [K₂, C5]; positivity
  let d₁ : ℝ := 6 * (C5 + M) * 1 * Real.sqrt I_S + 1
  let d₂ : ℝ := K₂ + 1
  let d₃ : ℝ := β * (C3 + K₂ + 1) + 1
  have hd₁ : 0 < d₁ := by dsimp [d₁, C5]; positivity
  have hd₂ : 0 < d₂ := by dsimp [d₂]; linarith
  have hd₃ : 0 < d₃ := by dsimp [d₃, β]; positivity
  let γ : ℝ := min 1 (min (1 / d₁) (min (1 / d₂) (1 / d₃)))
  have hγ_pos : 0 < γ := by positivity
  have hγ_le1 : γ ≤ 1 := min_le_left _ _
  have hγ_d1 : γ ≤ 1 / d₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hγ_d2 : γ ≤ 1 / d₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ_d3 : γ ≤ 1 / d₃ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hγ1 : 6 * γ * (C5 + M) * 1 * Real.sqrt I_S ≤ 1 := calc
    6 * γ * (C5 + M) * 1 * Real.sqrt I_S ≤ γ * d₁ := by
        have : 6 * (C5 + M) * 1 * Real.sqrt I_S ≤ d₁ := by dsimp [d₁]; linarith
        nlinarith [hγ_pos]
    _ ≤ (1 / d₁) * d₁ := mul_le_mul_of_nonneg_right hγ_d1 hd₁.le
    _ = 1 := one_div_mul_cancel hd₁.ne'
  have hγK₂ : γ * K₂ ≤ 1 := calc
    γ * K₂ ≤ γ * d₂ := mul_le_mul_of_nonneg_left (by dsimp [d₂]; linarith) hγ_pos.le
    _ ≤ (1 / d₂) * d₂ := mul_le_mul_of_nonneg_right hγ_d2 hd₂.le
    _ = 1 := one_div_mul_cancel hd₂.ne'
  have hβγ_le1 : β * (γ * C3 + γ ^ 2 * K₂) ≤ 1 := calc
    β * (γ * C3 + γ ^ 2 * K₂) ≤ β * (γ * C3 + γ * K₂) := by
        gcongr; nlinarith [hγ_pos, hγ_le1]
    _ = γ * (β * (C3 + K₂)) := by ring
    _ ≤ γ * d₃ := by
        have : β * (C3 + K₂) ≤ d₃ := by dsimp [d₃, β]; linarith
        exact mul_le_mul_of_nonneg_left this hγ_pos.le
    _ ≤ (1 / d₃) * d₃ := mul_le_mul_of_nonneg_right hγ_d3 hd₃.le
    _ = 1 := one_div_mul_cancel hd₃.ne'
  have hconc := betaSVGDPop_asymptotic_beta_pos_repaired (by norm_num : (0 : ℝ) < β)
    (by positivity : (0 : ℝ) < 1 / Real.sqrt (2 * Real.pi))
    isPotentialLSmooth_potentialQuad1D stdGaussian1D_eq_potential hρ hπ hH htrunc hw hC3 hlog
    hint_old hint_wV hγ_pos.le hγ1 hγK₂ hβγ_le1
  exact ⟨hne, hI_pos, M, C5, C3, γ, hM, by dsimp [C5]; positivity, hC3_nn, hγ_pos, hδ_pos,
    hδ_le, isPotentialLSmooth_potentialQuad1D, stdGaussian1D_eq_potential, hρ, hπ, hH, htrunc, hw,
    hC3, hlog, hint_old, hint_wV, hγ1, hγK₂, hβγ_le1, hconc⟩

end NonVacuityWitnesses

end Papers.arxiv_2210_00462
