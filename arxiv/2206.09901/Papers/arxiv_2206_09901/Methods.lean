module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Cunha, Gauthier Gidel, Fabian
   Pedregosa, Damien Scieur, Courtney Paquette, "Only Tails Matter: Average-Case Universality
   and Robustness in the Convex Regime", arXiv:2206.09901v1, https://arxiv.org/abs/2206.09901.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Probability.Distributions.FourParamBeta
public import TauCeti.Probability.Distributions.MarchenkoPastur.Basic

import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Spectral Distributions and First-Order Optimization Methods

Formalizes Section 3 and Appendix B of Cunha, Gidel, Pedregosa, Scieur, and Paquette,
*Only Tails Matter: Average-Case Universality and Robustness in the Convex Regime*
(`arXiv:2206.09901v1`): scaled Marchenko–Pastur and generalized Beta spectral distributions,
residual and affine-shift recurrence transformations, the Generalized Chebyshev Method (GCM),
Nesterov's method (polynomials, non-momentum proof at degree `5`, and `(1, 1)` Jacobi identity),
gradient descent, and the Laguerre method (all inside `Papers.«arxiv-2206.09901»`).

## Main declarations

* `ProbabilityTheory.marchenkoPasturScaled`,
  `ProbabilityTheory.isProbabilityMeasure_marchenkoPasturScaled`,
  `ProbabilityTheory.marchenkoPasturScaled_eq_withDensity`, `ProbabilityTheory.betaSpectralDist`,
  `ProbabilityTheory.isProbabilityMeasure_betaSpectralDist`,
  `ProbabilityTheory.integral_betaSpectralDist_eq`,
  `ProbabilityTheory.marchenkoPasturScaled_one_eq_betaSpectralDist`.
* `Polynomial.residualDelta`, `Polynomial.residualRecA`, `Polynomial.residualRecB`,
  `Polynomial.toResidualRecurrence`, `Polynomial.affineShiftRecurrence`,
  `Polynomial.affineShiftInvRecurrence`.
* `Polynomial.shiftedResidualJacobiPoly`, `Polynomial.eval_zero_shiftedResidualJacobiPoly`,
  `Polynomial.natDegree_shiftedResidualJacobiPoly`,
  `Polynomial.integral_betaSpectralDist_pow_mul_poly_mul_shiftedResidualJacobiPoly_eq_zero`,
  `Polynomial.integral_betaSpectralDist_pow_mul_shiftedResidualJacobiPoly_mul_eq_zero`.
* `Optimization.gcmCoeffA`, `Optimization.gcmCoeffB`, `Optimization.gcmCoeffGamma`,
  `Optimization.gcmDelta`, `Optimization.gcmIter`,
  `Optimization.gcmIter_eq_aeval_shiftedResidualJacobiPoly`.
* `Polynomial.nesterovPoly`, `Optimization.nesterovIter`, `Optimization.nesterovYIter`,
  `Optimization.nesterovIter_eq_aeval_nesterovPoly`,
  `Polynomial.not_exists_momentum_recurrence_nesterov`, `Polynomial.nesterovPoly_eval_one_sub_sq`.
* `Polynomial.gdPoly`, `Optimization.gdIter`, `Optimization.gdIter_eq_aeval_gdPoly`.
* `Polynomial.laguerreResidualPoly`, `Optimization.laguerreIter`,
  `Polynomial.genLaguerre_three_term`, `Polynomial.residualDelta_laguerre`,
  `Optimization.laguerreIter_eq_aeval_laguerreResidualPoly`,
  `Polynomial.sum_genLaguerre_range_succ`.
* Counterexamples: `lemmaB1_paper_formula_ne`, `lemmaB2_paper_formula_ne`,
  `gcm_algo1_paper_formula_ne`, `gcm_algo1_step_one_index_shift_ne`,
  `laguerre_rec_paper_sign_ne`.

## Source correspondence

* Section 3 (`\label{section: methods}`): `marchenkoPasturScaled`, `betaSpectralDist`,
  `marchenkoPasturScaled_one_eq_betaSpectralDist`, `nesterovIter`, `nesterovPoly`, `gdIter`.
* Algorithm 1 (`\label{algo: chebyshev}`): `gcmCoeffA`, `gcmCoeffB`, `gcmCoeffGamma`,
  `gcmDelta`, `gcmIter`, `gcmIter_eq_aeval_shiftedResidualJacobiPoly`.
* Appendix B (`\label{lemma: to residual}`, `\label{jacobi recurrence}`, Algorithm 2):
  `toResidualRecurrence`, `affineShiftRecurrence`, `affineShiftInvRecurrence`,
  `genLaguerre_three_term`, `laguerreIter`, `laguerreIter_eq_aeval_laguerreResidualPoly`,
  `sum_genLaguerre_range_succ`.

## Formalization notes

* Lemma B.1 (`\label{lemma: to residual}`): `δ_t` omits `⁻¹` present in Algorithm 1
  (`lemmaB1_paper_formula_ne`).
* Lemma B.2 (`\label{jacobi recurrence}`): `α'_t = α_t + b * β_t`, `β'_t = a * β_t` holds for
  `P_t(λ) = Ptilde_t(a * λ + b)`; `P_t(a * λ + b) = Ptilde_t(λ)` shifts by `-(b / a), 1 / a`
  (`lemmaB2_paper_formula_ne`).
* Algorithm 1 (`\label{algo: chebyshev}`): `2 * t ^ 2 + 2` in `a_t` should be `2 * t ^ 2 + 2 * t`
  (`gcm_algo1_paper_formula_ne`), and coefficients match step `t + 1` (`t - 1` for degree `t`,
  with pole-free `a_1 = -(β + 1)`, `b_1 = (α + β + 2) / L`;
  `gcm_algo1_step_one_index_shift_ne`); Appendix B also swaps `α_t, β_t` and writes `n`.
* Appendix B Laguerre recurrence: `L_{t - 2}^α` has sign `-(t + α - 1) / t`
  (`laguerre_rec_paper_sign_ne`); in Appendix C, `\sum_{k=0}^T L_k^α = L_T^{α + 1}`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_09901

open _root_.ProbabilityTheory _root_.Polynomial

/-! ### Section 1: Spectral Distributions -/

namespace ProbabilityTheory

open TauCeti.Probability Real

/-- Scaled Marchenko–Pastur distribution with aspect ratio `r` and scale `σSq`. -/
@[expose] def marchenkoPasturScaled (r σSq : ℝ≥0) : Measure ℝ :=
  (marchenkoPastur r).map fun x ↦ (σSq : ℝ) * x

theorem marchenkoPasturScaled_def (r σSq : ℝ≥0) :
    marchenkoPasturScaled r σSq = (marchenkoPastur r).map fun x ↦ (σSq : ℝ) * x := rfl

instance isProbabilityMeasure_marchenkoPasturScaled (r σSq : ℝ≥0) :
    IsProbabilityMeasure (marchenkoPasturScaled r σSq) := by
  rw [marchenkoPasturScaled_def]; infer_instance

/-- For `0 < r` and `0 < σSq`, `marchenkoPasturScaled r σSq` decomposes into the `0`-atom and the
scaled Marchenko–Pastur Lebesgue density. -/
theorem marchenkoPasturScaled_eq_withDensity {r σSq : ℝ≥0} (hr : 0 < r) (hσ : 0 < σSq) :
    marchenkoPasturScaled r σSq =
      ENNReal.ofReal (((r : ℝ) - 1) / r) • Measure.dirac 0 +
        volume.withDensity fun x ↦ ENNReal.ofReal
          (Real.sqrt (((σSq : ℝ) * (1 + Real.sqrt r) ^ 2 - x) *
            (x - (σSq : ℝ) * (1 - Real.sqrt r) ^ 2)) / (2 * Real.pi * σSq * r * x)) := by
  have hσ_pos : (0 : ℝ) < σSq := hσ
  have hm : Measurable (fun x : ℝ ↦ (σSq : ℝ) * x) := by fun_prop
  have hdir : (Measure.dirac (0 : ℝ)).map (fun x ↦ (σSq : ℝ) * x) = Measure.dirac 0 := by
    simp [hm]
  rw [marchenkoPasturScaled_def, marchenkoPastur_eq_withDensity hr, Measure.map_add _ _ hm,
    Measure.map_smul _ hm.aemeasurable, hdir]
  congr 1
  have hmap :
      (volume.withDensity fun x ↦ ENNReal.ofReal
          (Real.sqrt (((1 + Real.sqrt r) ^ 2 - x) * (x - (1 - Real.sqrt r) ^ 2)) /
            (2 * Real.pi * r * x))).map (fun x ↦ (σSq : ℝ) * x) =
        (volume.withDensity fun x ↦ ENNReal.ofReal
          (Real.sqrt (((1 + Real.sqrt r) ^ 2 - x) * (x - (1 - Real.sqrt r) ^ 2)) /
            (2 * Real.pi * r * x))).map (fun x ↦ 0 + (σSq : ℝ) * x) := by simp only [zero_add]
  rw [hmap, map_affine_withDensity_volume _ hσ_pos.ne']
  congr 1; funext x
  simp only [affineDensity_apply, sub_zero, abs_of_pos hσ_pos]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hσ_pos.le)]
  congr 1
  have hprod :
      ((1 + Real.sqrt r) ^ 2 - x / σSq) * (x / σSq - (1 - Real.sqrt r) ^ 2) =
        ((σSq : ℝ) * (1 + Real.sqrt r) ^ 2 - x) *
          (x - (σSq : ℝ) * (1 - Real.sqrt r) ^ 2) / (σSq : ℝ) ^ 2 := by field_simp [hσ_pos.ne']
  rw [hprod, Real.sqrt_div' _ (sq_nonneg (σSq : ℝ)), Real.sqrt_sq hσ_pos.le]
  field_simp [hσ_pos.ne']

/-- The scaled Marchenko–Pastur law is carried a.e. by `[0, σSq * (1 + √r)²]`. -/
theorem ae_mem_Icc_zero_marchenkoPasturScaled (r σSq : ℝ≥0) :
    ∀ᵐ x ∂marchenkoPasturScaled r σSq, x ∈ Set.Icc 0 ((σSq : ℝ) * (1 + Real.sqrt r) ^ 2) := by
  rw [marchenkoPasturScaled_def]
  apply (ae_map_iff (by fun_prop) measurableSet_Icc).2
  filter_upwards [ae_mem_Icc_zero_marchenkoPastur r] with x hx
  exact ⟨mul_nonneg σSq.coe_nonneg hx.1, mul_le_mul_of_nonneg_left hx.2 σSq.coe_nonneg⟩

theorem integrable_pow_marchenkoPasturScaled (r σSq : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (marchenkoPasturScaled r σSq) := by
  have _ := isProbabilityMeasure_marchenkoPasturScaled r σSq
  refine memLp_one_iff_integrable.mp <| memLp_of_bounded (a := 0)
    (b := ((σSq : ℝ) * (1 + Real.sqrt r) ^ 2) ^ k) ?_ (by fun_prop) 1
  filter_upwards [ae_mem_Icc_zero_marchenkoPasturScaled r σSq] with x hx
  exact ⟨pow_nonneg hx.1 k, pow_le_pow_left₀ hx.1 hx.2 k⟩

@[simp] theorem integral_id_marchenkoPasturScaled (r σSq : ℝ≥0) :
    ∫ x, x ∂marchenkoPasturScaled r σSq = σSq := by
  rw [marchenkoPasturScaled_def, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_marchenkoPastur, mul_one]

/-- Generalized Beta spectral distribution on `(0, L)` with edge exponents `τ` near `L` and
`ξ` near `0`, defined via `ProbabilityTheory.fourParamBetaMeasure (ξ + 1) (τ + 1) 0 L`. -/
@[expose] def betaSpectralDist (L τ ξ : ℝ) : Measure ℝ :=
  _root_.ProbabilityTheory.fourParamBetaMeasure (ξ + 1) (τ + 1) 0 L

theorem betaSpectralDist_def (L τ ξ : ℝ) :
    betaSpectralDist L τ ξ =
      _root_.ProbabilityTheory.fourParamBetaMeasure (ξ + 1) (τ + 1) 0 L := rfl

/-- For `-1 < τ` and `-1 < ξ`, `betaSpectralDist L τ ξ` is a probability measure. -/
theorem isProbabilityMeasure_betaSpectralDist {L τ ξ : ℝ} (hτ : -1 < τ) (hξ : -1 < ξ) :
    IsProbabilityMeasure (betaSpectralDist L τ ξ) :=
  _root_.ProbabilityTheory.isProbabilityMeasure_fourParamBetaMeasure
    (by linarith) (by linarith) 0 L

/-- For `0 < L`, `betaSpectralDist L τ ξ` has Lebesgue density proportional to
`x ^ ξ * (L - x) ^ τ` on `(0, L)`. -/
theorem betaSpectralDist_eq_withDensity {L τ ξ : ℝ} (hL : 0 < L) :
    betaSpectralDist L τ ξ =
      volume.withDensity fun x ↦ ENNReal.ofReal
        (if 0 < x ∧ x < L then
          (L ^ (ξ + τ + 1) * beta (ξ + 1) (τ + 1))⁻¹ * x ^ ξ * (L - x) ^ τ
        else 0) := by
  have hmap : betaSpectralDist L τ ξ =
      (volume.withDensity (betaPDF (ξ + 1) (τ + 1))).map fun u ↦ 0 + L * u := by
    simp only [betaSpectralDist_def, _root_.ProbabilityTheory.fourParamBetaMeasure_def,
      betaMeasure, sub_zero]
  rw [hmap, map_affine_withDensity_volume _ hL.ne']
  congr 1; funext x
  simp only [affineDensity_apply, sub_zero, abs_of_pos hL, betaPDF_eq]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hL.le)]
  congr 1
  have hiff : (0 < x / L ∧ x / L < 1) ↔ (0 < x ∧ x < L) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨(div_pos_iff_of_pos_right hL).mp h1, (div_lt_one hL).mp h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨div_pos h1 hL, (div_lt_one hL).mpr h2⟩⟩
  by_cases hx : 0 < x ∧ x < L
  · rw [ite_eq_left (hiff.mpr hx), ite_eq_left hx, add_sub_cancel_right, add_sub_cancel_right]
    have hpow1 : (x / L) ^ ξ = x ^ ξ * (L ^ ξ)⁻¹ := by
      rw [Real.div_rpow hx.1.le hL.le, div_eq_mul_inv]
    have hpow2 : (1 - x / L) ^ τ = (L - x) ^ τ * (L ^ τ)⁻¹ := by
      rw [show 1 - x / L = (L - x) / L by field_simp [hL.ne'],
        Real.div_rpow (sub_nonneg.mpr hx.2.le) hL.le, div_eq_mul_inv]
    have hLadd : L ^ (ξ + τ + 1) = L * L ^ ξ * L ^ τ := by
      rw [Real.rpow_add hL, Real.rpow_add hL, Real.rpow_one]; ring
    rw [hpow1, hpow2, hLadd]
    field_simp [hL.ne', (Real.rpow_pos_of_pos hL ξ).ne', (Real.rpow_pos_of_pos hL τ).ne']
  · rw [ite_eq_right (fun h ↦ hx (hiff.mp h)), ite_eq_right hx, mul_zero]

theorem ae_mem_Ioo_betaSpectralDist {L τ ξ : ℝ} (hL : 0 < L) :
    ∀ᵐ x ∂betaSpectralDist L τ ξ, x ∈ Set.Ioo 0 L :=
  _root_.ProbabilityTheory.ae_mem_Ioo_fourParamBetaMeasure hL

theorem ae_mem_Icc_betaSpectralDist {L τ ξ : ℝ} (hL : 0 < L) :
    ∀ᵐ x ∂betaSpectralDist L τ ξ, x ∈ Set.Icc 0 L :=
  _root_.ProbabilityTheory.ae_mem_Icc_fourParamBetaMeasure hL.le

/-- Integration against `betaSpectralDist L τ ξ` (`0 < L`, `-1 < τ`, `-1 < ξ`) transfers to the
normalized Lebesgue integral against `x ^ ξ * (L - x) ^ τ` on `(0, L)`. -/
theorem integral_betaSpectralDist_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L τ ξ : ℝ} (hL : 0 < L) (hτ : -1 < τ) (hξ : -1 < ξ) (f : ℝ → E) :
    ∫ x, f x ∂betaSpectralDist L τ ξ =
      (L ^ (ξ + τ + 1) * beta (ξ + 1) (τ + 1))⁻¹ •
        ∫ x in Set.Ioo 0 L, (x ^ ξ * (L - x) ^ τ) • f x := by
  have hb : 0 < beta (ξ + 1) (τ + 1) := beta_pos (by linarith) (by linarith)
  have hc : 0 ≤ (L ^ (ξ + τ + 1) * beta (ξ + 1) (τ + 1))⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (Real.rpow_pos_of_pos hL _).le hb.le)
  let w : ℝ → ℝ := fun x ↦
    if 0 < x ∧ x < L then (L ^ (ξ + τ + 1) * beta (ξ + 1) (τ + 1))⁻¹ * x ^ ξ * (L - x) ^ τ else 0
  have hw_nonneg : ∀ x : ℝ, 0 ≤ w x := fun x ↦ by
    dsimp only [w]
    split_ifs with hx
    · exact mul_nonneg (mul_nonneg hc (Real.rpow_nonneg hx.1.le _))
        (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
    · exact le_rfl
  rw [betaSpectralDist_eq_withDensity hL]
  change ∫ x, f x ∂volume.withDensity (fun x ↦ ENNReal.ofReal (w x)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (Measurable.ite measurableSet_Ioo (by fun_prop) (by fun_prop)).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun x : ℝ ↦ (ENNReal.ofReal (w x)).toReal • f x) =
      (Set.Ioo (0 : ℝ) L).indicator (fun x ↦ (L ^ (ξ + τ + 1) * beta (ξ + 1) (τ + 1))⁻¹ •
        ((x ^ ξ * (L - x) ^ τ) • f x)) := by
    funext x; rw [ENNReal.toReal_ofReal (hw_nonneg x)]
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) L
    · rw [Set.indicator_of_mem hx, smul_smul]; dsimp only [w]
      rw [ite_eq_left ⟨hx.1, hx.2⟩, mul_assoc]
    · rw [Set.indicator_of_notMem hx]; dsimp only [w]
      rw [ite_eq_right (fun h ↦ hx ⟨h.1, h.2⟩), zero_smul]
  rw [hcongr, integral_indicator measurableSet_Ioo, integral_smul]

theorem integrable_pow_betaSpectralDist {L τ ξ : ℝ} (hL : 0 < L) (hτ : -1 < τ) (hξ : -1 < ξ)
    (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) (betaSpectralDist L τ ξ) := by
  have _ := isProbabilityMeasure_betaSpectralDist (L := L) hτ hξ
  refine memLp_one_iff_integrable.mp <| memLp_of_bounded (a := 0) (b := L ^ k) ?_
    (by fun_prop) 1
  filter_upwards [ae_mem_Icc_betaSpectralDist (τ := τ) (ξ := ξ) hL] with x hx
  exact ⟨pow_nonneg hx.1 k, pow_le_pow_left₀ hx.1 hx.2 k⟩

theorem integrable_eval_betaSpectralDist {L τ ξ : ℝ} (hL : 0 < L) (hτ : -1 < τ) (hξ : -1 < ξ)
    (p : ℝ[X]) : Integrable (fun x : ℝ ↦ p.eval x) (betaSpectralDist L τ ξ) := by
  have _ := isProbabilityMeasure_betaSpectralDist (L := L) hτ hξ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn p.continuous.continuousOn
  refine Integrable.of_bound p.continuous.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_Icc_betaSpectralDist (τ := τ) (ξ := ξ) hL] with x hx
  exact hC x hx

/-- For `0 < σSq`, `marchenkoPasturScaled 1 σSq = betaSpectralDist (4 * σSq) (1 / 2) (-(1 / 2))`. -/
theorem marchenkoPasturScaled_one_eq_betaSpectralDist {σSq : ℝ≥0} (hσ : 0 < σSq) :
    marchenkoPasturScaled 1 σSq = betaSpectralDist (4 * (σSq : ℝ)) (1 / 2) (-(1 / 2)) := by
  have hσ_pos : (0 : ℝ) < σSq := hσ
  have hL : (0 : ℝ) < 4 * σSq := by positivity
  rw [marchenkoPasturScaled_eq_withDensity one_pos hσ, betaSpectralDist_eq_withDensity hL]
  simp only [NNReal.coe_one, sub_self, zero_div, ENNReal.ofReal_zero, zero_smul, zero_add,
    Real.sqrt_one, mul_one]
  congr 1; funext x; congr 1
  have hbeta : beta (-(1 / 2 : ℝ) + 1) (1 / 2 + 1) = Real.pi / 2 := by
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring, beta,
      show (1 / 2 : ℝ) + (1 / 2 + 1) = 2 by ring,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq,
      Real.Gamma_two]
    linarith [Real.mul_self_sqrt Real.pi_pos.le]
  rw [hbeta, show -(1 / 2 : ℝ) + 1 / 2 + 1 = 1 by ring, Real.rpow_one,
    show (σSq : ℝ) * (1 + 1) ^ 2 - x = 4 * (σSq : ℝ) - x by ring,
    show (σSq : ℝ) * (0 : ℝ) ^ 2 = 0 by ring, sub_zero]
  by_cases hx : 0 < x ∧ x < 4 * (σSq : ℝ)
  · rw [ite_eq_left hx, Real.sqrt_mul (sub_pos.mpr hx.2).le,
      show x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ by rw [Real.rpow_neg hx.1.le, Real.sqrt_eq_rpow],
      show (4 * (σSq : ℝ) - x) ^ (1 / 2 : ℝ) = Real.sqrt (4 * (σSq : ℝ) - x) by
        rw [Real.sqrt_eq_rpow]]
    have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
    field_simp [hσ_pos.ne', hx.1.ne', Real.pi_ne_zero, hne]
    rw [Real.sq_sqrt hx.1.le]; ring
  · rw [ite_eq_right hx]
    have hle : (4 * (σSq : ℝ) - x) * x ≤ 0 := by
      rcases le_or_gt x 0 with hx0 | hx0
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hx0
      · exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (not_lt.mp fun hlt ↦ hx ⟨hx0, hlt⟩)) hx0.le
    rw [Real.sqrt_eq_zero_of_nonpos hle, zero_div]

end ProbabilityTheory

/-! ### Section 2: Appendix B Recurrence Transformations -/

namespace Polynomial

section Helpers

private lemma natDegree_C_mul_X_add_C {a b : ℝ} (ha : a ≠ 0) :
    (C a * X + C b).natDegree = 1 := by
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_C_mul_X a ha
  · rw [natDegree_C_mul_X a ha]; exact (natDegree_C b).symm ▸ Nat.zero_lt_one

private lemma aeval_three_term_step {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (a b c : ℝ) (P Q : ℝ[X]) (v : EuclideanSpace ℝ (Fin d)) :
    aeval H.toEuclideanLin ((C a + C b * X) * P + C c * Q) v =
      a • aeval H.toEuclideanLin P v +
        b • H.toEuclideanLin (aeval H.toEuclideanLin P v) +
        c • aeval H.toEuclideanLin Q v := by
  simp only [map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self]

private lemma aeval_linear_step {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (a b : ℝ) (P : ℝ[X]) (v : EuclideanSpace ℝ (Fin d)) :
    aeval H.toEuclideanLin ((C a + C b * X) * P) v =
      a • aeval H.toEuclideanLin P v + b • H.toEuclideanLin (aeval H.toEuclideanLin P v) := by
  simp only [map_mul, map_add, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self]

end Helpers

section RecurrenceTransforms

/-- Auxiliary scaling sequence `δ_t` for Lemma B.1: `δ 0 = 0`,
`δ (t + 1) = (α_rec (t + 1) + γ_rec (t + 1) * δ t)⁻¹`. -/
@[expose] def residualDelta {K : Type*} [Field K] (α_rec γ_rec : ℕ → K) : ℕ → K
  | 0 => 0
  | t + 1 => (α_rec (t + 1) + γ_rec (t + 1) * residualDelta α_rec γ_rec t)⁻¹

@[simp, grind =] theorem residualDelta_zero {K : Type*} [Field K] (α_rec γ_rec : ℕ → K) :
    residualDelta α_rec γ_rec 0 = 0 := rfl
@[simp, grind =] theorem residualDelta_succ {K : Type*} [Field K] (α_rec γ_rec : ℕ → K) (t : ℕ) :
    residualDelta α_rec γ_rec (t + 1) =
      (α_rec (t + 1) + γ_rec (t + 1) * residualDelta α_rec γ_rec t)⁻¹ := rfl

/-- Residual three-term recurrence scalar coefficient `a_t = δ_t * α_t`. -/
@[expose] def residualRecA {K : Type*} [Field K] (α_rec γ_rec : ℕ → K) (t : ℕ) : K :=
  residualDelta α_rec γ_rec t * α_rec t
theorem residualRecA_def {K : Type*} [Field K] (α_rec γ_rec : ℕ → K) (t : ℕ) :
    residualRecA α_rec γ_rec t = residualDelta α_rec γ_rec t * α_rec t := rfl

/-- Residual three-term recurrence linear coefficient `b_t = δ_t * β_t`. -/
@[expose] def residualRecB {K : Type*} [Field K] (α_rec β_rec γ_rec : ℕ → K) (t : ℕ) : K :=
  residualDelta α_rec γ_rec t * β_rec t
theorem residualRecB_def {K : Type*} [Field K] (α_rec β_rec γ_rec : ℕ → K) (t : ℕ) :
    residualRecB α_rec β_rec γ_rec t = residualDelta α_rec γ_rec t * β_rec t := rfl

/-- Under a three-term recurrence with `Ptilde_t(0) ≠ 0`, `residualDelta` equals
`Ptilde_t(0) / Ptilde_{t + 1}(0)`. -/
theorem residualDelta_succ_eq_div {K : Type*} [Field K] (Ptilde : ℕ → K[X])
    (α_rec β_rec γ_rec : ℕ → K)
    (hrec : ∀ t : ℕ, Ptilde (t + 1) =
      (C (α_rec (t + 1)) + C (β_rec (t + 1)) * X) * Ptilde t +
        (if t = 0 then 0 else C (γ_rec (t + 1)) * Ptilde (t - 1)))
    (hne : ∀ t : ℕ, (Ptilde t).eval 0 ≠ 0) (t : ℕ) :
    residualDelta α_rec γ_rec (t + 1) = (Ptilde t).eval 0 / (Ptilde (t + 1)).eval 0 := by
  induction t with
  | zero =>
    have hev := congrArg (eval 0) (hrec 0)
    simp only [zero_add, ↓reduceIte, add_zero, eval_mul, eval_add, eval_C, eval_X, mul_zero] at hev
    rw [residualDelta_succ, residualDelta_zero, mul_zero, add_zero, hev, div_mul_cancel_right₀
      (hne 0)]
  | succ t ih =>
    have hev := congrArg (eval 0) (hrec (t + 1))
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, eval_add, eval_mul, eval_C,
      eval_X, mul_zero, add_zero] at hev
    rw [residualDelta_succ, ih, hev]; field_simp [hne (t + 1)]

/-- **Repaired Lemma B.1** (`\label{lemma: to residual}`): normalizing `Ptilde` by
`P_t = Ptilde_t(0)⁻¹ * Ptilde_t` gives residual polynomials `P_t(0) = 1` satisfying
`P_{t+1} = (a_{t+1} + b_{t+1} X) P_t + (1 - a_{t+1}) P_{t-1}`. -/
theorem toResidualRecurrence {K : Type*} [Field K] (Ptilde : ℕ → K[X])
    (α_rec β_rec γ_rec : ℕ → K)
    (hrec : ∀ t : ℕ, Ptilde (t + 1) =
      (C (α_rec (t + 1)) + C (β_rec (t + 1)) * X) * Ptilde t +
        (if t = 0 then 0 else C (γ_rec (t + 1)) * Ptilde (t - 1)))
    (hne : ∀ t : ℕ, (Ptilde t).eval 0 ≠ 0) :
    (∀ t : ℕ, (C ((Ptilde t).eval 0)⁻¹ * Ptilde t).eval 0 = 1) ∧
      (∀ t : ℕ, C ((Ptilde (t + 1)).eval 0)⁻¹ * Ptilde (t + 1) =
        (C (residualRecA α_rec γ_rec (t + 1)) +
          C (residualRecB α_rec β_rec γ_rec (t + 1)) * X) *
          (C ((Ptilde t).eval 0)⁻¹ * Ptilde t) +
        C (1 - residualRecA α_rec γ_rec (t + 1)) *
          (C ((Ptilde (t - 1)).eval 0)⁻¹ * Ptilde (t - 1))) := by
  refine ⟨fun t ↦ by simp [inv_mul_cancel₀ (hne t)], fun t ↦ ?_⟩
  have hδ := residualDelta_succ_eq_div Ptilde α_rec β_rec γ_rec hrec hne t
  have hpt : (Ptilde t).eval 0 ≠ 0 := hne t
  have hpt1 : (Ptilde (t + 1)).eval 0 ≠ 0 := hne (t + 1)
  have hlin : (C (residualRecA α_rec γ_rec (t + 1)) +
      C (residualRecB α_rec β_rec γ_rec (t + 1)) * X) *
      (C ((Ptilde t).eval 0)⁻¹ * Ptilde t) =
      C ((Ptilde (t + 1)).eval 0)⁻¹ *
        ((C (α_rec (t + 1)) + C (β_rec (t + 1)) * X) * Ptilde t) := by
    rw [residualRecA_def, residualRecB_def, hδ]
    have hc1 : (Ptilde t).eval 0 / (Ptilde (t + 1)).eval 0 * α_rec (t + 1) *
        ((Ptilde t).eval 0)⁻¹ = ((Ptilde (t + 1)).eval 0)⁻¹ * α_rec (t + 1) := by
      field_simp [hpt, hpt1]
    have hc2 : (Ptilde t).eval 0 / (Ptilde (t + 1)).eval 0 * β_rec (t + 1) *
        ((Ptilde t).eval 0)⁻¹ = ((Ptilde (t + 1)).eval 0)⁻¹ * β_rec (t + 1) := by
      field_simp [hpt, hpt1]
    calc (C ((Ptilde t).eval 0 / (Ptilde (t + 1)).eval 0 * α_rec (t + 1)) +
            C ((Ptilde t).eval 0 / (Ptilde (t + 1)).eval 0 * β_rec (t + 1)) * X) *
            (C ((Ptilde t).eval 0)⁻¹ * Ptilde t)
        = (C ((Ptilde t).eval 0 / (Ptilde (t + 1)).eval 0 * α_rec (t + 1) *
              ((Ptilde t).eval 0)⁻¹) +
            C ((Ptilde t).eval 0 / (Ptilde (t + 1)).eval 0 * β_rec (t + 1) *
              ((Ptilde t).eval 0)⁻¹) * X) * Ptilde t := by simp only [map_mul]; ring
      _ = _ := by rw [hc1, hc2]; simp only [map_mul]; ring
  rw [hlin]
  cases t with
  | zero =>
    have hev := congrArg (eval 0) (hrec 0)
    simp only [zero_add, ↓reduceIte, add_zero, eval_mul, eval_add, eval_C, eval_X, mul_zero] at hev
    have hα1 : α_rec 1 ≠ 0 := fun hz ↦ hne 1 (by rw [hev, hz, zero_mul])
    have ha1 : residualRecA α_rec γ_rec (0 + 1) = 1 := by
      rw [residualRecA_def, hδ, zero_add, hev]; field_simp [hpt, hα1]
    rw [ha1, sub_self, map_zero, zero_mul, add_zero, zero_add, hrec 0]; simp
  | succ m =>
    have hev := congrArg (eval 0) (hrec (m + 1))
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, eval_add, eval_mul, eval_C,
      eval_X, mul_zero, add_zero] at hev
    have hm : (Ptilde m).eval 0 ≠ 0 := hne m
    have hcoeff : (1 - residualRecA α_rec γ_rec (m + 1 + 1)) * ((Ptilde m).eval 0)⁻¹ =
        ((Ptilde (m + 1 + 1)).eval 0)⁻¹ * γ_rec (m + 1 + 1) := by
      have hsum : (Ptilde (m + 1)).eval 0 * α_rec (m + 1 + 1) +
          γ_rec (m + 1 + 1) * (Ptilde m).eval 0 ≠ 0 := by
        rw [mul_comm ((Ptilde (m + 1)).eval 0)]; exact hev ▸ hpt1
      rw [residualRecA_def, hδ, hev]
      field_simp [hpt1, hm, hsum]; ring
    nth_rw 2 [hrec (m + 1)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mul_add]
    congr 1; rw [← mul_assoc, ← map_mul, ← hcoeff, map_mul, mul_assoc]

/-- **Lemma B.2 (forward composition)**: `P_t(λ) = Ptilde_t(a * λ + b)` transforms the
recurrence coefficients to `α'_t = α_t + b * β_t`, `β'_t = a * β_t`, `γ'_t = γ_t`. -/
theorem affineShiftRecurrence {K : Type*} [CommRing K] (Ptilde : ℕ → K[X])
    (α_rec β_rec γ_rec : ℕ → K) (a b : K)
    (hrec : ∀ t : ℕ, Ptilde (t + 1) =
      (C (α_rec (t + 1)) + C (β_rec (t + 1)) * X) * Ptilde t +
        (if t = 0 then 0 else C (γ_rec (t + 1)) * Ptilde (t - 1))) (t : ℕ) :
    (Ptilde (t + 1)).comp (C a * X + C b) =
      (C (α_rec (t + 1) + b * β_rec (t + 1)) + C (a * β_rec (t + 1)) * X) *
        (Ptilde t).comp (C a * X + C b) +
      (if t = 0 then 0 else C (γ_rec (t + 1)) * (Ptilde (t - 1)).comp (C a * X + C b)) := by
  have hc := congrArg (fun Q : K[X] ↦ Q.comp (C a * X + C b)) (hrec t)
  simp only [add_comp, mul_comp, C_comp, X_comp] at hc
  rw [hc]
  split_ifs with ht
  · simp only [zero_comp, add_zero, map_add, map_mul]; ring
  · simp only [mul_comp, C_comp, map_add, map_mul]; ring

/-- **Lemma B.2 (inverse composition)**: `P_t(a * λ + b) = Ptilde_t(λ)` (`a ≠ 0`) transforms the
recurrence coefficients to `α'_t = α_t - (b / a) * β_t`, `β'_t = β_t / a`, `γ'_t = γ_t`. -/
theorem affineShiftInvRecurrence {K : Type*} [Field K] (P Ptilde : ℕ → K[X])
    (α_rec β_rec γ_rec : ℕ → K) {a : K} (ha : a ≠ 0) (b : K)
    (hcomp : ∀ t : ℕ, (P t).comp (C a * X + C b) = Ptilde t)
    (hrec : ∀ t : ℕ, Ptilde (t + 1) =
      (C (α_rec (t + 1)) + C (β_rec (t + 1)) * X) * Ptilde t +
        (if t = 0 then 0 else C (γ_rec (t + 1)) * Ptilde (t - 1))) (t : ℕ) :
    P (t + 1) =
      (C (α_rec (t + 1) - (b / a) * β_rec (t + 1)) + C (β_rec (t + 1) / a) * X) * P t +
      (if t = 0 then 0 else C (γ_rec (t + 1)) * P (t - 1)) := by
  have hlin : (C a * X + C b).comp (C a⁻¹ * X - C (b / a)) = X := by
    simp only [add_comp, mul_comp, C_comp, X_comp]
    calc C a * (C a⁻¹ * X - C (b / a)) + C b
        = (C a * C a⁻¹) * X - C a * C (b / a) + C b := by ring
      _ = X := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, mul_div_cancel₀ _ ha, map_one, one_mul]; ring
  have hP : ∀ k : ℕ, P k = (Ptilde k).comp (C a⁻¹ * X - C (b / a)) := fun k ↦ by
    have hk := congrArg (fun Q : K[X] ↦ Q.comp (C a⁻¹ * X - C (b / a))) (hcomp k)
    rwa [comp_assoc, hlin, comp_X] at hk
  have hsub_eq : C a⁻¹ * X - C (b / a) = C a⁻¹ * X + C (-(b / a)) := by simp [sub_eq_add_neg]
  rw [hP (t + 1), hP t, hsub_eq]
  have hsh := affineShiftRecurrence Ptilde α_rec β_rec γ_rec a⁻¹ (-(b / a)) hrec t
  rw [show α_rec (t + 1) + -(b / a) * β_rec (t + 1) = α_rec (t + 1) - (b / a) * β_rec (t + 1) by
      ring, show a⁻¹ * β_rec (t + 1) = β_rec (t + 1) / a by ring] at hsh
  rw [hsh]
  split_ifs with ht
  · rfl
  · rw [hP (t - 1), hsub_eq]

end RecurrenceTransforms

/-! ### Section 3: Shifted Residual Jacobi Polynomials -/

section ShiftedResidualJacobi

/-- Shifted residual Jacobi polynomial `P_t^{(α, β)}(2 X / L - 1) / P_t^{(α, β)}(-1)`. -/
@[expose] def shiftedResidualJacobiPoly (L α β : ℝ) (t : ℕ) : ℝ[X] :=
  C ((jacobiPoly ℝ α β t).eval (-1))⁻¹ * (jacobiPoly ℝ α β t).comp (C (2 / L) * X - 1)

theorem shiftedResidualJacobiPoly_def (L α β : ℝ) (t : ℕ) :
    shiftedResidualJacobiPoly L α β t =
      C ((jacobiPoly ℝ α β t).eval (-1))⁻¹ * (jacobiPoly ℝ α β t).comp (C (2 / L) * X - 1) := rfl

@[simp, grind =] theorem shiftedResidualJacobiPoly_zero (L α β : ℝ) :
    shiftedResidualJacobiPoly L α β 0 = 1 := by simp [shiftedResidualJacobiPoly_def]

private lemma eval_neg_one_jacobiPoly_ne_zero {α β : ℝ} (hβ : -1 < β) (t : ℕ) :
    (jacobiPoly ℝ α β t).eval (-1) ≠ 0 := by
  intro hz; have hpos := eval_neg_one_jacobiPoly_sign α hβ t; rw [hz, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Degree-`1` shifted residual Jacobi polynomial for `-1 < β`. -/
theorem shiftedResidualJacobiPoly_one (L α : ℝ) {β : ℝ} (hβ : -1 < β) :
    shiftedResidualJacobiPoly L α β 1 = 1 - C ((α + β + 2) / (L * (β + 1))) * X := by
  rw [shiftedResidualJacobiPoly_def, jacobiPoly_one]
  have hev : (C ((α + β + 2) / 2) * X + C ((α - β) / 2)).eval (-1) = -(β + 1) := by simp; ring
  have hβ1 : β + 1 ≠ 0 := by linarith
  rw [hev, show (-(β + 1))⁻¹ = -(β + 1)⁻¹ by rw [neg_inv]]
  simp only [add_comp, mul_comp, C_comp, X_comp]
  ext k; rcases k with _ | _ | k
  · simp; field_simp [hβ1]; ring
  · simp only [map_neg, neg_mul, zero_add, coeff_neg, coeff_C_mul, coeff_add, coeff_sub,
      coeff_mul_X, coeff_C_zero, coeff_C_succ, add_zero, coeff_one, one_ne_zero, ↓reduceIte,
      zero_sub]
    by_cases hL : L = 0 <;> [simp [hL]; (field_simp [hβ1, hL]; ring)]
  · simp [coeff_one, sub_eq_add_neg, mul_add]

@[simp] theorem eval_zero_shiftedResidualJacobiPoly (L α : ℝ) {β : ℝ} (hβ : -1 < β) (t : ℕ) :
    (shiftedResidualJacobiPoly L α β t).eval 0 = 1 := by
  rw [shiftedResidualJacobiPoly_def, eval_mul, eval_C, eval_comp, eval_sub, eval_mul, eval_C,
    eval_X, eval_one, mul_zero, zero_sub, inv_mul_cancel₀ (eval_neg_one_jacobiPoly_ne_zero hβ t)]

/-- Exact degree `t` of `shiftedResidualJacobiPoly L α β t` when `-1 < α`, `-1 < β`, and `L ≠ 0`. -/
theorem natDegree_shiftedResidualJacobiPoly {L α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hL : L ≠ 0) (t : ℕ) :
    (shiftedResidualJacobiPoly L α β t).natDegree = t := by
  have hcne : ((jacobiPoly ℝ α β t).eval (-1))⁻¹ ≠ 0 :=
    inv_ne_zero (eval_neg_one_jacobiPoly_ne_zero hβ t)
  have hlin : (C (2 / L) * X - 1 : ℝ[X]).natDegree = 1 := by
    rw [sub_eq_add_neg, ← map_one C, ← map_neg]
    exact natDegree_C_mul_X_add_C (div_ne_zero two_ne_zero hL)
  rw [shiftedResidualJacobiPoly_def, natDegree_C_mul hcne, natDegree_comp,
    natDegree_jacobiPoly_of_gt_neg_one hα hβ t, hlin, mul_one]

/-- Orthogonality of `shiftedResidualJacobiPoly L τ (ξ + l + 1) t` against every polynomial `Q`
of degree `< t` with respect to `λ ^ (l + 1) d(betaSpectralDist L τ ξ)`. -/
theorem integral_betaSpectralDist_pow_mul_poly_mul_shiftedResidualJacobiPoly_eq_zero
    {L τ ξ : ℝ} (hL : 0 < L) (hτ : -1 < τ) (hξ : -1 < ξ) (l t : ℕ)
    {Q : ℝ[X]} (hQ : Q.degree < t) :
    ∫ x, x ^ (l + 1) * Q.eval x * (shiftedResidualJacobiPoly L τ (ξ + l + 1) t).eval x
      ∂(ProbabilityTheory.betaSpectralDist L τ ξ) = 0 := by
  rw [ProbabilityTheory.integral_betaSpectralDist_eq hL hτ hξ]
  simp only [smul_eq_mul]
  suffices hzero :
      ∫ x in Set.Ioo 0 L, (x ^ ξ * (L - x) ^ τ) *
        (x ^ (l + 1) * Q.eval x * (shiftedResidualJacobiPoly L τ (ξ + l + 1) t).eval x) = 0 by
    rw [hzero, mul_zero]
  set cL : ℝ := L / 2
  let φ : ℝ → ℝ := fun u ↦ cL * (1 + u)
  have hφ_img : φ '' Set.Ioo (-1 : ℝ) 1 = Set.Ioo 0 L := by
    ext x; simp only [Set.mem_image, Set.mem_Ioo, φ, cL]
    refine ⟨fun ⟨u, ⟨hu1, hu2⟩, hux⟩ ↦ hux ▸ ⟨by nlinarith, by nlinarith⟩, fun ⟨hx0, hxL⟩ ↦ ?_⟩
    refine ⟨2 / L * x - 1, ⟨?_, ?_⟩, by field_simp [hL.ne']; ring⟩
    · linarith [mul_lt_mul_of_pos_left hx0 (div_pos two_pos hL)]
    · have h2L : 2 / L * L = 2 := by field_simp [hL.ne']
      linarith [mul_lt_mul_of_pos_left hxL (div_pos two_pos hL)]
  have hφ_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, HasDerivWithinAt φ cL (Set.Ioo (-1) 1) u :=
    fun u _ ↦ (((hasDerivAt_id u).const_add 1).const_mul cL).hasDerivWithinAt.congr_deriv
      (by ring)
  have hφ_inj : Set.InjOn φ (Set.Ioo (-1 : ℝ) 1) := fun u₁ _ u₂ _ h ↦ by
    linarith [mul_left_cancel₀ (by dsimp [cL]; positivity : cL ≠ 0) h]
  let R : ℝ[X] := Q.comp (C cL * (1 + X))
  have hR_deg : R.degree < t := by
    have hdeg_lin : (C cL * (1 + X) : ℝ[X]).natDegree = 1 := by
      rw [mul_add, mul_one, add_comm]; exact natDegree_C_mul_X_add_C (by dsimp [cL]; positivity)
    rcases eq_or_ne Q 0 with rfl | hQne
    · simp [R]
    · have hQn : Q.natDegree < t := natDegree_lt_iff_degree_lt hQne |>.mpr hQ
      have hRn : R.natDegree ≤ t - 1 :=
        natDegree_comp_le.trans (by rw [hdeg_lin, mul_one]; exact Nat.le_pred_of_lt hQn)
      exact lt_of_le_of_lt degree_le_natDegree
        (WithBot.coe_lt_coe.mpr (hRn.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt hQn) one_pos)))
  have hcβ : -1 < ξ + (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have hjac : ∫ u in (-1 : ℝ)..1, (1 - u) ^ τ * (1 + u) ^ (ξ + (l : ℝ) + 1) *
      R.eval u * (jacobiPoly ℝ τ (ξ + l + 1) t).eval u = 0 :=
    integral_jacobiWeight_mul_poly_eq_zero hτ hcβ t hR_deg
  rw [← hφ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj]
  have hcL : 0 < cL := by dsimp [cL]; positivity
  have hcongr : ∫ u in Set.Ioo (-1 : ℝ) 1,
      |cL| • ((φ u ^ ξ * (L - φ u) ^ τ) * (φ u ^ (l + 1) * Q.eval (φ u) *
        (shiftedResidualJacobiPoly L τ (ξ + l + 1) t).eval (φ u))) =
      (cL ^ (ξ + (l : ℝ) + 1 + τ + 1) * ((jacobiPoly ℝ τ (ξ + l + 1) t).eval (-1))⁻¹) *
        ∫ u in (-1 : ℝ)..1, (1 - u) ^ τ * (1 + u) ^ (ξ + (l : ℝ) + 1) *
          R.eval u * (jacobiPoly ℝ τ (ξ + l + 1) t).eval u := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have h1u : 0 < 1 + u := by linarith [hu.1]
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have hφ_pos : 0 < φ u := mul_pos hcL h1u
    have hφ_pow : φ u ^ ξ * φ u ^ (l + 1) = φ u ^ (ξ + (l : ℝ) + 1) := by
      rw [← Real.rpow_natCast (φ u) (l + 1), ← Real.rpow_add hφ_pos]; congr 1; push_cast; ring
    have hLφ : L - φ u = cL * (1 - u) := by dsimp [φ, cL]; ring
    have hP_eval : (shiftedResidualJacobiPoly L τ (ξ + l + 1) t).eval (φ u) =
        ((jacobiPoly ℝ τ (ξ + l + 1) t).eval (-1))⁻¹ *
          (jacobiPoly ℝ τ (ξ + l + 1) t).eval u := by
      rw [shiftedResidualJacobiPoly_def, eval_mul, eval_C, eval_comp]; congr 2
      simp only [φ, cL, eval_sub, eval_mul, eval_C, eval_X, eval_one]; field_simp [hL.ne']; ring
    have hQ_eval : Q.eval (φ u) = R.eval u := by
      simp [R, φ, eval_comp, eval_mul, eval_C, eval_add, eval_one, eval_X]
    have hpowL : cL * (cL ^ (ξ + (l : ℝ) + 1) * cL ^ τ) = cL ^ (ξ + (l : ℝ) + 1 + τ + 1) := by
      nth_rw 1 [← Real.rpow_one cL]; rw [← mul_assoc]
      rw [← Real.rpow_add hcL, ← Real.rpow_add hcL]; congr 1; ring
    rw [smul_eq_mul, abs_of_pos hcL, hLφ, hQ_eval, hP_eval]
    calc cL * (φ u ^ ξ * (cL * (1 - u)) ^ τ * (φ u ^ (l + 1) * R.eval u *
            (((jacobiPoly ℝ τ (ξ + l + 1) t).eval (-1))⁻¹ *
              (jacobiPoly ℝ τ (ξ + l + 1) t).eval u)))
        = cL * ((φ u ^ ξ * φ u ^ (l + 1)) * (cL * (1 - u)) ^ τ * R.eval u *
            (((jacobiPoly ℝ τ (ξ + l + 1) t).eval (-1))⁻¹ *
              (jacobiPoly ℝ τ (ξ + l + 1) t).eval u)) := by ring
      _ = cL * ((cL ^ (ξ + (l : ℝ) + 1) * (1 + u) ^ (ξ + (l : ℝ) + 1)) *
            (cL ^ τ * (1 - u) ^ τ) * R.eval u *
            (((jacobiPoly ℝ τ (ξ + l + 1) t).eval (-1))⁻¹ *
              (jacobiPoly ℝ τ (ξ + l + 1) t).eval u)) := by
          rw [hφ_pow, Real.mul_rpow hcL.le h1u.le, Real.mul_rpow hcL.le hu1.le]
      _ = (cL * (cL ^ (ξ + (l : ℝ) + 1) * cL ^ τ)) *
            ((jacobiPoly ℝ τ (ξ + l + 1) t).eval (-1))⁻¹ *
            ((1 - u) ^ τ * (1 + u) ^ (ξ + (l : ℝ) + 1) * R.eval u *
              (jacobiPoly ℝ τ (ξ + l + 1) t).eval u) := by ring
      _ = _ := by rw [hpowL]
  rw [hcongr, hjac, mul_zero]

/-- Mutual orthogonality of distinct `shiftedResidualJacobiPoly L τ (ξ + l + 1)` polynomials
with respect to `λ ^ (l + 1) d(betaSpectralDist L τ ξ)`. -/
theorem integral_betaSpectralDist_pow_mul_shiftedResidualJacobiPoly_mul_eq_zero
    {L τ ξ : ℝ} (hL : 0 < L) (hτ : -1 < τ) (hξ : -1 < ξ) (l : ℕ) {m n : ℕ} (hmn : m ≠ n) :
    ∫ x, x ^ (l + 1) * (shiftedResidualJacobiPoly L τ (ξ + l + 1) m).eval x *
      (shiftedResidualJacobiPoly L τ (ξ + l + 1) n).eval x
      ∂(ProbabilityTheory.betaSpectralDist L τ ξ) = 0 := by
  wlog hlt : m < n
  · have hgt : n < m := lt_of_le_of_ne (not_lt.mp hlt) hmn.symm
    have hcongr :
        (fun x : ℝ ↦ x ^ (l + 1) * (shiftedResidualJacobiPoly L τ (ξ + l + 1) m).eval x *
          (shiftedResidualJacobiPoly L τ (ξ + l + 1) n).eval x) =
        fun x : ℝ ↦ x ^ (l + 1) * (shiftedResidualJacobiPoly L τ (ξ + l + 1) n).eval x *
          (shiftedResidualJacobiPoly L τ (ξ + l + 1) m).eval x := by ext x; ring
    rw [hcongr]; exact this hL hτ hξ l hmn.symm hgt
  have hξl : -1 < ξ + (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have hnd : (shiftedResidualJacobiPoly L τ (ξ + l + 1) m).natDegree = m :=
    natDegree_shiftedResidualJacobiPoly hτ hξl hL.ne' m
  rw [← hnd] at hlt
  exact integral_betaSpectralDist_pow_mul_poly_mul_shiftedResidualJacobiPoly_eq_zero hL hτ hξ l n
    (lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt))

end ShiftedResidualJacobi

end Polynomial

/-! ### Section 4: Generalized Chebyshev Method (GCM) -/

namespace Optimization

open Polynomial

/-- Repaired scalar recurrence coefficient `a_t` for the degree-`t` step of GCM(`α, β`). -/
@[expose] def gcmCoeffA (α β : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(β + 1)
  | m + 2 =>
    let k : ℝ := m + 1
    (-2) * (β ^ 2 + α * β + (2 * k + 1) * (α + β) + 2 * k ^ 2 + 2 * k) * (2 * k + α + β + 1) /
      (2 * (k + 1) * (k + α + β + 1) * (2 * k + α + β))

@[simp, grind =] theorem gcmCoeffA_zero (α β : ℝ) : gcmCoeffA α β 0 = 0 := rfl
@[simp, grind =] theorem gcmCoeffA_one (α β : ℝ) : gcmCoeffA α β 1 = -(β + 1) := rfl
theorem gcmCoeffA_succ_succ (α β : ℝ) (m : ℕ) :
    gcmCoeffA α β (m + 2) =
      (-2) * (β ^ 2 + α * β + (2 * ((m : ℝ) + 1) + 1) * (α + β) + 2 * ((m : ℝ) + 1) ^ 2 +
          2 * ((m : ℝ) + 1)) * (2 * ((m : ℝ) + 1) + α + β + 1) /
        (2 * (((m : ℝ) + 1) + 1) * (((m : ℝ) + 1) + α + β + 1) *
          (2 * ((m : ℝ) + 1) + α + β)) := rfl

/-- Repaired linear recurrence coefficient `b_t` for the degree-`t` step of GCM(`α, β`). -/
@[expose] def gcmCoeffB (L α β : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (α + β + 2) / L
  | m + 2 =>
    let k : ℝ := m + 1
    (2 * k + α + β + 1) * (2 * k + α + β + 2) / (L * (k + 1) * (k + α + β + 1))

@[simp, grind =] theorem gcmCoeffB_zero (L α β : ℝ) : gcmCoeffB L α β 0 = 0 := rfl
@[simp, grind =] theorem gcmCoeffB_one (L α β : ℝ) : gcmCoeffB L α β 1 = (α + β + 2) / L := rfl
theorem gcmCoeffB_succ_succ (L α β : ℝ) (m : ℕ) :
    gcmCoeffB L α β (m + 2) =
      (2 * ((m : ℝ) + 1) + α + β + 1) * (2 * ((m : ℝ) + 1) + α + β + 2) /
        (L * (((m : ℝ) + 1) + 1) * (((m : ℝ) + 1) + α + β + 1)) := rfl

/-- Repaired momentum recurrence coefficient `γ_t` for the degree-`t` step of GCM(`α, β`). -/
@[expose] def gcmCoeffGamma (α β : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | m + 2 =>
    let k : ℝ := m + 1
    (-(k + α) * (k + β) * (2 * k + α + β + 2)) /
      ((k + 1) * (k + α + β + 1) * (2 * k + α + β))

@[simp, grind =] theorem gcmCoeffGamma_zero (α β : ℝ) : gcmCoeffGamma α β 0 = 0 := rfl
@[simp, grind =] theorem gcmCoeffGamma_one (α β : ℝ) : gcmCoeffGamma α β 1 = 0 := rfl
theorem gcmCoeffGamma_succ_succ (α β : ℝ) (m : ℕ) :
    gcmCoeffGamma α β (m + 2) =
      (-(((m : ℝ) + 1) + α) * (((m : ℝ) + 1) + β) * (2 * ((m : ℝ) + 1) + α + β + 2)) /
        ((((m : ℝ) + 1) + 1) * (((m : ℝ) + 1) + α + β + 1) * (2 * ((m : ℝ) + 1) + α + β)) := rfl

/-- Residual normalization scaling `δ_t` for GCM(`α, β`). -/
@[expose] def gcmDelta (α β : ℝ) (t : ℕ) : ℝ :=
  residualDelta (gcmCoeffA α β) (gcmCoeffGamma α β) t

theorem gcmDelta_def (α β : ℝ) (t : ℕ) :
    gcmDelta α β t = residualDelta (gcmCoeffA α β) (gcmCoeffGamma α β) t := rfl
@[simp, grind =] theorem gcmDelta_zero (α β : ℝ) : gcmDelta α β 0 = 0 := rfl
@[simp, grind =] theorem gcmDelta_succ (α β : ℝ) (t : ℕ) :
    gcmDelta α β (t + 1) =
      (gcmCoeffA α β (t + 1) + gcmCoeffGamma α β (t + 1) * gcmDelta α β t)⁻¹ := rfl

/-- The Generalized Chebyshev Method (Algorithm 1) iteration on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def gcmIter {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (L α β : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | 1 => x₀ + (gcmDelta α β 1 * gcmCoeffB L α β 1) • H.toEuclideanLin (x₀ - xStar)
  | t + 2 =>
    let xPrev := gcmIter H xStar L α β x₀ (t + 1)
    let xPrev2 := gcmIter H xStar L α β x₀ t
    xPrev + (gcmDelta α β (t + 2) * gcmCoeffA α β (t + 2) - 1) • (xPrev - xPrev2) +
      (gcmDelta α β (t + 2) * gcmCoeffB L α β (t + 2)) • H.toEuclideanLin (xPrev - xStar)

@[simp, grind =] theorem gcmIter_zero {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (L α β : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    gcmIter H xStar L α β x₀ 0 = x₀ := rfl
@[simp, grind =] theorem gcmIter_one {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (L α β : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    gcmIter H xStar L α β x₀ 1 =
      x₀ + (gcmDelta α β 1 * gcmCoeffB L α β 1) • H.toEuclideanLin (x₀ - xStar) := rfl
theorem gcmIter_succ_succ {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (L α β : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gcmIter H xStar L α β x₀ (t + 2) =
      gcmIter H xStar L α β x₀ (t + 1) +
        (gcmDelta α β (t + 2) * gcmCoeffA α β (t + 2) - 1) •
          (gcmIter H xStar L α β x₀ (t + 1) - gcmIter H xStar L α β x₀ t) +
        (gcmDelta α β (t + 2) * gcmCoeffB L α β (t + 2)) •
          H.toEuclideanLin (gcmIter H xStar L α β x₀ (t + 1) - xStar) := rfl

private lemma shiftedJacobi_comp_rec {L α β : ℝ} (hL : 0 < L) (hα : -1 < α) (hβ : -1 < β)
    (t : ℕ) :
    (jacobiPoly ℝ α β (t + 1)).comp (C (2 / L) * X - 1) =
      (C (gcmCoeffA α β (t + 1)) + C (gcmCoeffB L α β (t + 1)) * X) *
        (jacobiPoly ℝ α β t).comp (C (2 / L) * X - 1) +
      (if t = 0 then 0 else
        C (gcmCoeffGamma α β (t + 1)) *
          (jacobiPoly ℝ α β (t - 1)).comp (C (2 / L) * X - 1)) := by
  cases t with
  | zero =>
    rw [zero_add, ite_eq_left rfl, add_zero, jacobiPoly_zero, one_comp, mul_one, jacobiPoly_one,
      gcmCoeffA_one, gcmCoeffB_one]
    simp only [add_comp, mul_comp, C_comp, X_comp]
    ext k; rcases k with _ | _ | k
    · simp; ring
    · simp [coeff_one]; field_simp [hL.ne']
    · simp [coeff_one, sub_eq_add_neg, mul_add]
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    set D : ℝ := 2 * ((m : ℝ) + 2) * ((m : ℝ) + α + β + 2) * (2 * (m : ℝ) + α + β + 2)
    have h1 : (m : ℝ) + 2 ≠ 0 := by positivity
    have h2 : (m : ℝ) + α + β + 2 ≠ 0 := by linarith
    have h3 : 2 * (m : ℝ) + α + β + 2 ≠ 0 := by linarith
    have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (by positivity) h2) h3
    have hcomp := congrArg (fun Q : ℝ[X] ↦ Q.comp (C (2 / L) * X - 1))
      (jacobiPoly_three_term_cleared ℝ α β m)
    simp only [mul_comp, add_comp, sub_comp, C_comp, X_comp] at hcomp
    set s1 := 2 * (m : ℝ) + α + β + 3
    set s02 := (2 * (m : ℝ) + α + β + 2) * (2 * (m : ℝ) + α + β + 4)
    set ab := α ^ 2 - β ^ 2
    set g := 2 * ((m : ℝ) + 1 + α) * ((m : ℝ) + 1 + β) * (2 * (m : ℝ) + α + β + 4)
    have hcA : s1 * (s02 * (-1) + ab) = D * gcmCoeffA α β (m + 2) := by
      dsimp [s1, s02, ab, D]; rw [gcmCoeffA_succ_succ]
      rw [show ((m : ℝ) + 1) + 1 = (m : ℝ) + 2 by ring,
        show ((m : ℝ) + 1) + α + β + 1 = (m : ℝ) + α + β + 2 by ring,
        show 2 * ((m : ℝ) + 1) + α + β = 2 * (m : ℝ) + α + β + 2 by ring]
      field_simp [h1, h2, h3]; ring
    have hcB : s1 * (s02 * (2 / L)) = D * gcmCoeffB L α β (m + 2) := by
      dsimp [s1, s02, D]; rw [gcmCoeffB_succ_succ]
      rw [show ((m : ℝ) + 1) + 1 = (m : ℝ) + 2 by ring,
        show ((m : ℝ) + 1) + α + β + 1 = (m : ℝ) + α + β + 2 by ring]
      field_simp [hL.ne', h1, h2]; ring
    have hcG : -g = D * gcmCoeffGamma α β (m + 2) := by
      dsimp [g, D]; rw [gcmCoeffGamma_succ_succ]
      rw [show ((m : ℝ) + 1) + 1 = (m : ℝ) + 2 by ring,
        show ((m : ℝ) + 1) + α + β + 1 = (m : ℝ) + α + β + 2 by ring,
        show 2 * ((m : ℝ) + 1) + α + β = 2 * (m : ℝ) + α + β + 2 by ring]
      field_simp [h1, h2, h3]; ring
    have hlin : C s1 * (C s02 * (C (2 / L) * X - 1) + C ab) =
        C (s1 * (s02 * (-1) + ab)) + C (s1 * (s02 * (2 / L))) * X := by
      ext k; rcases k with _ | _ | k <;> simp [sub_eq_add_neg, mul_add]
    apply mul_left_cancel₀ (show C D ≠ 0 by rwa [Ne, C_eq_zero])
    rw [hcomp, hlin, hcA, hcB, sub_eq_add_neg, ← neg_mul, ← map_neg, hcG]
    simp only [map_mul, mul_add]; ring

/-- For `-1 < α`, `-1 < β`, and `0 < L`,
`gcmIter H xStar L α β x₀ t - xStar` equals `aeval H.toEuclideanLin` of
`shiftedResidualJacobiPoly L α β t` applied to `x₀ - xStar`. -/
theorem gcmIter_eq_aeval_shiftedResidualJacobiPoly {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    {L α β : ℝ} (hL : 0 < L) (hα : -1 < α) (hβ : -1 < β)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gcmIter H xStar L α β x₀ t - xStar =
      aeval H.toEuclideanLin (shiftedResidualJacobiPoly L α β t) (x₀ - xStar) := by
  let Ptilde : ℕ → ℝ[X] := fun k ↦ (jacobiPoly ℝ α β k).comp (C (2 / L) * X - 1)
  have heval0 : ∀ k : ℕ, (Ptilde k).eval 0 = (jacobiPoly ℝ α β k).eval (-1) := fun k ↦ by
    simp [Ptilde, eval_comp]
  have hne : ∀ k : ℕ, (Ptilde k).eval 0 ≠ 0 := fun k ↦ by
    rw [heval0 k]; intro hz
    have hpos := eval_neg_one_jacobiPoly_sign α hβ k
    rw [hz, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hres := (toResidualRecurrence Ptilde (gcmCoeffA α β) (gcmCoeffB L α β)
    (gcmCoeffGamma α β) (shiftedJacobi_comp_rec hL hα hβ) hne).2
  have hP_eq : ∀ k : ℕ,
      C ((Ptilde k).eval 0)⁻¹ * Ptilde k = shiftedResidualJacobiPoly L α β k := fun k ↦ by
    rw [heval0 k, shiftedResidualJacobiPoly_def]
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | m
    · simp
    · have hr0 := hres 0
      rw [hP_eq 1, hP_eq 0, shiftedResidualJacobiPoly_zero] at hr0
      have ha1 : residualRecA (gcmCoeffA α β) (gcmCoeffGamma α β) 1 = 1 := by
        rw [residualRecA_def, residualDelta_succ, residualDelta_zero, gcmCoeffGamma_one,
          gcmCoeffA_one, zero_mul, add_zero, inv_mul_cancel₀ (neg_ne_zero.mpr (by linarith))]
      rw [zero_add, ha1, sub_self, map_zero, zero_mul, add_zero, mul_one] at hr0
      rw [gcmIter_one, hr0, ← mul_one (C 1 + C _ * X), aeval_linear_step, map_one,
        one_apply_eq_self, one_smul, residualRecB_def, gcmDelta_def]
      module
    · have hr := hres (m + 1)
      rw [hP_eq (m + 2), hP_eq (m + 1), Nat.add_sub_cancel, hP_eq m] at hr
      rw [gcmIter_succ_succ,
        show gcmIter H xStar L α β x₀ (m + 1) +
            (gcmDelta α β (m + 2) * gcmCoeffA α β (m + 2) - 1) •
              (gcmIter H xStar L α β x₀ (m + 1) - gcmIter H xStar L α β x₀ m) +
            (gcmDelta α β (m + 2) * gcmCoeffB L α β (m + 2)) •
              H.toEuclideanLin (gcmIter H xStar L α β x₀ (m + 1) - xStar) - xStar =
          (gcmDelta α β (m + 2) * gcmCoeffA α β (m + 2)) •
              (gcmIter H xStar L α β x₀ (m + 1) - xStar) +
            (gcmDelta α β (m + 2) * gcmCoeffB L α β (m + 2)) •
              H.toEuclideanLin (gcmIter H xStar L α β x₀ (m + 1) - xStar) +
            (1 - gcmDelta α β (m + 2) * gcmCoeffA α β (m + 2)) •
              (gcmIter H xStar L α β x₀ m - xStar) by module,
        ih (m + 1) (by omega), ih m (by omega), hr, aeval_three_term_step,
        residualRecA_def, residualRecB_def, gcmDelta_def]

end Optimization

/-! ### Section 5: Nesterov's Method -/

namespace Polynomial

/-- Residual polynomial sequence `nesterovPoly L t` of Nesterov's accelerated method. -/
@[expose] def nesterovPoly (L : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 - C L⁻¹ * X
  | t + 2 =>
    let p := nesterovPoly L (t + 1)
    (1 - C L⁻¹ * X) * (p + C ((t : ℝ) / ((t : ℝ) + 3)) * (p - nesterovPoly L t))

@[simp, grind =] theorem nesterovPoly_zero (L : ℝ) : nesterovPoly L 0 = 1 := rfl
@[simp, grind =] theorem nesterovPoly_one (L : ℝ) : nesterovPoly L 1 = 1 - C L⁻¹ * X := rfl
theorem nesterovPoly_succ_succ (L : ℝ) (t : ℕ) :
    nesterovPoly L (t + 2) =
      (1 - C L⁻¹ * X) * (nesterovPoly L (t + 1) +
        C ((t : ℝ) / ((t : ℝ) + 3)) * (nesterovPoly L (t + 1) - nesterovPoly L t)) := rfl

theorem nesterovPoly_succ_of_one_le (L : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    nesterovPoly L (t + 1) =
      (1 - C L⁻¹ * X) * (nesterovPoly L t +
        C (((t : ℝ) - 1) / ((t : ℝ) + 2)) * (nesterovPoly L t - nesterovPoly L (t - 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [nesterovPoly_succ_succ, Nat.add_sub_cancel,
    show (((m + 1 : ℕ) : ℝ) - 1) / (((m + 1 : ℕ) : ℝ) + 2) = (m : ℝ) / ((m : ℝ) + 3) by
      push_cast; ring]

@[simp] theorem eval_zero_nesterovPoly (L : ℝ) (t : ℕ) : (nesterovPoly L t).eval 0 = 1 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | m
    · simp
    · simp
    · rw [nesterovPoly_succ_succ, eval_mul, eval_sub, eval_one, eval_mul, eval_C, eval_X,
        mul_zero, sub_zero, one_mul, eval_add, eval_mul, eval_C, eval_sub,
        ih (m + 1) (by omega), ih m (by omega), sub_self, mul_zero, add_zero]

theorem natDegree_nesterovPoly_le (L : ℝ) (t : ℕ) : (nesterovPoly L t).natDegree ≤ t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | m
    · simp
    · exact (natDegree_sub_le _ _).trans
        (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    · rw [nesterovPoly_succ_succ]
      have h1 : (1 - C L⁻¹ * X : ℝ[X]).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
      have h2 : (nesterovPoly L (m + 1) +
          C ((m : ℝ) / ((m : ℝ) + 3)) * (nesterovPoly L (m + 1) - nesterovPoly L m)).natDegree ≤
          m + 1 :=
        (natDegree_add_le _ _).trans (max_le (ih (m + 1) (by omega))
          ((natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
            (max_le (ih (m + 1) (by omega)) ((ih m (by omega)).trans (Nat.le_succ m))))))
      exact natDegree_mul_le.trans (by omega)

/-- Exact degree `(nesterovPoly L t).natDegree = t` when `L ≠ 0`. -/
theorem natDegree_nesterovPoly {L : ℝ} (hL : L ≠ 0) (t : ℕ) : (nesterovPoly L t).natDegree = t := by
  have hlin : (1 - C L⁻¹ * X : ℝ[X]).natDegree = 1 := by
    rw [sub_eq_add_neg, add_comm, ← map_one C, ← neg_mul, ← map_neg C]
    exact natDegree_C_mul_X_add_C (neg_ne_zero.mpr (inv_ne_zero hL))
  have hne_lin : (1 - C L⁻¹ * X : ℝ[X]) ≠ 0 := fun h ↦ by
    rw [h, natDegree_zero] at hlin; exact one_ne_zero hlin.symm
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | m
    · simp
    · exact hlin
    · rw [nesterovPoly_succ_succ]
      let B : ℝ[X] := nesterovPoly L (m + 1) +
        C ((m : ℝ) / ((m : ℝ) + 3)) * (nesterovPoly L (m + 1) - nesterovPoly L m)
      have ih1 := ih (m + 1) (by omega)
      have hc0 : (nesterovPoly L m).coeff (m + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt
          ((natDegree_nesterovPoly_le L m).trans_lt (Nat.lt_succ_self m))
      have hpos : (0 : ℝ) < 1 + (m : ℝ) / ((m : ℝ) + 3) := by positivity
      have hne1 : nesterovPoly L (m + 1) ≠ 0 := fun h ↦ by
        rw [h, natDegree_zero] at ih1; exact Nat.succ_ne_zero m ih1.symm
      have hlead : (nesterovPoly L (m + 1)).coeff (m + 1) ≠ 0 := by
        simpa [leadingCoeff, ih1] using leadingCoeff_ne_zero.mpr hne1
      have hBc : B.coeff (m + 1) =
          (1 + (m : ℝ) / ((m : ℝ) + 3)) * (nesterovPoly L (m + 1)).coeff (m + 1) := by
        simp only [B, coeff_add, coeff_C_mul, coeff_sub, hc0, sub_zero]; ring
      have hBne : B ≠ 0 := fun h ↦ by
        rw [h, coeff_zero] at hBc; exact mul_ne_zero hpos.ne' hlead hBc.symm
      have hBdeg : B.natDegree = m + 1 := by
        refine le_antisymm ?_
          (le_natDegree_of_ne_zero (by rw [hBc]; exact mul_ne_zero hpos.ne' hlead))
        exact (natDegree_add_le _ _).trans (max_le ih1.le
          ((natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
            (max_le ih1.le ((natDegree_nesterovPoly_le L m).trans (Nat.le_succ m))))))
      rw [natDegree_mul hne_lin hBne, hlin, hBdeg, add_comm]

/-- Nesterov's method cannot be written as a momentum recurrence
`P_{t+1} = P_t + h_t X P_t + m_t (P_t - P_{t-1})`, failing already at `t = 4` (degree `5`). -/
theorem not_exists_momentum_recurrence_nesterov :
    ¬ ∃ h m : ℕ → ℝ, ∀ t ≥ 1,
      nesterovPoly 1 (t + 1) =
        nesterovPoly 1 t + C (h t) * X * nesterovPoly 1 t +
          C (m t) * (nesterovPoly 1 t - nesterovPoly 1 (t - 1)) := by
  rintro ⟨h, m, hm⟩
  have h4 := hm 4 (by omega)
  have he1 := congrArg (eval (-1)) h4
  have he2 := congrArg (eval 2) h4
  have he3 := congrArg (eval (-2)) h4
  have he4 := congrArg (eval 3) h4
  simp only [nesterovPoly_succ_succ, nesterovPoly_one, nesterovPoly_zero, eval_add, eval_sub,
    eval_mul, eval_C, eval_X, eval_one] at he1 he2 he3 he4
  norm_num at he1 he2 he3 he4; linarith

/-- **Exact Jacobi evaluation identity for Nesterov polynomials**: for `t ≥ 1`, `L ≠ 0`, and
`r : ℝ`, `(nesterovPoly L t).eval (L * (1 - r ^ 2))` equals
`(r ^ (t + 1) / t) * (jacobiPoly ℝ 1 1 (t - 1)).eval r`. -/
theorem nesterovPoly_eval_one_sub_sq {L : ℝ} (hL : L ≠ 0) {t : ℕ} (ht : 1 ≤ t) (r : ℝ) :
    (nesterovPoly L t).eval (L * (1 - r ^ 2)) =
      r ^ (t + 1) / (t : ℝ) * (jacobiPoly ℝ 1 1 (t - 1)).eval r := by
  have h1sub : 1 - L⁻¹ * (L * (1 - r ^ 2)) = r ^ 2 := by field_simp [hL]; ring
  have htwo : ∀ k : ℕ, 1 ≤ k →
      (nesterovPoly L k).eval (L * (1 - r ^ 2)) =
        r ^ (k + 1) / (k : ℝ) * (jacobiPoly ℝ 1 1 (k - 1)).eval r ∧
      (nesterovPoly L (k + 1)).eval (L * (1 - r ^ 2)) =
        r ^ (k + 2) / ((k : ℝ) + 1) * (jacobiPoly ℝ 1 1 k).eval r := by
    intro k hk
    induction k with
    | zero => exact absurd hk (by omega)
    | succ m ih =>
      rcases m with _ | n
      · constructor
        · simp [nesterovPoly_one, h1sub]
        · rw [nesterovPoly_succ_succ, nesterovPoly_one, nesterovPoly_zero, jacobiPoly_one]
          simp only [Nat.cast_zero, zero_div, map_zero, zero_mul, add_zero, eval_mul, eval_sub,
            eval_one, eval_C, eval_X, eval_add, h1sub]
          norm_num; ring
      · obtain ⟨ih0, ih1⟩ := ih (Nat.succ_pos n)
        rw [Nat.add_sub_cancel] at ih0
        refine ⟨by
          rw [Nat.add_sub_cancel, show n + 1 + 1 + 1 = n + 1 + 2 by omega,
            show ((n + 1 + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
          exact ih1, ?_⟩
        rw [nesterovPoly_succ_succ, eval_mul, eval_sub, eval_one, eval_mul, eval_C, eval_X, h1sub,
          eval_add, eval_mul, eval_C, eval_sub, ih1, ih0]
        have hrec := congrArg (eval r) (X_mul_jacobiPoly_succ ℝ (1 : ℝ) 1 n
          (by positivity) (by positivity) (by positivity))
        simp only [eval_add, eval_mul, eval_C, eval_X] at hrec
        have hc0 : (1 : ℝ) ^ 2 - 1 ^ 2 = 0 := by norm_num
        rw [hc0, zero_div, zero_mul, add_zero] at hrec
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
        have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
        have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
        have hrec' : (2 * (n : ℝ) + 5) * r * (jacobiPoly ℝ 1 1 (n + 1)).eval r -
            ((n : ℝ) + 2) * (jacobiPoly ℝ 1 1 n).eval r =
            ((n : ℝ) + 2) * ((n : ℝ) + 4) / ((n : ℝ) + 3) * (jacobiPoly ℝ 1 1 (n + 2)).eval r := by
          have hd0 : 2 * ((n : ℝ) + 1) + 1 + 1 ≠ 0 := by positivity
          have hd1 : 2 * ((n : ℝ) + 1) + 1 + 1 + 1 ≠ 0 := by positivity
          have hd2 : 2 * ((n : ℝ) + 1) + 1 + 1 + 2 ≠ 0 := by positivity
          field_simp [hd0, hd1, hd2, hn3] at hrec ⊢
          apply mul_left_cancel₀ (show (4 * ((n : ℝ) + 2)) ≠ 0 by positivity)
          linear_combination hrec
        have hstep : r ^ 2 * (r ^ (n + 1 + 2) / ((n : ℝ) + 2) * (jacobiPoly ℝ 1 1 (n + 1)).eval r +
            ((n : ℝ) + 1) / ((n : ℝ) + 4) *
              (r ^ (n + 1 + 2) / ((n : ℝ) + 2) * (jacobiPoly ℝ 1 1 (n + 1)).eval r -
               r ^ (n + 1 + 1) / ((n : ℝ) + 1) * (jacobiPoly ℝ 1 1 n).eval r)) =
            r ^ (n + 1 + 3) / ((n : ℝ) + 3) * (jacobiPoly ℝ 1 1 (n + 2)).eval r := by
          calc r ^ 2 * (r ^ (n + 1 + 2) / ((n : ℝ) + 2) * (jacobiPoly ℝ 1 1 (n + 1)).eval r +
                  ((n : ℝ) + 1) / ((n : ℝ) + 4) *
                    (r ^ (n + 1 + 2) / ((n : ℝ) + 2) * (jacobiPoly ℝ 1 1 (n + 1)).eval r -
                     r ^ (n + 1 + 1) / ((n : ℝ) + 1) * (jacobiPoly ℝ 1 1 n).eval r))
              = r ^ (n + 1 + 3) / (((n : ℝ) + 2) * ((n : ℝ) + 4)) *
                  ((2 * (n : ℝ) + 5) * r * (jacobiPoly ℝ 1 1 (n + 1)).eval r -
                    ((n : ℝ) + 2) * (jacobiPoly ℝ 1 1 n).eval r) := by
                field_simp [hn1, hn2, hn4]; ring
            _ = r ^ (n + 1 + 3) / ((n : ℝ) + 3) * (jacobiPoly ℝ 1 1 (n + 2)).eval r := by
                rw [hrec']; field_simp [hn2, hn3, hn4]
        push_cast at hstep ⊢
        rw [show (n : ℝ) + 1 + 1 + 1 = (n : ℝ) + 3 by ring,
          show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring,
          show (n : ℝ) + 1 + 3 = (n : ℝ) + 4 by ring,
          show n + 1 + 1 + 2 = n + 1 + 3 by omega,
          show n + 1 + 1 = n + 2 by omega]
        exact hstep
  exact (htwo t ht).1

end Polynomial

namespace Optimization

open Polynomial

/-- Coupled iterate pair `(x_t, y_t)` for Nesterov's accelerated method. -/
@[expose] def nesterovPair {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (x₀, x₀)
  | t + 1 =>
    let prev := nesterovPair H xStar L x₀ t
    let xNext := prev.2 - L⁻¹ • H.toEuclideanLin (prev.2 - xStar)
    let yNext := xNext + ((t : ℝ) / ((t : ℝ) + 3)) • (xNext - prev.1)
    (xNext, yNext)

/-- Primary iterate `x_t` of Nesterov's accelerated method on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def nesterovIter {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (nesterovPair H xStar L x₀ t).1

/-- Extrapolated iterate `y_t` of Nesterov's accelerated method on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def nesterovYIter {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  (nesterovPair H xStar L x₀ t).2

@[simp, grind =] theorem nesterovIter_zero {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    nesterovIter H xStar L x₀ 0 = x₀ := rfl
@[simp, grind =] theorem nesterovYIter_zero {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    nesterovYIter H xStar L x₀ 0 = x₀ := rfl
theorem nesterovIter_succ {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    nesterovIter H xStar L x₀ (t + 1) =
      nesterovYIter H xStar L x₀ t -
        L⁻¹ • H.toEuclideanLin (nesterovYIter H xStar L x₀ t - xStar) := rfl
theorem nesterovYIter_succ {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    nesterovYIter H xStar L x₀ (t + 1) =
      nesterovIter H xStar L x₀ (t + 1) +
        ((t : ℝ) / ((t : ℝ) + 3)) •
          (nesterovIter H xStar L x₀ (t + 1) - nesterovIter H xStar L x₀ t) := rfl

/-- Nesterov's iterates satisfy
`nesterovIter H xStar L x₀ t - xStar = aeval H.toEuclideanLin (nesterovPoly L t) (x₀ - xStar)`. -/
theorem nesterovIter_eq_aeval_nesterovPoly {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    nesterovIter H xStar L x₀ t - xStar =
      aeval H.toEuclideanLin (nesterovPoly L t) (x₀ - xStar) := by
  have hboth : ∀ k : ℕ,
      (nesterovIter H xStar L x₀ k - xStar =
        aeval H.toEuclideanLin (nesterovPoly L k) (x₀ - xStar)) ∧
      (nesterovYIter H xStar L x₀ k - xStar =
        if k = 0 then aeval H.toEuclideanLin (1 : ℝ[X]) (x₀ - xStar)
        else aeval H.toEuclideanLin
          (nesterovPoly L k + C (((k : ℝ) - 1) / ((k : ℝ) + 2)) *
            (nesterovPoly L k - nesterovPoly L (k - 1))) (x₀ - xStar)) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      obtain ⟨ihx, ihy⟩ := ih
      have hx_eq : nesterovIter H xStar L x₀ (m + 1) - xStar =
          aeval H.toEuclideanLin (nesterovPoly L (m + 1)) (x₀ - xStar) := by
        rw [nesterovIter_succ, sub_right_comm, ihy]
        have hstep : ∀ Q : ℝ[X],
            aeval H.toEuclideanLin Q (x₀ - xStar) -
              L⁻¹ • H.toEuclideanLin (aeval H.toEuclideanLin Q (x₀ - xStar)) =
              aeval H.toEuclideanLin ((1 - C L⁻¹ * X) * Q) (x₀ - xStar) := fun Q ↦ by
          rw [show (1 - C L⁻¹ * X : ℝ[X]) = C 1 + C (-L⁻¹) * X by simp [sub_eq_add_neg],
            aeval_linear_step, one_smul, neg_smul, sub_eq_add_neg]
        rcases eq_or_ne m 0 with rfl | hm0
        · rw [ite_eq_left rfl, hstep 1, mul_one, nesterovPoly_one]
        · rw [ite_eq_right hm0, hstep, ← nesterovPoly_succ_of_one_le L (Nat.pos_of_ne_zero hm0)]
      refine ⟨hx_eq, ?_⟩
      rw [ite_eq_right (Nat.succ_ne_zero m), nesterovYIter_succ, Nat.add_sub_cancel]
      have hpoly (c : ℝ) (P Q : ℝ[X]) (v : EuclideanSpace ℝ (Fin d)) :
          aeval H.toEuclideanLin (P + C c * (P - Q)) v =
            aeval H.toEuclideanLin P v +
              c • (aeval H.toEuclideanLin P v - aeval H.toEuclideanLin Q v) := by
        simp only [map_add, map_mul, map_sub, aeval_C, Algebra.algebraMap_eq_smul_one,
          LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
          one_apply_eq_self, smul_sub]
      rw [hpoly, ← hx_eq, ← ihx]
      have hcoef : (((m + 1 : ℕ) : ℝ) - 1) / (((m + 1 : ℕ) : ℝ) + 2) = (m : ℝ) / ((m : ℝ) + 3) := by
        push_cast; ring
      rw [hcoef]; module
  exact (hboth t).1

end Optimization

/-! ### Section 6: Gradient Descent and Laguerre Method -/

namespace Polynomial

/-- Residual polynomial `(1 - L⁻¹ X) ^ t` of gradient descent with stepsize `1 / L`. -/
@[expose] def gdPoly (L : ℝ) (t : ℕ) : ℝ[X] := (1 - C L⁻¹ * X) ^ t

theorem gdPoly_def (L : ℝ) (t : ℕ) : gdPoly L t = (1 - C L⁻¹ * X) ^ t := rfl
@[simp, grind =] theorem gdPoly_zero (L : ℝ) : gdPoly L 0 = 1 := by simp [gdPoly_def]
theorem gdPoly_succ (L : ℝ) (t : ℕ) : gdPoly L (t + 1) = (1 - C L⁻¹ * X) * gdPoly L t := by
  rw [gdPoly_def, gdPoly_def, pow_succ']
@[simp] theorem eval_zero_gdPoly (L : ℝ) (t : ℕ) : (gdPoly L t).eval 0 = 1 := by simp [gdPoly_def]

theorem natDegree_gdPoly_le (L : ℝ) (t : ℕ) : (gdPoly L t).natDegree ≤ t := by
  rw [gdPoly_def]
  have h1 : (1 - C L⁻¹ * X : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  exact natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left t h1)

/-- Exact degree `(gdPoly L t).natDegree = t` when `L ≠ 0`. -/
theorem natDegree_gdPoly {L : ℝ} (hL : L ≠ 0) (t : ℕ) : (gdPoly L t).natDegree = t := by
  have h1 : (1 - C L⁻¹ * X : ℝ[X]).natDegree = 1 := by
    rw [sub_eq_add_neg, add_comm, ← map_one C, ← neg_mul, ← map_neg C]
    exact natDegree_C_mul_X_add_C (neg_ne_zero.mpr (inv_ne_zero hL))
  rw [gdPoly_def, natDegree_pow, h1, mul_one]

/-- Residual Laguerre polynomial `L_t^{(α)}(X) / L_t^{(α)}(0)`. -/
@[expose] def laguerreResidualPoly (α : ℝ) (t : ℕ) : ℝ[X] :=
  C ((genLaguerre ℝ α t).eval 0)⁻¹ * genLaguerre ℝ α t

theorem laguerreResidualPoly_def (α : ℝ) (t : ℕ) :
    laguerreResidualPoly α t = C ((genLaguerre ℝ α t).eval 0)⁻¹ * genLaguerre ℝ α t := rfl
@[simp, grind =] theorem laguerreResidualPoly_zero (α : ℝ) : laguerreResidualPoly α 0 = 1 := by
  simp [laguerreResidualPoly_def]

private lemma eval_zero_genLaguerre_pos {α : ℝ} (hα : -1 < α) (t : ℕ) :
    0 < (genLaguerre ℝ α t).eval 0 := by
  rw [eval_zero_genLaguerre, show α + (t : ℝ) = (t : ℝ) + (α + 1) - 1 by ring]
  exact ring_choose_add_sub_one_pos (by linarith) t

@[simp] theorem eval_zero_laguerreResidualPoly {α : ℝ} (hα : -1 < α) (t : ℕ) :
    (laguerreResidualPoly α t).eval 0 = 1 := by
  rw [laguerreResidualPoly_def, eval_mul, eval_C,
    inv_mul_cancel₀ (eval_zero_genLaguerre_pos hα t).ne']

theorem natDegree_laguerreResidualPoly {α : ℝ} (hα : -1 < α) (t : ℕ) :
    (laguerreResidualPoly α t).natDegree = t := by
  rw [laguerreResidualPoly_def, natDegree_C_mul (inv_ne_zero (eval_zero_genLaguerre_pos hα t).ne'),
    natDegree_genLaguerre]

/-- Scalar constant recurrence coefficient `(2t + α - 1) / t` (`0` at `t = 0`) of `L_t^{(α)}`. -/
@[expose] def laguerreRecA (α : ℝ) (t : ℕ) : ℝ :=
  if t = 0 then 0 else (2 * (t : ℝ) + α - 1) / (t : ℝ)

/-- Scalar linear recurrence coefficient `-1 / t` (`0` at `t = 0`) of `L_t^{(α)}`. -/
@[expose] def laguerreRecB (t : ℕ) : ℝ := if t = 0 then 0 else -((t : ℝ)⁻¹)

/-- Corrected momentum recurrence coefficient `-(t + α - 1) / t` (`0` at `t ≤ 1`) of `L_t^{(α)}`. -/
@[expose] def laguerreRecGamma (α : ℝ) (t : ℕ) : ℝ :=
  if t ≤ 1 then 0 else -(((t : ℝ) + α - 1) / (t : ℝ))

@[simp, grind =] theorem laguerreRecA_zero (α : ℝ) : laguerreRecA α 0 = 0 := rfl
theorem laguerreRecA_succ (α : ℝ) (t : ℕ) :
    laguerreRecA α (t + 1) = (2 * ((t : ℝ) + 1) + α - 1) / ((t : ℝ) + 1) := by simp [laguerreRecA]
@[simp, grind =] theorem laguerreRecB_zero : laguerreRecB 0 = 0 := rfl
theorem laguerreRecB_succ (t : ℕ) : laguerreRecB (t + 1) = -(((t : ℝ) + 1)⁻¹) := by
  simp [laguerreRecB]
@[simp, grind =] theorem laguerreRecGamma_zero (α : ℝ) : laguerreRecGamma α 0 = 0 := rfl
@[simp, grind =] theorem laguerreRecGamma_one (α : ℝ) : laguerreRecGamma α 1 = 0 := rfl
theorem laguerreRecGamma_succ_succ (α : ℝ) (m : ℕ) :
    laguerreRecGamma α (m + 2) = -(((m : ℝ) + 2 + α - 1) / ((m : ℝ) + 2)) := by
  simp [laguerreRecGamma, show ¬ m + 2 ≤ 1 by omega]

/-- **Corrected Laguerre three-term recurrence** (fixing the sign of the `L_{t-2}^{(α)}` term). -/
theorem genLaguerre_three_term (α : ℝ) (t : ℕ) :
    genLaguerre ℝ α (t + 1) =
      (C (laguerreRecA α (t + 1)) + C (laguerreRecB (t + 1)) * X) * genLaguerre ℝ α t +
        (if t = 0 then 0 else C (laguerreRecGamma α (t + 1)) * genLaguerre ℝ α (t - 1)) := by
  cases t with
  | zero =>
    rw [zero_add, ite_eq_left rfl, add_zero, genLaguerre_zero, mul_one, genLaguerre_one,
      laguerreRecA_succ, laguerreRecB_succ]
    simp only [Nat.cast_zero, zero_add, mul_one, show 2 + α - 1 = α + 1 by ring, div_one, inv_one,
      map_neg, map_one]; ring
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
    have hrec := genLaguerre_mul_succ_of_one_le ℝ α (show 1 ≤ m + 1 by omega)
    rw [Nat.add_sub_cancel] at hrec
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ (show C ((m : ℝ) + 2) ≠ 0 by rwa [Ne, C_eq_zero])
    rw [show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring] at hrec
    rw [hrec, mul_add, ← mul_assoc, ← mul_assoc, mul_add (C _), ← mul_assoc (C _) (C _),
      ← map_mul, ← map_mul, ← map_mul, laguerreRecA_succ, laguerreRecB_succ,
      laguerreRecGamma_succ_succ]
    have ha : ((m : ℝ) + 2) * ((2 * (((m + 1 : ℕ) : ℝ) + 1) + α - 1) / (((m + 1 : ℕ) : ℝ) + 1)) =
        2 * ((m + 1 : ℕ) : ℝ) + α + 1 := by push_cast; field_simp [hm2]; ring
    have hb : ((m : ℝ) + 2) * (-((((m + 1 : ℕ) : ℝ) + 1)⁻¹)) = -1 := by
      push_cast; rw [show ((m : ℝ) + 1) + 1 = (m : ℝ) + 2 by ring]; field_simp [hm2]
    have hc : ((m : ℝ) + 2) * (-(((m : ℝ) + 2 + α - 1) / ((m : ℝ) + 2))) =
        -(((m + 1 : ℕ) : ℝ) + α) := by push_cast; field_simp [hm2]; ring
    rw [ha, hb, hc]; simp only [map_neg, map_one]; ring

/-- Explicit closed form `δ_t = t / (t + α)` for the Laguerre residual scaling when `-1 < α`. -/
theorem residualDelta_laguerre {α : ℝ} (hα : -1 < α) (t : ℕ) :
    residualDelta (laguerreRecA α) (laguerreRecGamma α) t = (t : ℝ) / ((t : ℝ) + α) := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [residualDelta_succ, ih]
    rcases m with _ | k
    · simp [laguerreRecA_succ, laguerreRecGamma_one]; ring
    · rw [laguerreRecA_succ, laguerreRecGamma_succ_succ]
      have h1 : (k : ℝ) + 1 + α ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h3 : (k : ℝ) + 2 ≠ 0 := by positivity
      have hcomb : (2 * (((k + 1 : ℕ) : ℝ) + 1) + α - 1) / (((k + 1 : ℕ) : ℝ) + 1) +
          (-(((k : ℝ) + 2 + α - 1) / ((k : ℝ) + 2))) *
            (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + α)) =
          ((k : ℝ) + 2 + α) / ((k : ℝ) + 2) := by
        push_cast; rw [show ((k : ℝ) + 1) + 1 = (k : ℝ) + 2 by ring]
        field_simp [h1, h3]; ring
      rw [hcomb, inv_div]; push_cast; ring

/-- **Telescoping parameter-sum identity for generalized Laguerre polynomials** (Szegő 5.1.13):
`∑ k ∈ Finset.range (t + 1), L_k^{(β)} = L_t^{(β + 1)}`. -/
theorem sum_genLaguerre_range_succ (β : ℝ) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), genLaguerre ℝ β k = genLaguerre ℝ (β + 1) t := by
  induction t with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, genLaguerre_succ_eq_sub ℝ β m]; ring

end Polynomial

namespace Optimization

open Polynomial

/-- Gradient descent iteration `x_{t+1} = x_t - L⁻¹ ∇f(x_t)` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def gdIter {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | t + 1 =>
    let x := gdIter H xStar L x₀ t
    x - L⁻¹ • H.toEuclideanLin (x - xStar)

@[simp, grind =] theorem gdIter_zero {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    gdIter H xStar L x₀ 0 = x₀ := rfl
theorem gdIter_succ {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gdIter H xStar L x₀ (t + 1) =
      gdIter H xStar L x₀ t - L⁻¹ • H.toEuclideanLin (gdIter H xStar L x₀ t - xStar) := rfl

/-- Gradient descent iterates satisfy
`gdIter H xStar L x₀ t - xStar = Polynomial.aeval H.toEuclideanLin (gdPoly L t) (x₀ - xStar)`. -/
theorem gdIter_eq_aeval_gdPoly {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gdIter H xStar L x₀ t - xStar = aeval H.toEuclideanLin (gdPoly L t) (x₀ - xStar) := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [gdIter_succ, sub_right_comm, ih, gdPoly_succ,
      show (1 - C L⁻¹ * X : ℝ[X]) = C 1 + C (-L⁻¹) * X by simp [sub_eq_add_neg],
      aeval_linear_step, one_smul, neg_smul, sub_eq_add_neg]

/-- The Laguerre optimization method (Algorithm 2) on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def laguerreIter {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | 1 => x₀ - (1 / (1 + α)) • H.toEuclideanLin (x₀ - xStar)
  | t + 2 =>
    let xPrev := laguerreIter H xStar α x₀ (t + 1)
    let xPrev2 := laguerreIter H xStar α x₀ t
    xPrev + (((t : ℝ) + 1) / ((t : ℝ) + 2 + α)) • (xPrev - xPrev2) -
      (1 / ((t : ℝ) + 2 + α)) • H.toEuclideanLin (xPrev - xStar)

@[simp, grind =] theorem laguerreIter_zero {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    laguerreIter H xStar α x₀ 0 = x₀ := rfl
@[simp, grind =] theorem laguerreIter_one {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    laguerreIter H xStar α x₀ 1 =
      x₀ - (1 / (1 + α)) • H.toEuclideanLin (x₀ - xStar) := rfl
theorem laguerreIter_succ_succ {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    laguerreIter H xStar α x₀ (t + 2) =
      laguerreIter H xStar α x₀ (t + 1) +
        (((t : ℝ) + 1) / ((t : ℝ) + 2 + α)) •
          (laguerreIter H xStar α x₀ (t + 1) - laguerreIter H xStar α x₀ t) -
        (1 / ((t : ℝ) + 2 + α)) •
          H.toEuclideanLin (laguerreIter H xStar α x₀ (t + 1) - xStar) := rfl

/-- For `-1 < α`, `laguerreIter H xStar α x₀ t - xStar` equals `aeval H.toEuclideanLin` of
`laguerreResidualPoly α t` applied to `x₀ - xStar`. -/
theorem laguerreIter_eq_aeval_laguerreResidualPoly {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα : -1 < α)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    laguerreIter H xStar α x₀ t - xStar =
      aeval H.toEuclideanLin (laguerreResidualPoly α t) (x₀ - xStar) := by
  have hne : ∀ k : ℕ, (genLaguerre ℝ α k).eval 0 ≠ 0 := fun k ↦ by
    rw [eval_zero_genLaguerre, show α + (k : ℝ) = (k : ℝ) + (α + 1) - 1 by ring]
    exact (ring_choose_add_sub_one_pos (by linarith) k).ne'
  have hres := (toResidualRecurrence (genLaguerre ℝ α) (laguerreRecA α) laguerreRecB
    (laguerreRecGamma α) (genLaguerre_three_term α) hne).2
  have hP_eq : ∀ k : ℕ,
      C ((genLaguerre ℝ α k).eval 0)⁻¹ * genLaguerre ℝ α k = laguerreResidualPoly α k := fun _ ↦ rfl
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | m
    · simp
    · have hr0 := hres 0
      rw [hP_eq 1, hP_eq 0, laguerreResidualPoly_zero, residualRecA_def, residualRecB_def,
        residualDelta_laguerre hα 1, laguerreRecA_succ, laguerreRecB_succ] at hr0
      have ha1 : (1 : ℝ) / (1 + α) * ((2 * ((0 : ℝ) + 1) + α - 1) / ((0 : ℝ) + 1)) = 1 := by
        field_simp [(by linarith : 1 + α ≠ 0)]; ring
      have hb1 : (1 : ℝ) / (1 + α) * -(((0 : ℝ) + 1)⁻¹) = -(1 / (1 + α)) := by
        field_simp [(by linarith : 1 + α ≠ 0)]; ring
      simp only [Nat.cast_one, Nat.cast_zero, zero_add] at hr0 ha1 hb1
      rw [ha1, hb1, sub_self, map_zero, zero_mul, add_zero, mul_one] at hr0
      rw [laguerreIter_one, hr0, ← mul_one (C 1 + C _ * X), aeval_linear_step, map_one,
        one_apply_eq_self, one_smul]
      module
    · have hr := hres (m + 1)
      rw [hP_eq (m + 2), hP_eq (m + 1), Nat.add_sub_cancel, hP_eq m, residualRecA_def,
        residualRecB_def, residualDelta_laguerre hα (m + 2), laguerreRecA_succ,
        laguerreRecB_succ] at hr
      have hm2 : (m : ℝ) + 2 + α ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hm2' : (m : ℝ) + 2 ≠ 0 := by positivity
      have ha : ((m + 2 : ℕ) : ℝ) / (((m + 2 : ℕ) : ℝ) + α) *
          ((2 * (((m + 1 : ℕ) : ℝ) + 1) + α - 1) / (((m + 1 : ℕ) : ℝ) + 1)) =
          1 + ((m : ℝ) + 1) / ((m : ℝ) + 2 + α) := by push_cast; field_simp [hm2, hm2']; ring
      have hb : ((m + 2 : ℕ) : ℝ) / (((m + 2 : ℕ) : ℝ) + α) * -((((m + 1 : ℕ) : ℝ) + 1)⁻¹) =
          -(1 / ((m : ℝ) + 2 + α)) := by push_cast; field_simp [hm2, hm2']; ring
      have hc : 1 - (1 + ((m : ℝ) + 1) / ((m : ℝ) + 2 + α)) =
          -(((m : ℝ) + 1) / ((m : ℝ) + 2 + α)) := by ring
      rw [ha, hb, hc] at hr
      rw [laguerreIter_succ_succ,
        show laguerreIter H xStar α x₀ (m + 1) +
            (((m : ℝ) + 1) / ((m : ℝ) + 2 + α)) •
              (laguerreIter H xStar α x₀ (m + 1) - laguerreIter H xStar α x₀ m) -
            (1 / ((m : ℝ) + 2 + α)) •
              H.toEuclideanLin (laguerreIter H xStar α x₀ (m + 1) - xStar) - xStar =
          (1 + ((m : ℝ) + 1) / ((m : ℝ) + 2 + α)) •
              (laguerreIter H xStar α x₀ (m + 1) - xStar) +
            (-(1 / ((m : ℝ) + 2 + α))) •
              H.toEuclideanLin (laguerreIter H xStar α x₀ (m + 1) - xStar) +
            (-(((m : ℝ) + 1) / ((m : ℝ) + 2 + α))) •
              (laguerreIter H xStar α x₀ m - xStar) by module,
        ih (m + 1) (by omega), ih m (by omega), hr, aeval_three_term_step]

end Optimization

/-! ### Section 7: Appendix B and Algorithm 1 Errata Counterexamples -/

section ErrataCounterexamples

open Polynomial Optimization

/-- **Erratum witness for Lemma B.1** (`\label{lemma: to residual}`): for
`Ptilde 0 = 1`, `Ptilde t = (2 + X) ^ t`, the true scaling is
`Ptilde 0 (0) / Ptilde 1 (0) = 1 / 2`, whereas the uninverted formula
`α_1 + γ_1 * δ_0 = 2` omits the reciprocal. -/
theorem lemmaB1_paper_formula_ne :
    let Ptilde : ℕ → ℝ[X] := fun t ↦ (C 2 + X) ^ t
    (Ptilde 0).eval 0 / (Ptilde 1).eval 0 ≠ (2 : ℝ) + 0 * 0 := by
  norm_num

/-- **Erratum witness for Lemma B.2** (`\label{jacobi recurrence}`): for
`Ptilde_1(λ) = λ` (`α_1 = 0, β_1 = 1`) and `m(λ) = 2 * λ + 1`, the polynomial `P_1`
with `P_1(m(λ)) = Ptilde_1(λ)` is `(1 / 2) * X - 1 / 2`, whose coefficients
`(-1 / 2, 1 / 2)` differ from `(α_1 + b * β_1, a * β_1) = (1, 2)`. -/
theorem lemmaB2_paper_formula_ne :
    let P1 : ℝ[X] := C (1 / 2 : ℝ) * X - C (1 / 2 : ℝ)
    P1.comp (C 2 * X + 1) = X ∧
      (P1.eval 0 ≠ (0 : ℝ) + 1 * 1 ∨ P1.coeff 1 ≠ (2 : ℝ) * 1) := by
  refine ⟨?_, Or.inl (by norm_num)⟩
  ext k; rcases k with _ | _ | k <;> simp [coeff_one, coeff_X, sub_eq_add_neg]

/-- **Erratum witness for Algorithm 1 (`a_t` numerator)** (`\label{algo: chebyshev}`): at
`α = 0, β = 0, t = 2`, replacing `2 * t ^ 2 + 2 * t` by `2 * t ^ 2 + 2` gives
`-5 / 6` instead of `gcmCoeffA 0 0 3 = -1`. -/
theorem gcm_algo1_paper_formula_ne :
    let t : ℝ := 2
    let paperA : ℝ :=
      (-2) * (0 ^ 2 + 0 * 0 + (2 * t + 1) * (0 + 0) + 2 * t ^ 2 + 2) * (2 * t + 0 + 0 + 1) /
        (2 * (t + 1) * (t + 0 + 0 + 1) * (2 * t + 0 + 0))
    paperA ≠ gcmCoeffA 0 0 3 := by
  rw [gcmCoeffA_succ_succ]
  norm_num

/-- **Erratum witness for Algorithm 1 (step-`1` index shift)**: at `L = 1, α = 1, β = 0`,
evaluating Algorithm 1's `k = 1` coefficients at step `t = 1` gives linear coefficient
`-15 / 7`, whereas the degree-`1` shifted residual Jacobi polynomial
`shiftedResidualJacobiPoly 1 1 0 1 = 1 - 3 * X` has linear coefficient `-3`. -/
theorem gcm_algo1_step_one_index_shift_ne :
    let aAlgo1 : ℝ :=
      (-2) * (0 ^ 2 + 1 * 0 + 3 * 1 + 2 * 1 ^ 2 + 2) * (2 * 1 + 1 + 0 + 1) /
        (2 * 2 * (1 + 1 + 0 + 1) * (2 * 1 + 1 + 0))
    let bAlgo1 : ℝ := (2 * 1 + 1 + 0 + 1) * (2 * 1 + 1 + 0 + 2) / (1 * 2 * (1 + 1 + 0 + 1))
    (aAlgo1 + 0 * 0)⁻¹ * bAlgo1 ≠ (shiftedResidualJacobiPoly 1 1 0 1).coeff 1 := by
  rw [shiftedResidualJacobiPoly_one 1 1 (by norm_num)]
  simp only [coeff_sub, coeff_one, one_ne_zero, ↓reduceIte, coeff_C_mul, coeff_X, mul_one,
    zero_sub]
  norm_num

/-- **Erratum witness for Appendix B Laguerre recurrence**: at `t = 2, α = 0, λ = 0`,
writing `+ (t + α - 1) / t * L_{t-2}^α(0)` instead of `- (t + α - 1) / t * L_{t-2}^α(0)`
yields `2 ≠ 1 = (genLaguerre ℝ 0 2).eval 0`. -/
theorem laguerre_rec_paper_sign_ne :
    ((2 * (2 : ℝ) + 0 - 1) / 2 - 0 / 2) * (genLaguerre ℝ 0 1).eval 0 +
      ((2 + 0 - 1) / 2) * (genLaguerre ℝ 0 0).eval 0 ≠
      (genLaguerre ℝ 0 2).eval 0 := by
  have h0 : (genLaguerre ℝ 0 0).eval 0 = 1 := by simp
  have h1 : (genLaguerre ℝ 0 1).eval 0 = 1 := by simp [genLaguerre_one]
  have h2 : (genLaguerre ℝ 0 2).eval 0 = 1 := by
    rw [eval_zero_genLaguerre, show (0 : ℝ) + (2 : ℕ) = ((2 : ℕ) : ℝ) by norm_num,
      Ring.choose_natCast]
    norm_num
  rw [h0, h1, h2]; norm_num

end ErrataCounterexamples

end Papers.arxiv_2206_09901

end
