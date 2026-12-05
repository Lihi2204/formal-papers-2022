module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florent Benaych-Georges, "A short proof of Ledoit-Péché's RIE formula for covariance matrices",
arXiv:2201.05690 (submitted 2022-01-14), https://arxiv.org/abs/2201.05690.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2201_05690.DenominatorAndSpectralBridge
public import Papers.arxiv_2201_05690.ResolventConcentration
public import Papers.arxiv_2201_05690.ResolventMasterEquation

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Master Resolvent Equation, Main RIE Theorem, and Scale-Invariant Generalization

This module completes the proof of the asymptotic Ledoit–Péché rotationally invariant estimator
(RIE) formula (Theorem , master equation , and Remark 2) in
Florent Benaych-Georges, *A short proof of Ledoit-Péché's RIE formula for covariance matrices*,
`arXiv:2201.05690v1`, under standard Lean axioms:

1. **Master equation  (`main.tex`, lines 601–602)**:
   * `integral_norm_empAuxH_sub_empWeightedL_add_mul_le`: quantitative `O(T⁻¹)` `L¹` error bound
     on `H(z) - (L(z) + L(z) H(z))` combining the Gaussian Stein bias bound
     (`ResolventMasterEquation`) with `L²` Gaussian Poincaré concentration
     (`ResolventConcentration`).
   * `tendsto_prob_empAuxH_sub_empWeightedL_add_mul`: convergence in probability
     `H(z) - (L(z) + L(z) H(z)) → 0` as `T → ∞` under bounded aspect ratio `q = n / T` and
     bounded operator norm `‖S‖`.
2. **Main Theorem  and  (`main.tex`, lines 563 & 603–608)**:
   * `rieStieltjesApprox` and `rieStieltjesApprox_def`: the RIE Stieltjes formula
     `1 - (1 - q + z G)⁻¹`.
   * `one_add_empAuxH_eq_rieDenominator` and `empWeightedL_sub_rieFormula_eq_neg_div`: algebraic
     division step rewriting `L(z) - (1 - (1 - q + z G(z))⁻¹)` as `-(H - (L + L H)) / (1 + H)`.
   * `tendsto_prob_empWeightedL_sub_rieFormula` and
     `tendstoInMeasure_empWeightedL_sub_rieFormula`: convergence in probability of
     `L(z) - (1 - (1 - n / T + z G(z))⁻¹)` to `0`.
3. **Remark 2: Scale invariance and eigenvalue-mean order (`main.tex`, lines 577–578)**:
   * `mean_eigenvalue_le_opNorm`: `\mathrm{Tr}(S) / n ≤ ‖S‖` for `0 < n` and `S.PosSemidef`.
   * `empResolvent_smul`, `mul_empStieltjesG_smul`, `empWeightedL_smul`, and
     `rieCleanedEigenvalue_smul`: exact covariance and spectral rescaling identities.
   * `tendsto_prob_empWeightedL_rescaled_of_same_order`: asymptotic RIE formula at `z_k = ‖S_k‖ z₀`
     assuming only that `‖S_k‖` and `\mathrm{Tr}(S_k) / n_k` have the same order, without requiring
     `‖S_k‖` to be bounded.
4. **Intended-domain joint non-vacuity witness**:
   * `main_theorem_joint_witness`: non-isotropic positive-definite covariance sequence (`q = 1 / 2`,
     `S_k = \mathrm{diag}(2, 1, …, 1) ≠ I`) satisfying all hypotheses and conclusions of
     `tendsto_prob_empWeightedL_sub_rieFormula` jointly.

## Source correspondence

* `main.tex` (`arXiv:2201.05690v1`):
  * Theorem  and Equation  (`lines 563, 603–608`):
    `rieStieltjesApprox`, `one_add_empAuxH_eq_rieDenominator`,
    `empWeightedL_sub_rieFormula_eq_neg_div`, `tendsto_prob_empWeightedL_sub_rieFormula`,
    `tendstoInMeasure_empWeightedL_sub_rieFormula`.
  * Master equation  (`lines 601–602`):
    `integral_norm_empAuxH_sub_empWeightedL_add_mul_le`,
    `tendsto_prob_empAuxH_sub_empWeightedL_add_mul`.
  * Remark 2 (`lines 577–578`): `mean_eigenvalue_le_opNorm`, `empResolvent_smul`,
    `mul_empStieltjesG_smul`, `empWeightedL_smul`, `rieCleanedEigenvalue_smul`,
    `tendsto_prob_empWeightedL_rescaled_of_same_order`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_05690

open Complex Filter MeasureTheory ProbabilityTheory Matrix Real Set Topology WithLp
open scoped BigOperators ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace
  Topology

/-! ### 1. Master resolvent equation  (`L¹` error bound and convergence) -/

section MasterEquation

private lemma integral_mul_norm_le_sqrt_mul_sqrt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hf_meas : AEStronglyMeasurable f P) (hg_meas : AEStronglyMeasurable g P)
    {Bf Bg : ℝ} (hf_bdd : ∀ ω, f ω ≤ Bf) (hg_bdd : ∀ ω, g ω ≤ Bg) :
    ∫ ω, f ω * g ω ∂P ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have hf_sq_int : Integrable (fun ω ↦ f ω ^ 2) P :=
    Integrable.of_bound (hf_meas.pow 2) (Bf ^ 2) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [hf_nn ω, hf_bdd ω])
  have hg_sq_int : Integrable (fun ω ↦ g ω ^ 2) P :=
    Integrable.of_bound (hg_meas.pow 2) (Bg ^ 2) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [hg_nn ω, hg_bdd ω])
  have hfg_int : Integrable (fun ω ↦ f ω * g ω) P :=
    Integrable.of_bound (hf_meas.mul hg_meas) (Bf * Bg) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hf_nn ω) (hg_nn ω))]
      exact mul_le_mul (hf_bdd ω) (hg_bdd ω) (hg_nn ω) ((hf_nn ω).trans (hf_bdd ω)))
  let a := Real.sqrt (∫ ω, f ω ^ 2 ∂P)
  let b := Real.sqrt (∫ ω, g ω ^ 2 ∂P)
  by_cases ha : a = 0
  · have hfa : ∫ ω, f ω ^ 2 ∂P = 0 := by
      have hsq := Real.sq_sqrt (integral_nonneg (μ := P) fun ω ↦ sq_nonneg (f ω))
      rw [show Real.sqrt (∫ ω, f ω ^ 2 ∂P) = 0 from ha] at hsq; linarith
    have hf_ae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf_sq_int).mp hfa
    have hfg_ae : (fun ω ↦ f ω * g ω) =ᵐ[P] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hf_ae] with ω hω; simp [sq_eq_zero_iff.mp hω]
    rw [integral_congr_ae hfg_ae, integral_zero]; positivity
  · by_cases hb : b = 0
    · have hgb : ∫ ω, g ω ^ 2 ∂P = 0 := by
        have hsq := Real.sq_sqrt (integral_nonneg (μ := P) fun ω ↦ sq_nonneg (g ω))
        rw [show Real.sqrt (∫ ω, g ω ^ 2 ∂P) = 0 from hb] at hsq; linarith
      have hg_ae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hg_sq_int).mp hgb
      have hfg_ae : (fun ω ↦ f ω * g ω) =ᵐ[P] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [hg_ae] with ω hω; simp [sq_eq_zero_iff.mp hω]
      rw [integral_congr_ae hfg_ae, integral_zero]; positivity
    · have ha_pos : 0 < a := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ha)
      have hb_pos : 0 < b := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hb)
      have ha_sq : a ^ 2 = ∫ ω, f ω ^ 2 ∂P := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
      have hb_sq : b ^ 2 = ∫ ω, g ω ^ 2 ∂P := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
      have hpw (ω : Ω) : (a * b)⁻¹ * (f ω * g ω) ≤
          (2⁻¹ * (a ^ 2)⁻¹) * f ω ^ 2 + (2⁻¹ * (b ^ 2)⁻¹) * g ω ^ 2 := by
        have hdiv : 0 ≤ (b * f ω - a * g ω) ^ 2 / (2 * a ^ 2 * b ^ 2) := by positivity
        have hid : (2⁻¹ * (a ^ 2)⁻¹) * f ω ^ 2 + (2⁻¹ * (b ^ 2)⁻¹) * g ω ^ 2 -
            (a * b)⁻¹ * (f ω * g ω) = (b * f ω - a * g ω) ^ 2 / (2 * a ^ 2 * b ^ 2) := by
          field_simp [ha_pos.ne', hb_pos.ne']; ring
        linarith
      have hint_le := integral_mono (hfg_int.const_mul (a * b)⁻¹)
        ((hf_sq_int.const_mul (2⁻¹ * (a ^ 2)⁻¹)).add (hg_sq_int.const_mul (2⁻¹ * (b ^ 2)⁻¹))) hpw
      have hadd := integral_add (f := fun ω ↦ (2⁻¹ * (a ^ 2)⁻¹) * f ω ^ 2)
        (g := fun ω ↦ (2⁻¹ * (b ^ 2)⁻¹) * g ω ^ 2) (hf_sq_int.const_mul _) (hg_sq_int.const_mul _)
      simp only [Pi.add_apply] at hint_le
      rw [integral_const_mul, hadd, integral_const_mul, integral_const_mul,
        ← ha_sq, ← hb_sq] at hint_le
      have hrhs : (2⁻¹ * (a ^ 2)⁻¹) * a ^ 2 + (2⁻¹ * (b ^ 2)⁻¹) * b ^ 2 = 1 := by
        field_simp [ha_pos.ne', hb_pos.ne']; norm_num
      rw [hrhs] at hint_le
      have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
      have hmul := mul_le_mul_of_nonneg_left hint_le hab_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hab_pos.ne', one_mul, mul_one] at hmul

private lemma integral_norm_le_sqrt_integral_norm_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℂ} (hZ_meas : AEStronglyMeasurable Z P) {B : ℝ} (hZ_bdd : ∀ ω, ‖Z ω‖ ≤ B) :
    ∫ ω, ‖Z ω‖ ∂P ≤ Real.sqrt (∫ ω, ‖Z ω‖ ^ 2 ∂P) := by
  simpa [one_pow, integral_const, probReal_univ, one_smul] using
    integral_mul_norm_le_sqrt_mul_sqrt (fun _ ↦ norm_nonneg _) (fun _ ↦ zero_le_one)
      hZ_meas.norm aestronglyMeasurable_const hZ_bdd (fun _ ↦ le_rfl)

private lemma aestronglyMeasurable_empWeightedL_sampleCovariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n T : ℕ} {S W : Matrix (Fin n) (Fin n) ℝ}
    {X : Ω → Matrix (Fin n) (Fin T) ℝ}
    (hX_law : ∀ t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X ω i t)) (multivariateGaussian 0 S) P)
    {z : ℂ} (hz : z.im ≠ 0) :
    AEStronglyMeasurable (fun ω ↦ empWeightedL T (Matrix.sampleCovariance (X ω)) W z) P := by
  have hcont : Continuous (fun M : Matrix (Fin n) (Fin T) ℝ ↦
      empWeightedL T (Matrix.sampleCovariance M) W z) := by
    simp_rw [empWeightedL_def]
    exact continuous_const.mul
      (((contDiff_empResolvent_sampleCovariance hz).continuous.matrix_mul
        continuous_const).matrix_trace)
  exact hcont.aestronglyMeasurable.comp_aemeasurable (aemeasurable_of_columns hX_law)

private lemma aestronglyMeasurable_empStieltjesG_sampleCovariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n T : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    {X : Ω → Matrix (Fin n) (Fin T) ℝ}
    (hX_law : ∀ t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X ω i t)) (multivariateGaussian 0 S) P)
    {z : ℂ} (hz : z.im ≠ 0) :
    AEStronglyMeasurable (fun ω ↦ empStieltjesG T (Matrix.sampleCovariance (X ω)) z) P := by
  have heq : (fun ω ↦ empStieltjesG T (Matrix.sampleCovariance (X ω)) z) =
      fun ω ↦ empWeightedL T (Matrix.sampleCovariance (X ω)) 1 z := funext fun ω ↦ by
    rw [empStieltjesG_def, empWeightedL_def,
      Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one]
  exact heq ▸ aestronglyMeasurable_empWeightedL_sampleCovariance hX_law hz

private lemma aestronglyMeasurable_empAuxH_sampleCovariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n T : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    {X : Ω → Matrix (Fin n) (Fin T) ℝ}
    (hX_law : ∀ t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X ω i t)) (multivariateGaussian 0 S) P)
    {z : ℂ} (hz : z.im ≠ 0) :
    AEStronglyMeasurable (fun ω ↦ empAuxH T (Matrix.sampleCovariance (X ω)) z) P := by
  have heq : (fun ω ↦ empAuxH T (Matrix.sampleCovariance (X ω)) z) =
      fun ω ↦ z * empStieltjesG T (Matrix.sampleCovariance (X ω)) z - ((n : ℝ) / (T : ℝ) : ℂ) :=
    funext fun ω ↦ empAuxH_eq_mul_empStieltjesG_sub_div T
      (Matrix.posSemidef_sampleCovariance (X ω)).isHermitian hz
  exact heq ▸ ((aestronglyMeasurable_empStieltjesG_sampleCovariance hX_law hz).const_mul z).sub
    aestronglyMeasurable_const

/-- **Quantitative `O(T⁻¹)` `L¹` error bound for the master equation **
(`main.tex`, lines 601–602): combining the Gaussian Stein bias bound
`norm_integral_empAuxH_sub_empWeightedL_sub_integral_mul_le` with the `L²` Gaussian Poincaré
concentration bounds `integral_norm_empWeightedL_sub_mean_sq_le` and
`integral_norm_empAuxH_sub_mean_sq_le` yields an explicit `(T : ℝ)⁻¹` bound on
`E[‖H(z) - (L(z) + L(z) H(z))‖]` in terms of `q = n / T`, `‖S‖`, `‖z‖`, and `|Im z|⁻¹`. -/
theorem integral_norm_empAuxH_sub_empWeightedL_add_mul_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n T : ℕ} (hT : 0 < T) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {X : Ω → Matrix (Fin n) (Fin T) ℝ}
    (hX_indep : iIndepFun (fun (t : Fin T) ω i ↦ X ω i t) P)
    (hX_law : ∀ t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X ω i t))
      (multivariateGaussian 0 S) P)
    {z : ℂ} (hz : z.im ≠ 0) :
    ∫ ω, ‖empAuxH T (Matrix.sampleCovariance (X ω)) z -
        (empWeightedL T (Matrix.sampleCovariance (X ω)) S z +
          empWeightedL T (Matrix.sampleCovariance (X ω)) S z *
            empAuxH T (Matrix.sampleCovariance (X ω)) z)‖ ∂P ≤
      (T : ℝ)⁻¹ *
        (((n : ℝ) / (T : ℝ)) * |z.im|⁻¹ ^ 2 * ‖S‖ ^ 2 +
          2 * Real.sqrt ((n : ℝ) / (T : ℝ)) * |z.im|⁻¹ ^ 2 * ‖S‖ *
            (‖z‖ + ‖S‖ + ((n : ℝ) / (T : ℝ)) * ‖S‖ * (‖z‖ * |z.im|⁻¹ + 1) +
              ((n : ℝ) / (T : ℝ)) * |z.im|⁻¹ * ‖z‖ * ‖S‖) +
          8 * ((n : ℝ) / (T : ℝ)) * |z.im|⁻¹ ^ 4 * ‖z‖ * ‖S‖ ^ 3) := by
  let _ : IsProbabilityMeasure P := (hX_law ⟨0, hT⟩).isProbabilityMeasure
  let Lf : Ω → ℂ := fun ω ↦ empWeightedL T (Matrix.sampleCovariance (X ω)) S z
  let Hf : Ω → ℂ := fun ω ↦ empAuxH T (Matrix.sampleCovariance (X ω)) z
  let q : ℝ := (n : ℝ) / (T : ℝ)
  have hq_nn : 0 ≤ q := by positivity
  have hT_pos_r : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have htr_le : S.trace ≤ (n : ℝ) * ‖S‖ := trace_le_card_mul_opNorm_of_posSemidef hS
  have htr_div_T : (T : ℝ)⁻¹ * S.trace ≤ q * ‖S‖ := by
    calc (T : ℝ)⁻¹ * S.trace
        ≤ (T : ℝ)⁻¹ * ((n : ℝ) * ‖S‖) :=
          mul_le_mul_of_nonneg_left htr_le (inv_nonneg.mpr (Nat.cast_nonneg T))
      _ = q * ‖S‖ := by dsimp [q]; ring
  let BL : ℝ := q * |z.im|⁻¹ * ‖S‖
  let BH : ℝ := q * (‖z‖ * |z.im|⁻¹ + 1)
  have hBL_nn : 0 ≤ BL := by positivity
  have hBH_nn : 0 ≤ BH := by positivity
  have hL_bdd (ω : Ω) : ‖Lf ω‖ ≤ BL := by
    refine (norm_empWeightedL_le T
      (Matrix.posSemidef_sampleCovariance (X ω)).isHermitian hS hz).trans ?_
    calc (T : ℝ)⁻¹ * |z.im|⁻¹ * S.trace
        = |z.im|⁻¹ * ((T : ℝ)⁻¹ * S.trace) := by ring
      _ ≤ |z.im|⁻¹ * (q * ‖S‖) := mul_le_mul_of_nonneg_left htr_div_T (by positivity)
      _ = BL := by dsimp [BL]; ring
  have hH_bdd (ω : Ω) : ‖Hf ω‖ ≤ BH :=
    norm_empAuxH_le T (Matrix.posSemidef_sampleCovariance (X ω)).isHermitian hz
  have hL_meas : AEStronglyMeasurable Lf P :=
    aestronglyMeasurable_empWeightedL_sampleCovariance hX_law hz
  have hH_meas : AEStronglyMeasurable Hf P :=
    aestronglyMeasurable_empAuxH_sampleCovariance hX_law hz
  have hL_int : Integrable Lf P :=
    Integrable.of_bound hL_meas BL (Filter.Eventually.of_forall hL_bdd)
  have hH_int : Integrable Hf P :=
    Integrable.of_bound hH_meas BH (Filter.Eventually.of_forall hH_bdd)
  have hLH_int : Integrable (fun ω ↦ Lf ω * Hf ω) P :=
    Integrable.of_bound (hL_meas.mul hH_meas) (BL * BH)
      (Filter.Eventually.of_forall fun ω ↦
        (norm_mul_le _ _).trans (mul_le_mul (hL_bdd ω) (hH_bdd ω) (norm_nonneg _) hBL_nn))
  let mL : ℂ := ∫ ω, Lf ω ∂P
  let mH : ℂ := ∫ ω, Hf ω ∂P
  have hmL_le : ‖mL‖ ≤ BL :=
    (norm_integral_le_integral_norm Lf).trans
      ((integral_mono hL_int.norm (integrable_const BL) hL_bdd).trans_eq
        (by rw [integral_const, probReal_univ, one_smul]))
  have hmH_le : ‖mH‖ ≤ BH :=
    (norm_integral_le_integral_norm Hf).trans
      ((integral_mono hH_int.norm (integrable_const BH) hH_bdd).trans_eq
        (by rw [integral_const, probReal_univ, one_smul]))
  let dL : Ω → ℂ := fun ω ↦ Lf ω - mL
  let dH : Ω → ℂ := fun ω ↦ Hf ω - mH
  have hdL_meas : AEStronglyMeasurable dL P := hL_meas.sub aestronglyMeasurable_const
  have hdH_meas : AEStronglyMeasurable dH P := hH_meas.sub aestronglyMeasurable_const
  have hdL_bdd (ω : Ω) : ‖dL ω‖ ≤ 2 * BL :=
    (norm_sub_le _ _).trans (by linarith [hL_bdd ω, hmL_le])
  have hdH_bdd (ω : Ω) : ‖dH ω‖ ≤ 2 * BH :=
    (norm_sub_le _ _).trans (by linarith [hH_bdd ω, hmH_le])
  have hdL_int : Integrable (fun ω ↦ ‖dL ω‖) P :=
    Integrable.of_bound hdL_meas.norm (2 * BL)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hdL_bdd ω)
  have hdH_int : Integrable (fun ω ↦ ‖dH ω‖) P :=
    Integrable.of_bound hdH_meas.norm (2 * BH)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hdH_bdd ω)
  have hdLdH_int : Integrable (fun ω ↦ ‖dL ω‖ * ‖dH ω‖) P :=
    Integrable.of_bound (hdL_meas.norm.mul hdH_meas.norm) ((2 * BL) * (2 * BH))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul (hdL_bdd ω) (hdH_bdd ω) (norm_nonneg _) (by positivity))
  have hcov_eq : ∫ ω, Lf ω * Hf ω ∂P - mL * mH = ∫ ω, dL ω * dH ω ∂P := by
    have hexp : (fun ω ↦ dL ω * dH ω) =
        fun ω ↦ (Lf ω * Hf ω - mH * Lf ω) - mL * Hf ω + mL * mH := by
      funext ω; dsimp only [dL, dH]; ring
    have hadd1 := integral_add
      (f := fun ω ↦ (Lf ω * Hf ω - mH * Lf ω) - mL * Hf ω) (g := fun _ ↦ mL * mH)
      ((hLH_int.sub (hL_int.const_mul mH)).sub (hH_int.const_mul mL))
      (integrable_const (mL * mH))
    have hsub1 := integral_sub
      (f := fun ω ↦ Lf ω * Hf ω - mH * Lf ω) (g := fun ω ↦ mL * Hf ω)
      (hLH_int.sub (hL_int.const_mul mH)) (hH_int.const_mul mL)
    have hsub2 := integral_sub
      (f := fun ω ↦ Lf ω * Hf ω) (g := fun ω ↦ mH * Lf ω)
      hLH_int (hL_int.const_mul mH)
    rw [hexp, hadd1, hsub1, hsub2, integral_const_mul, integral_const_mul, integral_const,
      probReal_univ, one_smul]
    dsimp only [mL, mH]
    ring
  let bias0 : ℂ := mH - mL - ∫ ω, Lf ω * Hf ω ∂P
  let bias1 : ℂ := ∫ ω, dL ω * dH ω ∂P
  have hpw_decomp (ω : Ω) :
      Hf ω - (Lf ω + Lf ω * Hf ω) =
        dH ω - (1 + mH) * dL ω - mL * dH ω - dL ω * dH ω + bias0 + bias1 := by
    have h1 : bias0 + bias1 = mH - mL - mL * mH := by
      dsimp only [bias0, bias1]
      rw [← hcov_eq]
      ring
    rw [add_assoc _ bias0 bias1, h1]
    dsimp only [dL, dH]
    ring
  have hpw_norm (ω : Ω) :
      ‖Hf ω - (Lf ω + Lf ω * Hf ω)‖ ≤
        (1 + ‖mL‖) * ‖dH ω‖ + (1 + ‖mH‖) * ‖dL ω‖ + ‖dL ω‖ * ‖dH ω‖ +
          (‖bias0‖ + ‖bias1‖) := by
    rw [hpw_decomp ω]
    have h1 := norm_add_le
      (dH ω - (1 + mH) * dL ω - mL * dH ω - dL ω * dH ω + bias0) bias1
    have h2 := norm_add_le
      (dH ω - (1 + mH) * dL ω - mL * dH ω - dL ω * dH ω) bias0
    have h3 := norm_sub_le (dH ω - (1 + mH) * dL ω - mL * dH ω) (dL ω * dH ω)
    have h4 := norm_sub_le (dH ω - (1 + mH) * dL ω) (mL * dH ω)
    have h5 := norm_sub_le (dH ω) ((1 + mH) * dL ω)
    have h6 : ‖(1 + mH) * dL ω‖ ≤ (1 + ‖mH‖) * ‖dL ω‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((norm_add_le 1 mH).trans_eq (by simp)) (norm_nonneg _)
    have h7 : ‖mL * dH ω‖ = ‖mL‖ * ‖dH ω‖ := norm_mul mL (dH ω)
    have h8 : ‖dL ω * dH ω‖ = ‖dL ω‖ * ‖dH ω‖ := norm_mul (dL ω) (dH ω)
    linarith
  have hres_int : Integrable (fun ω ↦ Hf ω - (Lf ω + Lf ω * Hf ω)) P :=
    hH_int.sub (hL_int.add hLH_int)
  have hrhs_int : Integrable (fun ω ↦
      (1 + ‖mL‖) * ‖dH ω‖ + (1 + ‖mH‖) * ‖dL ω‖ + ‖dL ω‖ * ‖dH ω‖ +
        (‖bias0‖ + ‖bias1‖)) P :=
    (((hdH_int.const_mul _).add (hdL_int.const_mul _)).add hdLdH_int).add (integrable_const _)
  have hint_le := integral_mono hres_int.norm hrhs_int hpw_norm
  have hint_split : ∫ ω, ((1 + ‖mL‖) * ‖dH ω‖ + (1 + ‖mH‖) * ‖dL ω‖ + ‖dL ω‖ * ‖dH ω‖ +
      (‖bias0‖ + ‖bias1‖)) ∂P =
      (1 + ‖mL‖) * ∫ ω, ‖dH ω‖ ∂P + (1 + ‖mH‖) * ∫ ω, ‖dL ω‖ ∂P +
        ∫ ω, ‖dL ω‖ * ‖dH ω‖ ∂P + (‖bias0‖ + ‖bias1‖) := by
    have ha1 := integral_add
      (f := fun ω ↦ (1 + ‖mL‖) * ‖dH ω‖ + (1 + ‖mH‖) * ‖dL ω‖ + ‖dL ω‖ * ‖dH ω‖)
      (g := fun _ ↦ ‖bias0‖ + ‖bias1‖)
      (((hdH_int.const_mul _).add (hdL_int.const_mul _)).add hdLdH_int) (integrable_const _)
    have ha2 := integral_add
      (f := fun ω ↦ (1 + ‖mL‖) * ‖dH ω‖ + (1 + ‖mH‖) * ‖dL ω‖)
      (g := fun ω ↦ ‖dL ω‖ * ‖dH ω‖)
      ((hdH_int.const_mul _).add (hdL_int.const_mul _)) hdLdH_int
    have ha3 := integral_add
      (f := fun ω ↦ (1 + ‖mL‖) * ‖dH ω‖)
      (g := fun ω ↦ (1 + ‖mH‖) * ‖dL ω‖)
      (hdH_int.const_mul _) (hdL_int.const_mul _)
    rw [ha1, ha2, ha3, integral_const_mul, integral_const_mul, integral_const,
      probReal_univ, one_smul]
  rw [hint_split] at hint_le
  have hbias1_le : ‖bias1‖ ≤ ∫ ω, ‖dL ω‖ * ‖dH ω‖ ∂P :=
    (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ norm_mul (dL ω) (dH ω)))
  have hvarL : ∫ ω, ‖dL ω‖ ^ 2 ∂P ≤
      (2 * (T : ℝ)⁻¹ * Real.sqrt q * |z.im|⁻¹ ^ 2 * ‖S‖ ^ 2) ^ 2 := by
    refine (integral_norm_empWeightedL_sub_mean_sq_le hT hS hX_indep hX_law hz).trans ?_
    have hsq_q : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq_nn
    calc 4 * (T : ℝ)⁻¹ ^ 3 * |z.im|⁻¹ ^ 4 * ‖S‖ ^ 3 * S.trace
        = (4 * (T : ℝ)⁻¹ ^ 2 * |z.im|⁻¹ ^ 4 * ‖S‖ ^ 3) * ((T : ℝ)⁻¹ * S.trace) := by ring
      _ ≤ (4 * (T : ℝ)⁻¹ ^ 2 * |z.im|⁻¹ ^ 4 * ‖S‖ ^ 3) * (q * ‖S‖) :=
          mul_le_mul_of_nonneg_left htr_div_T (by positivity)
      _ = (2 * (T : ℝ)⁻¹ * Real.sqrt q * |z.im|⁻¹ ^ 2 * ‖S‖ ^ 2) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, hsq_q]; ring
  have hvarH : ∫ ω, ‖dH ω‖ ^ 2 ∂P ≤
      (2 * (T : ℝ)⁻¹ * Real.sqrt q * |z.im|⁻¹ ^ 2 * ‖z‖ * ‖S‖) ^ 2 := by
    refine (integral_norm_empAuxH_sub_mean_sq_le hT hS hX_indep hX_law hz).trans ?_
    have hsq_q : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq_nn
    calc 4 * ‖z‖ ^ 2 * (T : ℝ)⁻¹ ^ 3 * |z.im|⁻¹ ^ 4 * ‖S‖ * S.trace
        = (4 * ‖z‖ ^ 2 * (T : ℝ)⁻¹ ^ 2 * |z.im|⁻¹ ^ 4 * ‖S‖) * ((T : ℝ)⁻¹ * S.trace) := by ring
      _ ≤ (4 * ‖z‖ ^ 2 * (T : ℝ)⁻¹ ^ 2 * |z.im|⁻¹ ^ 4 * ‖S‖) * (q * ‖S‖) :=
          mul_le_mul_of_nonneg_left htr_div_T (by positivity)
      _ = (2 * (T : ℝ)⁻¹ * Real.sqrt q * |z.im|⁻¹ ^ 2 * ‖z‖ * ‖S‖) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hsq_q]; ring
  let sL : ℝ := 2 * (T : ℝ)⁻¹ * Real.sqrt q * |z.im|⁻¹ ^ 2 * ‖S‖ ^ 2
  let sH : ℝ := 2 * (T : ℝ)⁻¹ * Real.sqrt q * |z.im|⁻¹ ^ 2 * ‖z‖ * ‖S‖
  have hsL_nn : 0 ≤ sL := by positivity
  have hsH_nn : 0 ≤ sH := by positivity
  have hsqrtL : Real.sqrt (∫ ω, ‖dL ω‖ ^ 2 ∂P) ≤ sL :=
    (Real.sqrt_le_sqrt hvarL).trans_eq (Real.sqrt_sq hsL_nn)
  have hsqrtH : Real.sqrt (∫ ω, ‖dH ω‖ ^ 2 ∂P) ≤ sH :=
    (Real.sqrt_le_sqrt hvarH).trans_eq (Real.sqrt_sq hsH_nn)
  have hdL_l1 : ∫ ω, ‖dL ω‖ ∂P ≤ sL :=
    (integral_norm_le_sqrt_integral_norm_sq hdL_meas hdL_bdd).trans hsqrtL
  have hdH_l1 : ∫ ω, ‖dH ω‖ ∂P ≤ sH :=
    (integral_norm_le_sqrt_integral_norm_sq hdH_meas hdH_bdd).trans hsqrtH
  have hdLdH_l1 : ∫ ω, ‖dL ω‖ * ‖dH ω‖ ∂P ≤ sL * sH := by
    refine (integral_mul_norm_le_sqrt_mul_sqrt (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      hdL_meas.norm hdH_meas.norm hdL_bdd hdH_bdd).trans ?_
    exact mul_le_mul hsqrtL hsqrtH (Real.sqrt_nonneg _) hsL_nn
  have hbias0_le : ‖bias0‖ ≤ (T : ℝ)⁻¹ * (q * |z.im|⁻¹ ^ 2 * ‖S‖ ^ 2) := by
    refine (norm_integral_empAuxH_sub_empWeightedL_sub_integral_mul_le
      hT hS hX_indep hX_law hz).trans ?_
    calc (T : ℝ)⁻¹ ^ 2 * |z.im|⁻¹ ^ 2 * ‖S‖ * S.trace
        = ((T : ℝ)⁻¹ * |z.im|⁻¹ ^ 2 * ‖S‖) * ((T : ℝ)⁻¹ * S.trace) := by ring
      _ ≤ ((T : ℝ)⁻¹ * |z.im|⁻¹ ^ 2 * ‖S‖) * (q * ‖S‖) :=
          mul_le_mul_of_nonneg_left htr_div_T (by positivity)
      _ = (T : ℝ)⁻¹ * (q * |z.im|⁻¹ ^ 2 * ‖S‖ ^ 2) := by ring
  have hsLsH_le : 2 * (sL * sH) ≤ (T : ℝ)⁻¹ * (8 * q * |z.im|⁻¹ ^ 4 * ‖z‖ * ‖S‖ ^ 3) := by
    have hsq_q : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq_nn
    have hT_inv_le : (T : ℝ)⁻¹ ≤ 1 := by
      have h1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
      exact inv_le_one_of_one_le₀ h1
    calc 2 * (sL * sH)
        = (T : ℝ)⁻¹ * (T : ℝ)⁻¹ *
            (8 * (Real.sqrt q * Real.sqrt q) * |z.im|⁻¹ ^ 4 * ‖z‖ * ‖S‖ ^ 3) := by
          dsimp [sL, sH]; ring
      _ = (T : ℝ)⁻¹ * ((T : ℝ)⁻¹ * (8 * q * |z.im|⁻¹ ^ 4 * ‖z‖ * ‖S‖ ^ 3)) := by
          rw [hsq_q]; ring
      _ ≤ (T : ℝ)⁻¹ * (1 * (8 * q * |z.im|⁻¹ ^ 4 * ‖z‖ * ‖S‖ ^ 3)) := by
          gcongr
      _ = (T : ℝ)⁻¹ * (8 * q * |z.im|⁻¹ ^ 4 * ‖z‖ * ‖S‖ ^ 3) := by ring
  have h1_mL : (1 + ‖mL‖) * ∫ ω, ‖dH ω‖ ∂P ≤ (1 + BL) * sH :=
    mul_le_mul (by linarith [hmL_le]) hdH_l1 (integral_nonneg fun _ ↦ norm_nonneg _)
      (by positivity)
  have h1_mH : (1 + ‖mH‖) * ∫ ω, ‖dL ω‖ ∂P ≤ (1 + BH) * sL :=
    mul_le_mul (by linarith [hmH_le]) hdL_l1 (integral_nonneg fun _ ↦ norm_nonneg _)
      (by positivity)
  have hmid_eq : (1 + BL) * sH + (1 + BH) * sL =
      (T : ℝ)⁻¹ * (2 * Real.sqrt q * |z.im|⁻¹ ^ 2 * ‖S‖ *
        (‖z‖ + ‖S‖ + q * ‖S‖ * (‖z‖ * |z.im|⁻¹ + 1) + q * |z.im|⁻¹ * ‖z‖ * ‖S‖)) := by
    dsimp [BL, BH, sL, sH]
    ring
  calc ∫ ω, ‖Hf ω - (Lf ω + Lf ω * Hf ω)‖ ∂P
      ≤ (1 + ‖mL‖) * ∫ ω, ‖dH ω‖ ∂P + (1 + ‖mH‖) * ∫ ω, ‖dL ω‖ ∂P +
          ∫ ω, ‖dL ω‖ * ‖dH ω‖ ∂P + (‖bias0‖ + ‖bias1‖) := hint_le
    _ ≤ (1 + BL) * sH + (1 + BH) * sL + 2 * (sL * sH) +
          (T : ℝ)⁻¹ * (q * |z.im|⁻¹ ^ 2 * ‖S‖ ^ 2) := by
        linarith [h1_mL, h1_mH, hdLdH_l1, hbias0_le, hbias1_le]
    _ ≤ (T : ℝ)⁻¹ * (2 * Real.sqrt q * |z.im|⁻¹ ^ 2 * ‖S‖ *
          (‖z‖ + ‖S‖ + q * ‖S‖ * (‖z‖ * |z.im|⁻¹ + 1) + q * |z.im|⁻¹ * ‖z‖ * ‖S‖)) +
          (T : ℝ)⁻¹ * (8 * q * |z.im|⁻¹ ^ 4 * ‖z‖ * ‖S‖ ^ 3) +
          (T : ℝ)⁻¹ * (q * |z.im|⁻¹ ^ 2 * ‖S‖ ^ 2) := by
        rw [hmid_eq]
        linarith [hsLsH_le]
    _ = (T : ℝ)⁻¹ *
          (q * |z.im|⁻¹ ^ 2 * ‖S‖ ^ 2 +
            2 * Real.sqrt q * |z.im|⁻¹ ^ 2 * ‖S‖ *
              (‖z‖ + ‖S‖ + q * ‖S‖ * (‖z‖ * |z.im|⁻¹ + 1) + q * |z.im|⁻¹ * ‖z‖ * ‖S‖) +
            8 * q * |z.im|⁻¹ ^ 4 * ‖z‖ * ‖S‖ ^ 3) := by ring

/-- **Master resolvent equation  in probability** (`main.tex`, line 602):
as `T k → ∞` with `q_k = n k / T k` and `‖S k‖` bounded, `H(z) - (L(z) + L(z) H(z))` converges
to `0` in probability for every `z : ℂ` with `z.im ≠ 0`. -/
theorem tendsto_prob_empAuxH_sub_empWeightedL_add_mul
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    {n T : ℕ → ℕ}
    (hT : Tendsto T atTop atTop) (hT_pos : ∀ k, 0 < T k)
    (hq_bdd : ∃ Bq : ℝ, ∀ k, (n k : ℝ) / (T k : ℝ) ≤ Bq)
    {S : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ} (hS_psd : ∀ k, (S k).PosSemidef)
    (hS_bdd : ∃ BS : ℝ, ∀ k, ‖S k‖ ≤ BS)
    {X : ∀ k, Ω k → Matrix (Fin (n k)) (Fin (T k)) ℝ}
    (hX_indep : ∀ k, iIndepFun (fun (t : Fin (T k)) ω i ↦ X k ω i t) (P k))
    (hX_law : ∀ k t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X k ω i t))
      (multivariateGaussian 0 (S k)) (P k))
    {z : ℂ} (hz : z.im ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (P k).real
      {ω | ε ≤ ‖empAuxH (T k) (Matrix.sampleCovariance (X k ω)) z -
        (empWeightedL (T k) (Matrix.sampleCovariance (X k ω)) (S k) z +
          empWeightedL (T k) (Matrix.sampleCovariance (X k ω)) (S k) z *
            empAuxH (T k) (Matrix.sampleCovariance (X k ω)) z)‖})
      atTop (𝓝 0) := by
  obtain ⟨Bq, hBq⟩ := hq_bdd
  obtain ⟨BS, hBS⟩ := hS_bdd
  have hBq_nn : 0 ≤ Bq := le_trans (by positivity) (hBq 0)
  have hBS_nn : 0 ≤ BS := le_trans (norm_nonneg _) (hBS 0)
  let C_num : ℝ := Bq * |z.im|⁻¹ ^ 2 * BS ^ 2 +
    2 * Real.sqrt Bq * |z.im|⁻¹ ^ 2 * BS *
      (‖z‖ + BS + Bq * BS * (‖z‖ * |z.im|⁻¹ + 1) + Bq * |z.im|⁻¹ * ‖z‖ * BS) +
    8 * Bq * |z.im|⁻¹ ^ 4 * ‖z‖ * BS ^ 3
  have hT_real : Tendsto (fun k ↦ (T k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hT
  have hzero : Tendsto (fun k ↦ ε⁻¹ * ((T k : ℝ)⁻¹ * C_num)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k ↦ (T k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hT_real
    simpa using (hinv.mul_const C_num).const_mul ε⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
  let _ : IsProbabilityMeasure (P k) := (hX_law k ⟨0, hT_pos k⟩).isProbabilityMeasure
  let res : Ω k → ℂ := fun ω ↦
    empAuxH (T k) (Matrix.sampleCovariance (X k ω)) z -
      (empWeightedL (T k) (Matrix.sampleCovariance (X k ω)) (S k) z +
        empWeightedL (T k) (Matrix.sampleCovariance (X k ω)) (S k) z *
          empAuxH (T k) (Matrix.sampleCovariance (X k ω)) z)
  have hL_meas := aestronglyMeasurable_empWeightedL_sampleCovariance (W := S k) (hX_law k) hz
  have hH_meas := aestronglyMeasurable_empAuxH_sampleCovariance (hX_law k) hz
  have hres_meas : AEStronglyMeasurable res (P k) :=
    hH_meas.sub (hL_meas.add (hL_meas.mul hH_meas))
  let qk : ℝ := (n k : ℝ) / (T k : ℝ)
  have hBL_k : ∀ ω, ‖empWeightedL (T k) (Matrix.sampleCovariance (X k ω)) (S k) z‖ ≤
      (T k : ℝ)⁻¹ * |z.im|⁻¹ * (S k).trace := fun ω ↦
    norm_empWeightedL_le (T k) (Matrix.posSemidef_sampleCovariance (X k ω)).isHermitian
      (hS_psd k) hz
  have hBH_k : ∀ ω, ‖empAuxH (T k) (Matrix.sampleCovariance (X k ω)) z‖ ≤
      qk * (‖z‖ * |z.im|⁻¹ + 1) := fun ω ↦
    norm_empAuxH_le (T k) (Matrix.posSemidef_sampleCovariance (X k ω)).isHermitian hz
  let B_res : ℝ := qk * (‖z‖ * |z.im|⁻¹ + 1) + (T k : ℝ)⁻¹ * |z.im|⁻¹ * (S k).trace +
    ((T k : ℝ)⁻¹ * |z.im|⁻¹ * (S k).trace) * (qk * (‖z‖ * |z.im|⁻¹ + 1))
  have hres_int : Integrable (fun ω ↦ ‖res ω‖) (P k) :=
    Integrable.of_bound hres_meas.norm B_res (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      dsimp only [res, B_res]
      have h1 := norm_sub_le (empAuxH (T k) (Matrix.sampleCovariance (X k ω)) z)
        (empWeightedL (T k) (Matrix.sampleCovariance (X k ω)) (S k) z +
          empWeightedL (T k) (Matrix.sampleCovariance (X k ω)) (S k) z *
            empAuxH (T k) (Matrix.sampleCovariance (X k ω)) z)
      have h2 := norm_add_le (empWeightedL (T k) (Matrix.sampleCovariance (X k ω)) (S k) z)
        (empWeightedL (T k) (Matrix.sampleCovariance (X k ω)) (S k) z *
          empAuxH (T k) (Matrix.sampleCovariance (X k ω)) z)
      have h3 : ‖empWeightedL (T k) (Matrix.sampleCovariance (X k ω)) (S k) z *
          empAuxH (T k) (Matrix.sampleCovariance (X k ω)) z‖ ≤
          ((T k : ℝ)⁻¹ * |z.im|⁻¹ * (S k).trace) * (qk * (‖z‖ * |z.im|⁻¹ + 1)) :=
        (norm_mul_le _ _).trans (mul_le_mul (hBL_k ω) (hBH_k ω) (norm_nonneg _)
          (mul_nonneg (by positivity) (hS_psd k).trace_nonneg))
      linarith [hBL_k ω, hBH_k ω])
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ norm_nonneg (res ω)) hres_int ε
  have hl1 := integral_norm_empAuxH_sub_empWeightedL_add_mul_le
    (hT_pos k) (hS_psd k) (hX_indep k) (hX_law k) hz
  have hqk_le : qk ≤ Bq := hBq k
  have hSk_le : ‖S k‖ ≤ BS := hBS k
  have hsqrt_le : Real.sqrt qk ≤ Real.sqrt Bq := Real.sqrt_le_sqrt hqk_le
  have hC_le :
      qk * |z.im|⁻¹ ^ 2 * ‖S k‖ ^ 2 +
        2 * Real.sqrt qk * |z.im|⁻¹ ^ 2 * ‖S k‖ *
          (‖z‖ + ‖S k‖ + qk * ‖S k‖ * (‖z‖ * |z.im|⁻¹ + 1) + qk * |z.im|⁻¹ * ‖z‖ * ‖S k‖) +
        8 * qk * |z.im|⁻¹ ^ 4 * ‖z‖ * ‖S k‖ ^ 3 ≤ C_num := by
    dsimp only [C_num]
    have hqk_nn : 0 ≤ qk := by positivity
    have hSk_nn : 0 ≤ ‖S k‖ := norm_nonneg _
    gcongr
  have hint_bound : ∫ ω, ‖res ω‖ ∂(P k) ≤ (T k : ℝ)⁻¹ * C_num :=
    hl1.trans (mul_le_mul_of_nonneg_left hC_le (inv_nonneg.mpr (Nat.cast_nonneg (T k))))
  have hmul_ε := mul_le_mul_of_nonneg_left (hmarkov.trans hint_bound) (inv_nonneg.mpr hε.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at hmul_ε

end MasterEquation

/-! ### 2. Main RIE Theorem ( and ) -/

section MainRIETheorem

/-- The asymptotic Ledoit–Péché RIE Stieltjes approximation `1 - (1 - q + z G)⁻¹`
(`main.tex`, line 563, ). -/
def rieStieltjesApprox (q : ℝ) (z G_val : ℂ) : ℂ :=
  1 - (1 - (q : ℂ) + z * G_val)⁻¹

/-- Definitional unfolding lemma for `rieStieltjesApprox`. -/
theorem rieStieltjesApprox_def (q : ℝ) (z G_val : ℂ) :
    rieStieltjesApprox q z G_val = 1 - (1 - (q : ℂ) + z * G_val)⁻¹ :=
  (rfl)

/-- Algebraic identity `1 + H(z) = 1 - n / T + z G(z)` (`main.tex`, line 604) for real symmetric
`E` and `z.im ≠ 0`. -/
theorem one_add_empAuxH_eq_rieDenominator {n : ℕ} (T : ℕ)
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    1 + empAuxH T E z = 1 - ((n : ℝ) / (T : ℝ) : ℂ) + z * empStieltjesG T E z := by
  rw [empAuxH_eq_mul_empStieltjesG_sub_div T hE hz]
  ring

/-- Algebraic division identity (`main.tex`, lines 604 & 608): whenever `E` is real symmetric,
`z.im ≠ 0`, and the RIE denominator `D = 1 - n / T + z G(z) = 1 + H(z)` is nonzero,
`L(z) - (1 - D⁻¹) = -(H(z) - (L(z) + L(z) H(z))) / D`. -/
theorem empWeightedL_sub_rieFormula_eq_neg_div {n : ℕ} (T : ℕ)
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsHermitian) (S : Matrix (Fin n) (Fin n) ℝ)
    {z : ℂ} (hz : z.im ≠ 0)
    (hden : 1 - ((n : ℝ) / (T : ℝ) : ℂ) + z * empStieltjesG T E z ≠ 0) :
    empWeightedL T E S z -
        (1 - (1 - ((n : ℝ) / (T : ℝ) : ℂ) + z * empStieltjesG T E z)⁻¹) =
      -(empAuxH T E z - (empWeightedL T E S z + empWeightedL T E S z * empAuxH T E z)) /
        (1 - ((n : ℝ) / (T : ℝ) : ℂ) + z * empStieltjesG T E z) := by
  rw [← one_add_empAuxH_eq_rieDenominator T hE hz] at hden ⊢
  refine (eq_div_iff hden).mpr ?_
  calc (empWeightedL T E S z - (1 - (1 + empAuxH T E z)⁻¹)) * (1 + empAuxH T E z)
      = empWeightedL T E S z * (1 + empAuxH T E z) -
          (1 + empAuxH T E z - (1 + empAuxH T E z)⁻¹ * (1 + empAuxH T E z)) := by ring
    _ = empWeightedL T E S z * (1 + empAuxH T E z) - (1 + empAuxH T E z - 1) := by
        rw [inv_mul_cancel₀ hden]
    _ = -(empAuxH T E z - (empWeightedL T E S z + empWeightedL T E S z * empAuxH T E z)) := by
        ring

/-- **Main Theorem  / Equation ** (`main.tex`, line 563):
for any fixed `z ∈ ℂ \ ℝ` (`z.im ≠ 0`), as `n_k, T_k → ∞` with `q_k = n_k / T_k`, `‖S_k‖`, and
`T_k / \mathrm{Tr}(S_k)` bounded above,
`L(z) - (1 - (1 - q_k + z G(z))⁻¹)` converges to `0` in probability. -/
theorem tendsto_prob_empWeightedL_sub_rieFormula
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    {n T : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop) (hT_pos : ∀ k, 0 < T k)
    (hq_bdd : ∃ Bq : ℝ, ∀ k, (n k : ℝ) / (T k : ℝ) ≤ Bq)
    {S : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ} (hS_psd : ∀ k, (S k).PosSemidef)
    (hS_bdd : ∃ BS : ℝ, ∀ k, ‖S k‖ ≤ BS)
    (hS_tr_pos : ∀ k, 0 < (S k).trace)
    (hT_tr_bdd : ∃ Btr : ℝ, ∀ k, (T k : ℝ) / (S k).trace ≤ Btr)
    {X : ∀ k, Ω k → Matrix (Fin (n k)) (Fin (T k)) ℝ}
    (hX_indep : ∀ k, iIndepFun (fun (t : Fin (T k)) ω i ↦ X k ω i t) (P k))
    (hX_law : ∀ k t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X k ω i t))
      (multivariateGaussian 0 (S k)) (P k))
    {z : ℂ} (hz : z.im ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (P k).real
      {ω | ε ≤ ‖empWeightedL (T k) (Matrix.sampleCovariance (X k ω)) (S k) z -
        (1 - (1 - ((n k : ℝ) / (T k : ℝ) : ℂ) +
          z * empStieltjesG (T k) (Matrix.sampleCovariance (X k ω)) z)⁻¹)‖})
      atTop (𝓝 0) := by
  let _ : ∀ k, IsProbabilityMeasure (P k) := fun k ↦ (hX_law k ⟨0, hT_pos k⟩).isProbabilityMeasure
  obtain ⟨c, hc_pos, hc_tendsto⟩ := tendsto_prob_norm_rieDenominator_gt
    hn hT hT_pos hq_bdd hS_psd hS_bdd hS_tr_pos hT_tr_bdd hX_indep hX_law hz
  have hmaster := tendsto_prob_empAuxH_sub_empWeightedL_add_mul
    hT hT_pos hq_bdd hS_psd hS_bdd hX_indep hX_law hz (mul_pos hε hc_pos)
  have hsum_zero : Tendsto
      (fun k ↦ (P k).real
          {ω | ε * c ≤ ‖empAuxH (T k) (Matrix.sampleCovariance (X k ω)) z -
            (empWeightedL (T k) (Matrix.sampleCovariance (X k ω)) (S k) z +
              empWeightedL (T k) (Matrix.sampleCovariance (X k ω)) (S k) z *
                empAuxH (T k) (Matrix.sampleCovariance (X k ω)) z)‖} +
        (1 - (P k).real
          {ω | c < ‖1 - ((n k : ℝ) / (T k : ℝ) : ℂ) +
            z * empStieltjesG (T k) (Matrix.sampleCovariance (X k ω)) z‖}))
      atTop (𝓝 0) := by
    simpa using hmaster.add ((tendsto_const_nhds (x := (1 : ℝ))).sub hc_tendsto)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_zero
    (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
  let A_k : Set (Ω k) :=
    {ω | ε ≤ ‖empWeightedL (T k) (Matrix.sampleCovariance (X k ω)) (S k) z -
      (1 - (1 - ((n k : ℝ) / (T k : ℝ) : ℂ) +
        z * empStieltjesG (T k) (Matrix.sampleCovariance (X k ω)) z)⁻¹)‖}
  let M_k : Set (Ω k) :=
    {ω | ε * c ≤ ‖empAuxH (T k) (Matrix.sampleCovariance (X k ω)) z -
      (empWeightedL (T k) (Matrix.sampleCovariance (X k ω)) (S k) z +
        empWeightedL (T k) (Matrix.sampleCovariance (X k ω)) (S k) z *
          empAuxH (T k) (Matrix.sampleCovariance (X k ω)) z)‖}
  let G_k : Set (Ω k) :=
    {ω | c < ‖1 - ((n k : ℝ) / (T k : ℝ) : ℂ) +
      z * empStieltjesG (T k) (Matrix.sampleCovariance (X k ω)) z‖}
  have hG_null : NullMeasurableSet G_k (P k) := by
    have hG_meas := aestronglyMeasurable_empStieltjesG_sampleCovariance (hX_law k) hz
    have hden_meas : AEStronglyMeasurable
        (fun ω ↦ ‖1 - ((n k : ℝ) / (T k : ℝ) : ℂ) +
          z * empStieltjesG (T k) (Matrix.sampleCovariance (X k ω)) z‖) (P k) :=
      (aestronglyMeasurable_const.add (hG_meas.const_mul z)).norm
    exact hden_meas.aemeasurable.nullMeasurable measurableSet_Ioi
  have hsub_union : A_k ⊆ M_k ∪ G_kᶜ := by
    intro ω hω
    by_cases hωG : ω ∈ G_k
    · refine Or.inl ?_
      have hden_gt : c < ‖1 - ((n k : ℝ) / (T k : ℝ) : ℂ) +
          z * empStieltjesG (T k) (Matrix.sampleCovariance (X k ω)) z‖ := hωG
      have hden_pos : 0 < ‖1 - ((n k : ℝ) / (T k : ℝ) : ℂ) +
          z * empStieltjesG (T k) (Matrix.sampleCovariance (X k ω)) z‖ := hc_pos.trans hden_gt
      have hden_ne : 1 - ((n k : ℝ) / (T k : ℝ) : ℂ) +
          z * empStieltjesG (T k) (Matrix.sampleCovariance (X k ω)) z ≠ 0 :=
        norm_ne_zero_iff.mp hden_pos.ne'
      have hdiv := empWeightedL_sub_rieFormula_eq_neg_div (T k)
        (Matrix.posSemidef_sampleCovariance (X k ω)).isHermitian (S k) hz hden_ne
      have herr_le : ε ≤ ‖empAuxH (T k) (Matrix.sampleCovariance (X k ω)) z -
          (empWeightedL (T k) (Matrix.sampleCovariance (X k ω)) (S k) z +
            empWeightedL (T k) (Matrix.sampleCovariance (X k ω)) (S k) z *
              empAuxH (T k) (Matrix.sampleCovariance (X k ω)) z)‖ /
          ‖1 - ((n k : ℝ) / (T k : ℝ) : ℂ) +
            z * empStieltjesG (T k) (Matrix.sampleCovariance (X k ω)) z‖ := by
        have hω' : ε ≤ _ := hω
        rwa [hdiv, norm_div, norm_neg] at hω'
      have hmul := (le_div_iff₀ hden_pos).mp herr_le
      exact (mul_le_mul_of_nonneg_left hden_gt.le hε.le).trans hmul
    · exact Or.inr hωG
  have hcompl : (P k).real G_kᶜ = 1 - (P k).real G_k :=
    probReal_compl_eq_one_sub₀ hG_null
  calc (P k).real A_k
      ≤ (P k).real (M_k ∪ G_kᶜ) := measureReal_mono hsub_union
    _ ≤ (P k).real M_k + (P k).real G_kᶜ := measureReal_union_le M_k G_kᶜ
    _ = (P k).real M_k + (1 - (P k).real G_k) := by rw [hcompl]

/-- **Single-probability-space `TendstoInMeasure` formulation of Theorem **:
when all random matrices `X k` are defined on a common probability space `(Ω, P)`,
`L_k(z) - (1 - (1 - q_k + z G_k(z))⁻¹)` converges to `0` in `P`-measure. -/
theorem tendstoInMeasure_empWeightedL_sub_rieFormula
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n T : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop) (hT_pos : ∀ k, 0 < T k)
    (hq_bdd : ∃ Bq : ℝ, ∀ k, (n k : ℝ) / (T k : ℝ) ≤ Bq)
    {S : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ} (hS_psd : ∀ k, (S k).PosSemidef)
    (hS_bdd : ∃ BS : ℝ, ∀ k, ‖S k‖ ≤ BS)
    (hS_tr_pos : ∀ k, 0 < (S k).trace)
    (hT_tr_bdd : ∃ Btr : ℝ, ∀ k, (T k : ℝ) / (S k).trace ≤ Btr)
    {X : ∀ k, Ω → Matrix (Fin (n k)) (Fin (T k)) ℝ}
    (hX_indep : ∀ k, iIndepFun (fun (t : Fin (T k)) ω i ↦ X k ω i t) P)
    (hX_law : ∀ k t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X k ω i t))
      (multivariateGaussian 0 (S k)) P)
    {z : ℂ} (hz : z.im ≠ 0) :
    MeasureTheory.TendstoInMeasure P
      (fun k ω ↦ empWeightedL (T k) (Matrix.sampleCovariance (X k ω)) (S k) z -
        (1 - (1 - ((n k : ℝ) / (T k : ℝ) : ℂ) +
          z * empStieltjesG (T k) (Matrix.sampleCovariance (X k ω)) z)⁻¹))
      atTop 0 := by
  rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  simpa only [Pi.zero_apply, sub_zero] using
    tendsto_prob_empWeightedL_sub_rieFormula (Ω := fun _ ↦ Ω) (P := fun _ ↦ P)
      hn hT hT_pos hq_bdd hS_psd hS_bdd hS_tr_pos hT_tr_bdd hX_indep hX_law hz hε

end MainRIETheorem

/-! ### 3. Remark 2: Scale invariance and eigenvalue-mean vs. operator-norm order -/

section ScaleInvarianceAndRemark2

/-- The mean eigenvalue `\mathrm{Tr}(S) / n` of a positive-semidefinite `n × n` matrix (`0 < n`)
is at most its operator norm `‖S‖` (`main.tex`, lines 577–578). -/
theorem mean_eigenvalue_le_opNorm {n : ℕ} (hn : 0 < n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) :
    S.trace / (n : ℝ) ≤ ‖S‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact (div_le_iff₀ hn_pos).mpr
    ((trace_le_card_mul_opNorm_of_posSemidef hS).trans_eq (mul_comm _ _))

/-- Exact scale covariance of `empResolvent`: scaling `E` and `z` by a nonzero real scalar `c`
scales `(z I_n - E)⁻¹` by `c⁻¹`. -/
theorem empResolvent_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (E : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    empResolvent (c • E) ((c : ℂ) * z) = ((c : ℂ)⁻¹) • empResolvent E z := by
  have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  let A : Matrix (Fin n) (Fin n) ℂ := z • (1 : Matrix (Fin n) (Fin n) ℂ) - E.map Complex.ofReal
  have hmap : (c • E).map Complex.ofReal = (c : ℂ) • E.map Complex.ofReal := by
    ext i j; simp
  have hsub : ((c : ℂ) * z) • (1 : Matrix (Fin n) (Fin n) ℂ) - (c • E).map Complex.ofReal =
      (c : ℂ) • A := by
    rw [hmap, smul_sub, smul_smul]
  rw [empResolvent_def, empResolvent_def, hsub]
  change ((c : ℂ) • A)⁻¹ = (c : ℂ)⁻¹ • A⁻¹
  by_cases hA : IsUnit A.det
  · refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc_c, one_smul,
      Matrix.nonsing_inv_mul _ hA]
  · have hAc : ¬ IsUnit ((c : ℂ) • A).det := by
      rw [Matrix.det_smul]
      intro hdet
      exact hA (isUnit_of_mul_isUnit_right hdet)
    rw [Matrix.nonsing_inv_apply_not_isUnit A hA,
      Matrix.nonsing_inv_apply_not_isUnit ((c : ℂ) • A) hAc, smul_zero]

/-- Exact scale invariance of `z G(z)` under `(E, z) ↦ (c • E, c * z)` for `c ≠ 0`. -/
theorem mul_empStieltjesG_smul {n : ℕ} (T : ℕ) {c : ℝ} (hc : c ≠ 0)
    (E : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    ((c : ℂ) * z) * empStieltjesG T (c • E) ((c : ℂ) * z) = z * empStieltjesG T E z := by
  have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  rw [empStieltjesG_def, empStieltjesG_def, empResolvent_smul hc, Matrix.trace_smul, smul_eq_mul]
  calc ((c : ℂ) * z) * ((T : ℂ)⁻¹ * ((c : ℂ)⁻¹ * (empResolvent E z).trace))
      = ((c : ℂ) * (c : ℂ)⁻¹) * (z * ((T : ℂ)⁻¹ * (empResolvent E z).trace)) := by ring
    _ = z * ((T : ℂ)⁻¹ * (empResolvent E z).trace) := by rw [mul_inv_cancel₀ hc_c, one_mul]

/-- Exact scale invariance of `empWeightedL` under `(E, S, z) ↦ (c • E, c • S, c * z)` for
`c ≠ 0`. -/
theorem empWeightedL_smul {n : ℕ} (T : ℕ) {c : ℝ} (hc : c ≠ 0)
    (E S : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    empWeightedL T (c • E) (c • S) ((c : ℂ) * z) = empWeightedL T E S z := by
  have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hmap : (c • S).map Complex.ofReal = (c : ℂ) • S.map Complex.ofReal := by
    ext i j; simp
  rw [empWeightedL_def, empWeightedL_def, empResolvent_smul hc, hmap,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc_c, one_smul]

/-- Exact scale equivariance of the RIE cleaned eigenvalue  under
`(E, λ, η) ↦ (c • E, c * λ, c * η)` for `c ≠ 0`. -/
theorem rieCleanedEigenvalue_smul {n : ℕ} (T : ℕ) {c : ℝ} (hc : c ≠ 0)
    (E : Matrix (Fin n) (Fin n) ℝ) (lam η : ℝ) :
    rieCleanedEigenvalue T (c • E) (c * lam) (c * η) =
      c * rieCleanedEigenvalue T E lam η := by
  rw [rieCleanedEigenvalue_def, rieCleanedEigenvalue_def, cleanedEigenvalue_def,
    cleanedEigenvalue_def]
  have hz_eq : ((c * lam : ℝ) : ℂ) + ((c * η : ℝ) : ℂ) * Complex.I =
      (c : ℂ) * ((lam : ℂ) + (η : ℂ) * Complex.I) := by
    push_cast; ring
  have hG_inv : (((c * lam : ℝ) : ℂ) *
        empStieltjesG T (c • E) (((c * lam : ℝ) : ℂ) + ((c * η : ℝ) : ℂ) * Complex.I)) =
      (lam : ℂ) * empStieltjesG T E ((lam : ℂ) + (η : ℂ) * Complex.I) := by
    rw [hz_eq]
    have hmul := mul_empStieltjesG_smul T hc E ((lam : ℂ) + (η : ℂ) * Complex.I)
    have hmul_lam : ((c * lam : ℝ) : ℂ) *
        empStieltjesG T (c • E) ((c : ℂ) * ((lam : ℂ) + (η : ℂ) * Complex.I)) =
        (lam : ℂ) * (((c : ℂ) * ((lam : ℂ) + (η : ℂ) * Complex.I)) *
          empStieltjesG T (c • E) ((c : ℂ) * ((lam : ℂ) + (η : ℂ) * Complex.I))) /
          ((lam : ℂ) + (η : ℂ) * Complex.I) := by
      by_cases hz0 : (lam : ℂ) + (η : ℂ) * Complex.I = 0
      · have hlam0 : lam = 0 := by simpa using congrArg Complex.re hz0
        simp [hlam0]
      · push_cast
        field_simp [hz0]
    by_cases hz0 : (lam : ℂ) + (η : ℂ) * Complex.I = 0
    · have hlam0 : lam = 0 := by simpa using congrArg Complex.re hz0
      simp [hlam0]
    · rw [hmul_lam, hmul]
      field_simp [hz0]
  rw [hG_inv, mul_div_assoc]

/-- **Remark 2: Scale-invariant main RIE theorem under same-order eigenvalue mean and operator
norm** (`main.tex`, lines 577–578): assuming `0 < cq ≤ n_k / T_k ≤ Bq` and only that `‖S_k‖` and
`\mathrm{Tr}(S_k) / n_k` have the same order (`‖S_k‖ ≤ Br * (\mathrm{Tr}(S_k) / n_k)`, with no
boundedness hypothesis on `‖S_k‖`), the RIE formula holds at the natural spectral scale
`z_k = ‖S_k‖ z₀` for every fixed `z₀ ∈ ℂ \ ℝ`. -/
theorem tendsto_prob_empWeightedL_rescaled_of_same_order
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    {n T : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop) (hT_pos : ∀ k, 0 < T k)
    {cq : ℝ} (hcq : 0 < cq) (hcq_le : ∀ k, cq ≤ (n k : ℝ) / (T k : ℝ))
    (hq_bdd : ∃ Bq : ℝ, ∀ k, (n k : ℝ) / (T k : ℝ) ≤ Bq)
    {S : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ} (hS_psd : ∀ k, (S k).PosSemidef)
    (hS_tr_pos : ∀ k, 0 < (S k).trace)
    (hS_order : ∃ Br : ℝ, ∀ k, ‖S k‖ ≤ Br * ((S k).trace / (n k : ℝ)))
    {X : ∀ k, Ω k → Matrix (Fin (n k)) (Fin (T k)) ℝ}
    (hX_indep : ∀ k, iIndepFun (fun (t : Fin (T k)) ω i ↦ X k ω i t) (P k))
    (hX_law : ∀ k t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X k ω i t))
      (multivariateGaussian 0 (S k)) (P k))
    {z₀ : ℂ} (hz₀ : z₀.im ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (P k).real
      {ω | ε ≤ ‖empWeightedL (T k) (Matrix.sampleCovariance (X k ω)) (S k) ((‖S k‖ : ℂ) * z₀) -
        (1 - (1 - ((n k : ℝ) / (T k : ℝ) : ℂ) +
          ((‖S k‖ : ℂ) * z₀) *
            empStieltjesG (T k) (Matrix.sampleCovariance (X k ω)) ((‖S k‖ : ℂ) * z₀))⁻¹)‖})
      atTop (𝓝 0) := by
  obtain ⟨Br, hBr⟩ := hS_order
  have hn_pos (k : ℕ) : 0 < n k := by
    have hTk_pos : (0 : ℝ) < T k := Nat.cast_pos.mpr (hT_pos k)
    have hnk_pos : (0 : ℝ) < n k := by
      have hdiv_pos : 0 < (n k : ℝ) / (T k : ℝ) := lt_of_lt_of_le hcq (hcq_le k)
      exact (div_pos_iff_of_pos_right hTk_pos).mp hdiv_pos
    exact Nat.cast_pos.mp hnk_pos
  have hS_norm_pos (k : ℕ) : 0 < ‖S k‖ := by
    have htr_le := trace_le_card_mul_opNorm_of_posSemidef (hS_psd k)
    have hprod_pos : 0 < (n k : ℝ) * ‖S k‖ := lt_of_lt_of_le (hS_tr_pos k) htr_le
    exact pos_of_mul_pos_right hprod_pos (Nat.cast_nonneg (n k))
  let S' : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ := fun k ↦ ‖S k‖⁻¹ • S k
  let X' : ∀ k, Ω k → Matrix (Fin (n k)) (Fin (T k)) ℝ :=
    fun k ω ↦ (Real.sqrt ‖S k‖)⁻¹ • X k ω
  have hS'_psd (k : ℕ) : (S' k).PosSemidef :=
    (hS_psd k).smul (inv_nonneg.mpr (norm_nonneg _))
  have hS'_bdd : ∃ BS : ℝ, ∀ k, ‖S' k‖ ≤ BS := by
    refine ⟨1, fun k ↦ ?_⟩
    dsimp only [S']
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (hS_norm_pos k).ne']
  have hS'_tr_pos (k : ℕ) : 0 < (S' k).trace := by
    dsimp only [S']
    rw [Matrix.trace_smul, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (hS_norm_pos k)) (hS_tr_pos k)
  have hT_tr_bdd' : ∃ Btr : ℝ, ∀ k, (T k : ℝ) / (S' k).trace ≤ Btr := by
    refine ⟨Br / cq, fun k ↦ ?_⟩
    have hnk_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn_pos k)
    have hSk_pos := hS_norm_pos k
    have htrk_pos := hS_tr_pos k
    have htr_S' : (S' k).trace = ‖S k‖⁻¹ * (S k).trace := by
      simp [S']
    have h1 : ‖S k‖ / (S k).trace ≤ Br / (n k : ℝ) := by
      have h : ‖S k‖ ≤ (Br * (S k).trace) / (n k : ℝ) := by
        simpa [mul_div_assoc] using hBr k
      have hmul_n : ‖S k‖ * (n k : ℝ) ≤ Br * (S k).trace := (le_div_iff₀ hnk_pos).mp h
      rw [div_le_div_iff₀ htrk_pos hnk_pos]
      exact hmul_n
    have h2 : (T k : ℝ) / (n k : ℝ) ≤ cq⁻¹ := by
      have hq := hcq_le k
      have hinv := inv_anti₀ hcq hq
      simpa [inv_div] using hinv
    rw [htr_S']
    calc (T k : ℝ) / (‖S k‖⁻¹ * (S k).trace)
        = ((T k : ℝ) / (n k : ℝ)) * ((n k : ℝ) * (‖S k‖ / (S k).trace)) := by
            field_simp [hnk_pos.ne', hSk_pos.ne', htrk_pos.ne']
      _ ≤ cq⁻¹ * ((n k : ℝ) * (Br / (n k : ℝ))) := by
            refine mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 hnk_pos.le) (by positivity)
              (inv_nonneg.mpr hcq.le)
      _ = Br / cq := by
            field_simp [hnk_pos.ne', hcq.ne']
  have hX'_indep (k : ℕ) : iIndepFun (fun (t : Fin (T k)) ω i ↦ X' k ω i t) (P k) := by
    let r : ℝ := (Real.sqrt ‖S k‖)⁻¹
    have hscale_meas : Measurable (fun v : Fin (n k) → ℝ ↦ r • v) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).const_smul r
    have heq : (fun (t : Fin (T k)) ω i ↦ X' k ω i t) =
        fun t ω ↦ r • (fun i ↦ X k ω i t) := rfl
    rw [heq]
    exact (hX_indep k).comp (fun _ v ↦ r • v) (fun _ ↦ hscale_meas)
  have hX'_law (k : ℕ) (t : Fin (T k)) :
      HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X' k ω i t))
        (multivariateGaussian 0 (S' k)) (P k) := by
    let r : ℝ := (Real.sqrt ‖S k‖)⁻¹
    let scaleCLM : EuclideanSpace ℝ (Fin (n k)) →L[ℝ] EuclideanSpace ℝ (Fin (n k)) :=
      r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n k)))
    have hr_sq : r ^ 2 = ‖S k‖⁻¹ := by
      dsimp only [r]
      rw [inv_pow, Real.sq_sqrt (hS_norm_pos k).le]
    have hscale_law : HasLaw scaleCLM (multivariateGaussian 0 (S' k))
        (multivariateGaussian 0 (S k)) := by
      refine ⟨scaleCLM.continuous.measurable.aemeasurable, ?_⟩
      have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin (n k))) (hS_psd k) 0 r
      have hfn : (fun z : EuclideanSpace ℝ (Fin (n k)) ↦ (0 : EuclideanSpace ℝ (Fin (n k))) +
          r • z) = ⇑scaleCLM := by
        funext z; simp [scaleCLM]
      rw [hfn, zero_add, smul_zero, hr_sq] at hmap
      exact hmap
    have hcomp : (fun ω ↦ WithLp.toLp 2 (fun i ↦ X' k ω i t)) =
        scaleCLM ∘ (fun ω ↦ WithLp.toLp 2 (fun i ↦ X k ω i t)) := by
      funext ω; ext i; simp [X', scaleCLM, r]
    rw [hcomp]
    exact hscale_law.comp (hX_law k t)
  have hmain := tendsto_prob_empWeightedL_sub_rieFormula
    hn hT hT_pos hq_bdd hS'_psd hS'_bdd hS'_tr_pos hT_tr_bdd' hX'_indep hX'_law hz₀ hε
  refine hmain.congr fun k ↦ ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  let c : ℝ := ‖S k‖
  have hc_pos : 0 < c := hS_norm_pos k
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hsc_eq : Matrix.sampleCovariance (X k ω) = c • Matrix.sampleCovariance (X' k ω) := by
    let r : ℝ := (Real.sqrt c)⁻¹
    have hr_sq : c * (r * r) = 1 := by
      dsimp only [r]
      rw [← sq, inv_pow, Real.sq_sqrt hc_pos.le, mul_inv_cancel₀ hc_ne]
    have hprod : X' k ω * (X' k ω)ᴴ = (r * r) • (X k ω * (X k ω)ᴴ) := by
      dsimp only [X', r, c]
      rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Matrix.sampleCovariance_def, Matrix.sampleCovariance_def, hprod, smul_smul, smul_smul]
    congr 1
    calc 1 / (Fintype.card (Fin (T k)) : ℝ)
        = (1 / (Fintype.card (Fin (T k)) : ℝ)) * (c * (r * r)) := by rw [hr_sq, mul_one]
      _ = c * (1 / (Fintype.card (Fin (T k)) : ℝ)) * (r * r) := by ring
  have hS_eq : S k = c • S' k := by
    dsimp only [S', c]
    rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
  have hL_eq : empWeightedL (T k) (Matrix.sampleCovariance (X k ω)) (S k) ((c : ℂ) * z₀) =
      empWeightedL (T k) (Matrix.sampleCovariance (X' k ω)) (S' k) z₀ := by
    rw [hsc_eq, hS_eq]
    exact empWeightedL_smul (T k) hc_ne (Matrix.sampleCovariance (X' k ω)) (S' k) z₀
  have hG_eq : ((c : ℂ) * z₀) *
        empStieltjesG (T k) (Matrix.sampleCovariance (X k ω)) ((c : ℂ) * z₀) =
      z₀ * empStieltjesG (T k) (Matrix.sampleCovariance (X' k ω)) z₀ := by
    rw [hsc_eq]
    exact mul_empStieltjesG_smul (T k) hc_ne (Matrix.sampleCovariance (X' k ω)) z₀
  change _ ≤ ‖empWeightedL (T k) (Matrix.sampleCovariance (X' k ω)) (S' k) z₀ - _‖ ↔
    _ ≤ ‖empWeightedL (T k) (Matrix.sampleCovariance (X k ω)) (S k) ((c : ℂ) * z₀) -
      (1 - (1 - ((n k : ℝ) / (T k : ℝ) : ℂ) +
        ((c : ℂ) * z₀) *
          empStieltjesG (T k) (Matrix.sampleCovariance (X k ω)) ((c : ℂ) * z₀))⁻¹)‖
  rw [hL_eq, hG_eq]

end ScaleInvarianceAndRemark2

/-! ### 4. Intended-domain joint non-vacuity witness -/

section NonVacuity

private lemma hasLaw_col_stdGaussianMatrix_witness (n T : ℕ) (t : Fin T) :
    HasLaw (fun Y : Matrix (Fin n) (Fin T) ℝ ↦ WithLp.toLp 2 (fun i ↦ Y i t))
      (stdGaussian (EuclideanSpace ℝ (Fin n)))
      (TauCeti.Probability.stdGaussianMatrix n T) := by
  refine ⟨(WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply) |>.aemeasurable, ?_⟩
  rw [TauCeti.Probability.stdGaussianMatrix_def,
    TauCeti.Probability.map_col_matrixNormalMeasure 0
      Matrix.PosSemidef.one Matrix.PosSemidef.one t]
  have hz : (WithLp.toLp 2 fun _ : Fin n ↦ (0 : ℝ)) = 0 := rfl
  simp [hz, multivariateGaussian_zero_one]

private lemma cols_mul_cfcSqrt_indep_and_law_witness {n T : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    iIndepFun (fun (t : Fin T) (Y : Matrix (Fin n) (Fin T) ℝ) i ↦ (CFC.sqrt S * Y) i t)
        (TauCeti.Probability.stdGaussianMatrix n T) ∧
      ∀ t : Fin T,
        HasLaw (fun Y : Matrix (Fin n) (Fin T) ℝ ↦ WithLp.toLp 2 (fun i ↦ (CFC.sqrt S * Y) i t))
          (multivariateGaussian 0 S) (TauCeti.Probability.stdGaussianMatrix n T) := by
  let cols : Matrix (Fin n) (Fin T) ℝ → (Fin T → EuclideanSpace ℝ (Fin n)) :=
    fun Y t ↦ WithLp.toLp 2 (fun i ↦ Y i t)
  let ofCols : (Fin T → EuclideanSpace ℝ (Fin n)) → Matrix (Fin n) (Fin T) ℝ :=
    fun c ↦ Matrix.of fun i t ↦ (c t).ofLp i
  have hcols_meas : Measurable cols :=
    measurable_pi_iff.mpr fun t ↦ (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)
  have hofCols_meas : Measurable ofCols :=
    (continuous_matrix fun i t ↦ ((EuclideanSpace.proj i).continuous).comp
      (continuous_apply t)).measurable
  have hindep_std : iIndepFun (fun (t : Fin T) Y ↦ cols Y t)
      (TauCeti.Probability.stdGaussianMatrix n T) := by
    rw [iIndepFun_iff_map_fun_eq_pi_map
      (fun t ↦ (hasLaw_col_stdGaussianMatrix_witness n T t).aemeasurable)]
    have hid := map_sqrt_mul_stdGaussianMatrix_eq (n := n) (T := T)
      (S := (1 : Matrix (Fin n) (Fin n) ℝ)) Matrix.PosSemidef.one
      (P := Measure.pi fun _ : Fin T ↦ multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ))
      (X := ofCols)
      ((iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
        (fun _ ↦ WithLp.ofLp) (fun _ ↦ WithLp.measurable_ofLp 2 _))
      (fun t ↦ by
        simpa [ofCols] using (MeasureTheory.measurePreserving_eval
          (fun _ : Fin T ↦ multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) t).hasLaw)
    rw [show (fun Y : Matrix (Fin n) (Fin T) ℝ ↦
      CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℝ) * Y) = id from funext fun Y ↦ by simp,
      Measure.map_id] at hid
    change (TauCeti.Probability.stdGaussianMatrix n T).map cols = _
    have hcomp_id : cols ∘ ofCols = id := by funext c t; ext i; rfl
    conv_lhs => rw [← hid, Measure.map_map hcols_meas hofCols_meas, hcomp_id, Measure.map_id]
    refine congrArg Measure.pi (funext fun t ↦ ?_)
    rw [(hasLaw_col_stdGaussianMatrix_witness n T t).map_eq, multivariateGaussian_zero_one]
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hφ_meas : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ (L v).ofLp) :=
    (WithLp.measurable_ofLp 2 _).comp L.continuous.measurable
  have heq : (fun (t : Fin T) (Y : Matrix (Fin n) (Fin T) ℝ) i ↦ (CFC.sqrt S * Y) i t) =
      fun t Y ↦ (L (cols Y t)).ofLp := by
    funext t Y i; simp [L, cols, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  refine ⟨heq ▸ hindep_std.comp (fun _ v ↦ (L v).ofLp) (fun _ ↦ hφ_meas), fun t ↦ ?_⟩
  have hL_law : HasLaw L (multivariateGaussian 0 S) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ⟨L.continuous.measurable.aemeasurable,
      (TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S).symm⟩
  have hcomp : (fun Y : Matrix (Fin n) (Fin T) ℝ ↦
      WithLp.toLp 2 (fun i ↦ (CFC.sqrt S * Y) i t)) = L ∘ (fun Y ↦ cols Y t) := by
    funext Y; ext i; simp [L, cols, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  exact hcomp ▸ hL_law.comp (hasLaw_col_stdGaussianMatrix_witness n T t)

/-- **Intended-domain joint non-vacuity witness** (`main_theorem_joint_witness`):
the non-isotropic positive-definite covariance sequence `S k = \mathrm{diag}(2, 1, …, 1)` of
growing dimension `n k = k + 2` and sample size `T k = 2 (k + 2)` (`q_k = 1 / 2`) with Gaussian
observations `X k Y = CFC.sqrt (S k) * Y` on `stdGaussianMatrix (n k) (T k)` and spectral
parameter `z = 1 + i` jointly satisfies every hypothesis of
`tendsto_prob_empWeightedL_sub_rieFormula` together with non-isotropy (`S k ≠ 1`), strict positive
definiteness (`(S k).PosDef`), and convergence in probability of the RIE error to `0`. -/
theorem main_theorem_joint_witness :
    let n : ℕ → ℕ := fun k ↦ k + 2
    let T : ℕ → ℕ := fun k ↦ 2 * (k + 2)
    let d : ∀ k, Fin (n k) → ℝ := fun _ i ↦ if (i : ℕ) = 0 then 2 else 1
    let S : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ := fun k ↦ Matrix.diagonal (d k)
    let P : ∀ k, Measure (Matrix (Fin (n k)) (Fin (T k)) ℝ) :=
      fun k ↦ TauCeti.Probability.stdGaussianMatrix (n k) (T k)
    let X : ∀ k, Matrix (Fin (n k)) (Fin (T k)) ℝ → Matrix (Fin (n k)) (Fin (T k)) ℝ :=
      fun k Y ↦ CFC.sqrt (S k) * Y
    let z : ℂ := 1 + Complex.I
    Tendsto n atTop atTop ∧
      Tendsto T atTop atTop ∧
      (∀ k, 0 < T k) ∧
      (∀ k, (n k : ℝ) / (T k : ℝ) = 1 / 2) ∧
      (∀ k, (S k).PosDef) ∧
      (∀ k, S k ≠ 1) ∧
      (∀ k, ‖S k‖ ≤ 2) ∧
      (∀ k, 0 < (S k).trace) ∧
      (∀ k, (T k : ℝ) / (S k).trace ≤ 2) ∧
      (∀ k, iIndepFun (fun (t : Fin (T k)) Y i ↦ X k Y i t) (P k)) ∧
      (∀ k t, HasLaw (fun Y ↦ WithLp.toLp 2 (fun i ↦ X k Y i t))
        (multivariateGaussian 0 (S k)) (P k)) ∧
      z.im ≠ 0 ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun k ↦ (P k).real
          {Y | ε ≤ ‖empWeightedL (T k) (Matrix.sampleCovariance (X k Y)) (S k) z -
            (1 - (1 - ((n k : ℝ) / (T k : ℝ) : ℂ) +
              z * empStieltjesG (T k) (Matrix.sampleCovariance (X k Y)) z)⁻¹)‖})
          atTop (𝓝 0)) := by
  intro n T d S P X z
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_add_right k 2) tendsto_id
  have hT : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by dsimp [T]; omega) tendsto_id
  have hT_pos : ∀ k, 0 < T k := fun k ↦ by dsimp [T]; omega
  have hq_eq : ∀ k, (n k : ℝ) / (T k : ℝ) = 1 / 2 := fun k ↦ by
    have hnk_pos : (0 : ℝ) < k + 2 := by positivity
    dsimp [n, T]
    push_cast
    field_simp [hnk_pos.ne']
  have hq_bdd : ∃ Bq : ℝ, ∀ k, (n k : ℝ) / (T k : ℝ) ≤ Bq :=
    ⟨1 / 2, fun k ↦ (hq_eq k).le⟩
  have hS_pd : ∀ k, (S k).PosDef := fun k ↦
    Matrix.PosDef.diagonal fun i ↦ by dsimp [d]; split_ifs <;> norm_num
  have hS_psd : ∀ k, (S k).PosSemidef := fun k ↦ (hS_pd k).posSemidef
  have hS_ne_one : ∀ k, S k ≠ 1 := fun k h1 ↦ by
    have h00 := congrFun (congrFun h1 ⟨0, by dsimp [n]; omega⟩) ⟨0, by dsimp [n]; omega⟩
    simp [S, d] at h00
  have hS_bdd_2 : ∀ k, ‖S k‖ ≤ 2 := fun k ↦ by
    dsimp [S]
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    dsimp [d]
    split_ifs <;> norm_num
  have hS_tr_eq : ∀ k, (S k).trace = (n k : ℝ) + 1 := fun k ↦ by
    dsimp [S, Matrix.trace, Matrix.diag]
    let i0 : Fin (n k) := ⟨0, by dsimp [n]; omega⟩
    have hsum : (∑ i : Fin (n k), d k i) = (∑ _ : Fin (n k), (1 : ℝ)) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hi0 : d k i0 = 2 := by simp [d, i0]
      have herase : ∀ j ∈ Finset.univ.erase i0, d k j = 1 := by
        intro j hj
        have hj_ne : j ≠ i0 := (Finset.mem_erase.mp hj).1
        have hval_ne : (j : ℕ) ≠ 0 := fun h0 ↦ hj_ne (Fin.ext h0)
        exact ite_eq_right_iff.mpr fun h0 ↦ (hval_ne h0).elim
      rw [hi0, Finset.sum_congr rfl herase, Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
      have hnk_ge : 1 ≤ n k := by dsimp [n]; omega
      simp [Nat.cast_sub hnk_ge]
      ring
    simpa [Matrix.diagonal_apply_eq] using hsum
  have hS_tr_pos : ∀ k, 0 < (S k).trace := fun k ↦ by
    rw [hS_tr_eq k]; positivity
  have hT_tr_le : ∀ k, (T k : ℝ) / (S k).trace ≤ 2 := fun k ↦ by
    rw [hS_tr_eq k, div_le_iff₀ (by positivity)]
    dsimp [T, n]
    push_cast
    linarith
  have hX_both := fun k ↦ cols_mul_cfcSqrt_indep_and_law_witness (T := T k) (S k)
  have hX_indep : ∀ k, iIndepFun (fun (t : Fin (T k)) Y i ↦ X k Y i t) (P k) :=
    fun k ↦ (hX_both k).1
  have hX_law : ∀ k t, HasLaw (fun Y ↦ WithLp.toLp 2 (fun i ↦ X k Y i t))
      (multivariateGaussian 0 (S k)) (P k) :=
    fun k ↦ (hX_both k).2
  have hz : z.im ≠ 0 := by simp [z]
  exact ⟨hn, hT, hT_pos, hq_eq, hS_pd, hS_ne_one, hS_bdd_2, hS_tr_pos, hT_tr_le,
    hX_indep, hX_law, hz, fun ε hε ↦ tendsto_prob_empWeightedL_sub_rieFormula
      hn hT hT_pos hq_bdd hS_psd ⟨2, hS_bdd_2⟩ hS_tr_pos ⟨2, hT_tr_le⟩ hX_indep hX_law hz hε⟩

end NonVacuity

end Papers.arxiv_2201_05690

end
