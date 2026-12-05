module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvis Han Cui, "D-optimal Approximate
   Design for Binary Regression and Quantal Response in Toxicology Studies", arXiv:2209.13191
   (v1), https://arxiv.org/abs/2209.13191. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13191.AsymmetricLinks
public import Papers.arxiv_2209_13191.BinaryRegression
public import Papers.arxiv_2209_13191.SymmetricLinks
public import Papers.arxiv_2209_13191.ThreeParamModel
public import Papers.arxiv_2209_13191.TwoParamWC
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Statistics.HypothesisTesting.StudentT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic

/-!
# Counterexamples to Compiled-Source Discrepancies in `arXiv:2209.13191v1`

This module formalizes compiling counterexamples on canonical carriers satisfying all standing
hypotheses of Elvis Han Cui, *D-optimal Approximate Design for Binary Regression and Quantal
Response in Toxicology Studies* (`arXiv:2209.13191v1`), under standard Lean axioms, corresponding
one-to-one with `README.md#formalization-notes`.

## Main declarations

* `erratum_equivalence_argmin_counterexample`: refutes `\arg\min_\xi \det M(\xi)` in
  `thm:equivalence` (`OptimalDesign.tex` `L234`).
* `erratum_twoParamDet_missing_quarter`: refutes the missing `1 / 4` prefactor in `L261` and
  `L304`.
* `erratum_symmetry_around_twoA_counterexample`: refutes `"symmetric around 2a"` (`L266`) and the
  literal index assignment in `L283`.
* `erratum_logitWeight_formula_counterexample`: refutes `w = 1 / ((1 + exp η)(1 - exp η))` at
  `L315`.
* `erratum_probitCDF_integral_limit_counterexample`: refutes `\int_\infty^\eta f(s) ds` at `L336`.
* `erratum_studentT_cdf_neg_counterexample`: refutes the unconditional Student `t` CDF formula at
  `L199` for `η < 0`.
* `erratum_erraticLogit_wc_counterexample`: refutes the `η(x) = ±1.5434` reduction at `L383–384`.
* `erratum_coxWeight_formula_counterexample`: refutes the Cox weight denominator typo at `L194`.
* `erratum_designSpace_notation_counterexamples`: records design-space/Table 1 notation errors at
  `L122, L386, L396, L455, L469`.
* `erratum_oneHitH_refutation`: summarizes the One-Hit `h(η)` asymptotics, value at `1`, pole in
  `(1, 2)`, and non-vanishing away from the pole refuting `L437–443` and Figure `exp_WC.jpeg`.
* `erratum_weibull_density_counterexample`: refutes `f(x) = exp(-β₀ - β₁ x^α)` as the Weibull
  density at `L467`.
* `erratum_threeParam_score_and_info_counterexample`: refutes `c ≠ 0` substitutions in `L488–509`.
* `erratum_threeParam_tiltedCov_missing_factor`: refutes the omitted `(1 - c)` factor in `L530`.
* `erratum_threeParam_dsOptimality_missing_weights`: refutes the omitted `p_i` weights in `L533`.
* `erratum_threeParam_sensitivity_counterexample`: refutes `- d` and unscaled `S(η)` in `L536–537`.

## Formalization Notes

All results here certify compiled-source discrepancies documented in
`README.md#formalization-notes`.
-/

public section

open PaperLib
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2209_13191

/-! ### 1. Equivalence Theorem `arg min`, Missing `1/4`, and Symmetry Phrasing -/

/-- Counterexample to `thm:equivalence` Item 1 (`OptimalDesign.tex` `L234`): under the Logit
two-parameter model (`β₀ = 0`, `β₁ = 1`), `det M(ξ) ≥ 0` for all designs `ξ` and `dirac 0`
attains the global minimum `0` (with singular `M`), while even among positive-definite designs,
`ξ_wide = balancedTwoPointDesign (-5) 5` has strictly smaller determinant than
`balancedTwoPointDesign (-1) 1` yet positive sensitivity `ψ(0) > 0`. -/
theorem erratum_equivalence_argmin_counterexample :
    let w : ℝ → ℝ := fun x ↦ fisherWeight logitDensity logitCDF (twoParamEta 0 1 x)
    (∀ ξ : ProbabilityTheory.DiscreteDesign ℝ, 0 ≤ (binaryInfoMatrix w twoParamRegVec ξ).det) ∧
      (binaryInfoMatrix w twoParamRegVec (ProbabilityTheory.DiscreteDesign.dirac 0)).det = 0 ∧
      ¬ (binaryInfoMatrix w twoParamRegVec (ProbabilityTheory.DiscreteDesign.dirac 0)).PosDef ∧
      (binaryInfoMatrix w twoParamRegVec (balancedTwoPointDesign (-5) 5)).PosDef ∧
      (binaryInfoMatrix w twoParamRegVec (balancedTwoPointDesign (-5) 5)).det <
        (binaryInfoMatrix w twoParamRegVec (balancedTwoPointDesign (-1) 1)).det ∧
      0 < sensitivity w twoParamRegVec (balancedTwoPointDesign (-5) 5) 0 ∧
      ¬ ProbabilityTheory.IsLocallyDOptimal
          (binaryRegressor w twoParamRegVec) (balancedTwoPointDesign (-5) 5) := by
  intro w
  have hw_pos : ∀ x : ℝ, 0 < w x := fun x ↦ by
    dsimp only [w]; rw [twoParamEta_apply, logitFisherWeight_eq]; positivity
  have hw_symm : ∀ x : ℝ, w (-x) = w x := fun x ↦ by
    dsimp only [w]
    simp only [twoParamEta_apply, zero_add, one_mul, logitFisherWeight_eq, Real.exp_neg]
    field_simp [(Real.exp_pos x).ne']; ring
  have hnonneg : ∀ ξ : ProbabilityTheory.DiscreteDesign ℝ,
      0 ≤ (binaryInfoMatrix w twoParamRegVec ξ).det :=
    fun ξ ↦ (binaryInfoMatrix_posSemidef w twoParamRegVec ξ).det_nonneg
  have hdirac_det :
      (binaryInfoMatrix w twoParamRegVec (ProbabilityTheory.DiscreteDesign.dirac 0)).det = 0 := by
    rw [binaryInfoMatrix_apply, ProbabilityTheory.infoMatrix_dirac, binaryRegressor_apply,
      ProbabilityTheory.elemInfoMatrix_smul, Matrix.det_smul, Fintype.card_fin]
    have hdet0 : (ProbabilityTheory.elemInfoMatrix (twoParamRegVec 0)).det = 0 := by
      simp [Matrix.det_fin_two, ProbabilityTheory.elemInfoMatrix_apply, twoParamRegVec_apply]
    rw [hdet0, mul_zero]
  have hdirac_not_pd :
      ¬ (binaryInfoMatrix w twoParamRegVec (ProbabilityTheory.DiscreteDesign.dirac 0)).PosDef :=
    fun hpd ↦ by linarith [hpd.det_pos, hdirac_det]
  have hwide_pd : (binaryInfoMatrix w twoParamRegVec (balancedTwoPointDesign (-5) 5)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨binaryInfoMatrix_isHermitian _ _ _, fun {v} hv ↦ ?_⟩
    have hM : binaryInfoMatrix w twoParamRegVec (balancedTwoPointDesign (-5) 5) =
        (1 / 2 : ℝ) • Matrix.of
          ![![2 * w 5, 0], ![0, 50 * w 5]] := by
      rw [binaryInfoMatrix_balancedTwoPoint (hw_pos (-5)).le (hw_pos 5).le, hw_symm 5]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [hM, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hquad : star v ⬝ᵥ (Matrix.of ![![2 * w 5, 0], ![0, 50 * w 5]] *ᵥ v) =
        2 * w 5 * v 0 ^ 2 + 50 * w 5 * v 1 ^ 2 := by
      simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hquad]
    refine mul_pos (by norm_num) ?_
    have hsq : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra hle; push Not at hle
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      exact hv (by ext i; fin_cases i <;> [exact hv0; exact hv1])
    nlinarith [hw_pos 5, sq_nonneg (v 0), sq_nonneg (v 1)]
  have hw5_lt : w 5 < 1 / 100 := by
    dsimp only [w]; rw [twoParamEta_apply, zero_add, one_mul, logitFisherWeight_eq]
    have h1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (2.718 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 5 ≠ 0)
    rw [← Real.exp_nat_mul, show (5 : ℕ) * (1 : ℝ) = 5 by norm_num] at hpow
    have hexp5 : (140 : ℝ) < Real.exp 5 := by
      linarith [show (140 : ℝ) < (2.718 : ℝ) ^ 5 by norm_num, hpow]
    rw [div_lt_iff₀ (sq_pos_of_pos (by positivity))]
    nlinarith [hexp5, Real.exp_pos 5]
  have hdet_lt :
      (binaryInfoMatrix w twoParamRegVec (balancedTwoPointDesign (-5) 5)).det <
        (binaryInfoMatrix w twoParamRegVec (balancedTwoPointDesign (-1) 1)).det := by
    rw [det_binaryInfoMatrix_balancedTwoPoint (hw_pos (-5)).le (hw_pos 5).le,
      det_binaryInfoMatrix_balancedTwoPoint (hw_pos (-1)).le (hw_pos 1).le,
      hw_symm 5, hw_symm 1]
    have hw1_gt : (1 / 8 : ℝ) < w 1 := by
      dsimp only [w]; rw [twoParamEta_apply, zero_add, one_mul, logitFisherWeight_eq]
      have hle : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hgt : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      rw [lt_div_iff₀ (sq_pos_of_pos (by positivity))]
      nlinarith
    nlinarith [hw_pos 5, hw_pos 1, hw1_gt, hw5_lt]
  have hsens_pos : 0 < sensitivity w twoParamRegVec (balancedTwoPointDesign (-5) 5) 0 := by
    have hη_eq : sensitivity w twoParamRegVec (balancedTwoPointDesign (-5) 5) 0 =
        w 0 / w 5 - 2 := by
      calc
        sensitivity w twoParamRegVec (balancedTwoPointDesign (-5) 5) 0 =
            sensitivity w twoParamRegVec
              (balancedTwoPointDesign ((5 - 0) / 1) ((-5 - 0) / 1)) 0 := by
          rw [balancedTwoPointDesign_comm]; norm_num
        _ = w 0 / w 5 - 2 := by
          rw [sensitivity_balancedTwoPoint_affine (wEta := w) one_ne_zero
              (fun _ ↦ by dsimp only [w]; simp only [twoParamEta_apply, zero_add, one_mul]),
            show (0 : ℝ) + 1 * 0 = 0 by ring,
            sensitivity_symmetricTwoPoint_eq (hw_pos 5) (hw_symm 5) (by norm_num)]
          simp
    have hw0 : w 0 = 1 / 4 := by
      dsimp only [w]; simp only [twoParamEta_apply, mul_zero, add_zero, logitFisherWeight_eq,
        Real.exp_zero]; norm_num
    rw [hη_eq, hw0, sub_pos, lt_div_iff₀ (hw_pos 5)]
    linarith
  have hnot_opt : ¬ ProbabilityTheory.IsLocallyDOptimal
      (binaryRegressor w twoParamRegVec) (balancedTwoPointDesign (-5) 5) := fun hopt ↦ by
    have hle := (equivalence_theorem w twoParamRegVec (balancedTwoPointDesign (-5) 5)
      (fun x ↦ (hw_pos x).le) hwide_pd).mp hopt 0
    linarith
  exact ⟨hnonneg, hdirac_det, hdirac_not_pd, hwide_pd, hdet_lt, hsens_pos, hnot_opt⟩

/-- Counterexample to the missing `1 / 4` factor in `OptimalDesign.tex` `L261` and `L304`:
for Logit (`β₀ = 0`, `β₁ = 1`, `η₁ = 1`, `η₂ = -1`), the exact determinant is `1 / 4` times the
printed RHS. -/
theorem erratum_twoParamDet_missing_quarter :
    let ξ := balancedTwoPointDesign (twoParamX 0 1 1) (twoParamX 0 1 (-1))
    let w := fun x ↦ fisherWeight logitDensity logitCDF (twoParamEta 0 1 x)
    let rhs261 := logitDensity 1 ^ 2 * logitDensity (-1) ^ 2 /
      (logitCDF 1 * (1 - logitCDF 1) * logitCDF (-1) * (1 - logitCDF (-1))) *
      ((1 - (-1)) / 1) ^ 2
    let rhs304 := logitDensity 1 ^ 4 / (logitCDF 1 ^ 2 * (1 - logitCDF 1) ^ 2) * (2 * 1 / 1) ^ 2
    (binaryInfoMatrix w twoParamRegVec ξ).det ≠ rhs261 ∧
      (binaryInfoMatrix w twoParamRegVec ξ).det ≠ rhs304 ∧
      4 * (binaryInfoMatrix w twoParamRegVec ξ).det = rhs261 ∧
      rhs261 = rhs304 := by
  intro ξ w rhs261 rhs304
  have hdet := det_binaryInfoMatrix_balancedTwoPoint_eta (f := logitDensity) (F := logitCDF)
    (β₀ := 0) (β₁ := 1) (η₁ := 1) (η₂ := -1) one_ne_zero (logitCDF_pos _).le
    (logitCDF_lt_one _).le (logitCDF_pos _).le (logitCDF_lt_one _).le
  have hrhs : rhs261 = rhs304 := by
    dsimp only [rhs261, rhs304]
    rw [logitDensity_neg, logitCDF_neg]; ring
  have h4 : 4 * (binaryInfoMatrix w twoParamRegVec ξ).det = rhs304 := by
    dsimp only [ξ, w]
    rw [hdet, fisherWeight_apply, fisherWeight_apply, logitDensity_neg, logitCDF_neg]
    dsimp only [rhs304]
    have hF1 : logitCDF 1 ≠ 0 := (logitCDF_pos 1).ne'
    have hS1 : 1 - logitCDF 1 ≠ 0 := (sub_pos.mpr (logitCDF_lt_one 1)).ne'
    rw [sub_sub_cancel]; field_simp [hF1, hS1]; ring
  have hrhs_pos : 0 < rhs304 := by
    dsimp only [rhs304]
    exact mul_pos (div_pos (pow_pos (logitDensity_pos 1) 4)
      (mul_pos (pow_pos (logitCDF_pos 1) 2) (pow_pos (sub_pos.mpr (logitCDF_lt_one 1)) 2)))
      (by norm_num)
  exact ⟨by linarith, by linarith, by linarith, hrhs⟩

/-- Counterexample to `"symmetric around 2a"` (`OptimalDesign.tex` `L266`) and the literal
index-1 assignment in the Lemma 2 proof (`L283`): for `f(s) = logitDensity (s - 1)` symmetric
around `a = 1`, `(0, 4)` is symmetric around `2a = 2` yet not fixed by `η ↦ 2a - η`, whereas
`(0, 2)` satisfying `η₁* + η₂* = 2a` is fixed. -/
theorem erratum_symmetry_around_twoA_counterexample :
    (∀ s : ℝ, logitDensity ((1 : ℝ) + s - 1) = logitDensity ((1 : ℝ) - s - 1)) ∧
      ((0 : ℝ) + 4) / 2 = 2 * (1 : ℝ) ∧
      balancedTwoPointDesign (twoParamX 0 1 0) (twoParamX 0 1 4) ≠
        balancedTwoPointDesign (twoParamX 0 1 (2 * 1 - 4)) (twoParamX 0 1 (2 * 1 - 0)) ∧
      balancedTwoPointDesign (twoParamX 0 1 0) (twoParamX 0 1 2) =
        balancedTwoPointDesign (twoParamX 0 1 (2 * 1 - 2)) (twoParamX 0 1 (2 * 1 - 0)) ∧
      (twoParamX 0 1 (-1) - twoParamX 0 1 (-1)) ^ 2 ≠
        (twoParamX 0 1 (-1) - twoParamX 0 1 1) ^ 2 := by
  refine ⟨fun s ↦ by simpa [add_sub_cancel_left] using (logitDensity_neg s).symm, by norm_num, ?_,
    ?_, ?_⟩
  · exact balancedTwoPointDesign_symm_ne (a := 1) (β₀ := 0) (β₁ := 1) (η₁_star := 0) (η₂_star := 4)
      one_ne_zero (by norm_num)
  · norm_num
  · simp only [twoParamX_apply]; norm_num

/-! ### 2. Section 2 Link Formula Errata (Logit, Probit, Student t, One-Hit, Weibull) -/

/-- Counterexample to the printed Logit Fisher weight `w = 1 / ((1 + exp η)(1 - exp η))` at
`OptimalDesign.tex` `L315`: it is negative at `η = 1` and `0` at `η = 0`. -/
theorem erratum_logitWeight_formula_counterexample :
    1 / ((1 + Real.exp 1) * (1 - Real.exp 1)) < 0 ∧
      0 < fisherWeight logitDensity logitCDF 1 ∧
      1 / ((1 + Real.exp 1) * (1 - Real.exp 1)) ≠ fisherWeight logitDensity logitCDF 1 ∧
      1 / ((1 + Real.exp 0) * (1 - Real.exp 0)) ≠ fisherWeight logitDensity logitCDF 0 := by
  have hneg : 1 / ((1 + Real.exp 1) * (1 - Real.exp 1)) < 0 := by
    have h1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    exact div_neg_of_pos_of_neg one_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
  have hpos1 : 0 < fisherWeight logitDensity logitCDF 1 := by
    rw [logitFisherWeight_eq]; positivity
  have h0 : 1 / ((1 + Real.exp 0) * (1 - Real.exp 0)) = 0 := by norm_num
  have hpos0 : fisherWeight logitDensity logitCDF 0 = 1 / 4 := by
    rw [logitFisherWeight_eq, Real.exp_zero]; norm_num
  exact ⟨hneg, hpos1, by linarith, by linarith⟩

/-- Counterexample to the lower integration limit `\Phi(η) = \int_\infty^\eta f(s) ds` at
`OptimalDesign.tex` `L336`: at `η = 0`, `-∫ s in Set.Ioi 0, probitDensity s = -1 / 2 ≠ 1 / 2`. -/
theorem erratum_probitCDF_integral_limit_counterexample :
    -∫ s in Set.Ioi (0 : ℝ), probitDensity s = -(1 / 2 : ℝ) ∧
      probitCDF 0 = (1 / 2 : ℝ) ∧
      -∫ s in Set.Ioi (0 : ℝ), probitDensity s ≠ probitCDF 0 := by
  have hpd_eq : probitDensity = ProbabilityTheory.gaussianPDFReal 0 1 := funext probitDensity_apply
  have hint : MeasureTheory.Integrable probitDensity MeasureTheory.volume :=
    hpd_eq ▸ ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have htot : ∫ s, probitDensity s = 1 := by
    rw [hpd_eq]
    exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have hsymm : ∫ s in Set.Iic (0 : ℝ), probitDensity s =
      ∫ s in Set.Ioi (0 : ℝ), probitDensity s := by
    have hpre : (fun s : ℝ ↦ -s) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic (0 : ℝ) := Set.ext fun s ↦ by
      simp
    have hemb := (MeasureTheory.Measure.measurePreserving_neg
      MeasureTheory.volume).setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
      probitDensity (Set.Ici (0 : ℝ))
    rw [hpre] at hemb
    calc
      ∫ s in Set.Iic (0 : ℝ), probitDensity s =
          ∫ s in Set.Iic (0 : ℝ), probitDensity (-s) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun s _ ↦
          (probitDensity_neg s).symm
      _ = ∫ s in Set.Ici (0 : ℝ), probitDensity s := hemb
      _ = ∫ s in Set.Ioi (0 : ℝ), probitDensity s := MeasureTheory.integral_Ici_eq_integral_Ioi
  have hadd : (∫ s in Set.Iic (0 : ℝ), probitDensity s) +
      (∫ s in Set.Ioi (0 : ℝ), probitDensity s) = 1 := by
    have h := MeasureTheory.integral_add_compl (measurableSet_Iic : MeasurableSet (Set.Iic (0 : ℝ)))
      hint
    rwa [Set.compl_Iic, htot] at h
  have hIoi : ∫ s in Set.Ioi (0 : ℝ), probitDensity s = 1 / 2 := by linarith
  have hcdf0 : probitCDF 0 = 1 / 2 := by
    rw [probitCDF_apply, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  exact ⟨by linarith, hcdf0, by linarith⟩

/-- Counterexample to the Student `t` CDF formula at `OptimalDesign.tex` `L199` when `η < 0`:
for `k = 2` and `η = -1`, `studentTCDF 2 (-1) < 1 / 2` while the formula
`1 - (1 / 2) * I_{k / (η^2 + k)}(k / 2, 1 / 2)` exceeds `1 / 2`. -/
theorem erratum_studentT_cdf_neg_counterexample :
    studentTCDF 2 (-1) < 1 / 2 ∧
      1 / 2 < 1 - TauCeti.regularizedIncompleteBeta ((2 : ℝ) / 2) (1 / 2)
        ((2 : ℝ) / ((-1 : ℝ) ^ 2 + 2)) / 2 ∧
      studentTCDF 2 (-1) ≠ 1 - TauCeti.regularizedIncompleteBeta ((2 : ℝ) / 2) (1 / 2)
        ((2 : ℝ) / ((-1 : ℝ) ^ 2 + 2)) / 2 := by
  have hk : (0 : ℝ) < 2 := by norm_num
  have hzero : studentTCDF 2 0 = 1 / 2 := by
    have hneg := TauCeti.Probability.cdf_studentTMeasure_neg hk 0
    rw [neg_zero] at hneg
    rw [studentTCDF_apply]; linarith
  have hmono := TauCeti.Probability.strictMono_cdf_studentTMeasure hk
  have hlt : studentTCDF 2 (-1) < 1 / 2 := by
    rw [← hzero, studentTCDF_apply, studentTCDF_apply]
    exact hmono (by norm_num : (-1 : ℝ) < 0)
  have hgt : 1 / 2 < studentTCDF 2 1 := by
    rw [← hzero, studentTCDF_apply, studentTCDF_apply]
    exact hmono (by norm_num : (0 : ℝ) < 1)
  have hrhs : studentTCDF 2 1 = 1 - TauCeti.regularizedIncompleteBeta ((2 : ℝ) / 2) (1 / 2)
      ((2 : ℝ) / ((-1 : ℝ) ^ 2 + 2)) / 2 := by
    simpa [show ((-1 : ℝ) ^ 2 + 2) = (1 : ℝ) ^ 2 + 2 by norm_num] using
      studentTCDF_eq_of_nonneg hk (by norm_num : (0 : ℝ) ≤ 1)
  rw [← hrhs]
  exact ⟨hlt, hgt, by linarith⟩

/-- Counterexample to `OptimalDesign.tex` `L383–384`: for the erratic Logit model
`η(x) = x + 1 / (|x| + 1)` (`β₀ = 0, β₁ = 1`) and any positive solution `η*` of the symmetric
Logit WC equation (`η* ∈ (1.543, 1.544)`), solutions `x₁ ∈ (1, 2)` to `η(x₁) = η*` and
`x₂ ∈ (-2, 0)` to `η(x₂) = -η*` exist, yet every such pair has `x₁ > 0, x₂ < 0`, strictly positive
sum of nonlinear two-point stationarity residuals, and fails both `IsLocalMax` and
`IsLocallyDOptimal`. -/
theorem erratum_erraticLogit_wc_counterexample :
    let η := erraticPredictor 0 1
    ∀ {η_star : ℝ}, 0 < η_star →
      2 - 4 * Real.exp η_star / (1 + Real.exp η_star) + 2 / η_star = 0 →
      (∃ x₁ ∈ Set.Ioo (1 : ℝ) 2, ∃ x₂ ∈ Set.Ioo (-2 : ℝ) 0,
        η x₁ = η_star ∧ η x₂ = -η_star) ∧
      (∀ x₁ x₂ : ℝ, η x₁ = η_star → η x₂ = -η_star →
        0 < x₁ ∧ x₂ < 0 ∧
          0 < (wcWeight logitDensity
              (fun s ↦ (1 - Real.exp s) / (1 + Real.exp s) * logitDensity s)
              logitCDF (fun s ↦ 1 - logitCDF s) (η x₁) * (1 - 1 / (x₁ + 1) ^ 2) +
              2 / (x₁ - x₂)) +
            (wcWeight logitDensity
              (fun s ↦ (1 - Real.exp s) / (1 + Real.exp s) * logitDensity s)
              logitCDF (fun s ↦ 1 - logitCDF s) (η x₂) * (1 + 1 / (1 - x₂) ^ 2) +
              2 / (x₂ - x₁)) ∧
          ¬ IsLocalMax (fun p : ℝ × ℝ ↦
            (binaryInfoMatrix (fun x ↦ fisherWeight logitDensity logitCDF (η x))
              twoParamRegVec (balancedTwoPointDesign p.1 p.2)).det) (x₁, x₂) ∧
          ¬ ProbabilityTheory.IsLocallyDOptimal
            (binaryRegressor (fun x ↦ fisherWeight logitDensity logitCDF (η x)) twoParamRegVec)
            (balancedTwoPointDesign x₁ x₂)) := by
  intro η η_star hpos hroot
  have hmem := logit_wcRoot_mem_Ioo hpos hroot
  have hcont : Continuous η := by
    rw [show η = fun x : ℝ ↦ (0 : ℝ) + 1 * x + 1 / (|x| + 1) from
      funext (erraticPredictor_apply 0 1)]
    exact (continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.div (continuous_abs.add continuous_const) fun x ↦ by
        linarith only [abs_nonneg x])
  have hex : ∃ x₁ ∈ Set.Ioo (1 : ℝ) 2, ∃ x₂ ∈ Set.Ioo (-2 : ℝ) 0,
      η x₁ = η_star ∧ η x₂ = -η_star := by
    have h1 : η 1 < η_star := by simp only [η, erraticPredictor_apply]; norm_num; linarith [hmem.1]
    have h2 : η_star < η 2 := by simp only [η, erraticPredictor_apply]; norm_num; linarith [hmem.2]
    have hm2 : η (-2) < -η_star := by
      simp only [η, erraticPredictor_apply]; norm_num; linarith [hmem.2]
    have h0 : -η_star < η 0 := by
      simp only [η, erraticPredictor_apply]; norm_num; linarith [hpos]
    obtain ⟨x₁, hx₁, hfx₁⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hcont.continuousOn
      ⟨h1, h2⟩
    obtain ⟨x₂, hx₂, hfx₂⟩ := intermediate_value_Ioo (by norm_num : (-2 : ℝ) ≤ 0) hcont.continuousOn
      ⟨hm2, h0⟩
    exact ⟨x₁, hx₁, x₂, hx₂, hfx₁, hfx₂⟩
  refine ⟨hex, fun x₁ x₂ hη1 hη2 ↦ ?_⟩
  have hx1 : 0 < x₁ := by
    by_contra hle; push Not at hle
    have hinv : 1 / (|x₁| + 1) ≤ 1 := div_le_one_of_le₀ (by linarith only [abs_nonneg x₁])
      (by linarith only [abs_nonneg x₁])
    have hle1 : η x₁ ≤ 1 := by
      dsimp only [η]; rw [erraticPredictor_apply]; linarith only [hle, hinv]
    linarith only [hη1, hle1, hmem.1]
  have hx2 : x₂ < 0 := by
    by_contra hge; push Not at hge
    have hinv : 0 < 1 / (|x₂| + 1) := div_pos one_pos (by linarith only [abs_nonneg x₂])
    have hgt0 : 0 < η x₂ := by
      dsimp only [η]; rw [erraticPredictor_apply]; linarith only [hge, hinv]
    linarith only [hη2, hgt0, hpos]
  have hwc : wcWeight logitDensity
      (fun s ↦ (1 - Real.exp s) / (1 + Real.exp s) * logitDensity s)
      logitCDF (fun s ↦ 1 - logitCDF s) η_star = -(1 / η_star) := by
    have h := (symmetric_wcEquation_iff _ _ _ _ hpos.ne').mp
      ((logit_symmetric_wcEquation_iff hpos.ne').mpr hroot)
    linarith only [h]
  have hwc_neg : wcWeight logitDensity
      (fun s ↦ (1 - Real.exp s) / (1 + Real.exp s) * logitDensity s)
      logitCDF (fun s ↦ 1 - logitCDF s) (-η_star) = 1 / η_star := by
    rw [wcWeight_apply, logitDensity_neg, logitCDF_neg, sub_sub_cancel]
    have hderiv : (1 - Real.exp (-η_star)) / (1 + Real.exp (-η_star)) =
        -((1 - Real.exp η_star) / (1 + Real.exp η_star)) := by
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos η_star).ne', (add_pos one_pos (Real.exp_pos η_star)).ne']; ring
    rw [hderiv]
    have hneg : 2 * (-((1 - Real.exp η_star) / (1 + Real.exp η_star)) * logitDensity η_star) /
        logitDensity η_star - logitDensity η_star / (1 - logitCDF η_star) +
        logitDensity η_star / logitCDF η_star =
        -(wcWeight logitDensity
          (fun s ↦ (1 - Real.exp s) / (1 + Real.exp s) * logitDensity s)
          logitCDF (fun s ↦ 1 - logitCDF s) η_star) := by
      rw [wcWeight_apply]; ring
    rw [hneg, hwc]; ring
  have hres_pos : 0 < (wcWeight logitDensity
        (fun s ↦ (1 - Real.exp s) / (1 + Real.exp s) * logitDensity s)
        logitCDF (fun s ↦ 1 - logitCDF s) (η x₁) * (1 - 1 / (x₁ + 1) ^ 2) + 2 / (x₁ - x₂)) +
      (wcWeight logitDensity
        (fun s ↦ (1 - Real.exp s) / (1 + Real.exp s) * logitDensity s)
        logitCDF (fun s ↦ 1 - logitCDF s) (η x₂) * (1 + 1 / (1 - x₂) ^ 2) + 2 / (x₂ - x₁)) := by
    rw [hη1, hη2, hwc, hwc_neg]
    have hcancel : 2 / (x₁ - x₂) + 2 / (x₂ - x₁) = 0 := by
      rw [show x₂ - x₁ = -(x₁ - x₂) by ring, div_neg, add_neg_cancel]
    have hdiff : -(1 / η_star) * (1 - 1 / (x₁ + 1) ^ 2) + 2 / (x₁ - x₂) +
        (1 / η_star * (1 + 1 / (1 - x₂) ^ 2) + 2 / (x₂ - x₁)) =
        (1 / η_star) * (1 / (x₁ + 1) ^ 2 + 1 / (1 - x₂) ^ 2) := by
      linarith only [hcancel, show -(1 / η_star) * (1 - 1 / (x₁ + 1) ^ 2) +
        1 / η_star * (1 + 1 / (1 - x₂) ^ 2) =
        1 / η_star * (1 / (x₁ + 1) ^ 2 + 1 / (1 - x₂) ^ 2) by ring]
    rw [hdiff]
    exact mul_pos (one_div_pos.mpr hpos)
      (add_pos (one_div_pos.mpr (sq_pos_of_pos (by linarith only [hx1])))
        (one_div_pos.mpr (sq_pos_of_pos (by linarith only [hx2]))))
  have hnot_max : ¬ IsLocalMax (fun p : ℝ × ℝ ↦
      (binaryInfoMatrix (fun x ↦ fisherWeight logitDensity logitCDF (η x))
        twoParamRegVec (balancedTwoPointDesign p.1 p.2)).det) (x₁, x₂) := fun hmax ↦ by
    have hst := erraticLogit_isLocalMax_implies_nonlinear_wcEquation
      (by simpa using erraticPredictor_hasDerivAt_pos (β₀ := 0) (β₁ := 1) hx1)
      (by simpa using erraticPredictor_hasDerivAt_neg (β₀ := 0) (β₁ := 1) hx2)
      (by linarith only [hx1, hx2]) hmax
    rw [← one_div, ← one_div] at hst
    dsimp only [η] at hres_pos
    linarith only [hres_pos, hst.1, hst.2]
  have hnot_opt : ¬ ProbabilityTheory.IsLocallyDOptimal
      (binaryRegressor (fun x ↦ fisherWeight logitDensity logitCDF (η x)) twoParamRegVec)
      (balancedTwoPointDesign x₁ x₂) := fun hopt ↦ by
    apply hnot_max
    rw [IsLocalMax]
    refine Filter.Eventually.of_forall fun p ↦ ?_
    simpa only [binaryInfoMatrix_apply] using
      ((ProbabilityTheory.isLocallyDOptimal_iff _ _).mp hopt).2 (balancedTwoPointDesign p.1 p.2)
  exact ⟨hx1, hx2, hres_pos, hnot_max, hnot_opt⟩

/-- Counterexample to the Cox Fisher weight denominator at `OptimalDesign.tex` `L194`:
at `η = 0`, `exp(-exp(0) - exp(-2 * exp(0))) > exp(-exp(0)) - exp(-2 * exp(0)) > 0`, so the
printed expression is strictly smaller than `fisherWeight coxDensity coxCDF 0`. -/
theorem erratum_coxWeight_formula_counterexample :
    Real.exp (2 * 0 - 2 * Real.exp 0) /
        Real.exp (-Real.exp 0 - Real.exp (-2 * Real.exp 0)) <
      fisherWeight coxDensity coxCDF 0 ∧
    Real.exp (2 * 0 - 2 * Real.exp 0) /
        Real.exp (-Real.exp 0 - Real.exp (-2 * Real.exp 0)) ≠
      fisherWeight coxDensity coxCDF 0 := by
  rw [coxFisherWeight_eq 0]
  simp only [Real.exp_zero, mul_zero, zero_sub, mul_one]
  have hnum : 0 < Real.exp (-2 : ℝ) := Real.exp_pos _
  have hden_pos : 0 < Real.exp (-1 : ℝ) - Real.exp (-2 : ℝ) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))
  have hexp_lt : Real.exp (-2 : ℝ) < Real.exp (-1 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
  have h1 : 1 - Real.exp (-1 : ℝ) < Real.exp (-Real.exp (-2 : ℝ)) := by
    have hadd := Real.add_one_lt_exp (neg_ne_zero.mpr (Real.exp_pos (-2 : ℝ)).ne')
    linarith only [hexp_lt, hadd]
  have hden_lt : Real.exp (-1 : ℝ) - Real.exp (-2 : ℝ) < Real.exp (-1 - Real.exp (-2 : ℝ)) := by
    rw [sub_eq_add_neg (-1 : ℝ), Real.exp_add]
    have hmul := mul_lt_mul_of_pos_left h1 (Real.exp_pos (-1 : ℝ))
    rw [mul_sub, mul_one, ← Real.exp_add, show (-1 : ℝ) + -1 = -2 by ring] at hmul
    exact hmul
  have hlt := div_lt_div_of_pos_left hnum hden_pos hden_lt
  exact ⟨hlt, hlt.ne⟩

/-- Counterexamples to design-space and Table 1 notation discrepancies in `OptimalDesign.tex`:
`L396` (`x₁ = 1.7121 ∉ [0, 1]`), `L386` (`η(10) ∉ [-10, 10]`), `L455` (`η(0) = 0.3 ∉ [1, ∞)`),
`L469` (`η(3) = 27.5 ∉ [0, 3]`), and `L122` (`E`-optimality maximizes `λ_min`; minimizing
`λ_min` prefers `I` over `2 • I` despite larger `det`). -/
theorem erratum_designSpace_notation_counterexamples :
    (17121 / 10000 : ℝ) ∉ Set.Icc (0 : ℝ) 1 ∧
      erraticPredictor (1 / 10) 1 10 ∉ Set.Icc (-10 : ℝ) 10 ∧
      twoParamEta (3 / 10) 1 0 ∉ Set.Ici (1 : ℝ) ∧
      weibullPredictor (1 / 2) 1 3 3 ∉ Set.Icc (0 : ℝ) 3 ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
        (1 : Matrix (Fin 2) (Fin 2) ℝ).det <
          ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det) := by
  refine ⟨by norm_num, ?_, ?_, ?_, Matrix.PosDef.one, Matrix.PosDef.one.smul (by norm_num), ?_⟩
  · simp only [erraticPredictor_apply, Set.mem_Icc, not_and, not_le]; intro _; norm_num
  · simp only [twoParamEta_apply, Set.mem_Ici, not_le]; norm_num
  · simp only [weibullPredictor_apply, Set.mem_Icc, not_and, not_le]; intro _; norm_num
  · simp [Fintype.card_fin]

/-- Summary refutation of `OptimalDesign.tex` `L437–443` and Figure `exp_WC.jpeg` for the One-Hit
model: `h(η) → 0` (with `h(η) / η → 2 / 3`), `h(1) ∈ (1.7, 1.8)`, `0 < h(η)` on `(0, 1]`,
`h(η) ≠ 0` on `(0, ∞)` away from the simple pole `η₀ ∈ (1, 2)`, and `η₀` exists. -/
theorem erratum_oneHitH_refutation :
    Filter.Tendsto (fun η ↦ oneHitH η / η) (𝓝[>] 0) (𝓝 (2 / 3 : ℝ)) ∧
      Filter.Tendsto oneHitH (𝓝[>] 0) (𝓝 0) ∧
      oneHitH 1 ∈ Set.Ioo (17 / 10 : ℝ) (18 / 10 : ℝ) ∧
      (∀ η ∈ Set.Ioc (0 : ℝ) 1, 0 < oneHitH η) ∧
      (∀ η : ℝ, 0 < η → 2 - 2 * Real.exp (-η) - η ≠ 0 → oneHitH η ≠ 0) ∧
      (∃ η₀ ∈ Set.Ioo (1 : ℝ) 2,
        2 - 2 * Real.exp (-η₀) - η₀ = 0 ∧
          1 - Real.exp (2 - 2 * Real.exp (-η₀) - η₀) = 0) :=
  ⟨tendsto_oneHitH_div_id, tendsto_oneHitH_nhdsGT_zero, oneHitH_one_mem_Ioo,
    fun _ h ↦ oneHitH_pos_of_mem_Ioc h, fun _ h hu ↦ oneHitH_ne_zero h hu, exists_oneHitH_pole⟩

/-- Counterexample to the Weibull density claim `f(x) = exp(-β₀ - β₁ x^α)` at
`OptimalDesign.tex` `L467`: for `β₀ = 1, β₁ = 1, α = 1` its integral over `(0, ∞)` is `exp(-1) < 1`
(a survival function), and for `β₀ = 0, β₁ = 1, α = 3` (`L469`) the true CDF derivative at `x = 1`
is `3 exp(-1) ≠ exp(-1)` (and `0 ≠ 1` at `x = 0`). -/
theorem erratum_weibull_density_counterexample :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 + 1 * x ^ (1 : ℝ)))) = Real.exp (-1) ∧
      Real.exp (-1) < 1 ∧
      HasDerivAt (weibullDoseResponse 0 1 3) (3 * Real.exp (-1)) 1 ∧
      (3 : ℝ) * Real.exp (-1) ≠ Real.exp (-0 - 1 * (1 : ℝ) ^ (3 : ℝ)) := by
  have hftc : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 + 1 * x ^ (1 : ℝ)))) = Real.exp (-1) := by
    have heq : (fun x : ℝ ↦ Real.exp (-(1 + 1 * x ^ (1 : ℝ)))) =
        fun x ↦ Real.exp (-1) * Real.exp (-x) := funext fun x ↦ by
      rw [Real.rpow_one, one_mul, neg_add, Real.exp_add]
    rw [heq, MeasureTheory.integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  have hderiv3 : HasDerivAt (weibullDoseResponse 0 1 3) (3 * Real.exp (-1)) 1 := by
    have hweq : weibullDoseResponse 0 1 3 = fun x ↦ 1 - Real.exp (-(x ^ (3 : ℝ))) :=
      funext fun x ↦ by simp [weibullDoseResponse_apply, weibullPredictor_apply]
    rw [hweq]
    have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (3 : ℝ)) 3 1 := by
      simpa using (Real.hasDerivAt_rpow_const (p := (3 : ℝ)) (Or.inl one_ne_zero))
    have hcomp := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub (hrpow.neg.exp)
    exact hcomp.congr_deriv (by norm_num [Pi.neg_apply]; ring)
  have hne : (3 : ℝ) * Real.exp (-1) ≠ Real.exp (-0 - 1 * (1 : ℝ) ^ (3 : ℝ)) := by
    rw [Real.one_rpow]; norm_num [Real.exp_ne_zero]
  exact ⟨hftc, Real.exp_lt_one_iff.mpr (by norm_num), hderiv3, hne⟩

/-! ### 3. Section 3 Three-Parameter Binary Regression Errata -/

/-- Counterexample to substituting `F(η)` for `π = c + (1 - c) F(η)` in `OptimalDesign.tex`
`L488–509`: at `c = 1 / 10`, `η = 0`, `y = 1` with Logit link, the true score factor is
`20 / 11 ≠ 2`, and on the 3-point Logit model `(β₀ = 1, β₁ = 1/2, c = 1/10)` the `(c, c)` entry
of `threeParamTrueInfo` differs from `threeParamPaperInfo`. -/
theorem erratum_threeParam_score_and_info_counterexample :
    let f : ℝ → ℝ := fun t ↦ Real.sigmoid t * (1 - Real.sigmoid t)
    let π := threeParamProb (1 / 10 : ℝ) Real.sigmoid 0
    let pts : Fin 3 → ℝ := ![0, (1 / 2 : ℝ), 1]
    let η : Fin 3 → ℝ := fun i ↦ 1 + (1 / 2 : ℝ) * pts i
    let x : Fin 3 → Fin 2 → ℝ := fun i ↦ ![1, pts i]
    (1 - π) / (π * (1 - π)) = 20 / 11 ∧
      (1 - Real.sigmoid 0) / (Real.sigmoid 0 * (1 - Real.sigmoid 0)) = 2 ∧
      (1 - π) / (π * (1 - π)) ≠
        (1 - Real.sigmoid 0) / (Real.sigmoid 0 * (1 - Real.sigmoid 0)) ∧
      threeParamTrueInfo (fun _ ↦ (1 / 3 : ℝ)) (1 / 10 : ℝ) f Real.sigmoid η x
          (Sum.inl ()) (Sum.inl ()) ≠
        threeParamPaperInfo (fun _ ↦ (1 / 3 : ℝ)) (1 / 10 : ℝ) f Real.sigmoid η x
          (Sum.inl ()) (Sum.inl ()) := by
  intro f π pts η x
  have hsig0 : Real.sigmoid 0 = 1 / 2 := by rw [Real.sigmoid_zero, one_div]
  have hπ_val : π = 11 / 20 := by dsimp only [π]; rw [threeParamProb_apply, hsig0]; norm_num
  have hscore1 : (1 - π) / (π * (1 - π)) = 20 / 11 := by rw [hπ_val]; norm_num
  have hscore2 : (1 - Real.sigmoid 0) / (Real.sigmoid 0 * (1 - Real.sigmoid 0)) = 2 := by
    rw [hsig0]; norm_num
  have hinfo_lt :
      threeParamPaperInfo (fun _ ↦ (1 / 3 : ℝ)) (1 / 10 : ℝ) f Real.sigmoid η x
          (Sum.inl ()) (Sum.inl ()) <
        threeParamTrueInfo (fun _ ↦ (1 / 3 : ℝ)) (1 / 10 : ℝ) f Real.sigmoid η x
          (Sum.inl ()) (Sum.inl ()) := by
    simp only [threeParamTrueInfo_apply, threeParamTrueInfoPt_apply,
      threeParamPaperInfo_apply, threeParamPaperInfoPt_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      ProbabilityTheory.elemInfoMatrix_apply, threeParamRegVec_apply, Sum.elim_inl]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨0, Finset.mem_univ 0, ?_⟩
    · have hF0 := Real.sigmoid_pos (η i)
      have hF1 := sub_pos.mpr (Real.sigmoid_lt_one (η i))
      have hπ_mem := threeParamProb_mem_Ioo (c := (1 / 10 : ℝ)) (by norm_num) (by norm_num)
        hF0 (Real.sigmoid_lt_one (η i))
      have hη_pos : (0 : ℝ) < η i := by
        fin_cases i <;> norm_num [η, pts]
      have hsig_gt : (1 / 2 : ℝ) < Real.sigmoid (η i) := by
        rw [show (1 / 2 : ℝ) = Real.sigmoid 0 by rw [Real.sigmoid_zero, one_div]]
        exact Real.sigmoid_strictMono hη_pos
      have hden_lt : threeParamProb (1 / 10) Real.sigmoid (η i) *
          (1 - threeParamProb (1 / 10) Real.sigmoid (η i)) <
          Real.sigmoid (η i) * (1 - Real.sigmoid (η i)) := by
        rw [one_sub_threeParamProb, threeParamProb_apply]
        nlinarith
      have hinv := (inv_lt_inv₀ (mul_pos hF0 hF1)
        (mul_pos hπ_mem.1 (sub_pos.mpr hπ_mem.2))).mpr hden_lt
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hinv.le (mul_nonneg hF1.le hF1.le)) (by norm_num)
    · have hF0 := Real.sigmoid_pos (η 0)
      have hF1 := sub_pos.mpr (Real.sigmoid_lt_one (η 0))
      have hπ_mem := threeParamProb_mem_Ioo (c := (1 / 10 : ℝ)) (by norm_num) (by norm_num)
        hF0 (Real.sigmoid_lt_one (η 0))
      have hsig_gt : (1 / 2 : ℝ) < Real.sigmoid (η 0) := by
        rw [show (1 / 2 : ℝ) = Real.sigmoid 0 by rw [Real.sigmoid_zero, one_div]]
        exact Real.sigmoid_strictMono (by norm_num [η, pts])
      have hden_lt : threeParamProb (1 / 10) Real.sigmoid (η 0) *
          (1 - threeParamProb (1 / 10) Real.sigmoid (η 0)) <
          Real.sigmoid (η 0) * (1 - Real.sigmoid (η 0)) := by
        rw [one_sub_threeParamProb, threeParamProb_apply]
        nlinarith
      have hinv := (inv_lt_inv₀ (mul_pos hF0 hF1)
        (mul_pos hπ_mem.1 (sub_pos.mpr hπ_mem.2))).mpr hden_lt
      exact mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_right hinv (mul_pos hF1 hF1)) (by norm_num)
  exact ⟨hscore1, hscore2, by linarith, hinfo_lt.ne'⟩

/-- Counterexample to omitting `(1 - c)` from `\tilde{x}_i` at `OptimalDesign.tex` `L530`:
for the 3-point Logit witness (`c = 1 / 10`), the omitted-`(1 - c)` tilted covariance determinant
equals `(10 / 9)^4` times the true tilted covariance determinant (which is strictly positive). -/
theorem erratum_threeParam_tiltedCov_missing_factor :
    let pts : Fin 3 → ℝ := ![0, (1 / 2 : ℝ), 1]
    let f : ℝ → ℝ := fun t ↦ Real.sigmoid t * (1 - Real.sigmoid t)
    let η : Fin 3 → ℝ := fun i ↦ 1 + (1 / 2 : ℝ) * pts i
    let x : Fin 3 → Fin 2 → ℝ := fun i ↦ ![1, pts i]
    let a : Fin 3 → ℝ := fun i ↦ (1 - Real.sigmoid (η i)) / Real.sigmoid (η i)
    let xtildeTrue : Fin 3 → Fin 2 → ℝ :=
      fun i ↦ ((f (η i) / (1 - Real.sigmoid (η i))) * (1 - (1 / 10 : ℝ))) • x i
    let xtildePaper : Fin 3 → Fin 2 → ℝ :=
      fun i ↦ (f (η i) / (1 - Real.sigmoid (η i))) • x i
    (tiltedCov (fun _ ↦ (1 / 3 : ℝ)) a xtildePaper).det ≠
      (tiltedCov (fun _ ↦ (1 / 3 : ℝ)) a xtildeTrue).det := by
  intro pts f η x a xtildeTrue xtildePaper
  have hcov_pos : 0 < (tiltedCov (fun _ ↦ (1 / 3 : ℝ)) a xtildeTrue).det := by
    have hdet := three_para_binary_paper (1 / 10 : ℝ) f Real.sigmoid η x
      (fun _ ↦ Real.sigmoid_pos _) (fun _ ↦ Real.sigmoid_lt_one _)
    have ha_pos : 0 < (1 / 27 : ℝ) * (∑ i : Fin 3, a i) ^ 3 :=
      mul_pos (by norm_num) (pow_pos (Finset.sum_pos (fun i _ ↦
        div_pos (sub_pos.mpr (Real.sigmoid_lt_one _)) (Real.sigmoid_pos _))
        Finset.univ_nonempty) 3)
    have hinfo_pos : 0 < (threeParamPaperInfo (fun _ ↦ (1 / 3 : ℝ)) (1 / 10 : ℝ) f
        Real.sigmoid η x).det := by
      have hpos_def : (threeParamPaperInfo (fun _ ↦ (1 / 3 : ℝ)) (1 / 10 : ℝ) f
          Real.sigmoid η x).PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        have htrue := threeParamLogitWitness_posDef
        refine ⟨?_, fun {w} hw ↦ ?_⟩
        · rw [Matrix.IsHermitian, threeParamPaperInfo_apply, Matrix.conjTranspose_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [threeParamPaperInfoPt_apply, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
              star_trivial, star_trivial, (ProbabilityTheory.elemInfoMatrix_isHermitian _).eq]
        · have hqd : 0 < star w ⬝ᵥ (threeParamTrueInfo (fun _ ↦ (1 / 3 : ℝ)) (1 / 10 : ℝ) f
              Real.sigmoid η x *ᵥ w) := (Matrix.posDef_iff_dotProduct_mulVec.mp htrue).2 hw
          by_contra hle; push Not at hle
          have hall : ∀ i : Fin 3,
              w ⬝ᵥ threeParamRegVec (1 / 10 : ℝ) f Real.sigmoid (η i) (x i) = 0 := by
            have hsum_eq : star w ⬝ᵥ (threeParamPaperInfo (fun _ ↦ (1 / 3 : ℝ)) (1 / 10 : ℝ) f
                Real.sigmoid η x *ᵥ w) =
                ∑ i : Fin 3, ((1 / 3 : ℝ) * (Real.sigmoid (η i) *
                  (1 - Real.sigmoid (η i)))⁻¹) *
                  (w ⬝ᵥ threeParamRegVec (1 / 10 : ℝ) f Real.sigmoid (η i) (x i)) ^ 2 := by
              simp only [star_trivial, threeParamPaperInfo_apply, threeParamPaperInfoPt_apply,
                smul_smul, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
                smul_eq_mul, ProbabilityTheory.dotProduct_elemInfoMatrix_mulVec]
            have hnn : ∀ i : Fin 3, 0 ≤ ((1 / 3 : ℝ) * (Real.sigmoid (η i) *
                (1 - Real.sigmoid (η i)))⁻¹) *
                (w ⬝ᵥ threeParamRegVec (1 / 10 : ℝ) f Real.sigmoid (η i) (x i)) ^ 2 := fun i ↦
              mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (mul_pos (Real.sigmoid_pos _)
                (sub_pos.mpr (Real.sigmoid_lt_one _))).le)) (sq_nonneg _)
            have hzero := le_antisymm (hsum_eq ▸ hle) (Finset.sum_nonneg fun i _ ↦ hnn i)
            intro i
            have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp hzero i
              (Finset.mem_univ i)
            exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left (mul_pos (by norm_num)
              (inv_pos.mpr (mul_pos (Real.sigmoid_pos _)
                (sub_pos.mpr (Real.sigmoid_lt_one _))))).ne')
          have htrue_zero : star w ⬝ᵥ (threeParamTrueInfo (fun _ ↦ (1 / 3 : ℝ)) (1 / 10 : ℝ) f
              Real.sigmoid η x *ᵥ w) = 0 := by
            simp only [star_trivial, threeParamTrueInfo_apply, threeParamTrueInfoPt_apply,
              Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
              smul_eq_mul, ProbabilityTheory.dotProduct_elemInfoMatrix_mulVec]
            exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i]; ring
          linarith
      exact hpos_def.det_pos
    rw [hdet] at hinfo_pos
    exact (mul_pos_iff.mp hinfo_pos).elim And.right fun ⟨hneg, _⟩ ↦ absurd ha_pos hneg.not_gt
  have hcov_scale : tiltedCov (fun _ ↦ (1 / 3 : ℝ)) a xtildeTrue =
      ((9 / 10 : ℝ) ^ 2) • tiltedCov (fun _ ↦ (1 / 3 : ℝ)) a xtildePaper := by
    have hx : ∀ i : Fin 3, xtildeTrue i = (9 / 10 : ℝ) • xtildePaper i := fun i ↦ by
      dsimp only [xtildeTrue, xtildePaper]
      rw [show (1 - (1 / 10 : ℝ)) = 9 / 10 by norm_num, mul_comm _ (9 / 10 : ℝ), mul_smul]
    have hs : ∑ i : Fin 3, tiltedWeights (fun _ ↦ (1 / 3 : ℝ)) a i • xtildeTrue i =
        (9 / 10 : ℝ) • ∑ i : Fin 3, tiltedWeights (fun _ ↦ (1 / 3 : ℝ)) a i • xtildePaper i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hx i, smul_comm]
    ext r s
    simp only [tiltedCov_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply,
      smul_eq_mul, ProbabilityTheory.elemInfoMatrix_apply, hs, Pi.smul_apply, Finset.sum_apply]
    simp_rw [hx, Pi.smul_apply, smul_eq_mul,
      show ∀ (wt u v : ℝ), wt * ((9 / 10 : ℝ) * u * ((9 / 10 : ℝ) * v)) =
        (9 / 10 : ℝ) ^ 2 * (wt * (u * v)) from fun wt u v ↦ by ring, ← Finset.mul_sum]
    ring
  have hpaper_pos : 0 < (tiltedCov (fun _ ↦ (1 / 3 : ℝ)) a xtildePaper).det := by
    rw [hcov_scale, Matrix.det_smul, Fintype.card_fin] at hcov_pos
    exact (mul_pos_iff.mp hcov_pos).elim And.right fun ⟨hneg, _⟩ ↦ by norm_num at hneg
  rw [hcov_scale, Matrix.det_smul, Fintype.card_fin]
  intro heq
  have h1 : ((9 / 10 : ℝ) ^ 2) ^ 2 = 1 := (mul_eq_right₀ hpaper_pos.ne').mp heq.symm
  norm_num at h1

/-- Counterexample to omitting `p_i` in the `(2, 2)` inverse block of $D_s$-optimality at
`OptimalDesign.tex` `L533`: even at `c = 0` (`p_i = 1 / 3`), omitting `p_i` divides the quadratic
penalty by `3`, yielding a strictly different value from `dsOptimalityObjective`. -/
theorem erratum_threeParam_dsOptimality_missing_weights :
    let pts : Fin 3 → ℝ := ![0, (1 / 2 : ℝ), 1]
    let f : ℝ → ℝ := fun t ↦ Real.sigmoid t * (1 - Real.sigmoid t)
    let η : Fin 3 → ℝ := fun i ↦ 1 + (1 / 2 : ℝ) * pts i
    let x : Fin 3 → Fin 2 → ℝ := fun i ↦ ![1, pts i]
    let p : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
    let M := threeParamTrueInfo p 0 f Real.sigmoid η x
    let b₀ : Fin 2 → ℝ := ∑ i : Fin 3, (p i * (f (η i) / Real.sigmoid (η i))) • x i
    let Dwrong := ∑ i : Fin 3,
      (f (η i) ^ 2 / (Real.sigmoid (η i) * (1 - Real.sigmoid (η i)))) •
        ProbabilityTheory.elemInfoMatrix (x i)
    dsOptimalityObjective M ≠
      (∑ i : Fin 3, p i * ((1 - Real.sigmoid (η i)) / Real.sigmoid (η i))) -
        b₀ ⬝ᵥ (Dwrong⁻¹ *ᵥ b₀) := by
  intro pts f η x p M b₀ Dwrong
  have hM_eq : M = threeParamPaperInfo p 0 f Real.sigmoid η x :=
    threeParamTrueInfo_zero p f Real.sigmoid η x
  have hds := dsOptimalityObjective_threeParamPaperInfo p (c := 0) (by norm_num) f Real.sigmoid η x
    (fun i ↦ (sub_pos.mpr (Real.sigmoid_lt_one (η i))).ne')
  dsimp only at hds
  rw [← hM_eq] at hds
  set D₀ := ∑ i : Fin 3, (p i * (f (η i) ^ 2 / (Real.sigmoid (η i) * (1 - Real.sigmoid (η i))))) •
    ProbabilityTheory.elemInfoMatrix (x i)
  have hDwrong_eq : Dwrong = (3 : ℝ) • D₀ := by
    dsimp only [Dwrong, D₀]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_smul]; congr 1; dsimp only [p]; ring
  have hM_pd : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun {w} hw ↦ ?_⟩
    · dsimp only [M]
      rw [Matrix.IsHermitian, threeParamTrueInfo_apply, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [threeParamTrueInfoPt_apply, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
          star_trivial, star_trivial, (ProbabilityTheory.elemInfoMatrix_isHermitian _).eq]
    · by_contra hle; push Not at hle
      have hα : ∀ i : Fin 3, 0 < p i * (threeParamProb 0 Real.sigmoid (η i) *
          (1 - threeParamProb 0 Real.sigmoid (η i)))⁻¹ := fun i ↦ by
        have hπ := threeParamProb_mem_Ioo (c := 0) le_rfl one_pos (Real.sigmoid_pos (η i))
          (Real.sigmoid_lt_one (η i))
        exact mul_pos (by norm_num [p]) (inv_pos.mpr (mul_pos hπ.1 (sub_pos.mpr hπ.2)))
      have hsum_eq : star w ⬝ᵥ (M *ᵥ w) =
          ∑ i : Fin 3, (p i * (threeParamProb 0 Real.sigmoid (η i) *
            (1 - threeParamProb 0 Real.sigmoid (η i)))⁻¹) *
            (w ⬝ᵥ threeParamRegVec 0 f Real.sigmoid (η i) (x i)) ^ 2 := by
        simp only [M, star_trivial, threeParamTrueInfo_apply, threeParamTrueInfoPt_apply, smul_smul,
          Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          ProbabilityTheory.dotProduct_elemInfoMatrix_mulVec]
      have hnn : ∀ i : Fin 3, 0 ≤ (p i * (threeParamProb 0 Real.sigmoid (η i) *
          (1 - threeParamProb 0 Real.sigmoid (η i)))⁻¹) *
          (w ⬝ᵥ threeParamRegVec 0 f Real.sigmoid (η i) (x i)) ^ 2 := fun i ↦
        mul_nonneg (hα i).le (sq_nonneg _)
      have hzero := le_antisymm (hsum_eq ▸ hle) (Finset.sum_nonneg fun i _ ↦ hnn i)
      have hdot0 : ∀ i : Fin 3, w ⬝ᵥ threeParamRegVec 0 f Real.sigmoid (η i) (x i) = 0 := fun i ↦
        sq_eq_zero_iff.mp ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp
          hzero i (Finset.mem_univ i))).resolve_left (hα i).ne')
      let w₀ := w (Sum.inl ()); let w₁ := w (Sum.inr 0); let w₂ := w (Sum.inr 1)
      have heq (i : Fin 3) : w₀ * (1 + Real.exp (-η i)) + (w₁ + w₂ * pts i) = 0 := by
        have hi := hdot0 i
        simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Fin.sum_univ_two,
          PUnit.default_eq_unit, threeParamRegVec_apply, Sum.elim_inl, Sum.elim_inr, f, x,
          Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, one_mul] at hi
        have h1 := (mul_eq_zero.mp (by linarith : (1 - Real.sigmoid (η i)) * (w₀ +
          Real.sigmoid (η i) * (w₁ + w₂ * pts i)) = 0)).resolve_left
            (sub_pos.mpr (Real.sigmoid_lt_one _)).ne'
        rw [Real.sigmoid_def] at h1
        field_simp [(add_pos zero_lt_one (Real.exp_pos _)).ne'] at h1; linarith
      have h0 := heq 0; have h1 := heq 1; have h2 := heq 2
      simp only [η, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
      have he : Real.exp (-1) - 2 * Real.exp (-(5 / 4 : ℝ)) + Real.exp (-(3 / 2 : ℝ)) =
          Real.exp (-1) * (1 - Real.exp (-(1 / 4 : ℝ))) ^ 2 := by
        rw [show -(5 / 4 : ℝ) = -1 + -(1 / 4 : ℝ) by norm_num,
          show -(3 / 2 : ℝ) = -1 + (-(1 / 4 : ℝ) + -(1 / 4 : ℝ)) by norm_num]
        simp only [Real.exp_add]; ring
      have hw0 : w₀ = 0 := (mul_eq_zero.mp (by linarith : w₀ * (Real.exp (-1) -
        2 * Real.exp (-(5 / 4 : ℝ)) + Real.exp (-(3 / 2 : ℝ))) = 0)).resolve_right
        (he ▸ mul_pos (Real.exp_pos _) (sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
          (by norm_num))))).ne'
      rw [hw0, zero_mul, zero_add] at h0 h2
      exact hw (by
        ext (u | j)
        · exact hw0
        · simp only [Pi.zero_apply]
          fin_cases j <;> [exact (by change w₁ = 0; linarith); exact (by change w₂ = 0; linarith)])
  have hD₀_eq : M.toBlocks₂₂ = D₀ := by
    ext r s
    simp only [M, threeParamTrueInfo_apply, threeParamTrueInfoPt_apply, Matrix.toBlocks₂₂,
      Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      ProbabilityTheory.elemInfoMatrix_apply, threeParamRegVec_apply, Sum.elim_inr,
      threeParamProb_apply, zero_add, one_mul, sub_zero, D₀]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hsig0 := (Real.sigmoid_pos (η i)).ne'
      have hsig1 := (sub_pos.mpr (Real.sigmoid_lt_one (η i))).ne'
      field_simp [hsig0, hsig1]
  have hD₀_pd : D₀.PosDef := hD₀_eq ▸ hM_pd.submatrix Sum.inr_injective
  have hb₀_ne : b₀ ≠ 0 := by
    intro h0
    have hcoord := congrFun h0 0
    simp only [b₀, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, x,
      Matrix.cons_val_zero, mul_one] at hcoord
    have hpos_term : ∀ i : Fin 3, 0 < p i * (f (η i) / Real.sigmoid (η i)) := fun i ↦
      mul_pos (by norm_num [p]) (div_pos (mul_pos (Real.sigmoid_pos _)
        (sub_pos.mpr (Real.sigmoid_lt_one _))) (Real.sigmoid_pos _))
    have hsum_pos : 0 < ∑ i : Fin 3, p i * (f (η i) / Real.sigmoid (η i)) :=
      Finset.sum_pos (fun i _ ↦ hpos_term i) Finset.univ_nonempty
    linarith
  have hquad_pos : 0 < b₀ ⬝ᵥ (D₀⁻¹ *ᵥ b₀) := by
    simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hD₀_pd.inv).2 hb₀_ne
  have hinv_wrong : Dwrong⁻¹ = (1 / 3 : ℝ) • D₀⁻¹ := by
    rw [hDwrong_eq]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, one_smul,
      Matrix.mul_nonsing_inv D₀ (isUnit_iff_ne_zero.mpr hD₀_pd.det_pos.ne')]
  rw [hds, hinv_wrong, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  linarith

/-- Counterexample to `OptimalDesign.tex` `L536–537` (`ψ = uᵀ M(ξ)⁻¹ u - d` with unscaled first
entry `S(η)` in `uᵀ`):
(1) Subtracting `d = 2` instead of `d + 1 = 3` gives weighted support sum `1 ≠ 0` on the
3-point Logit model `(β₀ = 1, β₁ = 1/2, c = 1/10)`.
(2) Even at `c = 0`, omitting `√w` from `S(η)` gives a strictly smaller quadratic form at `x = 0`
(`η = 1`) than the normalized score vector `threeParamScoreVec`. -/
theorem erratum_threeParam_sensitivity_counterexample :
    let pts : Fin 3 → ℝ := ![0, (1 / 2 : ℝ), 1]
    let f : ℝ → ℝ := fun t ↦ Real.sigmoid t * (1 - Real.sigmoid t)
    let η : Fin 3 → ℝ := fun i ↦ 1 + (1 / 2 : ℝ) * pts i
    let x : Fin 3 → Fin 2 → ℝ := fun i ↦ ![1, pts i]
    let ξ : ProbabilityTheory.DiscreteDesign (Fin 3) :=
      ProbabilityTheory.DiscreteDesign.empiricalFin (by norm_num : 0 < 3) id
    let w := threeParamTrueWeight (1 / 10 : ℝ) Real.sigmoid η
    let reg : Fin 3 → Unit ⊕ Fin 2 → ℝ :=
      fun i ↦ threeParamRegVec (1 / 10 : ℝ) f Real.sigmoid (η i) (x i)
    let M := binaryInfoMatrix w reg ξ
    (∑ i : Fin 3, ξ i *
      (threeParamScoreVec (w i) (1 / 10 : ℝ) f Real.sigmoid (η i) (x i) ⬝ᵥ
        (M⁻¹ *ᵥ threeParamScoreVec (w i) (1 / 10 : ℝ) f Real.sigmoid (η i) (x i)) - 2)) = 1 ∧
      (let uPaper : Unit ⊕ Fin 2 → ℝ :=
        Sum.elim (fun _ ↦ 1 - Real.sigmoid 1) (fun _ ↦ 0)
       let uTrue := threeParamScoreVec
         ((Real.sigmoid 1 * (1 - Real.sigmoid 1))⁻¹) 0 f Real.sigmoid 1 ![0, 0]
       uPaper ⬝ᵥ (M⁻¹ *ᵥ uPaper) < uTrue ⬝ᵥ (M⁻¹ *ᵥ uTrue)) := by
  intro pts f η x ξ w reg M
  have hξ_apply : ∀ i : Fin 3, ξ i = (1 / 3 : ℝ) := fun i ↦ by
    simp only [ξ, ProbabilityTheory.DiscreteDesign.empiricalFin_apply, id_eq]
    have hsum : ∑ j : Fin 3, ProbabilityTheory.DiscreteDesign.dirac j i = 1 := by
      have hite : ∀ j : Fin 3,
          ProbabilityTheory.DiscreteDesign.dirac j i = if j = i then 1 else 0 := fun j ↦ by
        rw [ProbabilityTheory.DiscreteDesign.dirac_apply]
        by_cases h : j = i <;> simp [h]
      simp [hite]
    rw [hsum, mul_one, one_div]; norm_num
  have hξ_supp : ξ.support = Finset.univ := by
    rw [show ξ = ProbabilityTheory.DiscreteDesign.empiricalFin (by norm_num : 0 < 3) id from rfl,
      ProbabilityTheory.DiscreteDesign.empiricalFin_support]
    simp
  have hM_eq : M = threeParamTrueInfo (fun _ ↦ (1 / 3 : ℝ)) (1 / 10 : ℝ) f Real.sigmoid η x := by
    rw [show M = binaryInfoMatrix w reg ξ from rfl,
      binaryInfoMatrix_eq_sum w reg ξ (fun z _ ↦ threeParamTrueWeight_nonneg (by norm_num)
        (by norm_num) (fun _ ↦ (Real.sigmoid_pos _).le) (fun _ ↦ (Real.sigmoid_lt_one _).le) z),
      hξ_supp, threeParamTrueInfo_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hξ_apply i, threeParamTrueInfoPt_apply, smul_smul]
      dsimp only [w, reg]
      rw [threeParamTrueWeight_apply]
  have hM_pd : M.PosDef := hM_eq ▸ threeParamLogitWitness_posDef
  have havg0 := sum_weighted_sensitivity_eq_zero w reg ξ (fun z _ ↦
    threeParamTrueWeight_nonneg (by norm_num) (by norm_num)
      (fun _ ↦ (Real.sigmoid_pos _).le) (fun _ ↦ (Real.sigmoid_lt_one _).le) z) hM_pd
  have havg3 :
      ∑ i : Fin 3, ξ i * threeParamSensitivity w (1 / 10 : ℝ) f Real.sigmoid η x ξ i = 0 := by
    rw [hξ_supp] at havg0
    rw [← havg0]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [threeParamSensitivity_eq_sensitivity w (1 / 10 : ℝ) f Real.sigmoid η x ξ
        (threeParamTrueWeight_nonneg (by norm_num) (by norm_num)
          (fun _ ↦ (Real.sigmoid_pos _).le) (fun _ ↦ (Real.sigmoid_lt_one _).le) _)]
  have hpart1 : (∑ i : Fin 3, ξ i *
      (threeParamScoreVec (w i) (1 / 10 : ℝ) f Real.sigmoid (η i) (x i) ⬝ᵥ
        (M⁻¹ *ᵥ threeParamScoreVec (w i) (1 / 10 : ℝ) f Real.sigmoid (η i) (x i)) - 2)) = 1 := by
    have hrewrite : ∀ i : Fin 3,
        threeParamScoreVec (w i) (1 / 10 : ℝ) f Real.sigmoid (η i) (x i) ⬝ᵥ
          (M⁻¹ *ᵥ threeParamScoreVec (w i) (1 / 10 : ℝ) f Real.sigmoid (η i) (x i)) - 2 =
          threeParamSensitivity w (1 / 10 : ℝ) f Real.sigmoid η x ξ i + 1 := fun i ↦ by
      rw [threeParamSensitivity_apply]; ring
    simp_rw [hrewrite, mul_add, Finset.sum_add_distrib, havg3, zero_add, mul_one,
      ← hξ_supp, ξ.sum_support_eq_one]
  refine ⟨hpart1, ?_⟩
  intro uPaper uTrue
  have hu_eq : uTrue = Real.sqrt ((Real.sigmoid 1 * (1 - Real.sigmoid 1))⁻¹) • uPaper := by
    ext (u | j)
    · simp [uTrue, uPaper, threeParamScoreVec_apply, threeParamRegVec_apply]
    · fin_cases j <;> simp [uTrue, uPaper, threeParamScoreVec_apply, threeParamRegVec_apply]
  have huPaper_ne : uPaper ≠ 0 := fun h0 ↦
    (sub_pos.mpr (Real.sigmoid_lt_one 1)).ne' (congrFun h0 (Sum.inl ()))
  have hq_pos : 0 < uPaper ⬝ᵥ (M⁻¹ *ᵥ uPaper) := by
    simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hM_pd.inv).2 huPaper_ne
  have hw_gt : (1 : ℝ) < (Real.sigmoid 1 * (1 - Real.sigmoid 1))⁻¹ := by
    have hprod_pos : 0 < Real.sigmoid 1 * (1 - Real.sigmoid 1) :=
      mul_pos (Real.sigmoid_pos 1) (sub_pos.mpr (Real.sigmoid_lt_one 1))
    have hprod_le : Real.sigmoid 1 * (1 - Real.sigmoid 1) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (Real.sigmoid 1 - 1 / 2)]
    rw [one_lt_inv₀ hprod_pos]; linarith
  rw [hu_eq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, Real.mul_self_sqrt (inv_nonneg.mpr (mul_pos (Real.sigmoid_pos 1)
      (sub_pos.mpr (Real.sigmoid_lt_one 1))).le)]
  exact lt_mul_of_one_lt_left hq_pos hw_gt

end Papers.arxiv_2209_13191
