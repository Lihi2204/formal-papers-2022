module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Gardini, Fedele Greco, Carlo
   Trivisano, "Design and Structure Dependent Priors for Scale Parameters in Latent Gaussian
   Models", arXiv:2212.09544 (v1), https://arxiv.org/abs/2212.09544, DOI:
   https://doi.org/10.1214/24-BA1454. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2212_09544.DSDMellin

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.BetaEuler
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Design and Structure Dependent (DSD) Prior and Theorem 3.1

Re-exports `DSDIntegralHelpers`, `DSDIntegralEq`, and `DSDMellin`, and formalizes Section 3.2
special cases, sharpness, kernel comparison, and fixed-effect specialization
(`3_Balanced_priors.tex` lines 131–198) of Gardini, Greco, and Trivisano (`arXiv:2212.09544v1`)
under standard Lean axioms.

## Main results

* **Main integral equation & Mellin transform proof of Theorem 3.1 (`\eqref{eq:inteqth}`)**:
  `integral_gammaPDFReal_mul_dsdPDFReal`, `dsdMeasure_bind_gammaMeasure` (via `DSDIntegralEq`),
  `hasMellin_gammaPDFReal`, `hasMellin_dsdPDFReal`,
  `mellin_mellinMulConv_gammaPDFReal_dsdPDFReal` (via `DSDMellin`).
* **Special cases, sharpness, and fixed-effect specialization (`m = 1`)**:
  `dsdPDFReal_eq_b2PDFReal_of_eq`, `dsdMeasure_eq_b2Measure_of_eq`,
  `dsdPDFReal_eq_b2PDFReal_of_p_eq`, `dsdMeasure_eq_b2Measure_of_p_eq`,
  `dsdPDFReal_neg_of_alphaTilde_lt_p`, `map_samplingVariance_const_mul_gaussianReal`,
  `dsdMeasure_fixedEffect`, `fixedEffect_erratum_n_three`,
  `map_mul_samplingVariance_dsdMeasure_fixedEffect`,
  `b2Kernel_mem_Ioo_and_strictMonoOn`, `dsdKernel_mem_Ioo_and_strictMonoOn`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2212_09544

/-! ### 4. Special cases, sharpness, and fixed-effect specialization (`m = 1`, L179–197) -/

private lemma rpow_mul_one_add_div_eq_b2PDFReal
    {A p q s : ℝ} (hA : 0 < A) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    (A ^ q / ProbabilityTheory.beta p q) * s ^ (-q - 1) * (1 + A / s) ^ (-(p + q)) =
      b2PDFReal A p q s := by
  rw [b2PDFReal_def,
    ProbabilityTheory.generalizedBetaPrimePDFReal_of_pos hp hq zero_lt_one hA hs,
    mul_one, Real.rpow_one, one_div, mul_inv, div_eq_mul_inv]
  have hid : 1 + A / s = (A / s) * (1 + s / A) := by field_simp [hs.ne', hA.ne']; ring
  rw [hid, Real.mul_rpow (div_nonneg hA.le hs.le) (by positivity),
    Real.div_rpow hA.le hs.le, Real.div_rpow hs.le hA.le,
    div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hs.le, neg_neg,
    div_eq_mul_inv (s ^ (p - 1)), ← Real.rpow_neg hA.le,
    div_eq_mul_inv _ ((1 + s * A⁻¹) ^ (p + q)), ← Real.rpow_neg (by positivity)]
  have hA_pow : A ^ q * A ^ (-(p + q)) = A⁻¹ * A ^ (-(p - 1)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hA, ← Real.rpow_add hA]; congr 1; ring
  have hs_pow : s ^ (-q - 1) * s ^ (p + q) = s ^ (p - 1) := by
    rw [← Real.rpow_add hs]; congr 1; ring
  calc A ^ q * (ProbabilityTheory.beta p q)⁻¹ * s ^ (-q - 1) *
        (A ^ (-(p + q)) * s ^ (p + q) * (1 + s * A⁻¹) ^ (-(p + q)))
      = (A ^ q * A ^ (-(p + q))) * (ProbabilityTheory.beta p q)⁻¹ *
          (s ^ (-q - 1) * s ^ (p + q)) * (1 + s * A⁻¹) ^ (-(p + q)) := by ring
    _ = (ProbabilityTheory.beta p q)⁻¹ * A⁻¹ * (s ^ (p - 1) * A ^ (-(p - 1))) *
          (1 + s * A⁻¹) ^ (-(p + q)) := by rw [hA_pow, hs_pow]; ring
    _ = _ := by rw [mul_comm (ProbabilityTheory.beta p q)⁻¹ A⁻¹]

/-- **Special case 1 (i.i.d. benchmark, L179)**: when `α̃ = α` and `β̃ = β`, `dsdPDFReal` reduces
identically to the base `B2(b, p, q)` density for all positive `α, β`. -/
theorem dsdPDFReal_eq_b2PDFReal_of_eq
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (b p q s : ℝ) :
    dsdPDFReal α β α β b p q s = b2PDFReal b p q s := by
  by_cases h : 0 < b ∧ 0 < p ∧ 0 < q ∧ 0 < s
  · obtain ⟨hb, hp, hq, hs⟩ := h
    rw [dsdPDFReal_of_pos hα hβ hα hβ hb hp hq hs, dsdNormConst_def,
      mul_div_cancel_right₀ b hβ.ne',
      gaussHypergeomNeg_self_left (q + p) (fun n ↦ by positivity)
        (by linarith [show 0 < b * β / (s * β) by positivity])]
    have hgam :
        (b ^ q / ProbabilityTheory.beta p q *
          (Real.Gamma α / Real.Gamma (q + α)) * (Real.Gamma (q + α) / Real.Gamma α)) =
        b ^ q / ProbabilityTheory.beta p q := by
      field_simp [(Real.Gamma_pos_of_pos hα).ne', (Real.Gamma_pos_of_pos (add_pos hq hα)).ne']
    have hid : 1 - -(b * β / (s * β)) = 1 + b / s := by field_simp [hβ.ne', hs.ne']; ring
    rw [hgam, hid, show -(q + p) = -(p + q) by ring]
    exact rpow_mul_one_add_div_eq_b2PDFReal hb hp hq hs
  · rw [dsdPDFReal_def, ite_eq_right fun h' ↦ h ⟨h'.2.2.2.2.1, h'.2.2.2.2.2.1,
      h'.2.2.2.2.2.2.1, h'.2.2.2.2.2.2.2⟩, b2PDFReal_def]
    by_cases hs : s ≤ 0
    · exact (ProbabilityTheory.generalizedBetaPrimePDFReal_of_nonpos hs p q 1 b).symm
    · exact (ProbabilityTheory.generalizedBetaPrimePDFReal_of_not_pos
        (fun h' ↦ h ⟨h'.2.2.2, h'.1, h'.2.1, lt_of_not_ge hs⟩) s).symm

/-- Distributional form of Special case 1: when `α̃ = α`, `β̃ = β`, and `p ≤ α`, `dsdMeasure`
equals `b2Measure b p q`. -/
theorem dsdMeasure_eq_b2Measure_of_eq
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (b p q : ℝ) (hpα : p ≤ α) :
    dsdMeasure α β α β b p q = b2Measure b p q := by
  by_cases h : 0 < b ∧ 0 < p ∧ 0 < q
  · rw [dsdMeasure_of_pos hα hβ hα hβ h.1 h.2.1 h.2.2 hpα, b2Measure_eq_withDensity]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [dsdPDF_eq_ofReal, b2PDF_eq_ofReal, dsdPDFReal_eq_b2PDFReal_of_eq hα hβ]
  · rw [dsdMeasure_def, ite_eq_right fun h' ↦ h ⟨h'.2.2.2.2.1, h'.2.2.2.2.2.1,
      h'.2.2.2.2.2.2.1⟩, b2Measure_of_not_pos h]

/-- **Special case 2 (`p = α̃`, L179)**: when `p = α̃ > 0`, `dsdPDFReal` reduces to the `B2`
density `B2(b * β̃ / β, α, q)`. -/
theorem dsdPDFReal_eq_b2PDFReal_of_p_eq
    {α β βTilde p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβT : 0 < βTilde) (hp : 0 < p)
    (b q s : ℝ) :
    dsdPDFReal α β p βTilde b p q s = b2PDFReal (b * βTilde / β) α q s := by
  set A : ℝ := b * βTilde / β
  by_cases h : 0 < b ∧ 0 < q ∧ 0 < s
  · obtain ⟨hb, hq, hs⟩ := h
    have hA : 0 < A := by positivity
    have hlt1 : -(b * βTilde / (s * β)) < 1 := by
      linarith [show 0 < b * βTilde / (s * β) by positivity]
    rw [dsdPDFReal_of_pos hα hβ hp hβT hb hp hq hs,
      gaussHypergeomNeg_self_right _ _ hlt1, dsdNormConst_def]
    dsimp only [ProbabilityTheory.beta]
    have hid : 1 - -(b * βTilde / (s * β)) = 1 + A / s := by dsimp only [A]; ring
    have hΓp : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
    have hΓpq : Real.Gamma (p + q) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hp hq)).ne'
    have hnorm :
        (A ^ q / (Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)) *
          (Real.Gamma p / Real.Gamma (q + p)) * (Real.Gamma (q + α) / Real.Gamma α)) =
        A ^ q / (Real.Gamma α * Real.Gamma q / Real.Gamma (α + q)) := by
      rw [show q + p = p + q by ring, show q + α = α + q by ring]; field_simp [hΓp, hΓpq]
    rw [hid, show -(q + α) = -(α + q) by ring, hnorm]
    exact rpow_mul_one_add_div_eq_b2PDFReal hA hα hq hs
  · rw [dsdPDFReal_def, ite_eq_right fun h' ↦ h ⟨h'.2.2.2.2.1, h'.2.2.2.2.2.2.1,
      h'.2.2.2.2.2.2.2⟩, b2PDFReal_def]
    by_cases hs : s ≤ 0
    · exact (ProbabilityTheory.generalizedBetaPrimePDFReal_of_nonpos hs α q 1 A).symm
    · refine (ProbabilityTheory.generalizedBetaPrimePDFReal_of_not_pos (fun h' ↦ h ⟨?_,
        h'.2.1, lt_of_not_ge hs⟩) s).symm
      exact pos_of_mul_pos_left (by simpa [A, mul_div_assoc] using h'.2.2.2)
        (div_nonneg hβT.le hβ.le)

/-- Distributional form of Special case 2: when `p = α̃ > 0`, `dsdMeasure` equals
`b2Measure (b * β̃ / β) α q`. -/
theorem dsdMeasure_eq_b2Measure_of_p_eq
    {α β βTilde p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβT : 0 < βTilde) (hp : 0 < p)
    (b q : ℝ) :
    dsdMeasure α β p βTilde b p q = b2Measure (b * βTilde / β) α q := by
  by_cases h : 0 < b ∧ 0 < q
  · rw [dsdMeasure_of_pos hα hβ hp hβT h.1 hp h.2 le_rfl, b2Measure_eq_withDensity]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [dsdPDF_eq_ofReal, b2PDF_eq_ofReal, dsdPDFReal_eq_b2PDFReal_of_p_eq hα hβ hβT hp]
  · rw [dsdMeasure_def, ite_eq_right fun h' ↦ h ⟨h'.2.2.2.2.1, h'.2.2.2.2.2.2.1⟩,
      b2Measure_of_not_pos fun h' ↦ h ⟨pos_of_mul_pos_left
        (by simpa [mul_div_assoc] using h'.1) (div_nonneg hβT.le hβ.le), h'.2.2⟩]

/-- **Sharpness of `p ≤ α̃` (Theorem 3.1, line 142)**: when `p > α̃`, the DSD density formula
`dsdPDFReal` fails to be nonnegative. At `(α, β, α̃, β̃, b, p, q) = (2, 1, 1, 1, 1, 3, 1)` and
`s = 1 / 3`, `dsdPDFReal` is strictly negative. -/
theorem dsdPDFReal_neg_of_alphaTilde_lt_p :
    dsdPDFReal 2 1 1 1 1 3 1 (1 / 3) < 0 := by
  rw [dsdPDFReal_of_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    gaussHypergeomNeg_of_lt_one _ _ _ (by norm_num), ordinaryHypergeometric_eq_tsum]
  have hpoch3 : (ascPochhammer ℝ 3).eval (-2 : ℝ) = 0 := by simp [ascPochhammer_succ_right]
  have hpoch_ge : ∀ n ≥ 3, (ascPochhammer ℝ n).eval (-2 : ℝ) = 0 := by
    intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero => exact hpoch3
    | succ k ih =>
        rw [← add_assoc, ascPochhammer_succ_right, Polynomial.eval_mul, ih (by omega), zero_mul]
  rw [show (1 + 1 - (1 + 3) : ℝ) = -2 by norm_num]
  have htsum : (∑' n : ℕ,
      (ordinaryHypergeometricCoefficient (1 + 2 : ℝ) (-2 : ℝ) (1 + 1 : ℝ) n) •
        (-(1 * 1 / ((1 / 3 : ℝ) * 1)) / (-(1 * 1 / ((1 / 3 : ℝ) * 1)) - 1)) ^ n) < 0 := by
    rw [tsum_eq_sum (s := Finset.range 3) (fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      simp [ordinaryHypergeometricCoefficient, hpoch_ge n hn])]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      ordinaryHypergeometricCoefficient, ascPochhammer_zero, ascPochhammer_succ_right]
    norm_num
  have hpos1 : 0 < dsdNormConst 2 1 1 1 1 3 1 :=
    dsdNormConst_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hpos2 : 0 < (1 / 3 : ℝ) ^ (-(1 : ℝ) - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hpos3 : 0 < (1 - -(1 * 1 / ((1 / 3 : ℝ) * 1))) ^ (-(1 + 2 : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  exact mul_neg_of_pos_of_neg (mul_pos hpos1 hpos2) (mul_neg_of_pos_of_neg hpos3 htsum)

/-- **Fixed-effect sampling variance law (`m = 1`, L186–192)**: if `ν = β • x` with
`β ~ N(0, σ²)` (`σ² > 0`) and `s_x² = samplingVariance x > 0`, then
`V_ν = samplingVariance (fun i ↦ β * x i)` has law `Gamma(1 / 2, 1 / (2 * σ² * s_x²))`. -/
theorem map_samplingVariance_const_mul_gaussianReal
    {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : 0 < samplingVariance x)
    {σSq : ℝ} (hσ : 0 < σSq) :
    (ProbabilityTheory.gaussianReal 0 σSq.toNNReal).map
        (fun β : ℝ ↦ samplingVariance (fun i ↦ β * x i)) =
      ProbabilityTheory.gammaMeasure (1 / 2) (1 / (2 * σSq * samplingVariance x)) := by
  let c : ℝ := Real.sqrt σSq
  have hgauss : (ProbabilityTheory.gaussianReal 0 1).map (c * ·) =
      ProbabilityTheory.gaussianReal 0 σSq.toNNReal := by
    rw [ProbabilityTheory.gaussianReal_map_const_mul c, mul_zero]
    congr 1; ext; simp [c, Real.sq_sqrt hσ.le, Real.coe_toNNReal σSq hσ.le]
  have hcomp1 : (fun β : ℝ ↦ samplingVariance (fun i ↦ β * x i)) =
      (fun u : ℝ ↦ samplingVariance x * u) ∘ (fun β : ℝ ↦ β ^ 2) := by
    ext β; rw [Function.comp_apply, samplingVariance_const_mul, mul_comm]
  have hcomp2 : (fun β : ℝ ↦ β ^ 2) ∘ (c * ·) =
      (fun u : ℝ ↦ σSq * u) ∘ (fun z : ℝ ↦ z ^ 2) := by
    ext z; simp [c, mul_pow, Real.sq_sqrt hσ.le]
  rw [hcomp1, ← Measure.map_map (measurable_const_mul _) (measurable_id'.pow_const 2),
    ← hgauss, Measure.map_map (measurable_id'.pow_const 2) (measurable_const_mul c),
    hcomp2, ← Measure.map_map (measurable_const_mul σSq) (measurable_id'.pow_const 2),
    TauCeti.Probability.gaussianReal_map_sq,
    TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure zero_lt_one,
    TauCeti.Probability.gammaMeasure_map_const_mul hσ,
    TauCeti.Probability.gammaMeasure_map_const_mul hx]
  congr 1; ring

/-- **Fixed-effect DSD prior (`m = 1`, L193–196)**: setting `α = β = (n - 1) / 2`,
`α̃ = 1 / 2`, `β̃ = (2 * s_x²)⁻¹`, and `p = 1 / 2` yields
`σ² ~ B2(b / ((n - 1) * s_x²), (n - 1) / 2, q)` (correcting the omitted `(n - 1)` denominator in
`3_Balanced_priors.tex` line 195). -/
theorem dsdMeasure_fixedEffect
    {n sxSq b q : ℝ} (hn : 2 ≤ n) (hsx : 0 < sxSq) (hb : 0 < b) :
    dsdMeasure ((n - 1) / 2) ((n - 1) / 2) (1 / 2) (2 * sxSq)⁻¹ b (1 / 2) q =
      b2Measure (b / ((n - 1) * sxSq)) ((n - 1) / 2) q := by
  rw [dsdMeasure_eq_b2Measure_of_p_eq (by linarith) (by linarith) (by positivity) (by norm_num)]
  congr 1; field_simp [show n - 1 ≠ 0 by linarith, hsx.ne']

/-- **Erratum witness for `3_Balanced_priors.tex` line 195**: at `n = 3, s_x² = 1, b = 1, q = 2`,
the fixed-effect DSD prior `B2(1 / 2, 1, 2)` differs from the printed `B2(1, 1, 2)`. -/
theorem fixedEffect_erratum_n_three :
    dsdMeasure ((3 - 1) / 2) ((3 - 1) / 2) (1 / 2) (2 * (1 : ℝ))⁻¹ 1 (1 / 2) 2 ≠
      b2Measure (1 / (1 : ℝ)) ((3 - 1) / 2) 2 := by
  rw [dsdMeasure_fixedEffect (by norm_num) zero_lt_one zero_lt_one]
  intro heq
  rw [show (1 / ((3 - 1) * (1 : ℝ))) = 1 / 2 by norm_num,
    show (3 - 1 : ℝ) / 2 = 1 by norm_num, show (1 / (1 : ℝ)) = 1 by norm_num] at heq
  have hmean := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) heq
  rw [b2Measure_def, b2Measure_def,
    ProbabilityTheory.integral_id_generalizedBetaPrimeMeasure_eq_Gamma
      zero_lt_one zero_lt_one (by norm_num) (by norm_num),
    ProbabilityTheory.integral_id_generalizedBetaPrimeMeasure_eq_Gamma
      zero_lt_one zero_lt_one zero_lt_one (by norm_num)] at hmean
  norm_num at hmean

/-- **Standardized fixed-effect invariance (L197)**: pushing forward the fixed-effect DSD prior
for `σ²` along `σ² ↦ s_x² * σ²` yields `B2(b / (n - 1), (n - 1) / 2, q)`, independent of the
covariate scale `s_x²`. -/
theorem map_mul_samplingVariance_dsdMeasure_fixedEffect
    {n sxSq b q : ℝ} (hn : 2 ≤ n) (hsx : 0 < sxSq) (hb : 0 < b) :
    (dsdMeasure ((n - 1) / 2) ((n - 1) / 2) (1 / 2) (2 * sxSq)⁻¹ b (1 / 2) q).map
        (sxSq * ·) =
      b2Measure (b / (n - 1)) ((n - 1) / 2) q := by
  rw [dsdMeasure_fixedEffect hn hsx hb, b2Measure_def, b2Measure_def,
    ProbabilityTheory.map_mul_generalizedBetaPrimeMeasure hsx]
  congr 1; field_simp [show n - 1 ≠ 0 by linarith, hsx.ne']

/-- **Kernel comparison (Section 3.2, line 178) — B2 kernel**: for `b, p, q > 0`, the kernel
factor `(1 + b / s) ^ (-p - q)` lies in `(0, 1)` for every `s > 0` and is strictly increasing
in `s` on `(0, ∞)`. -/
theorem b2Kernel_mem_Ioo_and_strictMonoOn {b p q : ℝ} (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) :
    (∀ s ∈ Ioi (0 : ℝ), (1 + b / s) ^ (-p - q) ∈ Ioo 0 1) ∧
      StrictMonoOn (fun s : ℝ ↦ (1 + b / s) ^ (-p - q)) (Ioi 0) := by
  have hpq : -p - q < 0 := by linarith
  refine ⟨fun s (hs : 0 < s) ↦ ?_, fun s₁ (hs₁ : 0 < s₁) s₂ (hs₂ : 0 < s₂) hs12 ↦ ?_⟩
  · have h1bs : 1 < 1 + b / s := lt_add_of_pos_right 1 (div_pos hb hs)
    exact ⟨Real.rpow_pos_of_pos (zero_lt_one.trans h1bs) _,
      Real.rpow_lt_one_of_one_lt_of_neg h1bs hpq⟩
  · have h1bs₂ : 0 < 1 + b / s₂ := by positivity
    have hlt : 1 + b / s₂ < 1 + b / s₁ := by gcongr
    exact Real.rpow_lt_rpow_of_neg h1bs₂ hlt hpq

/-- **Kernel comparison (Section 3.2, line 178) — DSD kernel**: for `α, β, α̃, β̃, b, p, q > 0`
with `p ≤ α̃`, the hypergeometric kernel factor
`₂F₁(q + α, q + p; q + α̃; -(b * β̃ / (s * β)))` lies in `(0, 1)` for every `s > 0` and is
strictly increasing in `s` on `(0, ∞)`. -/
theorem dsdKernel_mem_Ioo_and_strictMonoOn
    {α β αTilde βTilde b p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαT : 0 < αTilde)
    (hβT : 0 < βTilde) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hpαT : p ≤ αTilde) :
    (∀ s ∈ Ioi (0 : ℝ),
        gaussHypergeomNeg (q + α) (q + p) (q + αTilde) (-(b * βTilde / (s * β))) ∈ Ioo 0 1) ∧
      StrictMonoOn
        (fun s : ℝ ↦ gaussHypergeomNeg (q + α) (q + p) (q + αTilde) (-(b * βTilde / (s * β))))
        (Ioi 0) := by
  set A : ℝ := b * βTilde / β
  have hA : 0 < A := by positivity
  have harg : ∀ s : ℝ, -(b * βTilde / (s * β)) = -(A / s) := fun s ↦ by dsimp [A]; ring
  simp_rw [harg]
  rcases hpαT.eq_or_lt with rfl | hpαT_lt
  · have heq : EqOn (fun s : ℝ ↦ (1 + A / s) ^ (-q - α))
        (fun s : ℝ ↦ gaussHypergeomNeg (q + α) (q + p) (q + p) (-(A / s))) (Ioi 0) := by
      intro s (hs : 0 < s)
      dsimp only
      have hlt1 : -(A / s) < 1 := by linarith [div_pos hA hs]
      rw [gaussHypergeomNeg_self_right _ _ hlt1, sub_neg_eq_add]
      congr 1; ring
    obtain ⟨hmem, hmono⟩ := b2Kernel_mem_Ioo_and_strictMonoOn hA hq hα
    exact ⟨fun s hs ↦ by simpa only [← heq hs] using hmem s hs, hmono.congr heq⟩
  · have hqp : 0 < q + p := add_pos hq hp
    have hqα : 0 < q + α := add_pos hq hα
    have hdiff : (q + αTilde) - (q + p) = αTilde - p := by ring
    have hαTp : 0 < αTilde - p := sub_pos.mpr hpαT_lt
    have hqαT : (q + p) + (αTilde - p) = q + αTilde := by ring
    have hnorm : Real.Gamma (q + αTilde) / (Real.Gamma (q + p) * Real.Gamma (αTilde - p)) =
        (ProbabilityTheory.beta (q + p) (αTilde - p))⁻¹ := by
      rw [ProbabilityTheory.beta_eq_betaIntegralReal (q + p) (αTilde - p) hqp hαTp,
        Complex.betaIntegral_eq_Gamma_mul_div ((q + p : ℝ) : ℂ) ((αTilde - p : ℝ) : ℂ)
          (by simp [hqp]) (by simp [hαTp]),
        ← Complex.ofReal_add, hqαT, Complex.Gamma_ofReal (q + p),
        Complex.Gamma_ofReal (αTilde - p), Complex.Gamma_ofReal (q + αTilde),
        ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re, inv_div]
    have heul : ∀ s ∈ Ioi (0 : ℝ),
        gaussHypergeomNeg (q + α) (q + p) (q + αTilde) (-(A / s)) =
          (ProbabilityTheory.beta (q + p) (αTilde - p))⁻¹ *
            ∫ t in (0 : ℝ)..1,
              t ^ (q + p - 1) * (1 - t) ^ (αTilde - p - 1) * (1 + t * (A / s)) ^ (-(q + α)) := by
      intro s (hs : 0 < s)
      rw [gaussHypergeomNeg_eq_euler_integral (q + α) hqp (by linarith)
        (by linarith [div_pos hA hs]), hdiff, hnorm]
      refine congrArg (_ * ·) (intervalIntegral.integral_congr fun t _ ↦ ?_)
      rw [mul_neg, sub_neg_eq_add]
    have hint_beta :
        IntervalIntegrable (fun t : ℝ ↦ t ^ (q + p - 1) * (1 - t) ^ (αTilde - p - 1)) volume 0 1 :=
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hqp hαTp ⟨le_rfl, zero_le_one⟩
        ⟨zero_le_one, le_rfl⟩
    have hcont_fac : ∀ s : ℝ, 0 < s →
        ContinuousOn (fun t : ℝ ↦ (1 + t * (A / s)) ^ (-(q + α))) (uIcc 0 1) := by
      intro s hs t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hpos : 0 < 1 + t * (A / s) := by nlinarith [ht.1, ht.2, div_pos hA hs]
      exact ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).rpow_const
        (Or.inl hpos.ne')).continuousWithinAt
    have hβ_pos : 0 < ProbabilityTheory.beta (q + p) (αTilde - p) :=
      ProbabilityTheory.beta_pos hqp hαTp
    refine ⟨fun s (hs : 0 < s) ↦ ?_, fun s₁ (hs₁ : 0 < s₁) s₂ (hs₂ : 0 < s₂) hs12 ↦ ?_⟩
    · refine ⟨gaussHypergeomNeg_pos_of_lt (q + α) hqp (by linarith)
        (by linarith [div_pos hA hs]), ?_⟩
      rw [heul s hs, inv_mul_lt_iff₀ hβ_pos, mul_one,
        ← TauCeti.integral_rpow_mul_one_sub_rpow hqp hαTp]
      refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
        zero_le_one (hint_beta.mul_continuousOn (hcont_fac s hs)) hint_beta ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t (ht : t ∈ Ioc 0 1)
        have h1 : 1 ≤ 1 + t * (A / s) :=
          le_add_of_nonneg_right (mul_nonneg ht.1.le (div_pos hA hs).le)
        have hpow : (1 + t * (A / s)) ^ (-(q + α)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
        have hnonneg : 0 ≤ t ^ (q + p - 1) * (1 - t) ^ (αTilde - p - 1) :=
          mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hnonneg
      · have hsub : Ioo (0 : ℝ) 1 ⊆
            {t | t ^ (q + p - 1) * (1 - t) ^ (αTilde - p - 1) * (1 + t * (A / s)) ^ (-(q + α)) <
              t ^ (q + p - 1) * (1 - t) ^ (αTilde - p - 1)} := by
          intro t (ht : t ∈ Ioo 0 1)
          have h1 : 1 < 1 + t * (A / s) := lt_add_of_pos_right 1 (mul_pos ht.1 (div_pos hA hs))
          have hpow : (1 + t * (A / s)) ^ (-(q + α)) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)
          have hpos : 0 < t ^ (q + p - 1) * (1 - t) ^ (αTilde - p - 1) :=
            mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)
          change t ^ (q + p - 1) * (1 - t) ^ (αTilde - p - 1) * (1 + t * (A / s)) ^ (-(q + α)) <
            t ^ (q + p - 1) * (1 - t) ^ (αTilde - p - 1)
          simpa only [mul_one] using mul_lt_mul_of_pos_left hpow hpos
        intro hzero
        have hIoo_zero : volume.restrict (Ioc (0 : ℝ) 1) (Ioo (0 : ℝ) 1) = 0 :=
          le_antisymm ((measure_mono hsub).trans hzero.le) bot_le
        rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioc_self,
          Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at hIoo_zero
        exact one_ne_zero hIoo_zero
    · dsimp only
      rw [heul s₁ hs₁, heul s₂ hs₂]
      refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hβ_pos)
      refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
        zero_le_one (hint_beta.mul_continuousOn (hcont_fac s₁ hs₁))
        (hint_beta.mul_continuousOn (hcont_fac s₂ hs₂)) ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t (ht : t ∈ Ioc 0 1)
        have ht0 : 0 ≤ t := ht.1.le
        have hpos2 : 0 < 1 + t * (A / s₂) := by positivity
        have hle : 1 + t * (A / s₂) ≤ 1 + t * (A / s₁) := by gcongr
        have hpow : (1 + t * (A / s₁)) ^ (-(q + α)) ≤ (1 + t * (A / s₂)) ^ (-(q + α)) :=
          Real.rpow_le_rpow_of_nonpos hpos2 hle (by linarith)
        have hnonneg : 0 ≤ t ^ (q + p - 1) * (1 - t) ^ (αTilde - p - 1) :=
          mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
        exact mul_le_mul_of_nonneg_left hpow hnonneg
      · have hsub : Ioo (0 : ℝ) 1 ⊆
            {t | t ^ (q + p - 1) * (1 - t) ^ (αTilde - p - 1) *
                (1 + t * (A / s₁)) ^ (-(q + α)) <
              t ^ (q + p - 1) * (1 - t) ^ (αTilde - p - 1) *
                (1 + t * (A / s₂)) ^ (-(q + α))} := by
          intro t (ht : t ∈ Ioo 0 1)
          have ht0 : 0 < t := ht.1
          have hpos2 : 0 < 1 + t * (A / s₂) := by positivity
          have hlt : 1 + t * (A / s₂) < 1 + t * (A / s₁) := by gcongr
          have hpow : (1 + t * (A / s₁)) ^ (-(q + α)) < (1 + t * (A / s₂)) ^ (-(q + α)) :=
            Real.rpow_lt_rpow_of_neg hpos2 hlt (by linarith)
          have hpos : 0 < t ^ (q + p - 1) * (1 - t) ^ (αTilde - p - 1) :=
            mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)
          exact mul_lt_mul_of_pos_left hpow hpos
        intro hzero
        have hIoo_zero : volume.restrict (Ioc (0 : ℝ) 1) (Ioo (0 : ℝ) 1) = 0 :=
          le_antisymm ((measure_mono hsub).trans hzero.le) bot_le
        rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioc_self,
          Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at hIoo_zero
        exact one_ne_zero hIoo_zero

end Papers.arxiv_2212_09544
