module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Cole Thierrin, Fady Alajaji, Tamás
   Linder, "R\'{e}nyi Cross-Entropy Measures for Common Distributions and Processes with
   Memory", arXiv:2208.06983 (v1), https://arxiv.org/abs/2208.06983v1, DOI:
   https://doi.org/10.3390/e24101417. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06983.GammaChiFamilies
public import Papers.arxiv_2208_06983.GaussianFamilies
public import Papers.arxiv_2208_06983.ExtremeScaleFamilies
public import Papers.arxiv_2208_06983.GaussianProcesses

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Verified Counterexamples to Source Formula Errata

Formal, compiling counterexamples on canonical carriers under all standing and explicit assumptions
of Thierrin, Alajaji, and Linder (`arXiv:2208.06983v1`), proving that the printed expressions in
Appendix A, Table 1, Table 2,
and Table 3 disagree with the corresponding true mathematical quantities,
together with a divergence witness for an omitted Table 2 convergence hypothesis.

## Source correspondence

- `conference_101719.tex`, Section 3, Section 4, and Appendix A.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped Matrix NNReal RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2208_06983

section Helpers

private lemma gamma_three : Real.Gamma 3 = 2 := by
  rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero, Real.Gamma_two]
  norm_num

private lemma gamma_four : Real.Gamma 4 = 6 := by
  rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), gamma_three]
  norm_num

private lemma gamma_five : Real.Gamma 5 = 24 := by
  rw [show (5 : ℝ) = 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num), gamma_four]
  norm_num

private lemma beta_val_two_two : ProbabilityTheory.beta 2 2 = 1 / 6 := by
  rw [ProbabilityTheory.beta, show (2 : ℝ) + 2 = 4 by norm_num, Real.Gamma_two, gamma_four]
  norm_num

private lemma beta_val_two_one : ProbabilityTheory.beta 2 1 = 1 / 2 := by
  rw [ProbabilityTheory.beta, show (2 : ℝ) + 1 = 3 by norm_num, Real.Gamma_two, Real.Gamma_one,
    gamma_three]
  norm_num

private lemma beta_val_three_two : ProbabilityTheory.beta 3 2 = 1 / 12 := by
  rw [ProbabilityTheory.beta, show (3 : ℝ) + 2 = 5 by norm_num, Real.Gamma_two, gamma_three,
    gamma_five]
  norm_num

private lemma gamma_three_halves' : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
  rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

private lemma gamma_five_halves : Real.Gamma (5 / 2) = 3 * Real.sqrt Real.pi / 4 := by
  rw [show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_three_halves']
  ring

private lemma gamma_three_quarters_le : Real.Gamma (3 / 4) ≤ 4 / 3 := by
  have hconv := Real.convexOn_Gamma.2
    (show (1 : ℝ) ∈ Ioi 0 by norm_num) (show (2 : ℝ) ∈ Ioi 0 by norm_num)
    (show (0 : ℝ) ≤ 1 / 4 by norm_num) (show (0 : ℝ) ≤ 3 / 4 by norm_num) (by norm_num)
  have h74 : (1 / 4 : ℝ) • (1 : ℝ) + (3 / 4 : ℝ) • (2 : ℝ) = 7 / 4 := by norm_num
  rw [h74, smul_eq_mul, smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at hconv
  have hstep : Real.Gamma (7 / 4) = 3 / 4 * Real.Gamma (3 / 4) := by
    rw [show (7 : ℝ) / 4 = 3 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  linarith

private lemma gamma_one_quarter_gt_three : 3 < Real.Gamma (1 / 4) := by
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 4)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, mul_one_div, Real.sin_pi_div_four] at href
  have hprod : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2 := by
    rw [href]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hs2]
    rw [Real.sq_sqrt zero_le_two]
  have hs2_gt : (14 / 10 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hpi_gt : (3 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d2
  have h4_lt : 4 < Real.Gamma (1 / 4) * Real.Gamma (3 / 4) := by
    rw [hprod]
    nlinarith
  have hG34_pos : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hG14_pos : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  nlinarith [gamma_three_quarters_le]

private lemma integral_betaPDFReal_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x : ℝ, betaPDFReal a b x = 1 := by
  have hnn : ∀ x : ℝ, 0 ≤ betaPDFReal a b x := fun x ↦ by
    by_cases hx : 0 < x ∧ x < 1
    · exact (betaPDFReal_pos hx.1 hx.2 ha hb).le
    · simp [betaPDFReal, hx]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
    (stronglyMeasurable_betaPDFReal a b).aestronglyMeasurable]
  change ENNReal.toReal (∫⁻ x : ℝ, betaPDF a b x) = 1
  rw [lintegral_betaPDF_eq_one ha hb, ENNReal.toReal_one]

private lemma smul_one_toEuclideanLin_fin_two (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin v = c • v := by
  apply PiLp.ext
  intro i
  rw [map_smul, LinearMap.smul_apply]
  change c * (Matrix.toLpLin 2 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) v i) = c * v i
  rw [Matrix.toLpLin_one]
  rfl

end Helpers

section AppendixAErrata

/-- **Appendix A Beta PDF typo** (`\label{app-b}`, Row 1): the printed formula omits the reciprocal
on `B(a, b)`, so at `a = 2, b = 2` its integral over `(0, 1)` is `1 / 36 ≠ 1`, whereas the
canonical normalized density `betaPDFReal 2 2` integrates to `1`. -/
theorem betaPDF_appA_erratum :
    (∫ x : ℝ, betaPDFReal 2 2 x = 1) ∧
      ∫ x in Ioo (0 : ℝ) 1,
        ProbabilityTheory.beta 2 2 * x ^ ((2 : ℝ) - 1) * (1 - x) ^ ((2 : ℝ) - 1) = 1 / 36 ∧
      (1 / 36 : ℝ) ≠ 1 := by
  have h1 : ∫ x : ℝ, betaPDFReal 2 2 x = 1 :=
    integral_betaPDFReal_eq_one zero_lt_two zero_lt_two
  have hind : (Ioo (0 : ℝ) 1).indicator (betaPDFReal 2 2) = betaPDFReal 2 2 := funext fun x ↦ by
    by_cases hx : 0 < x ∧ x < 1
    · simp [hx]
    · simp [betaPDFReal, hx]
  have hIoo : ∫ x in Ioo (0 : ℝ) 1, betaPDFReal 2 2 x = 1 := by
    rw [← integral_indicator measurableSet_Ioo, hind, h1]
  have hcongr : Set.EqOn (betaPDFReal 2 2)
      (fun x : ℝ ↦ (1 / ProbabilityTheory.beta 2 2) *
        (x ^ ((2 : ℝ) - 1) * (1 - x) ^ ((2 : ℝ) - 1))) (Ioo 0 1) := by
    intro x hx
    rw [mem_Ioo] at hx
    rw [betaPDFReal, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    one_div_mul_eq_div, div_eq_one_iff_eq (beta_pos zero_lt_two zero_lt_two).ne'] at hIoo
  have hpaper :
      (∫ x in Ioo (0 : ℝ) 1,
          ProbabilityTheory.beta 2 2 * x ^ ((2 : ℝ) - 1) * (1 - x) ^ ((2 : ℝ) - 1)) =
        1 / 36 := by
    have hmul :
        (fun x : ℝ ↦
            ProbabilityTheory.beta 2 2 * x ^ ((2 : ℝ) - 1) * (1 - x) ^ ((2 : ℝ) - 1)) =
          fun x : ℝ ↦
            ProbabilityTheory.beta 2 2 * (x ^ ((2 : ℝ) - 1) * (1 - x) ^ ((2 : ℝ) - 1)) := by
      ext x; ring
    rw [hmul, integral_const_mul, hIoo, beta_val_two_two]
    norm_num
  exact ⟨h1, hpaper, by norm_num⟩

/-- **Appendix A Gamma PDF typo** (`\label{app-b}`, Row 6): prints `e^{-k/θ}` instead of
`e^{-x/θ}`, producing the constant function `e^{-1}` on `(0, ∞)` at `k = 1, θ = 1`, which is not
integrable on `Ioi 0` (whereas `gammaPDFReal 1 1⁻¹` integrates to `1`). -/
theorem gammaPDF_appA_erratum :
    (∫ x : ℝ, gammaPDFReal 1 1⁻¹ x = 1) ∧
      ¬ IntegrableOn (fun _ : ℝ ↦ Real.exp (-1)) (Ioi 0) := by
  have hint : ∫ x : ℝ, gammaPDFReal 1 1⁻¹ x = 1 := by
    have hnn : ∀ x : ℝ, 0 ≤ gammaPDFReal 1 1⁻¹ x :=
      gammaPDFReal_nonneg zero_lt_one (inv_pos.mpr zero_lt_one)
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
      (stronglyMeasurable_gammaPDFReal 1 1⁻¹).aestronglyMeasurable]
    change ENNReal.toReal (∫⁻ x : ℝ, gammaPDF 1 1⁻¹ x) = 1
    rw [inv_one, lintegral_gammaPDF_eq_one zero_lt_one one_pos, ENNReal.toReal_one]
  refine ⟨hint, fun h ↦ ?_⟩
  have hfin := integrable_const_iff.mp h
  rcases hfin with h0 | hfin
  · exact (Real.exp_pos (-1)).ne' h0
  · have htop : (volume.restrict (Ioi (0 : ℝ))) univ ≠ ⊤ := hfin.measure_univ_lt_top.ne
    simp [Real.volume_Ioi] at htop

/-- **Appendix A Multivariate Gaussian parameter typo** (`\label{app-b}`, Row 8): prints
`Σ^2 ≻ 0` instead of `Σ ≻ 0`, which is satisfied by `S = -(1 : Matrix (Fin 2) (Fin 2) ℝ)` even
though `S` is not positive definite. -/
theorem multivariateGaussian_appA_erratum :
    let S : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    (S ^ 2).PosDef ∧ ¬ S.PosDef := by
  intro S
  refine ⟨by simp [S, Matrix.PosDef.one], fun hpd ↦ ?_⟩
  have hx0 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hpos := hpd.dotProduct_mulVec_pos hx0
  simp only [S, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two] at hpos
  norm_num at hpos

/-- **Appendix A Maxwell–Boltzmann PDF normalization typo** (`\label{app-b}`, Row 12): prints
`2 x² / √(π σ⁶) exp(-x² / (2 σ²))`, which at `σ = 1` integrates to `√2 ≠ 1`, missing the factor
`1 / √2` relative to the normalized Maxwell–Boltzmann density `chiPDFReal 3 σ`. -/
theorem maxwellBoltzmannPDF_appA_erratum :
    (∫ x : ℝ, chiPDFReal 3 1 x = 1) ∧
      (∫ x in Ioi (0 : ℝ), (2 * x ^ 2 / Real.sqrt Real.pi) * Real.exp (-x ^ 2 / 2) =
        Real.sqrt 2) ∧
      Real.sqrt 2 ≠ 1 := by
  have h1 : ∫ x : ℝ, chiPDFReal 3 1 x = 1 := by
    have : IsProbabilityMeasure (chiMeasure 3 1) :=
      isProbabilityMeasure_chiMeasure (by norm_num) zero_lt_one
    have hwd := integral_withDensity_ofReal (μ := (volume : Measure ℝ))
      (measurable_chiPDFReal 3 1).aemeasurable
      (Eventually.of_forall (chiPDFReal_nonneg 3 1)) (fun _ : ℝ ↦ (1 : ℝ))
    have hdens :
        chiMeasure 3 1 = volume.withDensity (fun x ↦ ENNReal.ofReal (chiPDFReal 3 1 x)) := by
      rw [chiMeasure_eq_withDensity (by norm_num)]
      congr 1
      exact funext (chiPDF_eq_ofReal 3 1)
    rw [← hdens, integral_const, probReal_univ, smul_eq_mul, mul_one] at hwd
    simpa using hwd.symm
  have hind : (Ioi (0 : ℝ)).indicator (chiPDFReal 3 1) = chiPDFReal 3 1 := funext fun x ↦ by
    by_cases hx : 0 < x
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx, chiPDFReal_of_nonpos (not_lt.mp hx)]
  have hIoi : ∫ x in Ioi (0 : ℝ), chiPDFReal 3 1 x = 1 := by
    rw [← integral_indicator measurableSet_Ioi, hind, h1]
  have hcongr : Set.EqOn
      (fun x : ℝ ↦ (2 * x ^ 2 / Real.sqrt Real.pi) * Real.exp (-x ^ 2 / 2))
      (fun x : ℝ ↦ Real.sqrt 2 * chiPDFReal 3 1 x) (Ioi 0) := by
    intro x hx
    rw [mem_Ioi] at hx
    dsimp only
    rw [maxwellBoltzmannPDFReal_eq zero_lt_one hx, Real.sqrt_div zero_le_two]
    calc (2 * x ^ 2 / Real.sqrt Real.pi) * Real.exp (-x ^ 2 / 2)
        = (Real.sqrt 2 * Real.sqrt 2 / Real.sqrt Real.pi) * (x ^ 2 / 1 ^ 3) *
            Real.exp (-x ^ 2 / (2 * 1 ^ 2)) := by
          rw [Real.mul_self_sqrt zero_le_two]
          simp only [one_pow, mul_one]
          ring
      _ = Real.sqrt 2 *
            (Real.sqrt 2 / Real.sqrt Real.pi * (x ^ 2 / 1 ^ 3) *
              Real.exp (-x ^ 2 / (2 * 1 ^ 2))) := by ring
  have hneq : Real.sqrt 2 ≠ 1 := fun h ↦ by
    have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt zero_le_two] at hsq
    norm_num at hsq
  refine ⟨h1, ?_, hneq⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hIoi, mul_one]

/-- **Appendix A Pareto PDF exponent typo** (`\label{app-b}`, Row 11): prints `a m^a x^{-(1+m)}`
instead of `a m^a x^{-(1+a)}`, which at `m = 2, a = 1` integrates over `(2, ∞)` to `1 / 4 ≠ 1`,
whereas `paretoPDFReal 2 1` integrates to `1`. -/
theorem paretoPDF_appA_erratum :
    (∫ x : ℝ, paretoPDFReal 2 1 x = 1) ∧
      (∫ x in Ioi (2 : ℝ), (1 : ℝ) * (2 : ℝ) ^ (1 : ℝ) * x ^ (-((1 : ℝ) + 2)) = 1 / 4) ∧
      (1 / 4 : ℝ) ≠ 1 := by
  have hnn : ∀ x : ℝ, 0 ≤ paretoPDFReal 2 1 x := fun x ↦ by
    by_cases hx : 2 ≤ x
    · simp only [paretoPDFReal, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
      positivity
    · simp [paretoPDFReal, hx]
  have h1 : ∫ x : ℝ, paretoPDFReal 2 1 x = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
      (stronglyMeasurable_paretoPDFReal 2 1).aestronglyMeasurable]
    change ENNReal.toReal (∫⁻ x : ℝ, paretoPDF 2 1 x) = 1
    rw [lintegral_paretoPDF_eq_one zero_lt_two zero_lt_one, ENNReal.toReal_one]
  have hint := integral_Ioi_rpow_of_lt (a := (-3 : ℝ)) (c := (2 : ℝ)) (by norm_num) zero_lt_two
  have hpaper :
      (∫ x in Ioi (2 : ℝ), (1 : ℝ) * (2 : ℝ) ^ (1 : ℝ) * x ^ (-((1 : ℝ) + 2))) = 1 / 4 := by
    rw [integral_const_mul, show -((1 : ℝ) + 2) = -3 by norm_num, hint]
    norm_num [Real.rpow_neg zero_le_two]
  exact ⟨h1, hpaper, by norm_num⟩

/-- **Appendix A Laplace scale condition ambiguity** (`\label{app-b}`, Row 14): prints `b² > 0`
instead of `b > 0`, which is satisfied by negative values such as `b = -1`, making the printed
density `(2 b)⁻¹ exp(-|x| / b)` strictly negative everywhere and non-integrable on `ℝ`. -/
theorem laplace_appA_neg_scale_counterexample :
    (0 : ℝ) < (-1 : ℝ) ^ 2 ∧ ¬ (0 : ℝ) < (-1 : ℝ) ∧
      (∀ x : ℝ, (2 * (-1 : ℝ))⁻¹ * Real.exp (-|x| / (-1)) < 0) ∧
      ¬ Integrable (fun x : ℝ ↦ (2 * (-1 : ℝ))⁻¹ * Real.exp (-|x| / (-1))) := by
  refine ⟨by norm_num, by norm_num, fun x ↦ ?_, fun hint ↦ ?_⟩
  · have hexp : 0 < Real.exp (-|x| / (-1)) := Real.exp_pos _
    linarith
  · have hint_Ioi : IntegrableOn (fun x : ℝ ↦ (2 * (-1 : ℝ))⁻¹ * Real.exp (-|x| / (-1)))
        (Ioi (0 : ℝ)) := hint.integrableOn
    have hdom : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Ioi (0 : ℝ)) := by
      refine hint_Ioi.norm.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [mem_Ioi] at hx
      have hexp : 1 ≤ Real.exp (-|x| / (-1)) := by
        rw [Real.one_le_exp_iff, abs_of_pos hx]
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.norm_eq_abs,
        abs_mul, abs_of_neg (by norm_num : (2 * (-1 : ℝ))⁻¹ < 0),
        abs_of_pos (Real.exp_pos _)]
      linarith
    have hfin := integrable_const_iff.mp hdom
    rcases hfin with h0 | hfin
    · norm_num at h0
    · have htop : (volume.restrict (Ioi (0 : ℝ))) univ ≠ ⊤ := hfin.measure_univ_lt_top.ne
      simp [Real.volume_Ioi] at htop

end AppendixAErrata

section Table1Errata

/-- **Table 1 Beta erratum** (`\label{RenDivTable}`, Row 1): prints `(α - 1)⁻¹` instead of
`(1 - α)⁻¹`, giving `-2 ln 6 ≠ 0` at `α = 2, a₁ = 2, b₁ = 1, a₂ = 2, b₂ = 2`. -/
theorem beta_table1_erratum :
    let α : ℝ := 2
    let a₁ : ℝ := 2
    let b₁ : ℝ := 1
    let a₂ : ℝ := 2
    let b₂ : ℝ := 2
    let a_h := a₁ + (α - 1) * (a₂ - 1)
    let b_h := b₁ + (α - 1) * (b₂ - 1)
    diffRenyiCrossEntropy α (betaPDFReal a₁ b₁) (betaPDFReal a₂ b₂) = 0 ∧
      diffRenyiCrossEntropy α (betaPDFReal a₁ b₁) (betaPDFReal a₂ b₂) ≠
        Real.log (ProbabilityTheory.beta a₂ b₂) +
          (α - 1)⁻¹ * Real.log (ProbabilityTheory.beta a_h b_h / ProbabilityTheory.beta a₁ b₁) := by
  intro α a₁ b₁ a₂ b₂ a_h b_h
  have htrue := beta_diffRenyiCrossEntropy (α := 2) (a₁ := 2) (b₁ := 1) (a₂ := 2) (b₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have ha : a_h = 3 := by dsimp [a_h, α, a₁, a₂]; norm_num
  have hb : b_h = 2 := by dsimp [b_h, α, b₁, b₂]; norm_num
  have hl16 : Real.log (1 / 6 : ℝ) = -Real.log 6 := by rw [one_div, Real.log_inv]
  have hval : diffRenyiCrossEntropy α (betaPDFReal a₁ b₁) (betaPDFReal a₂ b₂) = 0 := by
    dsimp only [α, a₁, b₁, a₂, b₂]
    rw [htrue, show (2 + (2 - 1) * (2 - 1) : ℝ) = 3 by norm_num,
      show (1 + (2 - 1) * (2 - 1) : ℝ) = 2 by norm_num,
      beta_val_two_two, beta_val_three_two, beta_val_two_one]
    norm_num [Real.log_div, Real.log_inv]
  have hpaper :
      Real.log (ProbabilityTheory.beta a₂ b₂) +
          (α - 1)⁻¹ * Real.log (ProbabilityTheory.beta a_h b_h / ProbabilityTheory.beta a₁ b₁) =
        -2 * Real.log 6 := by
    rw [ha, hb]
    dsimp only [α, a₁, b₁, a₂, b₂]
    rw [beta_val_two_two, beta_val_three_two, beta_val_two_one]
    norm_num
    rw [hl16]
    ring
  refine ⟨hval, ?_⟩
  rw [hval, hpaper]
  have hl6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  linarith

/-- **Table 1 Chi (scaled) erratum** (`\label{RenDivTable}`, Row 2): prints `(α - 1)⁻¹` instead of
`(1 - α)⁻¹`, differing by `ln(3 / 2) ≠ 0` at `α = 3, k₁ = 2, σ₁ = 1, k₂ = 3, σ₂ = 1`. -/
theorem chi_table1_erratum :
    let α : ℝ := 3
    let k₁ : ℝ := 2
    let σ₁ : ℝ := 1
    let k₂ : ℝ := 3
    let σ₂ : ℝ := 1
    let σhSq := σ₁ ^ (-2 : ℝ) + (α - 1) * σ₂ ^ (-2 : ℝ)
    let k_h := k₁ + (α - 1) * (k₂ - 1)
    diffRenyiCrossEntropy α (chiPDFReal k₁ σ₁) (chiPDFReal k₂ σ₂) ≠
      (k₂ * Real.log (σ₂ ^ 2 * σhSq) - Real.log (2 * σhSq)) / 2 + Real.log (Real.Gamma (k₂ / 2)) +
        (α - 1)⁻¹ * (Real.log (Real.Gamma (k_h / 2)) - Real.log (Real.Gamma (k₁ / 2)) -
          k₁ / 2 * Real.log (σ₁ ^ 2 * σhSq)) := by
  intro α k₁ σ₁ k₂ σ₂ σhSq k_h
  have htrue := chi_diffRenyiCrossEntropy (α := 3) (k₁ := 2) (σ₁ := 1) (k₂ := 3) (σ₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hσh : σhSq = 3 := by dsimp [σhSq, α, σ₁, σ₂]; norm_num
  have hkh : k_h = 6 := by dsimp [k_h, α, k₁, k₂]; norm_num
  intro heq
  dsimp only [α, k₁, σ₁, k₂, σ₂] at htrue heq
  rw [htrue, hσh, hkh] at heq
  simp only [show (2 + (3 - 1) * (3 - 1) : ℝ) / 2 = 3 by norm_num,
    show (6 : ℝ) / 2 = 3 by norm_num, show (2 : ℝ) / 2 = 1 by norm_num,
    show (1 : ℝ) ^ (-2 : ℝ) + (3 - 1) * (1 : ℝ) ^ (-2 : ℝ) = 3 by norm_num,
    Real.Gamma_one, Real.log_one, one_pow, one_mul, sub_zero] at heq
  rw [gamma_three] at heq
  have hl : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- **Table 1 Chi (non-scaled) erratum** (`\label{RenDivTable}`, Row 3): prints `(α - 1)⁻¹` instead
of `(1 - α)⁻¹`, differing by `ln(3 / 2) ≠ 0` at `α = 3, k₁ = 2, k₂ = 3`. -/
theorem chiUnit_table1_erratum :
    let α : ℝ := 3
    let k₁ : ℝ := 2
    let k₂ : ℝ := 3
    let k_h := k₁ + (α - 1) * (k₂ - 1)
    diffRenyiCrossEntropy α (chiPDFReal k₁ 1) (chiPDFReal k₂ 1) ≠
      (k₂ * Real.log α - Real.log (2 * α)) / 2 + Real.log (Real.Gamma (k₂ / 2)) +
        (α - 1)⁻¹ * (Real.log (Real.Gamma (k_h / 2)) - Real.log (Real.Gamma (k₁ / 2)) -
          k₁ / 2 * Real.log α) := by
  intro α k₁ k₂ k_h
  have htrue := chiUnit_diffRenyiCrossEntropy (α := 3) (k₁ := 2) (k₂ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hkh : k_h = 6 := by dsimp [k_h, α, k₁, k₂]; norm_num
  intro heq
  dsimp only [α, k₁, k₂] at htrue heq
  rw [htrue, hkh] at heq
  simp only [show (2 + (3 - 1) * (3 - 1) : ℝ) / 2 = 3 by norm_num,
    show (6 : ℝ) / 2 = 3 by norm_num, show (2 : ℝ) / 2 = 1 by norm_num,
    Real.Gamma_one, Real.log_one, sub_zero] at heq
  rw [gamma_three] at heq
  have hl : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- **Table 1 Chi-squared erratum** (`\label{RenDivTable}`, Row 4): sign error on the `ln α` term,
giving `-ln 2` instead of `3 ln 2` at `α = 2, ν₁ = 2, ν₂ = 4`. -/
theorem chiSquared_table1_erratum :
    let α : ℝ := 2
    let ν₁ : ℝ := 2
    let ν₂ : ℝ := 4
    let ν_h := ν₁ + (α - 1) * (ν₂ - 2)
    diffRenyiCrossEntropy α (chiSquaredPDFReal ν₁) (chiSquaredPDFReal ν₂) = 3 * Real.log 2 ∧
      diffRenyiCrossEntropy α (chiSquaredPDFReal ν₁) (chiSquaredPDFReal ν₂) ≠
        (1 - α)⁻¹ * (ν₁ / 2 * Real.log α - Real.log (Real.Gamma (ν₁ / 2)) +
          Real.log (Real.Gamma (ν_h / 2))) +
          (2 - ν₂) / 2 * Real.log α + Real.log (2 * Real.Gamma (ν₂ / 2)) := by
  intro α ν₁ ν₂ ν_h
  have htrue := chiSquared_diffRenyiCrossEntropy (α := 2) (ν₁ := 2) (ν₂ := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hval : diffRenyiCrossEntropy α (chiSquaredPDFReal ν₁) (chiSquaredPDFReal ν₂) =
      3 * Real.log 2 := by
    dsimp only [α, ν₁, ν₂]
    rw [htrue]
    norm_num [Real.Gamma_one, Real.Gamma_two]
    ring
  have hpaper :
      (1 - α)⁻¹ * (ν₁ / 2 * Real.log α - Real.log (Real.Gamma (ν₁ / 2)) +
          Real.log (Real.Gamma (ν_h / 2))) +
          (2 - ν₂) / 2 * Real.log α + Real.log (2 * Real.Gamma (ν₂ / 2)) = -Real.log 2 := by
    dsimp only [ν_h, α, ν₁, ν₂]
    norm_num [Real.Gamma_one, Real.Gamma_two]
  refine ⟨hval, ?_⟩
  rw [hval, hpaper]
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith

/-- **Table 1 Gamma erratum** (`\label{RenDivTable}`, Row 6): prints `k_h := k₁ + (α - 1) k₂` and
`θ_h := (θ₁ + (α - 1) θ₂) / ((α - 1) θ₁²)` with `-k_h ln θ_h`, giving `ln 2 + 3 ln 3` instead of
`2 ln 3` at `α = 2, k₁ = 1, θ₁ = 1, k₂ = 2, θ₂ = 2`. -/
theorem gamma_table1_erratum :
    let α : ℝ := 2
    let k₁ : ℝ := 1
    let θ₁ : ℝ := 1
    let k₂ : ℝ := 2
    let θ₂ : ℝ := 2
    let θ_h := (θ₁ + (α - 1) * θ₂) / ((α - 1) * θ₁ * θ₁)
    let k_h := k₁ + (α - 1) * k₂
    diffRenyiCrossEntropy α (gammaPDFReal k₁ θ₁⁻¹) (gammaPDFReal k₂ θ₂⁻¹) = 2 * Real.log 3 ∧
      diffRenyiCrossEntropy α (gammaPDFReal k₁ θ₁⁻¹) (gammaPDFReal k₂ θ₂⁻¹) ≠
        Real.log (Real.Gamma k₂) + k₂ * Real.log θ₂ +
          (1 - α)⁻¹ * (Real.log (Real.Gamma k_h / Real.Gamma k₁) - k_h * Real.log θ_h -
            k₁ * Real.log θ₁) := by
  intro α k₁ θ₁ k₂ θ₂ θ_h k_h
  have htrue := gamma_diffRenyiCrossEntropy (α := 2) (k₁ := 1) (θ₁ := 1) (k₂ := 2) (θ₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hval : diffRenyiCrossEntropy α (gammaPDFReal k₁ θ₁⁻¹) (gammaPDFReal k₂ θ₂⁻¹) =
      2 * Real.log 3 := by
    dsimp only [α, k₁, θ₁, k₂, θ₂]
    rw [htrue]
    norm_num [Real.Gamma_one, Real.Gamma_two]
    rw [Real.log_div (by norm_num) (by norm_num)]
    ring
  have hpaper :
      Real.log (Real.Gamma k₂) + k₂ * Real.log θ₂ +
          (1 - α)⁻¹ * (Real.log (Real.Gamma k_h / Real.Gamma k₁) - k_h * Real.log θ_h -
            k₁ * Real.log θ₁) =
        Real.log 2 + 3 * Real.log 3 := by
    dsimp only [θ_h, k_h, α, k₁, θ₁, k₂, θ₂]
    norm_num [Real.Gamma_one, Real.Gamma_two, gamma_three]
    ring
  refine ⟨hval, ?_⟩
  rw [hval, hpaper]
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith

/-- **Table 1 Gumbel erratum** (`\label{RenDivTable}`, Row 9): prints `Γ(2 - α)` instead of
`Γ(α)` (together with negated exponent signs on `μ₁, μ₂`), differing by `2 ln 2 ≠ 0` at
`α = 1 / 2, μ₁ = 0, μ₂ = 0, β = 1`. -/
theorem gumbel_table1_erratum :
    let α : ℝ := 1 / 2
    let μ₁ : ℝ := 0
    let μ₂ : ℝ := 0
    let β : ℝ := 1
    let η_h := Real.exp (-μ₁ / β) + (α - 1) * Real.exp (-μ₂ / β)
    diffRenyiCrossEntropy α (gumbelPDFReal μ₁ β) (gumbelPDFReal μ₂ β) ≠
      (1 - α)⁻¹ * (Real.log (Real.Gamma (2 - α) / β) - μ₁ / β - α * Real.log η_h) + μ₂ / β := by
  intro α μ₁ μ₂ β η_h
  have htrue := gumbel_diffRenyiCrossEntropy (α := 1 / 2) (μ₁ := 0) (μ₂ := 0) (β := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro heq
  dsimp only [η_h, α, μ₁, μ₂, β] at htrue heq
  rw [htrue] at heq
  norm_num [gamma_three_halves', Real.Gamma_one_half_eq] at heq
  have hlog : Real.log (Real.sqrt Real.pi / 2) = Real.log (Real.sqrt Real.pi) - Real.log 2 :=
    Real.log_div (Real.sqrt_pos.mpr Real.pi_pos).ne' two_ne_zero
  rw [hlog] at heq
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith

/-- **Table 1 Laplace erratum** (`\label{RenDivTable}`, Row 11): prints `b_h := b₂ + (1 - α) b₁`
and `ln(b₂ / (2 b_h))`, differing by `2⁻¹ ln(5 / 2) ≠ 0` at `α = 3, b₁ = 1, b₂ = 3`. -/
theorem laplace_table1_erratum :
    let α : ℝ := 3
    let b₁ : ℝ := 1
    let b₂ : ℝ := 3
    let b_h := b₂ + (1 - α) * b₁
    diffRenyiCrossEntropy α (laplacePDFReal 0 b₁) (laplacePDFReal 0 b₂) ≠
      Real.log (2 * b₂) + (1 - α)⁻¹ * Real.log (b₂ / (2 * b_h)) := by
  intro α b₁ b₂ b_h
  have htrue := laplace_diffRenyiCrossEntropy (α := 3) (b₁ := 1) (b₂ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro heq
  dsimp only [b_h, α, b₁, b₂] at htrue heq
  rw [htrue] at heq
  norm_num at heq
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)] at heq
  have hl : Real.log 2 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- **Table 1 Pareto erratum** (`\label{RenDivTable}`, Row 13): prints `-ln m` instead of `+ln m`,
differing by `2 ln 2 ≠ 0` at `α = 2, m = 2, λ₁ = 1, λ₂ = 1`. -/
theorem pareto_table1_erratum :
    let α : ℝ := 2
    let m : ℝ := 2
    let lam₁ : ℝ := 1
    let lam₂ : ℝ := 1
    let lam_h := lam₁ + (α - 1) * (lam₂ + 1)
    diffRenyiCrossEntropy α (paretoPDFReal m lam₁) (paretoPDFReal m lam₂) ≠
      -Real.log m - Real.log lam₂ + (1 - α)⁻¹ * Real.log (lam₁ / lam_h) := by
  intro α m lam₁ lam₂ lam_h
  have htrue := pareto_diffRenyiCrossEntropy (α := 2) (m := 2) (lam₁ := 1) (lam₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro heq
  dsimp only [lam_h, α, m, lam₁, lam₂] at htrue heq
  rw [htrue] at heq
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith

/-- **Table 1 Rayleigh erratum** (`\label{RenDivTable}`, Row 14): prints `Γ((1 - α)/2)` instead of
`Γ((α + 1)/2)` along with incorrect scale-logarithm terms, giving a strictly larger value at
`α = 1 / 2, σ₁ = 1, σ₂ = 1`. -/
theorem rayleigh_table1_erratum :
    let α : ℝ := 1 / 2
    let σ₁ : ℝ := 1
    let σ₂ : ℝ := 1
    let σhSq := σ₁ ^ (-2 : ℝ) + (α - 1) * σ₂ ^ (-2 : ℝ)
    diffRenyiCrossEntropy α (rayleighPDFReal σ₁) (rayleighPDFReal σ₂) <
      (Real.log (σ₁ ^ 2) - α * Real.log σhSq + Real.log (Real.Gamma ((1 - α) / 2))) / (1 - α) +
        Real.log (2 * σ₂ ^ 2) := by
  intro α σ₁ σ₂ σhSq
  have htrue := rayleigh_diffRenyiCrossEntropy (α := 1 / 2) (σ₁ := 1) (σ₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only [σhSq, α, σ₁, σ₂]
  rw [htrue]
  norm_num [Real.log_div, Real.log_inv]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hG_lt : Real.log (Real.Gamma (3 / 4)) < Real.log (Real.Gamma (1 / 4)) :=
    Real.log_lt_log (Real.Gamma_pos_of_pos (by norm_num))
      (gamma_three_quarters_le.trans_lt (by linarith [gamma_one_quarter_gt_three]))
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [h4]
  linarith

end Table1Errata

section Table2Errata

/-- **Table 2 Chi (scaled) erratum** (`\label{RenNatTable}`, Row 2): prints `-ln(2 σ₁² / α)`
instead of `-ln(2 α) + ln(σ₁²)`, differing by `ln 2 ≠ 0` at `α = 2, k₁ = 2, σ₁ = 2, k₂ = 2, σ₂ = 2`.
-/
theorem chi_table2_erratum :
    let α : ℝ := 2
    let k₁ : ℝ := 2
    let σ₁ : ℝ := 2
    let k₂ : ℝ := 2
    let σ₂ : ℝ := 2
    let σaSq := α / σ₁ ^ 2 + (1 - α) / σ₂ ^ 2
    let k_α := α * k₁ + (1 - α) * k₂
    diffNaturalRenyiCrossEntropy α (chiPDFReal k₁ σ₁) (chiPDFReal k₂ σ₂) ≠
      (-Real.log (2 * σ₁ ^ 2 / α) + k₂ * Real.log (σ₂ ^ 2 * σaSq)) / 2 +
        Real.log (Real.Gamma (k₂ / 2)) +
        (1 - α)⁻¹ * (α * k₁ / 2 * Real.log (σaSq * σ₁ ^ 2 / α) -
          Real.log (Real.Gamma (k_α / 2)) +
          Real.log (Real.Gamma ((α * (k₁ - 1) + 1) / 2))) := by
  intro α k₁ σ₁ k₂ σ₂ σaSq k_α
  have htrue := chi_diffNaturalRenyiCrossEntropy (α := 2) (k₁ := 2) (σ₁ := 2) (k₂ := 2) (σ₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  intro heq
  dsimp only [σaSq, k_α, α, k₁, σ₁, k₂, σ₂] at htrue heq
  rw [htrue] at heq
  norm_num [Real.Gamma_one, Real.Gamma_two] at heq

/-- **Table 2 Chi-squared erratum** (`\label{RenNatTable}`, Row 4): even after correcting the
symbol typo `k` to `ν₂`, prints `α ln Γ(ν₁ / 2)` instead of `ln Γ((α(ν₁ - 2) + 2)/2)`, omits
the `-(α(ν₁ - 2) + 2)/2 * ln α` term and the factor `2` inside `ln(2 Γ(ν₂/2))`, giving
`ln 2 ≠ 4 ln 2` at `α = 2, ν₁ = 4, ν₂ = 2`. -/
theorem chiSquared_table2_erratum :
    let α : ℝ := 2
    let ν₁ : ℝ := 4
    let ν₂ : ℝ := 2
    let ν_α := α * ν₁ + (1 - α) * ν₂
    diffNaturalRenyiCrossEntropy α (chiSquaredPDFReal ν₁) (chiSquaredPDFReal ν₂) = 4 * Real.log 2 ∧
      diffNaturalRenyiCrossEntropy α (chiSquaredPDFReal ν₁) (chiSquaredPDFReal ν₂) ≠
        (1 - α)⁻¹ * (-Real.log (Real.Gamma (ν_α / 2)) + α * Real.log (Real.Gamma (ν₁ / 2))) +
          Real.log (Real.Gamma (ν₂ / 2)) := by
  intro α ν₁ ν₂ ν_α
  have htrue := chiSquared_diffNaturalRenyiCrossEntropy (α := 2) (ν₁ := 4) (ν₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hval : diffNaturalRenyiCrossEntropy α (chiSquaredPDFReal ν₁) (chiSquaredPDFReal ν₂) =
      4 * Real.log 2 := by
    dsimp only [α, ν₁, ν₂]
    rw [htrue]
    norm_num [Real.Gamma_one, gamma_three]
    ring
  have hpaper :
      (1 - α)⁻¹ * (-Real.log (Real.Gamma (ν_α / 2)) + α * Real.log (Real.Gamma (ν₁ / 2))) +
          Real.log (Real.Gamma (ν₂ / 2)) =
        Real.log 2 := by
    dsimp only [ν_α, α, ν₁, ν₂]
    norm_num [Real.Gamma_one, Real.Gamma_two, gamma_three]
  refine ⟨hval, ?_⟩
  rw [hval, hpaper]
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith

/-- **Table 2 Exponential erratum** (`\label{RenNatTable}`, Row 5): inverts the ratio to
`λ₁ / (α λ_α)` instead of `λ_α / (α λ₁)`, giving `ln 3 ≠ ln(4 / 3)` at
`α = 2, r₁ = 2, r₂ = 1`. -/
theorem exponential_table2_erratum :
    let α : ℝ := 2
    let r₁ : ℝ := 2
    let r₂ : ℝ := 1
    let r_α := α * r₁ + (1 - α) * r₂
    diffNaturalRenyiCrossEntropy α (exponentialPDFReal r₁) (exponentialPDFReal r₂) ≠
      (1 - α)⁻¹ * Real.log (r₁ / (α * r_α)) - Real.log r₂ := by
  intro α r₁ r₂ r_α
  have htrue := exponential_diffNaturalRenyiCrossEntropy (α := 2) (r₁ := 2) (r₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro heq
  dsimp only [r_α, α, r₁, r₂] at htrue heq
  rw [htrue] at heq
  norm_num [Real.log_div] at heq
  have hlt : Real.log 4 < Real.log 9 := Real.log_lt_log (by norm_num) (by norm_num)
  have h9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; ring
  linarith

/-- **Table 2 Gamma erratum** (`\label{RenNatTable}`, Row 6): prints `ln(Γ(k₁)/Γ(k_α)) -
k_α ln θ_α - α² k₁ ln θ₁`, giving `8 ln 2 ≠ 3 ln 2` at `α = 2, k₁ = 2, θ₁ = 2, k₂ = 2, θ₂ = 2`. -/
theorem gamma_table2_erratum :
    let α : ℝ := 2
    let k₁ : ℝ := 2
    let θ₁ : ℝ := 2
    let k₂ : ℝ := 2
    let θ₂ : ℝ := 2
    let θ_α := α * θ₁⁻¹ + (1 - α) * θ₂⁻¹
    let k_α := α * k₁ + (1 - α) * k₂
    diffNaturalRenyiCrossEntropy α (gammaPDFReal k₁ θ₁⁻¹) (gammaPDFReal k₂ θ₂⁻¹) = 3 * Real.log 2 ∧
      diffNaturalRenyiCrossEntropy α (gammaPDFReal k₁ θ₁⁻¹) (gammaPDFReal k₂ θ₂⁻¹) ≠
        Real.log (Real.Gamma k₂) + k₂ * Real.log θ₂ +
          (1 - α)⁻¹ * (Real.log (Real.Gamma k₁ / Real.Gamma k_α) - k_α * Real.log θ_α -
            α ^ 2 * k₁ * Real.log θ₁) := by
  intro α k₁ θ₁ k₂ θ₂ θ_α k_α
  have htrue := gamma_diffNaturalRenyiCrossEntropy (α := 2) (k₁ := 2) (θ₁ := 2) (k₂ := 2) (θ₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hl12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hval : diffNaturalRenyiCrossEntropy α (gammaPDFReal k₁ θ₁⁻¹) (gammaPDFReal k₂ θ₂⁻¹) =
      3 * Real.log 2 := by
    dsimp only [α, k₁, θ₁, k₂, θ₂]
    rw [htrue]
    norm_num [Real.Gamma_two, gamma_three]
    rw [hl12]
    ring
  have hpaper :
      Real.log (Real.Gamma k₂) + k₂ * Real.log θ₂ +
          (1 - α)⁻¹ * (Real.log (Real.Gamma k₁ / Real.Gamma k_α) - k_α * Real.log θ_α -
            α ^ 2 * k₁ * Real.log θ₁) =
        8 * Real.log 2 := by
    dsimp only [θ_α, k_α, α, k₁, θ₁, k₂, θ₂]
    norm_num [Real.Gamma_two]
    rw [hl12]
    ring
  refine ⟨hval, ?_⟩
  rw [hval, hpaper]
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith

/-- **Table 2 Univariate Gaussian erratum** (`\label{RenNatTable}`, Row 7): omits the factor `α`
in `α (μ₁ - μ₂)² / (σ²)_α` and inverts `α σ₂² / (σ²)_α`, differing by `(1 + 2 ln 2) / 2 ≠ 0` at
`α = 2, μ₁ = 0, μ₂ = 1, σ₁ = 1, σ₂ = 1`. -/
theorem gaussianReal_table2_erratum :
    let α : ℝ := 2
    let μ₁ : ℝ := 0
    let μ₂ : ℝ := 1
    let σ₁ : ℝ := 1
    let σ₂ : ℝ := 1
    let σaSq := α * σ₂ ^ 2 + (1 - α) * σ₁ ^ 2
    diffNaturalRenyiCrossEntropy α
        (gaussianPDFReal μ₁ (Real.toNNReal (σ₁ ^ 2)))
        (gaussianPDFReal μ₂ (Real.toNNReal (σ₂ ^ 2))) ≠
      (Real.log (2 * Real.pi * σ₂ ^ 2) + (μ₁ - μ₂) ^ 2 / σaSq +
        (1 - α)⁻¹ * Real.log (α * σ₂ ^ 2 / σaSq)) / 2 := by
  intro α μ₁ μ₂ σ₁ σ₂ σaSq
  have htrue := gaussianReal_stdDev_diffNaturalRenyiCrossEntropy (α := 2) (μ₁ := 0) (μ₂ := 1)
    (σ₁ := 1) (σ₂ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro heq
  dsimp only [σaSq, α, μ₁, μ₂, σ₁, σ₂] at htrue heq
  rw [htrue] at heq
  norm_num at heq
  have hl12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [hl12] at heq
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith

/-- **Table 2 Multivariate Gaussian erratum** (`\label{RenNatTable}`, Row 8): both the centered
formula (`-ln|α|` instead of `-n ln α`, wrong determinant factor `|Σ₁|² / |Σ₂|`) and the
non-centered quadratic term (`(μ₁ - μ₂)^T Σ₁ A Σ₂ (μ₁ - μ₂)` without inverse or `α (1 - α)`)
fail on `Fin 2`. -/
theorem multivariateGaussian_table2_erratum :
    let α : ℝ := 2
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A := α • S⁻¹ + (1 - α) • S⁻¹
    (diffNaturalRenyiCrossEntropy α
        (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin 2)) S)
        (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin 2)) S) ≠
      (-Real.log |α| + Real.log (A.det * S.det) + 0) / (2 - 2 * α) +
        Real.log ((2 * Real.pi) ^ (2 : ℕ) * S.det ^ 2 / S.det) / 2) ∧
    (let S₁ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
     let S₂ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
     let A' := α • S₁⁻¹ + (1 - α) • S₂⁻¹
     let Sα := α • S₂ + (1 - α) • S₁
     let μ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
     let μ₂ : EuclideanSpace ℝ (Fin 2) := 0
     α * (1 - α) * ⟪μ₁ - μ₂, Sα⁻¹.toEuclideanLin (μ₁ - μ₂)⟫ ≠
       ⟪μ₁ - μ₂, (S₁ * A' * S₂).toEuclideanLin (μ₁ - μ₂)⟫) := by
  intro α S A
  refine ⟨?_, ?_⟩
  · have hpd : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
    have hA_eq : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ + (1 - 2 : ℝ) • 1⁻¹ = 1 := by
      simp [sub_smul]
    have htrue := multivariateGaussian_diffNaturalRenyiCrossEntropy (ι := Fin 2)
      (α := 2) (by norm_num) (by norm_num) 0 0 hpd hpd (by simpa [hA_eq] using hpd)
    dsimp only [A, α, S] at htrue ⊢
    rw [htrue, hA_eq]
    intro heq
    norm_num [Matrix.det_one] at heq
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    linarith
  · intro S₁ S₂ A' Sα μ₁ μ₂
    have hinv2 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hA' : A' = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      dsimp [A', α, S₁, S₂]
      rw [hinv2]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num
    have hSα : Sα = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      dsimp [Sα, α, S₁, S₂]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num
    have hprod : S₁ * A' * S₂ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hA']
      dsimp [S₁, S₂]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num
    have hSαinv : Sα⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hSα, hinv2]
    rw [hSαinv, hprod, smul_one_toEuclideanLin_fin_two, smul_one_toEuclideanLin_fin_two,
      inner_smul_right, inner_smul_right]
    have hnorm : ⟪μ₁ - μ₂, μ₁ - μ₂⟫ = 1 := by
      simp only [μ₁, μ₂, sub_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hnorm]
    dsimp [α]
    norm_num

/-- **Table 2 Gumbel erratum** (`\label{RenNatTable}`, Row 9): prints `Γ(2 - α)` instead of
`Γ(α)` and `-ln(α β)` instead of `-α ln α + (1 - α) ln β`, differing by `ln 2 ≠ 0` at
`α = 1 / 2, μ₁ = 0, μ₂ = 0, β = 1`. -/
theorem gumbel_table2_erratum :
    let α : ℝ := 1 / 2
    let μ₁ : ℝ := 0
    let μ₂ : ℝ := 0
    let β : ℝ := 1
    let η_α := α * Real.exp (-μ₁ / β) + (1 - α) * Real.exp (-μ₂ / β)
    diffNaturalRenyiCrossEntropy α (gumbelPDFReal μ₁ β) (gumbelPDFReal μ₂ β) ≠
      (μ₂ + α * μ₁) / β +
        (1 - α)⁻¹ * (Real.log (Real.Gamma (2 - α) * η_α / (α * β)) + μ₁ / β) := by
  intro α μ₁ μ₂ β η_α
  have htrue := gumbel_diffNaturalRenyiCrossEntropy (α := 1 / 2) (μ₁ := 0) (μ₂ := 0) (β := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro heq
  dsimp only [η_α, α, μ₁, μ₂, β] at htrue heq
  rw [htrue] at heq
  norm_num [gamma_three_halves', Real.Gamma_one_half_eq] at heq
  rw [one_div, Real.log_inv] at heq
  ring_nf at heq
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith

/-- **Table 2 Half-Normal erratum** (`\label{RenNatTable}`, Row 10): inverts the ratio to
`α σ₂² / (σ²)_α` instead of `(σ²)_α / (α σ₂²)`, differing by `ln(8 / 7) ≠ 0` at
`α = 2, σ₁ = 1, σ₂ = 2`. -/
theorem halfNormal_table2_erratum :
    let α : ℝ := 2
    let σ₁ : ℝ := 1
    let σ₂ : ℝ := 2
    let σaSq := α * σ₂ ^ 2 + (1 - α) * σ₁ ^ 2
    diffNaturalRenyiCrossEntropy α (chiPDFReal 1 σ₁) (chiPDFReal 1 σ₂) ≠
      (Real.log (Real.pi * σ₂ ^ 2 / 2) + (1 - α)⁻¹ * Real.log (α * σ₂ ^ 2 / σaSq)) / 2 := by
  intro α σ₁ σ₂ σaSq
  have htrue := halfNormal_diffNaturalRenyiCrossEntropy (α := 2) (σ₁ := 1) (σ₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro heq
  dsimp only [σaSq, α, σ₁, σ₂] at htrue heq
  rw [htrue] at heq
  norm_num [Real.log_div] at heq
  have hl : Real.log 7 < Real.log 8 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- **Table 2 Laplace erratum** (`\label{RenNatTable}`, Row 11): prints `ln b_α + ln(α b₁)` instead
of `ln(b_α b₁ / α)`, giving `0 ≠ 2 ln 2` at `α = 2, b₁ = 1, b₂ = 1`. -/
theorem laplace_table2_erratum :
    let α : ℝ := 2
    let b₁ : ℝ := 1
    let b₂ : ℝ := 1
    let b_α := α / b₁ + (1 - α) / b₂
    diffNaturalRenyiCrossEntropy α (laplacePDFReal 0 b₁) (laplacePDFReal 0 b₂) = 2 * Real.log 2 ∧
      diffNaturalRenyiCrossEntropy α (laplacePDFReal 0 b₁) (laplacePDFReal 0 b₂) ≠
        (Real.log b_α + Real.log (α * b₁)) / (1 - α) + Real.log (2 * b₂) := by
  intro α b₁ b₂ b_α
  have htrue := laplace_diffNaturalRenyiCrossEntropy (α := 2) (b₁ := 1) (b₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hval : diffNaturalRenyiCrossEntropy α (laplacePDFReal 0 b₁) (laplacePDFReal 0 b₂) =
      2 * Real.log 2 := by
    dsimp only [α, b₁, b₂]
    rw [htrue]
    norm_num
    rw [hl12]
    ring
  have hpaper : (Real.log b_α + Real.log (α * b₁)) / (1 - α) + Real.log (2 * b₂) = 0 := by
    dsimp only [b_α, α, b₁, b₂]
    norm_num
    ring
  refine ⟨hval, ?_⟩
  rw [hval, hpaper]
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith

/-- **Table 2 Maxwell–Boltzmann erratum** (`\label{RenNatTable}`, Row 12): differs from the exact
value by `(3 / 2) ln 2 ≠ 0` at `α = 2, σ₁ = 2, σ₂ = 2`. -/
theorem maxwellBoltzmann_table2_erratum :
    let α : ℝ := 2
    let σ₁ : ℝ := 2
    let σ₂ : ℝ := 2
    let σaSq := α / σ₁ ^ 2 + (1 - α) / σ₂ ^ 2
    let σ_α := Real.sqrt σaSq
    diffNaturalRenyiCrossEntropy α (chiPDFReal 3 σ₁) (chiPDFReal 3 σ₂) ≠
      (-Real.log 2 + 3 * Real.log (σ₂ ^ 2)) / 2 + Real.log (α / σ₁ ^ 2) +
        (1 - α)⁻¹ * (3 / 2 * Real.log (σ_α * σ₁ ^ 2 / α) - α * Real.log (Real.sqrt Real.pi / 2) +
          Real.log (Real.Gamma (α + 1 / 2))) := by
  intro α σ₁ σ₂ σaSq σ_α
  have htrue := maxwellBoltzmann_diffNaturalRenyiCrossEntropy (α := 2) (σ₁ := 2) (σ₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro heq
  dsimp only [σ_α, σaSq, α, σ₁, σ₂] at htrue heq
  rw [htrue] at heq
  have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  norm_num [gamma_five_halves, hsq4] at heq
  have hl12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have h34 : Real.log (3 * Real.sqrt Real.pi / 4) =
      Real.log 3 + Real.log (Real.sqrt Real.pi) - 2 * Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos).ne', h4]
  have hsπ2 : Real.log (Real.sqrt Real.pi / 2) = Real.log (Real.sqrt Real.pi) - Real.log 2 :=
    Real.log_div (Real.sqrt_pos.mpr Real.pi_pos).ne' two_ne_zero
  rw [h34, hsπ2, hl12, h4] at heq
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith

/-- **Table 2 Pareto erratum** (`\label{RenNatTable}`, Row 13): prints `-ln(λ₂ m)` instead of
`ln m - ln λ₂` and `ln(1 - α(λ₁ - 1))` instead of `ln(α(λ₁ + 1) - 1)`, giving `-ln 2` instead
of `ln 6` at `α = 2, m = 2, λ₁ = 1, λ₂ = 1`. -/
theorem pareto_table2_erratum :
    let α : ℝ := 2
    let m : ℝ := 2
    let lam₁ : ℝ := 1
    let lam₂ : ℝ := 1
    let lam_α := α * lam₁ + (1 - α) * lam₂
    diffNaturalRenyiCrossEntropy α (paretoPDFReal m lam₁) (paretoPDFReal m lam₂) =
        Real.log 2 + Real.log 3 ∧
      diffNaturalRenyiCrossEntropy α (paretoPDFReal m lam₁) (paretoPDFReal m lam₂) ≠
        (1 - α)⁻¹ * (Real.log lam_α - Real.log (1 - α * (lam₁ - 1))) - Real.log (lam₂ * m) := by
  intro α m lam₁ lam₂ lam_α
  have htrue := pareto_diffNaturalRenyiCrossEntropy (α := 2) (m := 2) (lam₁ := 1) (lam₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hval : diffNaturalRenyiCrossEntropy α (paretoPDFReal m lam₁) (paretoPDFReal m lam₂) =
      Real.log 2 + Real.log 3 := by
    dsimp only [α, m, lam₁, lam₂]
    rw [htrue]
    norm_num
  have hpaper : (1 - α)⁻¹ * (Real.log lam_α - Real.log (1 - α * (lam₁ - 1))) -
      Real.log (lam₂ * m) = -Real.log 2 := by
    dsimp only [lam_α, α, m, lam₁, lam₂]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval, hpaper]
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith

/-- **Table 2 Rayleigh erratum** (`\label{RenNatTable}`, Row 14): garbles `(σ²)_\alpha`, replaces
`Γ((α+1)/2)` with `Γ((1-α)/2)`, and drops the factor `α`, giving a strictly larger value at
`α = 1 / 2, σ₁ = 1, σ₂ = 1`. -/
theorem rayleigh_table2_erratum :
    let α : ℝ := 1 / 2
    let σ₁ : ℝ := 1
    let σ₂ : ℝ := 1
    let σaSq_paper := α * σ₁ ^ (-2 : ℝ) + (1 / 2 : ℝ) * Real.log (2 * σ₁ ^ 4 * σ₂ ^ 4 / α)
    diffNaturalRenyiCrossEntropy α (rayleighPDFReal σ₁) (rayleighPDFReal σ₂) <
      (Real.log (σ₁ ^ 2 * σaSq_paper) + Real.log α + Real.log (Real.Gamma ((1 - α) / 2))) /
        (1 - α) + Real.log (2 * σ₁ ^ 2) := by
  intro α σ₁ σ₂ σaSq_paper
  have htrue := rayleigh_diffNaturalRenyiCrossEntropy (α := 1 / 2) (σ₁ := 1) (σ₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only [σaSq_paper, α, σ₁, σ₂]
  rw [htrue]
  norm_num
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hl12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hl2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have harg : (1 / 2 : ℝ) * (1 / 2 + 1 / 2 * Real.log 4) > 59 / 100 := by
    rw [h4]; linarith
  have hG34 : Real.Gamma (3 / 4) ≤ 4 / 3 := gamma_three_quarters_le
  have hG14 : 3 < Real.Gamma (1 / 4) := gamma_one_quarter_gt_three
  have hG34_pos : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hprod_lt :
      Real.Gamma (3 / 4) < ((1 / 2 : ℝ) + 1 / 2 * Real.log 4) * (1 / 2) * Real.Gamma (1 / 4) := by
    nlinarith
  have hlog_lt := Real.log_lt_log hG34_pos hprod_lt
  rw [Real.log_mul (by positivity) (Real.Gamma_pos_of_pos (by norm_num)).ne',
    Real.log_mul (by linarith) (by norm_num), hl12] at hlog_lt
  rw [hl12]
  linarith

end Table2Errata

section OmittedConvergenceWitnesses

/-- **Table 2 omitted Beta convergence boundary**: at `α = 2, a₁ = 1 / 2, b₁ = 1, a₂ = 1 / 4,
b₂ = 1`, all explicit positivity conditions in Table 2 hold (`a_α = 3 / 4 > 0`, `b_α = 1 > 0`),
yet `α (a₁ - 1) + 1 = 0` and `(betaPDFReal a₁ b₁ x) ^ α` is not integrable on `(0, 1)`. -/
theorem beta_table2_omitted_condition_diverges :
    let α : ℝ := 2
    let a₁ : ℝ := 1 / 2
    let b₁ : ℝ := 1
    let a₂ : ℝ := 1 / 4
    let b₂ : ℝ := 1
    (0 < α * a₁ + (1 - α) * a₂ ∧ 0 < α * b₁ + (1 - α) * b₂) ∧
      ¬ IntegrableOn (fun x : ℝ ↦ betaPDFReal a₁ b₁ x ^ α) (Ioo 0 1) := by
  intro α a₁ b₁ a₂ b₂
  refine ⟨by norm_num, fun hint ↦ ?_⟩
  have hB : 0 < ProbabilityTheory.beta (1 / 2) 1 := beta_pos (by norm_num) zero_lt_one
  have heq : Set.EqOn (fun x : ℝ ↦ (ProbabilityTheory.beta (1 / 2) 1) ^ 2 * betaPDFReal a₁ b₁ x ^ α)
      (fun x : ℝ ↦ x⁻¹) (Ioo 0 1) := by
    intro x hx
    rw [mem_Ioo] at hx
    dsimp only [α, a₁, b₁]
    rw [betaPDFReal, ite_eq_left_iff.mpr fun h ↦ absurd hx h, sub_self, Real.rpow_zero, mul_one,
      Real.rpow_two, mul_pow]
    have hpow : (x ^ ((1 / 2 : ℝ) - 1)) ^ (2 : ℕ) = x⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]
      norm_num [Real.rpow_neg_one]
    rw [hpow]
    field_simp [hB.ne']
  have hinv_Ioo : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioo (0 : ℝ) 1) :=
    IntegrableOn.congr_fun (hint.const_mul (ProbabilityTheory.beta (1 / 2) 1 ^ 2))
      heq measurableSet_Ioo
  have hinv_Ioc : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioc (0 : ℝ) 1) :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp hinv_Ioo
  have hbad : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hinv_Ioc
  rw [intervalIntegrable_inv_iff] at hbad
  rcases hbad with h0 | hmem
  · norm_num at h0
  · exact hmem (by simp)

end OmittedConvergenceWitnesses

section Table3Errata

/-- **Table 3 Natural Rényi Gaussian process rate erratum** (`\label{RencrosenTable}`, Row 2):
prints prefactor `4π²` instead of `2π` and swaps `f, g` in `j(λ) = α f(λ) + (1 - α) g(λ)`
relative to `α g(λ) + (1 - α) f(λ)`. For constant spectral densities `f ≡ 1`, `g ≡ 3` and `α = 1/3`,
the true rate is strictly smaller than the printed Table 3 expression, so the sequence does not
converge to the printed rate. -/
theorem gaussianProcess_naturalRenyi_table3_erratum :
    let α : ℝ := 1 / 3
    let f : ℝ → ℝ := fun _ ↦ 1
    let g : ℝ → ℝ := fun _ ↦ 3
    let j_true : ℝ → ℝ := fun θ ↦ α * g θ + (1 - α) * f θ
    let j_paper : ℝ → ℝ := fun θ ↦ α * f θ + (1 - α) * g θ
    let trueRate : ℝ :=
      Real.log (2 * Real.pi * α ^ (α - 1)⁻¹) / 2 +
        (4 * Real.pi * (1 - α))⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (j_true θ / g θ ^ α)
    let paperRate : ℝ :=
      Real.log (4 * Real.pi ^ 2 * α ^ (α - 1)⁻¹) / 2 +
        (4 * Real.pi * (1 - α))⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (j_paper θ / g θ ^ α)
    Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * diffNaturalRenyiCrossEntropy α
          (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n)) (toeplitzCovMatrix n f))
          (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n)) (toeplitzCovMatrix n g)))
        atTop (𝓝 trueRate) ∧
      trueRate < paperRate ∧
      ¬ Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * diffNaturalRenyiCrossEntropy α
          (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n)) (toeplitzCovMatrix n f))
          (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n)) (toeplitzCovMatrix n g)))
        atTop (𝓝 paperRate) := by
  intro α f g j_true j_paper trueRate paperRate
  have hlim := gaussianProcess_diffNaturalRenyiCrossEntropyRate (α := 1 / 3) (f := f) (g := g)
    (by norm_num) (by norm_num) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    intervalIntegrable_const intervalIntegrable_const
    zero_lt_one (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 5 / 3)
    (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun _ _ ↦ by dsimp [f, g]; norm_num)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := hpi.ne'
  have hα0 : (0 : ℝ) < α := by dsimp [α]; norm_num
  have htrue_eq : trueRate =
      Real.log (2 * Real.pi) / 2 + Real.log (α ^ (α - 1)⁻¹) / 2 +
        (3 / 4 : ℝ) * Real.log ((5 / 3 : ℝ) / (3 : ℝ) ^ α) := by
    dsimp only [trueRate, j_true, f, g]
    have hfun : (fun _ : ℝ ↦ Real.log ((α * 3 + (1 - α) * 1) / (3 : ℝ) ^ α)) =
        fun _ ↦ Real.log ((5 / 3 : ℝ) / (3 : ℝ) ^ α) := funext fun _ ↦ by
      dsimp [α]; norm_num
    rw [hfun, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hα0 _).ne']
    have hcoeff : (4 * Real.pi * (1 - α))⁻¹ * (2 * Real.pi) = 3 / 4 := by
      dsimp [α]; field_simp [hpi_ne]; ring
    calc (Real.log (2 * Real.pi) + Real.log (α ^ (α - 1)⁻¹)) / 2 +
          (4 * Real.pi * (1 - α))⁻¹ * (2 * Real.pi * Real.log ((5 / 3 : ℝ) / (3 : ℝ) ^ α))
        = Real.log (2 * Real.pi) / 2 + Real.log (α ^ (α - 1)⁻¹) / 2 +
            ((4 * Real.pi * (1 - α))⁻¹ * (2 * Real.pi)) * Real.log ((5 / 3 : ℝ) / (3 : ℝ) ^ α) :=
          by ring
      _ = _ := by rw [hcoeff]
  have hpaper_eq : paperRate =
      Real.log (4 * Real.pi ^ 2) / 2 + Real.log (α ^ (α - 1)⁻¹) / 2 +
        (3 / 4 : ℝ) * Real.log ((7 / 3 : ℝ) / (3 : ℝ) ^ α) := by
    dsimp only [paperRate, j_paper, f, g]
    have hfun : (fun _ : ℝ ↦ Real.log ((α * 1 + (1 - α) * 3) / (3 : ℝ) ^ α)) =
        fun _ ↦ Real.log ((7 / 3 : ℝ) / (3 : ℝ) ^ α) := funext fun _ ↦ by
      dsimp [α]; norm_num
    rw [hfun, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hα0 _).ne']
    have hcoeff : (4 * Real.pi * (1 - α))⁻¹ * (2 * Real.pi) = 3 / 4 := by
      dsimp [α]; field_simp [hpi_ne]; ring
    calc (Real.log (4 * Real.pi ^ 2) + Real.log (α ^ (α - 1)⁻¹)) / 2 +
          (4 * Real.pi * (1 - α))⁻¹ * (2 * Real.pi * Real.log ((7 / 3 : ℝ) / (3 : ℝ) ^ α))
        = Real.log (4 * Real.pi ^ 2) / 2 + Real.log (α ^ (α - 1)⁻¹) / 2 +
            ((4 * Real.pi * (1 - α))⁻¹ * (2 * Real.pi)) * Real.log ((7 / 3 : ℝ) / (3 : ℝ) ^ α) :=
          by ring
      _ = _ := by rw [hcoeff]
  have h4pi : Real.log (4 * Real.pi ^ 2) = 2 * Real.log (2 * Real.pi) := by
    rw [show 4 * Real.pi ^ 2 = (2 * Real.pi) ^ 2 by ring, Real.log_pow]; ring
  have h2pi_pos : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_d2])
  have hdiv_lt : Real.log ((5 / 3 : ℝ) / (3 : ℝ) ^ α) < Real.log ((7 / 3 : ℝ) / (3 : ℝ) ^ α) :=
    Real.log_lt_log (div_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
      (div_lt_div_of_pos_right (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
  have hlt : trueRate < paperRate := by
    rw [htrue_eq, hpaper_eq, h4pi]
    linarith
  exact ⟨hlim, hlt, fun hbad ↦ hlt.ne (tendsto_nhds_unique hlim hbad)⟩

/-- **Table 3 Rényi Gaussian process rate erratum** (`\label{RencrosenTable}`, Row 3): swaps `f`
and `g` in `h(λ) = f(λ) + (α - 1) g(λ)` relative to `g(λ) + (α - 1) f(λ)`. For constant
spectral densities `f ≡ 1`, `g ≡ 3` and `α = 3`, the true rate differs strictly from the printed
Table 3 expression by `(1 / 4) ln(7 / 5) ≠ 0`. -/
theorem gaussianProcess_renyi_table3_erratum :
    let α : ℝ := 3
    let f : ℝ → ℝ := fun _ ↦ 1
    let g : ℝ → ℝ := fun _ ↦ 3
    let h_true : ℝ → ℝ := fun θ ↦ g θ + (α - 1) * f θ
    let h_paper : ℝ → ℝ := fun θ ↦ f θ + (α - 1) * g θ
    let trueRate : ℝ :=
      Real.log (2 * Real.pi) / 2 +
        (4 * Real.pi * (1 - α))⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ((2 - α) * Real.log (g θ) - Real.log (h_true θ))
    let paperRate : ℝ :=
      Real.log (2 * Real.pi) / 2 +
        (4 * Real.pi * (1 - α))⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ((2 - α) * Real.log (g θ) - Real.log (h_paper θ))
    Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * diffRenyiCrossEntropy α
          (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n)) (toeplitzCovMatrix n f))
          (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n)) (toeplitzCovMatrix n g)))
        atTop (𝓝 trueRate) ∧
      trueRate < paperRate ∧
      ¬ Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * diffRenyiCrossEntropy α
          (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n)) (toeplitzCovMatrix n f))
          (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n)) (toeplitzCovMatrix n g)))
        atTop (𝓝 paperRate) := by
  intro α f g h_true h_paper trueRate paperRate
  have hlim := gaussianProcess_diffRenyiCrossEntropyRate (α := 3) (f := f) (g := g)
    (by norm_num) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    intervalIntegrable_const intervalIntegrable_const
    zero_lt_one (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 5)
    (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun _ _ ↦ by dsimp [f, g]; norm_num)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have htrue_eq : trueRate = Real.log (2 * Real.pi) / 2 + (Real.log 3 + Real.log 5) / 4 := by
    dsimp only [trueRate, h_true, α, f, g]
    have hfun : (fun _ : ℝ ↦ (2 - (3 : ℝ)) * Real.log 3 - Real.log (3 + (3 - 1) * 1)) =
        fun _ ↦ -Real.log 3 - Real.log 5 := funext fun _ ↦ by norm_num
    rw [hfun, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hpi_ne]
    ring
  have hpaper_eq : paperRate = Real.log (2 * Real.pi) / 2 + (Real.log 3 + Real.log 7) / 4 := by
    dsimp only [paperRate, h_paper, α, f, g]
    have hfun : (fun _ : ℝ ↦ (2 - (3 : ℝ)) * Real.log 3 - Real.log (1 + (3 - 1) * 3)) =
        fun _ ↦ -Real.log 3 - Real.log 7 := funext fun _ ↦ by norm_num
    rw [hfun, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hpi_ne]
    ring
  have hl57 : Real.log 5 < Real.log 7 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlt : trueRate < paperRate := by
    rw [htrue_eq, hpaper_eq]
    linarith
  exact ⟨hlim, hlt, fun hbad ↦ hlt.ne (tendsto_nhds_unique hlim hbad)⟩

end Table3Errata

end Papers.arxiv_2208_06983
