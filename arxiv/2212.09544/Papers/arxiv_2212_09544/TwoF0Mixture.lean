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

public import Papers.arxiv_2212_09544.BetaTwoMellin

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.MeasureTheory.Measure.Mixture.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Measurability

/-!
# The `₂ℱ₀` Gamma–B2 Mixture Law (Proposition 3.1 `\label{prop:2f0}`)

Formalizes Proposition 3.1, the Gamma–B2 mixture integral and bind
representation, positivity, measurability, and unit-mass normalization of `₂ℱ₀` from Gardini,
Greco, and Trivisano (`arXiv:2212.09544v1`) under standard Lean axioms.

## Main results

* `twoF0PDFReal_eq_hypergeometric2F0`, `twoF0PDFReal_eq_integral_gamma_mul_b2`,
  `twoF0PDFReal_eq_mellinMulConv_re`, `twoF0PDFReal_pos`, `twoF0PDFReal_nonneg`,
  `measurable_twoF0PDFReal`, `measurable_twoF0PDF`,
  `b2Measure_bind_gammaMeasure_eq_twoF0Measure`, `isProbabilityMeasure_twoF0Measure`,
  `integrable_twoF0PDFReal`, `integral_twoF0PDFReal_eq_one`:
  Proposition 3.1 and `₂ℱ₀` mixture distribution properties.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_09544

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

/-! ### Section 3.2: Proposition 3.1 and Mixture Law -/

/-- Proposition 3.1 (`\label{prop:2f0}`, `\eqref{eq:MG_f}`, corrected normalizing constant
`Γ(p + q)`): closed-form representation of the `₂ℱ₀` density in terms of
`hypergeometric2F0Neg`. -/
theorem twoF0PDFReal_eq_hypergeometric2F0 {α β b p q x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) :
    twoF0PDFReal α (β / b) p q x =
      (b / β) ^ q * (Real.Gamma (p + q) / (Real.Gamma p * ProbabilityTheory.beta α q)) *
        x ^ (-q - 1) * hypergeometric2F0Neg (α + q) (p + q) (-(b / (x * β))) := by
  have hs : 0 < β / b := div_pos hβ hb
  have harg_neg : -(b / (x * β)) < 0 := neg_lt_zero.mpr (div_pos hb (mul_pos hx hβ))
  rw [twoF0PDFReal_of_pos hα hs hp hq hx, hypergeometric2F0Neg_of_neg _ _ harg_neg]
  have hneg1 : -(-(b / (x * β))) = b / (x * β) := neg_neg _
  have hneg2 : -(-(b / (x * β)))⁻¹ = x * (β / b) := by
    rw [neg_inv, neg_neg, inv_div]; ring
  have hadd : 1 + (α + q) - (p + q) = 1 + α - p := by ring
  rw [hneg1, hneg2, hadd, ProbabilityTheory.beta]
  have hpow1 : (b / (x * β)) ^ (-(α + q)) = (x * (β / b)) ^ (α + q) := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    congr 1; ring
  have hpow2 : (x * (β / b)) ^ (α + q) = (x * (β / b)) ^ (α - 1) * (x * (β / b)) ^ (q + 1) := by
    rw [← Real.rpow_add (mul_pos hx hs)]; congr 1; ring
  have hpow3 : (x * (β / b)) ^ (q + 1) = x ^ (q + 1) * (β / b) ^ (q + 1) :=
    Real.mul_rpow hx.le hs.le
  have hpow4 : (b / β) ^ q * (β / b) ^ (q + 1) = β / b := by
    rw [Real.div_rpow hb.le hβ.le, Real.div_rpow hβ.le hb.le,
      Real.rpow_add hβ, Real.rpow_add hb, Real.rpow_one, Real.rpow_one]
    have hbq : b ^ q ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
    have hβq : β ^ q ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
    field_simp
  have hxpow : x ^ (-q - 1) * x ^ (q + 1) = 1 := by
    rw [← Real.rpow_add hx, show (-q - 1) + (q + 1) = 0 by ring, Real.rpow_zero]
  have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hGp : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  have hGq : Real.Gamma q ≠ 0 := (Real.Gamma_pos_of_pos hq).ne'
  have hGαq : Real.Gamma (α + q) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα hq)).ne'
  rw [hpow1, hpow2, hpow3]
  calc
    (β / b) * (Real.Gamma (α + q) * Real.Gamma (p + q) /
        (Real.Gamma α * Real.Gamma p * Real.Gamma q)) * (x * (β / b)) ^ (α - 1) *
        (Complex.kummerU ((α + q : ℝ) : ℂ) ((1 + α - p : ℝ) : ℂ) ((x * (β / b) : ℝ) : ℂ)).re
      = (β / b) * (Real.Gamma (p + q) /
          (Real.Gamma p * (Real.Gamma α * Real.Gamma q / Real.Gamma (α + q)))) *
          (x * (β / b)) ^ (α - 1) *
          (Complex.kummerU ((α + q : ℝ) : ℂ) ((1 + α - p : ℝ) : ℂ)
            ((x * (β / b) : ℝ) : ℂ)).re := by
        field_simp
    _ = ((b / β) ^ q * (β / b) ^ (q + 1)) *
          (Real.Gamma (p + q) /
            (Real.Gamma p * (Real.Gamma α * Real.Gamma q / Real.Gamma (α + q)))) *
          (x ^ (-q - 1) * x ^ (q + 1)) * (x * (β / b)) ^ (α - 1) *
          (Complex.kummerU ((α + q : ℝ) : ℂ) ((1 + α - p : ℝ) : ℂ)
            ((x * (β / b) : ℝ) : ℂ)).re := by
        rw [hpow4, hxpow, mul_one]
    _ = (b / β) ^ q *
          (Real.Gamma (p + q) /
            (Real.Gamma p * (Real.Gamma α * Real.Gamma q / Real.Gamma (α + q)))) *
          x ^ (-q - 1) *
          ((x * (β / b)) ^ (α - 1) * (x ^ (q + 1) * (β / b) ^ (q + 1)) *
            (Complex.kummerU ((α + q : ℝ) : ℂ) ((1 + α - p : ℝ) : ℂ)
              ((x * (β / b) : ℝ) : ℂ)).re) := by
        ring

private lemma kummerU_ofReal_re_eq_integral {a b w : ℝ} :
    (Complex.kummerU (a : ℂ) (b : ℂ) (w : ℂ)).re =
      (Real.Gamma a)⁻¹ *
        ∫ t in Ioi (0 : ℝ), Real.exp (-w * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1) := by
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ Complex.exp (-(w : ℂ) * t) * (t : ℂ) ^ ((a : ℂ) - 1) *
        (1 + (t : ℂ)) ^ ((b : ℂ) - a - 1))
      (fun t : ℝ ↦
        ((Real.exp (-w * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1) : ℝ) : ℂ)) (Ioi 0) := by
    intro t ht
    dsimp only
    have ht0 : 0 < t := mem_Ioi.mp ht
    have h1 : Complex.exp (-(w : ℂ) * t) = ((Real.exp (-w * t) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have h2 : (t : ℂ) ^ ((a : ℂ) - 1) = ((t ^ (a - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht0.le]; push_cast; rfl
    have h3 : (1 + (t : ℂ)) ^ ((b : ℂ) - a - 1) = (((1 + t) ^ (b - a - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by linarith : 0 ≤ 1 + t)]; push_cast; rfl
    rw [h1, h2, h3]; push_cast; rfl
  have hofReal : (∫ t in Ioi (0 : ℝ),
        ((Real.exp (-w * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1) : ℝ) : ℂ)) =
      ((∫ t in Ioi (0 : ℝ),
        Real.exp (-w * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1) : ℝ) : ℂ) :=
    integral_ofReal
  rw [Complex.kummerU_def, Complex.Gamma_ofReal, ← Complex.ofReal_inv,
    setIntegral_congr_fun measurableSet_Ioi hcongr, hofReal,
    Complex.re_ofReal_mul, Complex.ofReal_re]

private lemma gamma_mul_b2_subst_eq {α β b p q x t : ℝ}
    (hβ : 0 < β) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (ht : 0 < t) :
    t⁻¹ * (b / t *
      (ProbabilityTheory.gammaPDFReal α (β / (b / t)) x * b2PDFReal b p q (b / t))) =
      ((β / b) ^ α * x ^ (α - 1) / (Real.Gamma α * ProbabilityTheory.beta p q)) *
        (t ^ ((α + q) - 1) * Real.exp (-(x * (β / b) * t))) * (1 + t) ^ (-p - q) := by
  have hbt : 0 < b / t := div_pos hb ht
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le, b2PDFReal_eq_paper hb hp hq hbt]
  have hdiv_bt : b / (b / t) = t := by field_simp [hb.ne', ht.ne']
  have hpow_bt : (b / t) ^ (-q - 1) = b ^ (-q - 1) * t ^ (q + 1) := by
    rw [Real.div_rpow hb.le ht.le, show (-q - 1 : ℝ) = -(q + 1) by ring,
      Real.rpow_neg ht.le, div_inv_eq_mul]
  have hpow_b : b ^ q * b ^ (-q - 1) * b = 1 := by
    nth_rw 3 [← Real.rpow_one b]
    rw [← Real.rpow_add hb, ← Real.rpow_add hb, show q + (-q - 1) + 1 = 0 by ring, Real.rpow_zero]
  have hpow_t : t⁻¹ * t⁻¹ * (t ^ α * t ^ (q + 1)) = t ^ (α + q - 1) := by
    nth_rw 1 [← Real.rpow_neg_one t]
    rw [← Real.rpow_neg_one t, ← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1; ring
  rw [hdiv_bt, hpow_bt, show β / (b / t) = (β / b) * t by field_simp,
    Real.mul_rpow (div_pos hβ hb).le ht.le]
  calc
    t⁻¹ * (b / t *
        (((β / b) ^ α * t ^ α / Real.Gamma α * x ^ (α - 1) *
          Real.exp (-((β / b) * t * x))) *
          ((b ^ q / ProbabilityTheory.beta p q) * (b ^ (-q - 1) * t ^ (q + 1)) *
            (1 + t) ^ (-p - q))))
      = ((β / b) ^ α * x ^ (α - 1) / (Real.Gamma α * ProbabilityTheory.beta p q)) *
          (b ^ q * b ^ (-q - 1) * b) * (t⁻¹ * t⁻¹ * (t ^ α * t ^ (q + 1))) *
          Real.exp (-(x * (β / b) * t)) * (1 + t) ^ (-p - q) := by
        rw [show -((β / b) * t * x) = -(x * (β / b) * t) by ring]; ring
    _ = ((β / b) ^ α * x ^ (α - 1) / (Real.Gamma α * ProbabilityTheory.beta p q)) *
          (t ^ ((α + q) - 1) * Real.exp (-(x * (β / b) * t))) * (1 + t) ^ (-p - q) := by
        rw [hpow_b, mul_one, hpow_t]; ring

private lemma integrableOn_gamma_mul_b2_Ioi {α β b p q x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) :
    IntegrableOn (fun y : ℝ ↦ ProbabilityTheory.gammaPDFReal α (β / y) x * b2PDFReal b p q y)
      (Ioi 0) := by
  let C : ℝ := (β / b) ^ α * x ^ (α - 1) / (Real.Gamma α * ProbabilityTheory.beta p q)
  have hC : 0 ≤ C := by
    have hGa := Real.Gamma_pos_of_pos hα
    have hbe := ProbabilityTheory.beta_pos hp hq
    positivity
  have hdom : IntegrableOn
      (fun t : ℝ ↦ C * (t ^ ((α + q) - 1) * Real.exp (-(x * (β / b) * t)))) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (add_pos hα hq)
      (mul_pos hx (div_pos hβ hb))).const_mul C
  have hmeas_gamma :
      Measurable (fun t : ℝ ↦ ProbabilityTheory.gammaPDFReal α (β / (b / t)) x) := by
    simp only [ProbabilityTheory.gammaPDFReal]
    exact Measurable.ite (MeasurableSet.const _) (by fun_prop) measurable_const
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ t⁻¹ • (b / t *
        (ProbabilityTheory.gammaPDFReal α (β / (b / t)) x * b2PDFReal b p q (b / t))))
      (volume.restrict (Ioi 0)) := by
    have hm : Measurable (fun t : ℝ ↦ t⁻¹ • (b / t *
        (ProbabilityTheory.gammaPDFReal α (β / (b / t)) x * b2PDFReal b p q (b / t)))) :=
      (measurable_id.inv).smul
        ((measurable_const.div measurable_id).mul
          (hmeas_gamma.mul
            ((measurable_b2PDFReal b p q).comp (measurable_const.div measurable_id))))
    exact hm.aestronglyMeasurable
  have hint_t : IntegrableOn
      (fun t : ℝ ↦ t⁻¹ • (b / t *
        (ProbabilityTheory.gammaPDFReal α (β / (b / t)) x * b2PDFReal b p q (b / t))))
      (Ioi 0) := by
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [smul_eq_mul, gamma_mul_b2_subst_eq hβ hb hp hq hx ht,
      Real.norm_of_nonneg (by positivity)]
    have h1t_le : (1 + t) ^ (-p - q) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    calc
      C * (t ^ ((α + q) - 1) * Real.exp (-(x * (β / b) * t))) * (1 + t) ^ (-p - q)
        ≤ C * (t ^ ((α + q) - 1) * Real.exp (-(x * (β / b) * t))) * 1 := by
          gcongr
      _ = C * (t ^ ((α + q) - 1) * Real.exp (-(x * (β / b) * t))) := mul_one _
  have hint_y := (MeasureTheory.integrableOn_Ioi_inv_smul_div_iff hb
    (fun y : ℝ ↦ y * (ProbabilityTheory.gammaPDFReal α (β / y) x * b2PDFReal b p q y))).mp hint_t
  refine hint_y.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
  have hy0 : 0 < y := mem_Ioi.mp hy
  dsimp only
  rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hy0.ne', one_mul]

/-- Gamma–B2 mixture integral identity for `twoF0PDFReal`. -/
theorem twoF0PDFReal_eq_integral_gamma_mul_b2 {α β b p q x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) :
    twoF0PDFReal α (β / b) p q x =
      ∫ y in Ioi (0 : ℝ), ProbabilityTheory.gammaPDFReal α (β / y) x * b2PDFReal b p q y := by
  have hs : 0 < β / b := div_pos hβ hb
  have hsub : ∫ y in Ioi (0 : ℝ),
        ProbabilityTheory.gammaPDFReal α (β / y) x * b2PDFReal b p q y =
      ∫ t in Ioi (0 : ℝ), t⁻¹ • (b / t *
        (ProbabilityTheory.gammaPDFReal α (β / (b / t)) x * b2PDFReal b p q (b / t))) := by
    have hcongr : ∫ y in Ioi (0 : ℝ),
          ProbabilityTheory.gammaPDFReal α (β / y) x * b2PDFReal b p q y =
        ∫ y in Ioi (0 : ℝ), y⁻¹ • (y *
          (ProbabilityTheory.gammaPDFReal α (β / y) x * b2PDFReal b p q y)) :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
        rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (mem_Ioi.mp hy).ne', one_mul]
    rw [hcongr, ← MeasureTheory.integral_Ioi_inv_smul_div hb
      (fun y : ℝ ↦ y * (ProbabilityTheory.gammaPDFReal α (β / y) x * b2PDFReal b p q y))]
  rw [hsub, twoF0PDFReal_of_pos hα hs hp hq hx, kummerU_ofReal_re_eq_integral]
  have hGαq : Real.Gamma (α + q) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα hq)).ne'
  have hC_eq : (β / b) * (Real.Gamma (α + q) * Real.Gamma (p + q) /
      (Real.Gamma α * Real.Gamma p * Real.Gamma q)) *
      (x * (β / b)) ^ (α - 1) * (Real.Gamma (α + q))⁻¹ =
      (β / b) ^ α * x ^ (α - 1) / (Real.Gamma α * ProbabilityTheory.beta p q) := by
    rw [ProbabilityTheory.beta, Real.mul_rpow hx.le hs.le,
      show (β / b) ^ α = (β / b) * (β / b) ^ (α - 1) by
        nth_rw 2 [← Real.rpow_one (β / b)]
        rw [← Real.rpow_add hs, show 1 + (α - 1) = α by ring]]
    field_simp
  have hpre : (β / b) * (Real.Gamma (α + q) * Real.Gamma (p + q) /
      (Real.Gamma α * Real.Gamma p * Real.Gamma q)) *
      (x * (β / b)) ^ (α - 1) *
      ((Real.Gamma (α + q))⁻¹ *
        ∫ t in Ioi (0 : ℝ), Real.exp (-(x * (β / b)) * t) * t ^ (α + q - 1) *
          (1 + t) ^ (1 + α - p - (α + q) - 1)) =
      ((β / b) ^ α * x ^ (α - 1) / (Real.Gamma α * ProbabilityTheory.beta p q)) *
        ∫ t in Ioi (0 : ℝ), Real.exp (-(x * (β / b)) * t) * t ^ (α + q - 1) *
          (1 + t) ^ (1 + α - p - (α + q) - 1) := by
    rw [← hC_eq]; ring
  rw [hpre, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [smul_eq_mul, gamma_mul_b2_subst_eq hβ hb hp hq hx (mem_Ioi.mp ht),
    show 1 + α - p - (α + q) - 1 = -p - q by ring,
    show -(x * (β / b)) * t = -(x * (β / b) * t) by ring]
  ring

/-- Multiplicative convolution presentation of `twoF0PDFReal` matching `\eqref{eq:mult}`. -/
lemma mellinMulConv_gamma_b2_eq_twoF0PDFReal {α β b p q x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) :
    MeasureTheory.mellinMulConv (fun u ↦ (ProbabilityTheory.gammaPDFReal α β u : ℂ))
        (fun y ↦ (b2PDFReal b p q y : ℂ)) x =
      (twoF0PDFReal α (β / b) p q x : ℂ) := by
  rw [MeasureTheory.mellinMulConv_eq_integral]
  have hcongr : Set.EqOn
      (fun y : ℝ ↦ y⁻¹ • ((ProbabilityTheory.gammaPDFReal α β (x / y) : ℂ) *
        (b2PDFReal b p q y : ℂ)))
      (fun y : ℝ ↦ ((ProbabilityTheory.gammaPDFReal α (β / y) x * b2PDFReal b p q y : ℝ) : ℂ))
      (Ioi 0) := by
    intro y hy
    have hy0 : 0 < y := mem_Ioi.mp hy
    have hxy : 0 < x / y := div_pos hx hy0
    have h_gamma : y⁻¹ * ProbabilityTheory.gammaPDFReal α β (x / y) =
        ProbabilityTheory.gammaPDFReal α (β / y) x := by
      rw [TauCeti.Probability.gammaPDFReal_of_nonneg hxy.le,
        TauCeti.Probability.gammaPDFReal_of_nonneg hx.le,
        Real.div_rpow hx.le hy0.le, Real.div_rpow hβ.le hy0.le]
      have hy_pow : y⁻¹ * (y ^ (α - 1))⁻¹ = (y ^ α)⁻¹ := by
        rw [← Real.rpow_neg_one y, ← Real.rpow_neg hy0.le, ← Real.rpow_neg hy0.le,
          ← Real.rpow_add hy0]
        congr 1; ring
      calc
        y⁻¹ * (β ^ α / Real.Gamma α * (x ^ (α - 1) / y ^ (α - 1)) * Real.exp (-(β * (x / y))))
          = β ^ α * (y⁻¹ * (y ^ (α - 1))⁻¹) / Real.Gamma α * x ^ (α - 1) *
              Real.exp (-(β / y * x)) := by
            rw [show β * (x / y) = β / y * x by ring]; ring
        _ = (β ^ α / y ^ α) / Real.Gamma α * x ^ (α - 1) * Real.exp (-(β / y * x)) := by
            rw [hy_pow]; ring
    dsimp only
    rw [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_assoc, h_gamma]
  have hofReal : (∫ y in Ioi (0 : ℝ),
        ((ProbabilityTheory.gammaPDFReal α (β / y) x * b2PDFReal b p q y : ℝ) : ℂ)) =
      ((∫ y in Ioi (0 : ℝ),
        ProbabilityTheory.gammaPDFReal α (β / y) x * b2PDFReal b p q y : ℝ) : ℂ) :=
    integral_ofReal
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hofReal,
    twoF0PDFReal_eq_integral_gamma_mul_b2 hα hβ hb hp hq hx]

/-- Real-part Mellin multiplicative convolution formula for `twoF0PDFReal`. -/
theorem twoF0PDFReal_eq_mellinMulConv_re {α β b p q x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) :
    twoF0PDFReal α (β / b) p q x =
      (MeasureTheory.mellinMulConv (fun u ↦ (ProbabilityTheory.gammaPDFReal α β u : ℂ))
        (fun y ↦ (b2PDFReal b p q y : ℂ)) x).re := by
  rw [mellinMulConv_gamma_b2_eq_twoF0PDFReal hα hβ hb hp hq hx, Complex.ofReal_re]

/-- Strict positivity of `twoF0PDFReal α scale p q x` for positive parameters and `0 < x`. -/
theorem twoF0PDFReal_pos {α scale p q x : ℝ}
    (hα : 0 < α) (hs : 0 < scale) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) :
    0 < twoF0PDFReal α scale p q x := by
  rw [twoF0PDFReal_of_pos hα hs hp hq hx]
  have hk := Complex.kummerU_ofReal_re_pos (add_pos hα hq) (1 + α - p) (mul_pos hx hs)
  have hGa := Real.Gamma_pos_of_pos hα
  have hGp := Real.Gamma_pos_of_pos hp
  have hGq := Real.Gamma_pos_of_pos hq
  have hGaq := Real.Gamma_pos_of_pos (add_pos hα hq)
  have hGpq := Real.Gamma_pos_of_pos (add_pos hp hq)
  have hxs : 0 < (x * scale) ^ (α - 1) := Real.rpow_pos_of_pos (mul_pos hx hs) _
  positivity

/-- Everywhere nonnegativity of `twoF0PDFReal`. -/
theorem twoF0PDFReal_nonneg (α scale p q x : ℝ) : 0 ≤ twoF0PDFReal α scale p q x := by
  by_cases h : 0 < α ∧ 0 < scale ∧ 0 < p ∧ 0 < q ∧ 0 < x
  · exact (twoF0PDFReal_pos h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).le
  · rw [twoF0PDFReal_def, ite_eq_right h]

/-- Borelian measurability of `twoF0PDFReal α scale p q`. -/
@[fun_prop]
theorem measurable_twoF0PDFReal (α scale p q : ℝ) :
    Measurable (twoF0PDFReal α scale p q) := by
  by_cases h : 0 < α ∧ 0 < scale ∧ 0 < p ∧ 0 < q
  · obtain ⟨hα, hs, hp, hq⟩ := h
    let f : ℝ → ℝ := fun x ↦
      scale * (Real.Gamma (α + q) * Real.Gamma (p + q) /
        (Real.Gamma α * Real.Gamma p * Real.Gamma q)) *
        (x * scale) ^ (α - 1) *
        (Complex.kummerU ((α + q : ℝ) : ℂ) ((1 + α - p : ℝ) : ℂ) ((x * scale : ℝ) : ℂ)).re
    have hfun : twoF0PDFReal α scale p q = (Ioi 0).piecewise f 0 := by
      ext x
      by_cases hx : 0 < x
      · simp only [Set.piecewise, mem_Ioi, hx, ↓reduceIte, f,
          twoF0PDFReal_of_pos hα hs hp hq hx]
      · simp only [Set.piecewise, mem_Ioi, hx, ↓reduceIte, Pi.zero_apply,
          twoF0PDFReal_of_nonpos (not_lt.mp hx)]
    have hk_cont : ContinuousOn
        (fun x : ℝ ↦ (Complex.kummerU ((α + q : ℝ) : ℂ) ((1 + α - p : ℝ) : ℂ)
          ((x * scale : ℝ) : ℂ)).re) (Ioi 0) := by
      intro x (hx : 0 < x)
      have ha_re : 0 < ((α + q : ℝ) : ℂ).re := by
        simp only [Complex.ofReal_re]
        positivity
      have hz_re : 0 < ((x * scale : ℝ) : ℂ).re := by
        simp only [Complex.ofReal_re]
        positivity
      have hd := Complex.hasDerivAt_kummerU ha_re ((1 + α - p : ℝ) : ℂ) hz_re
      have hc_mul : Continuous (fun y : ℝ ↦ ((y * scale : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)
      have hc_u : ContinuousAt (fun y : ℝ ↦
          Complex.kummerU ((α + q : ℝ) : ℂ) ((1 + α - p : ℝ) : ℂ) ((y * scale : ℝ) : ℂ)) x :=
        ContinuousAt.comp (g := Complex.kummerU ((α + q : ℝ) : ℂ) ((1 + α - p : ℝ) : ℂ))
          hd.continuousAt hc_mul.continuousAt
      have hc_at : ContinuousAt (fun y : ℝ ↦
          (Complex.kummerU ((α + q : ℝ) : ℂ) ((1 + α - p : ℝ) : ℂ)
            ((y * scale : ℝ) : ℂ)).re) x :=
        Complex.continuous_re.continuousAt.comp hc_u
      exact hc_at.continuousWithinAt
    have hf_cont : ContinuousOn f (Ioi 0) := by
      refine ((continuousOn_const.mul ?_).mul hk_cont)
      exact (continuousOn_id.mul continuousOn_const).rpow_const
        fun x hx ↦ Or.inl (mul_pos (mem_Ioi.mp hx) hs).ne'
    rw [hfun]
    exact hf_cont.measurable_piecewise continuousOn_const measurableSet_Ioi
  · have hzero : twoF0PDFReal α scale p q = 0 := by
      ext x
      rw [twoF0PDFReal_def, ite_eq_right fun h' ↦ h ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩,
        Pi.zero_apply]
    rw [hzero]
    exact measurable_const

/-- Borelian measurability of `twoF0PDF α scale p q`. -/
@[fun_prop]
theorem measurable_twoF0PDF (α scale p q : ℝ) : Measurable (twoF0PDF α scale p q) := by
  have h : twoF0PDF α scale p q = fun x ↦ ENNReal.ofReal (twoF0PDFReal α scale p q x) :=
    funext (twoF0PDF_def α scale p q)
  rw [h]
  exact (measurable_twoF0PDFReal α scale p q).ennreal_ofReal

private lemma twoF0PDF_ae_eq_lintegral_b2_mul_gamma {α β b p q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) :
    (fun x : ℝ ↦ twoF0PDF α (β / b) p q x) =ᵐ[volume]
      fun x ↦ ∫⁻ y : ℝ, b2PDF b p q y * ProbabilityTheory.gammaPDF α (β / y) x := by
  have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by
    rw [ae_iff]; simp
  filter_upwards [hne0] with x (hx0 : x ≠ 0)
  have hprod : (fun y ↦ b2PDF b p q y * ProbabilityTheory.gammaPDF α (β / y) x) =
      fun y ↦ ENNReal.ofReal
        (ProbabilityTheory.gammaPDFReal α (β / y) x * b2PDFReal b p q y) := by
    funext y
    by_cases hy : 0 < y
    · have hf_eq : ProbabilityTheory.gammaPDF α (β / y) x =
          ENNReal.ofReal (ProbabilityTheory.gammaPDFReal α (β / y) x) := rfl
      rw [b2PDF_eq_ofReal, hf_eq, mul_comm,
        ← ENNReal.ofReal_mul (ProbabilityTheory.gammaPDFReal_nonneg hα (div_pos hβ hy) x)]
    · rw [b2PDF_of_nonpos (not_lt.mp hy), b2PDFReal_of_nonpos (not_lt.mp hy),
        zero_mul, mul_zero, ENNReal.ofReal_zero]
  rw [hprod, twoF0PDF_eq_ofReal]
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · rw [twoF0PDFReal_of_nonpos hx_neg.le, ENNReal.ofReal_zero]
    have hzero : ∀ y, ENNReal.ofReal
        (ProbabilityTheory.gammaPDFReal α (β / y) x * b2PDFReal b p q y) = 0 := by
      intro y
      have hgp : ProbabilityTheory.gammaPDFReal α (β / y) x = 0 := by
        rw [ProbabilityTheory.gammaPDFReal]
        exact ite_eq_right (not_le.mpr hx_neg)
      rw [hgp, zero_mul, ENNReal.ofReal_zero]
    simp_rw [hzero, lintegral_zero]
  · have hsplit : ∫⁻ y : ℝ, ENNReal.ofReal
          (ProbabilityTheory.gammaPDFReal α (β / y) x * b2PDFReal b p q y) =
        ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal
          (ProbabilityTheory.gammaPDFReal α (β / y) x * b2PDFReal b p q y) := by
      have hIic : ∀ y ∈ Iic (0 : ℝ),
          ENNReal.ofReal (ProbabilityTheory.gammaPDFReal α (β / y) x * b2PDFReal b p q y) = 0 :=
        fun y hy ↦ by rw [b2PDFReal_of_nonpos (mem_Iic.mp hy), mul_zero, ENNReal.ofReal_zero]
      rw [← lintegral_add_compl _ measurableSet_Iic,
        setLIntegral_eq_zero measurableSet_Iic hIic, zero_add, compl_Iic]
    rw [hsplit]
    have hint := integrableOn_gamma_mul_b2_Ioi hα hβ hb hp hq hx_pos
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
        fun y ↦ ProbabilityTheory.gammaPDFReal α (β / y) x * b2PDFReal b p q y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      exact mul_nonneg (ProbabilityTheory.gammaPDFReal_nonneg hα (div_pos hβ hy) x)
        (b2PDFReal_nonneg b p q y)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      twoF0PDFReal_eq_integral_gamma_mul_b2 hα hβ hb hp hq hx_pos]

/-- Mixture measure identity: if `Y ~ B2(b, p, q)` and `X | Y = y ~ Gamma(α, β / y)`, then
the marginal distribution of `X` is `twoF0Measure α (β / b) p q`. -/
theorem b2Measure_bind_gammaMeasure_eq_twoF0Measure {α β b p q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) :
    (b2Measure b p q).bind (fun y ↦ ProbabilityTheory.gammaMeasure α (β / y)) =
      twoF0Measure α (β / b) p q := by
  let _ := isProbabilityMeasure_b2Measure hb hp hq
  let f : ℝ → ℝ → ℝ≥0∞ := fun y x ↦ ProbabilityTheory.gammaPDF α (β / y) x
  have hm_pair : Measurable (fun q : ℝ × ℝ ↦ ((α, β / q.1), q.2)) :=
    (measurable_const.prodMk (measurable_const.div measurable_fst)).prodMk measurable_snd
  have hf_meas : Measurable f.uncurry :=
    TauCeti.Probability.measurable_uncurry_gammaPDF.comp hm_pair
  have hgamma_eq : ∀ y, ProbabilityTheory.gammaMeasure α (β / y) = volume.withDensity (f y) :=
    fun y ↦ rfl
  simp_rw [hgamma_eq]
  rw [Measure.bind_withDensity (b2Measure b p q) volume hf_meas,
    twoF0Measure_of_pos hα (div_pos hβ hb) hp hq]
  refine withDensity_congr_ae ?_
  filter_upwards [twoF0PDF_ae_eq_lintegral_b2_mul_gamma hα hβ hb hp hq] with x hx
  have hm_fx : Measurable (fun y : ℝ ↦ f y x) :=
    hf_meas.comp (measurable_id.prodMk measurable_const)
  rw [b2Measure_eq_withDensity,
    MeasureTheory.lintegral_withDensity_eq_lintegral_mul volume
      (measurable_b2PDF b p q) hm_fx, hx]
  rfl

/-- For positive parameters `0 < α, scale, p, q`, `twoF0Measure α scale p q` is a probability
measure. -/
theorem isProbabilityMeasure_twoF0Measure {α scale p q : ℝ}
    (hα : 0 < α) (hs : 0 < scale) (hp : 0 < p) (hq : 0 < q) :
    IsProbabilityMeasure (twoF0Measure α scale p q) := by
  let _ := isProbabilityMeasure_b2Measure one_pos hp hq
  have hbind := b2Measure_bind_gammaMeasure_eq_twoF0Measure hα hs one_pos hp hq
  rw [div_one] at hbind
  have hm_κ : Measurable (fun y : ℝ ↦ ProbabilityTheory.gammaMeasure α (scale / y)) := by
    fun_prop
  constructor
  rw [← hbind, Measure.bind_apply MeasurableSet.univ hm_κ.aemeasurable]
  have hae : (fun y : ℝ ↦ (ProbabilityTheory.gammaMeasure α (scale / y)) univ) =ᵐ[b2Measure 1 p q]
      fun _ ↦ 1 := by
    filter_upwards [ae_mem_Ioi_b2Measure 1 p q] with y (hy : 0 < y)
    exact (ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα (div_pos hs hy)).measure_univ
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

/-- `twoF0PDFReal α scale p q` is Lebesgue integrable for positive parameters. -/
theorem integrable_twoF0PDFReal {α scale p q : ℝ}
    (hα : 0 < α) (hs : 0 < scale) (hp : 0 < p) (hq : 0 < q) :
    Integrable (twoF0PDFReal α scale p q) := by
  let _ := isProbabilityMeasure_twoF0Measure hα hs hp hq
  have hlint : ∫⁻ x, ENNReal.ofReal (twoF0PDFReal α scale p q x) = 1 := by
    have h := measure_univ (μ := twoF0Measure α scale p q)
    rw [twoF0Measure_of_pos hα hs hp hq, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h
    simpa only [twoF0PDF_eq_ofReal] using h
  refine ⟨(measurable_twoF0PDFReal α scale p q).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hnorm : ∫⁻ x, ENNReal.ofReal ‖twoF0PDFReal α scale p q x‖ =
      ∫⁻ x, ENNReal.ofReal (twoF0PDFReal α scale p q x) :=
    lintegral_congr fun x ↦ by
      rw [Real.norm_of_nonneg (twoF0PDFReal_nonneg α scale p q x)]
  rw [hnorm, hlint]
  exact ENNReal.one_lt_top

/-- The `₂ℱ₀` probability density integrates to `1` over `ℝ`. -/
theorem integral_twoF0PDFReal_eq_one {α scale p q : ℝ}
    (hα : 0 < α) (hs : 0 < scale) (hp : 0 < p) (hq : 0 < q) :
    ∫ x, twoF0PDFReal α scale p q x = 1 := by
  let _ := isProbabilityMeasure_twoF0Measure hα hs hp hq
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (twoF0PDFReal_nonneg α scale p q))
    (measurable_twoF0PDFReal α scale p q).aestronglyMeasurable]
  have h := measure_univ (μ := twoF0Measure α scale p q)
  rw [twoF0Measure_of_pos hα hs hp hq, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h
  simp only [twoF0PDF_eq_ofReal] at h
  rw [h, ENNReal.toReal_one]

end Papers.arxiv_2212_09544
