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

public import Papers.arxiv_2212_09544.DSDIntegralHelpers

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.BetaEuler
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.Mixture.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Measurability
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Theorem 3.1 Integral Equation and Distributional Bind Identity

Formalizes the main integral equation (`\eqref{eq:inteqth}`) and distributional mixture identity
for Theorem 3.1 of Gardini, Greco, and Trivisano (`arXiv:2212.09544v1`)
under standard Lean axioms.

## Main results

* `integral_gammaPDFReal_mul_dsdPDFReal`, `dsdMeasure_bind_gammaMeasure`: pointwise and
  measure-level Theorem 3.1 mixture identities.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_09544

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

private lemma lintegral_gammaPDFReal_mul_dsdPDFReal
    {α β αTilde βTilde b p q v : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαT : 0 < αTilde) (hβT : 0 < βTilde)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hpαT : p ≤ αTilde) (hv : 0 < v) :
    (∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (ProbabilityTheory.gammaPDFReal αTilde (βTilde / s) v *
          dsdPDFReal α β αTilde βTilde b p q s)) =
      ENNReal.ofReal (twoF0PDFReal α (β / b) p q v) := by
  set A : ℝ := b * βTilde / β
  set z : ℝ := v * β / b
  have hA : 0 < A := by positivity
  have hz : 0 < z := by positivity
  have hAz : A * z = v * βTilde := by dsimp only [A, z]; field_simp [hβ.ne', hb.ne']
  set C₀ : ℝ := dsdNormConst α β αTilde βTilde b p q *
    (βTilde ^ αTilde / Real.Gamma αTilde) * v ^ (αTilde - 1)
  have hC₀ : 0 < C₀ :=
    mul_pos (mul_pos (dsdNormConst_pos hα hβ hαT hβT hb hp hq)
      (div_pos (Real.rpow_pos_of_pos hβT _) (Real.Gamma_pos_of_pos hαT)))
      (Real.rpow_pos_of_pos hv _)
  have h_integrand : ∀ s ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (ProbabilityTheory.gammaPDFReal αTilde (βTilde / s) v *
        dsdPDFReal α β αTilde βTilde b p q s) =
      ENNReal.ofReal C₀ * ENNReal.ofReal (s ^ (-(αTilde + q + 1)) * Real.exp (-(A * z / s))) *
        ENNReal.ofReal (gaussHypergeomNeg (q + α) (q + p) (q + αTilde) (-(A / s))) := by
    intro s hs; have hs0 : 0 < s := hs
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hv.le,
      dsdPDFReal_of_pos hα hβ hαT hβT hb hp hq hs0]
    have hpαT' : 0 ≤ gaussHypergeomNeg (q + α) (q + p) (q + αTilde) (-(A / s)) := by
      rcases hpαT.lt_or_eq with hlt | rfl
      · exact (gaussHypergeomNeg_pos_of_lt (q + α) (add_pos hq hp) (by linarith)
          (neg_nonpos.mpr (by positivity))).le
      · rw [gaussHypergeomNeg_self_right _ _ (by linarith [div_pos hA hs0])]
        exact Real.rpow_nonneg (by linarith [div_pos hA hs0]) _
    rw [← ENNReal.ofReal_mul hC₀.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hs_inv : (βTilde / s) ^ αTilde = βTilde ^ αTilde * s ^ (-αTilde) := by
      rw [Real.div_rpow hβT.le hs0.le, div_eq_mul_inv, ← Real.rpow_neg hs0.le]
    have hspow : s ^ (-αTilde) * s ^ (-q - 1) = s ^ (-(αTilde + q + 1)) := by
      rw [← Real.rpow_add hs0]; congr 1; ring
    rw [hs_inv, div_eq_mul_inv (βTilde ^ αTilde * s ^ (-αTilde)),
      show βTilde / s * v = A * z / s by rw [hAz]; ring,
      show b * βTilde / (s * β) = A / s by dsimp only [A]; ring]
    dsimp only [C₀]
    calc (βTilde ^ αTilde * s ^ (-αTilde) * (Real.Gamma αTilde)⁻¹ * v ^ (αTilde - 1) *
          Real.exp (-(A * z / s))) *
          (dsdNormConst α β αTilde βTilde b p q * s ^ (-q - 1) *
            gaussHypergeomNeg (q + α) (q + p) (q + αTilde) (-(A / s)))
        = dsdNormConst α β αTilde βTilde b p q * (βTilde ^ αTilde * (Real.Gamma αTilde)⁻¹) *
            v ^ (αTilde - 1) * ((s ^ (-αTilde) * s ^ (-q - 1)) * Real.exp (-(A * z / s))) *
            gaussHypergeomNeg (q + α) (q + p) (q + αTilde) (-(A / s)) := by ring
      _ = _ := by rw [hspow, ← div_eq_mul_inv (βTilde ^ αTilde)]
  rw [setLIntegral_congr_fun measurableSet_Ioi h_integrand]
  have hΓα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hΓp : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  have hΓq : Real.Gamma q ≠ 0 := (Real.Gamma_pos_of_pos hq).ne'
  have hΓαT : Real.Gamma αTilde ≠ 0 := (Real.Gamma_pos_of_pos hαT).ne'
  have hΓqα : Real.Gamma (q + α) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hq hα)).ne'
  have hΓqαT : Real.Gamma (q + αTilde) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hq hαT)).ne'
  have hΓpq : Real.Gamma (p + q) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hp hq)).ne'
  have hpow_alg :
      (b * βTilde / β) ^ q * βTilde ^ αTilde * v ^ (αTilde - 1) *
        (A * z) ^ (-(αTilde + q)) * z ^ (α + q) =
      (β / b) * (v * (β / b)) ^ (α - 1) := by
    rw [hAz]; dsimp only [z]
    rw [Real.div_rpow (mul_pos hb hβT).le hβ.le, Real.mul_rpow hb.le hβT.le,
      Real.mul_rpow hv.le hβT.le, Real.div_rpow (mul_pos hv hβ).le hb.le,
      Real.mul_rpow hv.le hβ.le, Real.mul_rpow hv.le (div_pos hβ hb).le,
      Real.div_rpow hβ.le hb.le, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      ← Real.rpow_neg hβ.le, ← Real.rpow_neg hb.le, ← Real.rpow_neg hb.le]
    have hβ1 : β * β ^ (α - 1) = β ^ α := by
      nth_rw 1 [← Real.rpow_one β]; rw [← Real.rpow_add hβ]; congr 1; ring
    have hb1 : b⁻¹ * b ^ (-(α - 1)) = b ^ (-α) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hb]; congr 1; ring
    have hb_pow : b ^ q * b ^ (-(α + q)) = b ^ (-α) := by
      rw [← Real.rpow_add hb]; congr 1; ring
    have hβ_pow : β ^ (-q) * β ^ (α + q) = β ^ α := by
      rw [← Real.rpow_add hβ]; congr 1; ring
    have hβT_pow : βTilde ^ q * βTilde ^ αTilde * βTilde ^ (-(αTilde + q)) = 1 := by
      rw [← Real.rpow_add hβT, ← Real.rpow_add hβT,
        show q + αTilde + -(αTilde + q) = 0 by ring, Real.rpow_zero]
    have hv_pow : v ^ (αTilde - 1) * v ^ (-(αTilde + q)) * v ^ (α + q) = v ^ (α - 1) := by
      rw [← Real.rpow_add hv, ← Real.rpow_add hv]; congr 1; ring
    calc (b ^ q * βTilde ^ q * β ^ (-q)) * βTilde ^ αTilde * v ^ (αTilde - 1) *
          (v ^ (-(αTilde + q)) * βTilde ^ (-(αTilde + q))) *
          (v ^ (α + q) * β ^ (α + q) * b ^ (-(α + q)))
        = (v ^ (αTilde - 1) * v ^ (-(αTilde + q)) * v ^ (α + q)) *
            (β ^ (-q) * β ^ (α + q)) * (b ^ q * b ^ (-(α + q))) *
            (βTilde ^ q * βTilde ^ αTilde * βTilde ^ (-(αTilde + q))) := by ring
      _ = v ^ (α - 1) * (β * β ^ (α - 1)) * (b⁻¹ * b ^ (-(α - 1))) := by
          rw [hv_pow, hβ_pow, hb_pow, hβT_pow, mul_one, hβ1, hb1]
      _ = _ := by ring
  rcases hpαT.eq_or_lt with rfl | hlt
  · -- Case `p = αTilde`
    let Ψ : ℝ → ℝ → ℝ := fun s w ↦
      w ^ ((α + q) - 1) * Real.exp (-w) * (s ^ (-(p + q + 1)) * Real.exp (-(A * (z + w) / s)))
    have h1 : ∀ s ∈ Ioi (0 : ℝ),
        ENNReal.ofReal C₀ * ENNReal.ofReal (s ^ (-(p + q + 1)) * Real.exp (-(A * z / s))) *
          ENNReal.ofReal (gaussHypergeomNeg (q + α) (q + p) (q + p) (-(A / s))) =
        ENNReal.ofReal (C₀ * (Real.Gamma (q + α))⁻¹) *
          ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (Ψ s w) := by
      intro s hs; have hs0 : 0 < s := hs
      rw [gaussHypergeomNeg_self_right _ _ (by linarith [div_pos hA hs0]), sub_neg_eq_add,
        lintegral_rpow_neg_eq_laplace (add_pos hq hα) (by positivity : 0 < 1 + A / s),
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      have hcongr_w : ∀ w ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (C₀ * (s ^ (-(p + q + 1)) * Real.exp (-(A * z / s))) *
            (Real.Gamma (q + α))⁻¹) *
            ENNReal.ofReal (w ^ (q + α - 1) * Real.exp (-((1 + A / s) * w))) =
          ENNReal.ofReal (C₀ * (Real.Gamma (q + α))⁻¹) * ENNReal.ofReal (Ψ s w) := by
        intro w hw; have hw0 : 0 < w := hw
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [Ψ]
        have hexp : Real.exp (-(A * z / s)) * Real.exp (-((1 + A / s) * w)) =
            Real.exp (-w) * Real.exp (-(A * (z + w) / s)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hw_exp : w ^ (q + α - 1) = w ^ ((α + q) - 1) := by ring_nf
        calc C₀ * (s ^ (-(p + q + 1)) * Real.exp (-(A * z / s))) * (Real.Gamma (q + α))⁻¹ *
              (w ^ (q + α - 1) * Real.exp (-((1 + A / s) * w)))
            = C₀ * (Real.Gamma (q + α))⁻¹ *
                (w ^ ((α + q) - 1) * (Real.exp (-(A * z / s)) * Real.exp (-((1 + A / s) * w))) *
                  s ^ (-(p + q + 1))) := by rw [hw_exp]; ring
          _ = _ := by rw [hexp]; ring
      rw [← lintegral_const_mul' (ENNReal.ofReal (C₀ * (s ^ (-(p + q + 1)) *
            Real.exp (-(A * z / s))) * (Real.Gamma (q + α))⁻¹)) _ ENNReal.ofReal_ne_top,
        setLIntegral_congr_fun measurableSet_Ioi hcongr_w,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hΨ_meas : Measurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal (Ψ q.1 q.2)) := by
      dsimp only [Ψ]; fun_prop
    have hinner : ∀ w ∈ Ioi (0 : ℝ),
        (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Ψ s w)) =
          ENNReal.ofReal ((A * z) ^ (-(p + q)) * Real.Gamma (p + q)) *
            ENNReal.ofReal (w ^ ((α + q) - 1) * Real.exp (-w) *
              (1 + w / z) ^ ((1 + α - p) - (α + q) - 1)) := by
      intro w hw; have hw0 : 0 < w := hw
      have hpull : ∀ s ∈ Ioi (0 : ℝ), ENNReal.ofReal (Ψ s w) =
          ENNReal.ofReal (w ^ ((α + q) - 1) * Real.exp (-w)) *
            ENNReal.ofReal (s ^ (-(p + q + 1)) * Real.exp (-(A * (z + w) / s))) :=
        fun _ _ ↦ ENNReal.ofReal_mul (by positivity)
      rw [setLIntegral_congr_fun measurableSet_Ioi hpull,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_rpow_mul_exp_neg_div (add_pos hp hq) (by positivity : 0 < A * (z + w)),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hAzw : A * (z + w) = (A * z) * (1 + w / z) := by field_simp [hz.ne']
      rw [hAzw, Real.mul_rpow (mul_pos hA hz).le (by positivity),
        show -(p + q) = (1 + α - p) - (α + q) - 1 by ring]; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi h1,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_lintegral_swap hΨ_meas.aemeasurable,
      setLIntegral_congr_fun measurableSet_Ioi hinner,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), lintegral_kummerU_kernel (add_pos hα hq) hz,
      ← ENNReal.ofReal_mul (by positivity), twoF0PDFReal_of_pos hα (div_pos hβ hb) hp hq hv]
    congr 1; dsimp only [C₀]
    rw [dsdNormConst_def, show q + α = α + q by ring, show q + p = p + q by ring]
    dsimp only [ProbabilityTheory.beta]
    have hgam :
        (1 / (Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)) *
          (Real.Gamma p / Real.Gamma (p + q)) * (Real.Gamma (α + q) / Real.Gamma α)) *
          (1 / Real.Gamma p) * (Real.Gamma (α + q))⁻¹ *
          Real.Gamma (p + q) * Real.Gamma (α + q) =
        Real.Gamma (α + q) * Real.Gamma (p + q) /
          (Real.Gamma α * Real.Gamma p * Real.Gamma q) := by
      field_simp [hΓα, hΓp, hΓq, hΓqα, hΓpq]
    calc ((b * βTilde / β) ^ q / (Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)) *
          (Real.Gamma p / Real.Gamma (p + q)) * (Real.Gamma (α + q) / Real.Gamma α)) *
          (βTilde ^ p / Real.Gamma p) * v ^ (p - 1) * (Real.Gamma (α + q))⁻¹ *
          ((A * z) ^ (-(p + q)) * Real.Gamma (p + q)) *
          (z ^ (α + q) * Real.Gamma (α + q) *
            (Complex.kummerU ((α + q : ℝ) : ℂ) ((1 + α - p : ℝ) : ℂ) (z : ℂ)).re)
        = ((b * βTilde / β) ^ q * βTilde ^ p * v ^ (p - 1) *
            (A * z) ^ (-(p + q)) * z ^ (α + q)) *
            ((1 / (Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)) *
              (Real.Gamma p / Real.Gamma (p + q)) * (Real.Gamma (α + q) / Real.Gamma α)) *
              (1 / Real.Gamma p) * (Real.Gamma (α + q))⁻¹ *
              Real.Gamma (p + q) * Real.Gamma (α + q)) *
            (Complex.kummerU ((α + q : ℝ) : ℂ) ((1 + α - p : ℝ) : ℂ) (z : ℂ)).re := by ring
      _ = _ := by rw [hpow_alg, hgam]; dsimp only [z]; field_simp [hb.ne']
  · -- Case `p < αTilde`
    have hqp : 0 < q + p := add_pos hq hp
    have hqαT : 0 < q + αTilde := add_pos hq hαT
    have hαTp : 0 < αTilde - p := sub_pos.mpr hlt
    have hqα : 0 < q + α := add_pos hq hα
    have hΓ_euler : 0 < Real.Gamma (q + αTilde) /
        (Real.Gamma (q + p) * Real.Gamma (αTilde - p)) :=
      div_pos (Real.Gamma_pos_of_pos hqαT)
        (mul_pos (Real.Gamma_pos_of_pos hqp) (Real.Gamma_pos_of_pos hαTp))
    have h_euler : ∀ s ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (gaussHypergeomNeg (q + α) (q + p) (q + αTilde) (-(A / s))) =
          ENNReal.ofReal (Real.Gamma (q + αTilde) /
              (Real.Gamma (q + p) * Real.Gamma (αTilde - p)) * (Real.Gamma (q + α))⁻¹) *
            ∫⁻ t in Ioo (0 : ℝ) 1,
              ∫⁻ w in Ioi (0 : ℝ),
                ENNReal.ofReal (t ^ (q + p - 1) * (1 - t) ^ (αTilde - p - 1) *
                  (w ^ (q + α - 1) * Real.exp (-((1 + A * t / s) * w)))) := by
      intro s hs; have hs0 : 0 < s := hs
      rw [gaussHypergeomNeg_eq_euler_integral (q + α) hqp (by linarith)
          (by linarith [div_pos hA hs0]),
        show q + αTilde - (q + p) = αTilde - p by ring,
        ENNReal.ofReal_mul hΓ_euler.le,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t * -(A / s)) ^ (-(q + α))) (uIcc 0 1) := by
        intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
        have hpos : 0 < 1 - t * -(A / s) := by nlinarith [ht.1, div_pos hA hs0]
        exact ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).rpow_const
          (Or.inl hpos.ne')).continuousWithinAt
      have hint := (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hqp hαTp
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).mul_continuousOn hcont
      have hof := ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint)
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
          have : 0 ≤ 1 - t * -(A / s) := by nlinarith [ht.1, div_pos hA hs0]
          exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
            (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)) (Real.rpow_nonneg this _))
      rw [hof, ENNReal.ofReal_mul hΓ_euler.le, mul_assoc]
      congr 1; rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have ht0 : 0 < t := ht.1; have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      rw [show 1 - t * -(A / s) = 1 + A * t / s by ring, ENNReal.ofReal_mul (by positivity),
        lintegral_rpow_neg_eq_laplace hqα (by positivity : 0 < 1 + A * t / s),
        ← mul_assoc, mul_comm (ENNReal.ofReal _), mul_assoc,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
    set K₁ : ℝ := C₀ * (Real.Gamma (q + αTilde) /
      (Real.Gamma (q + p) * Real.Gamma (αTilde - p))) * (Real.Gamma (q + α))⁻¹
    have hK₁ : 0 < K₁ := by positivity
    let Φ : ℝ → ℝ → ℝ → ℝ := fun s t w ↦
      t ^ (q + p - 1) * (1 - t) ^ (αTilde - p - 1) * (w ^ ((α + q) - 1) * Real.exp (-w)) *
        (s ^ (-(αTilde + q + 1)) * Real.exp (-(A * (z + w * t) / s)))
    have hstep1 : ∀ s ∈ Ioi (0 : ℝ),
        ENNReal.ofReal C₀ * ENNReal.ofReal (s ^ (-(αTilde + q + 1)) * Real.exp (-(A * z / s))) *
          ENNReal.ofReal (gaussHypergeomNeg (q + α) (q + p) (q + αTilde) (-(A / s))) =
        ENNReal.ofReal K₁ * ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ w in Ioi (0 : ℝ),
          ENNReal.ofReal (Φ s t w) := by
      intro s hs; have hs0 : 0 < s := hs
      have hK₁_eq :
          ENNReal.ofReal C₀ * ENNReal.ofReal (s ^ (-(αTilde + q + 1)) * Real.exp (-(A * z / s))) *
            ENNReal.ofReal (Real.Gamma (q + αTilde) /
              (Real.Gamma (q + p) * Real.Gamma (αTilde - p)) * (Real.Gamma (q + α))⁻¹) =
          ENNReal.ofReal K₁ *
            ENNReal.ofReal (s ^ (-(αTilde + q + 1)) * Real.exp (-(A * z / s))) := by
        rw [mul_right_comm (ENNReal.ofReal C₀), ← ENNReal.ofReal_mul hC₀.le]
        dsimp only [K₁]; congr 1; ring_nf
      rw [h_euler s hs, ← mul_assoc, hK₁_eq, mul_assoc,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1; refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have ht0 : 0 < t := ht.1; have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
      have hw0 : 0 < w := hw
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [Φ]
      have hexp : Real.exp (-(A * z / s)) * Real.exp (-((1 + A * t / s) * w)) =
          Real.exp (-w) * Real.exp (-(A * (z + w * t) / s)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hw_exp : w ^ (q + α - 1) = w ^ ((α + q) - 1) := by ring_nf
      calc s ^ (-(αTilde + q + 1)) * Real.exp (-(A * z / s)) *
            (t ^ (q + p - 1) * (1 - t) ^ (αTilde - p - 1) *
              (w ^ (q + α - 1) * Real.exp (-((1 + A * t / s) * w))))
          = t ^ (q + p - 1) * (1 - t) ^ (αTilde - p - 1) *
              (w ^ ((α + q) - 1) * (Real.exp (-(A * z / s)) *
                Real.exp (-((1 + A * t / s) * w)))) * s ^ (-(αTilde + q + 1)) := by
            rw [hw_exp]; ring
        _ = _ := by rw [hexp]; ring
    have hΦ_meas : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ ENNReal.ofReal (Φ q.1.1 q.1.2 q.2)) := by
      dsimp only [Φ]; fun_prop
    have hswap1 :
        (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ w in Ioi (0 : ℝ),
            ENNReal.ofReal (Φ s t w)) =
        ∫⁻ w in Ioi (0 : ℝ), ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (Φ s t w) := by
      rw [lintegral_lintegral_swap ((hΦ_meas.lintegral_prod_right').aemeasurable)]
      have hmid :
          (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ s in Ioi (0 : ℝ), ∫⁻ w in Ioi (0 : ℝ),
              ENNReal.ofReal (Φ s t w)) =
          ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ w in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
              ENNReal.ofReal (Φ s t w) :=
        setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦
          lintegral_lintegral_swap ((hΦ_meas.comp (Measurable.prodMk
            (Measurable.prodMk measurable_fst measurable_const) measurable_snd)).aemeasurable)
      rw [hmid, lintegral_lintegral_swap ((hΦ_meas.comp (Measurable.prodMk
        (Measurable.prodMk measurable_snd measurable_fst.fst)
        measurable_fst.snd)).lintegral_prod_right').aemeasurable]
    have hinner_t : ∀ w ∈ Ioi (0 : ℝ),
        (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Φ s t w)) =
          ENNReal.ofReal ((A * z) ^ (-(αTilde + q)) * Real.Gamma (αTilde + q) *
              ProbabilityTheory.beta (q + p) (αTilde - p)) *
            ENNReal.ofReal (w ^ ((α + q) - 1) * Real.exp (-w) *
              (1 + w / z) ^ ((1 + α - p) - (α + q) - 1)) := by
      intro w hw; have hw0 : 0 < w := hw
      have ht_congr : ∀ t ∈ Ioo (0 : ℝ) 1,
          (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Φ s t w)) =
            ENNReal.ofReal ((A * z) ^ (-(αTilde + q)) * Real.Gamma (αTilde + q) *
                (w ^ ((α + q) - 1) * Real.exp (-w))) *
              ENNReal.ofReal (t ^ (q + p - 1) * (1 - t) ^ (αTilde - p - 1) *
                (1 + (w / z) * t) ^ (-((q + p) + (αTilde - p)))) := by
        intro t ht; have ht0 : 0 < t := ht.1; have h1t : 0 < 1 - t := sub_pos.mpr ht.2
        have hpull : ∀ s ∈ Ioi (0 : ℝ),
            ENNReal.ofReal (Φ s t w) =
              ENNReal.ofReal (t ^ (q + p - 1) * (1 - t) ^ (αTilde - p - 1) *
                (w ^ ((α + q) - 1) * Real.exp (-w))) *
              ENNReal.ofReal (s ^ (-(αTilde + q + 1)) * Real.exp (-(A * (z + w * t) / s))) :=
          fun _ _ ↦ ENNReal.ofReal_mul (by positivity)
        rw [setLIntegral_congr_fun measurableSet_Ioi hpull,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_rpow_mul_exp_neg_div (add_pos hαT hq) (by positivity : 0 < A * (z + w * t)),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hAzwt : A * (z + w * t) = (A * z) * (1 + (w / z) * t) := by field_simp [hz.ne']
        rw [hAzwt, Real.mul_rpow (mul_pos hA hz).le (by positivity),
          show -((q + p) + (αTilde - p)) = -(αTilde + q) by ring]; ring
      rw [setLIntegral_congr_fun measurableSet_Ioo ht_congr,
        lintegral_const_mul _ (by measurability),
        lintegral_beta_one_add_mul hqp hαTp (div_pos hw0 hz),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (ProbabilityTheory.beta_pos hqp hαTp).le)]
      congr 1; rw [show -(q + p) = (1 + α - p) - (α + q) - 1 by ring]; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hstep1,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hswap1,
      setLIntegral_congr_fun measurableSet_Ioi hinner_t,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc (ENNReal.ofReal K₁),
      ← ENNReal.ofReal_mul hK₁.le, lintegral_kummerU_kernel (add_pos hα hq) hz,
      ← ENNReal.ofReal_mul (mul_nonneg hK₁.le
        (mul_nonneg (by positivity) (ProbabilityTheory.beta_pos hqp hαTp).le)),
      twoF0PDFReal_of_pos hα (div_pos hβ hb) hp hq hv]
    congr 1; dsimp only [K₁, C₀, ProbabilityTheory.beta]
    rw [dsdNormConst_def, show q + α = α + q by ring, show q + p = p + q by ring,
      show p + q + (αTilde - p) = q + αTilde by ring]
    have hΓαTp : Real.Gamma (αTilde - p) ≠ 0 := (Real.Gamma_pos_of_pos hαTp).ne'
    have hΓαTq : Real.Gamma (αTilde + q) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hαT hq)).ne'
    have hgam :
        (1 / (Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)) *
          (Real.Gamma αTilde / Real.Gamma (q + αTilde)) * (Real.Gamma (α + q) / Real.Gamma α)) *
          (1 / Real.Gamma αTilde) *
          (Real.Gamma (q + αTilde) / (Real.Gamma (p + q) * Real.Gamma (αTilde - p))) *
          (Real.Gamma (α + q))⁻¹ * Real.Gamma (αTilde + q) *
          (Real.Gamma (p + q) * Real.Gamma (αTilde - p) / Real.Gamma (q + αTilde)) *
          Real.Gamma (α + q) =
        Real.Gamma (α + q) * Real.Gamma (p + q) /
          (Real.Gamma α * Real.Gamma p * Real.Gamma q) := by
      rw [show αTilde + q = q + αTilde by ring]
      field_simp [hΓα, hΓp, hΓq, hΓαT, hΓqα, hΓqαT, hΓpq, hΓαTp]
    calc ((b * βTilde / β) ^ q / (Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)) *
          (Real.Gamma αTilde / Real.Gamma (q + αTilde)) * (Real.Gamma (α + q) / Real.Gamma α)) *
          (βTilde ^ αTilde / Real.Gamma αTilde) * v ^ (αTilde - 1) *
          (Real.Gamma (q + αTilde) / (Real.Gamma (p + q) * Real.Gamma (αTilde - p))) *
          (Real.Gamma (α + q))⁻¹ *
          ((A * z) ^ (-(αTilde + q)) * Real.Gamma (αTilde + q) *
            (Real.Gamma (p + q) * Real.Gamma (αTilde - p) / Real.Gamma (q + αTilde))) *
          (z ^ (α + q) * Real.Gamma (α + q) *
            (Complex.kummerU ((α + q : ℝ) : ℂ) ((1 + α - p : ℝ) : ℂ) (z : ℂ)).re)
        = ((b * βTilde / β) ^ q * βTilde ^ αTilde * v ^ (αTilde - 1) *
            (A * z) ^ (-(αTilde + q)) * z ^ (α + q)) *
            ((1 / (Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)) *
              (Real.Gamma αTilde / Real.Gamma (q + αTilde)) *
              (Real.Gamma (α + q) / Real.Gamma α)) * (1 / Real.Gamma αTilde) *
              (Real.Gamma (q + αTilde) / (Real.Gamma (p + q) * Real.Gamma (αTilde - p))) *
              (Real.Gamma (α + q))⁻¹ * Real.Gamma (αTilde + q) *
              (Real.Gamma (p + q) * Real.Gamma (αTilde - p) / Real.Gamma (q + αTilde)) *
              Real.Gamma (α + q)) *
            (Complex.kummerU ((α + q : ℝ) : ℂ) ((1 + α - p : ℝ) : ℂ) (z : ℂ)).re := by ring
      _ = _ := by rw [hpow_alg, hgam]; dsimp only [z]; field_simp [hb.ne']

/-- **Main integral equation of Theorem 3.1 (`\eqref{eq:inteqth}`)**: mixing the Box Gamma kernel
`Gamma(α̃, β̃ / s)` against the DSD prior `f_{σ²}^{DSD}(s)` yields the exact benchmark marginal
density `₂ℱ₀(α, β / b, p, q)` for every `v > 0`. -/
theorem integral_gammaPDFReal_mul_dsdPDFReal
    {α β αTilde βTilde b p q v : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαT : 0 < αTilde) (hβT : 0 < βTilde)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hpαT : p ≤ αTilde) (hv : 0 < v) :
    ∫ s in Ioi (0 : ℝ),
        ProbabilityTheory.gammaPDFReal αTilde (βTilde / s) v *
          dsdPDFReal α β αTilde βTilde b p q s =
      twoF0PDFReal α (β / b) p q v := by
  have hcont : ContinuousOn (fun s : ℝ ↦
      (βTilde / s) ^ αTilde * (Real.Gamma αTilde)⁻¹ * v ^ (αTilde - 1) *
        Real.exp (-(βTilde / s * v))) (Ioi 0) := by
    fun_prop (disch := intro s hs; exact ne_of_gt hs)
  have hmeas_gam : AEStronglyMeasurable
      (fun s : ℝ ↦ ProbabilityTheory.gammaPDFReal αTilde (βTilde / s) v)
      (volume.restrict (Ioi 0)) :=
    (hcont.aestronglyMeasurable measurableSet_Ioi).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦
        (TauCeti.Probability.gammaPDFReal_of_nonneg hv.le).symm)
  have h2f0_nonneg : 0 ≤ twoF0PDFReal α (β / b) p q v := by
    rw [twoF0PDFReal_of_pos hα (div_pos hβ hb) hp hq hv]
    have h1 := Real.Gamma_pos_of_pos (add_pos hα hq)
    have h2 := Real.Gamma_pos_of_pos (add_pos hp hq)
    have h3 := Real.Gamma_pos_of_pos hα
    have h4 := Real.Gamma_pos_of_pos hp
    have h5 := Real.Gamma_pos_of_pos hq
    have h6 := Complex.kummerU_ofReal_re_pos (add_pos hα hq) (1 + α - p)
      (mul_pos hv (div_pos hβ hb))
    positivity
  rw [integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
      mul_nonneg (ProbabilityTheory.gammaPDFReal_nonneg hαT (div_pos hβT hs) v)
        (dsdPDFReal_nonneg hpαT s))
      (hmeas_gam.mul (measurable_dsdPDFReal _ _ _ _ _ _ _).aestronglyMeasurable),
    lintegral_gammaPDFReal_mul_dsdPDFReal hα hβ hαT hβT hb hp hq hpαT hv,
    ENNReal.toReal_ofReal h2f0_nonneg]

/-- **Distributional form of Theorem 3.1**: binding the Gamma scale kernel
`s ↦ Gamma(α̃, β̃ / s)` to `dsdMeasure α β αTilde βTilde b p q` produces
`twoF0Measure α (β / b) p q`. -/
theorem dsdMeasure_bind_gammaMeasure
    {α β αTilde βTilde b p q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαT : 0 < αTilde) (hβT : 0 < βTilde)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hpαT : p ≤ αTilde) :
    (dsdMeasure α β αTilde βTilde b p q).bind
        (fun s : ℝ ↦ ProbabilityTheory.gammaMeasure αTilde (βTilde / s)) =
      twoF0Measure α (β / b) p q := by
  let _ : IsProbabilityMeasure (dsdMeasure α β αTilde βTilde b p q) :=
    isProbabilityMeasure_dsdMeasure hα hβ hαT hβT hb hp hq hpαT
  let f : ℝ → ℝ → ℝ≥0∞ := fun s v ↦
    ENNReal.ofReal (ProbabilityTheory.gammaPDFReal αTilde (βTilde / s) v)
  have hf_meas : Measurable f.uncurry :=
    TauCeti.Probability.measurable_uncurry_gammaPDF.comp
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ ((αTilde, βTilde / p.1), p.2))
  have hK : (fun s : ℝ ↦ ProbabilityTheory.gammaMeasure αTilde (βTilde / s)) =
      fun s : ℝ ↦ volume.withDensity (f s) := by
    ext1 s; exact TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal αTilde (βTilde / s)
  rw [hK, MeasureTheory.Measure.bind_withDensity _ volume hf_meas,
    twoF0Measure_of_pos hα (div_pos hβ hb) hp hq]
  refine withDensity_congr_ae ?_
  have hae : ∀ᵐ v ∂(volume : Measure ℝ), v ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hae] with v hv0
  have hf_v : AEMeasurable (fun s ↦ f s v) volume :=
    (hf_meas.comp (Measurable.prodMk measurable_id measurable_const)).aemeasurable
  rw [dsdMeasure_of_pos hα hβ hαT hβT hb hp hq hpαT,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_dsdPDF _ _ _ _ _ _ _).aemeasurable hf_v]
  simp only [Pi.mul_apply]
  rcases lt_or_gt_of_ne hv0 with hv | hv
  · rw [twoF0PDF_of_nonpos hv.le]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun s ↦ ?_)
    change dsdPDF α β αTilde βTilde b p q s *
      ProbabilityTheory.gammaPDF αTilde (βTilde / s) v = 0
    rw [ProbabilityTheory.gammaPDF_of_neg hv, mul_zero]
  · rw [← lintegral_add_compl _ measurableSet_Ioi, compl_Ioi,
      setLIntegral_eq_zero measurableSet_Iic fun s hs ↦ by
        rw [dsdPDF_of_nonpos hs, zero_mul]; rfl,
      add_zero]
    have hcongr : ∫⁻ s in Ioi (0 : ℝ), dsdPDF α β αTilde βTilde b p q s * f s v =
        ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (ProbabilityTheory.gammaPDFReal αTilde (βTilde / s) v *
            dsdPDFReal α β αTilde βTilde b p q s) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      dsimp only [f]; rw [dsdPDF_eq_ofReal, ← ENNReal.ofReal_mul (dsdPDFReal_nonneg hpαT s),
        mul_comm]
    rw [hcongr, lintegral_gammaPDFReal_mul_dsdPDFReal hα hβ hαT hβT hb hp hq hpαT hv,
      twoF0PDF_eq_ofReal]

end Papers.arxiv_2212_09544
