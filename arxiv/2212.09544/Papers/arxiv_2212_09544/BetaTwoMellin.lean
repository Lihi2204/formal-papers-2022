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

public import PaperLib.Analysis.MellinTransform.Convolution
public import Mathlib.Analysis.MellinTransform
public import Papers.arxiv_2212_09544.B2Distribution

import PaperLib.Analysis.MellinTransform.Asymptotics
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Measurability

/-!
# Mellin Transforms of Gamma and B2 Densities

Formalizes the Gamma and Beta-second-kind Mellin transform identities and multiplicative
convolution identity (Appendix A and proof of Proposition 3.1 `\label{prop:2f0}` of Gardini,
Greco, and Trivisano, `arXiv:2212.09544v1`) under standard Lean axioms.

## Main results

* `mellinConvergent_gammaPDFReal`, `mellin_gammaPDFReal`,
  `mellinConvergent_b2PDFReal`, `mellin_b2PDFReal`, `mellin_mulConv_eq_mul`: Mellin transforms
  of the Gamma and B2 densities and multiplicative convolution identity.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_09544

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

/-! ### Appendix A & Section 3.2: Mellin Transforms -/

private lemma gammaPDFReal_mellin_integrand_eq {α β : ℝ} (hβ : 0 < β) (z : ℂ)
    {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (z - 1) * (ProbabilityTheory.gammaPDFReal α β x : ℂ) =
      ((β : ℂ) ^ (α : ℂ) / Complex.Gamma (α : ℂ)) *
        ((x : ℂ) ^ ((α : ℂ) + z - 1 - 1) * Complex.exp (-((β : ℂ) * (x : ℂ)))) := by
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
  push_cast
  rw [← Complex.Gamma_ofReal, Complex.ofReal_cpow hβ.le, Complex.ofReal_cpow hx.le]
  push_cast
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hcp : (x : ℂ) ^ (z - 1) * (x : ℂ) ^ ((α : ℂ) - 1) = (x : ℂ) ^ ((α : ℂ) + z - 1 - 1) := by
    rw [← Complex.cpow_add _ _ hx0]
    congr 1; ring
  calc
    (x : ℂ) ^ (z - 1) * ((β : ℂ) ^ (α : ℂ) / Complex.Gamma (α : ℂ) *
        (x : ℂ) ^ ((α : ℂ) - 1) * Complex.exp (-((β : ℂ) * (x : ℂ))))
      = ((β : ℂ) ^ (α : ℂ) / Complex.Gamma (α : ℂ)) *
          (((x : ℂ) ^ (z - 1) * (x : ℂ) ^ ((α : ℂ) - 1)) *
            Complex.exp (-((β : ℂ) * (x : ℂ)))) := by
        ring
    _ = ((β : ℂ) ^ (α : ℂ) / Complex.Gamma (α : ℂ)) *
          ((x : ℂ) ^ ((α : ℂ) + z - 1 - 1) * Complex.exp (-((β : ℂ) * (x : ℂ)))) := by
        rw [hcp]

/-- Mellin transform convergence of the `Gamma(α, β)` density on `Re(z) > 1 - α`. -/
theorem mellinConvergent_gammaPDFReal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {z : ℂ}
    (hz : 1 - α < z.re) :
    MellinConvergent (fun x ↦ (ProbabilityTheory.gammaPDFReal α β x : ℂ)) z := by
  have hint_rpow := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
    (a := α + z.re - 1) (r := β) (by linarith) hβ
  have hconst := hint_rpow.const_mul (β ^ α / Real.Gamma α)
  have hcont_pow : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (z - 1)) (Ioi 0) :=
    Complex.continuous_ofReal.continuousOn.cpow_const fun x hx ↦
      Complex.ofReal_mem_slitPlane.mpr (mem_Ioi.mp hx)
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) • (ProbabilityTheory.gammaPDFReal α β x : ℂ))
      (volume.restrict (Ioi 0)) :=
    (hcont_pow.aestronglyMeasurable measurableSet_Ioi).smul
      (Complex.measurable_ofReal.comp
        (ProbabilityTheory.measurable_gammaPDFReal α β)).aestronglyMeasurable
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [smul_eq_mul, gammaPDFReal_mellin_integrand_eq hβ z hx, norm_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp]
  have hre_const : ‖(β : ℂ) ^ (α : ℂ) / Complex.Gamma (α : ℂ)‖ = β ^ α / Real.Gamma α := by
    rw [← Complex.ofReal_cpow hβ.le, Complex.Gamma_ofReal, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hre_const]
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.sub_re, Complex.add_re, Complex.one_re, le_refl]

/-- Closed-form Mellin transform (`\eqref{eq:mellin_gamma}`) of the `Gamma(α, β)` density. -/
theorem mellin_gammaPDFReal {α β : ℝ} (hβ : 0 < β) {z : ℂ}
    (hz : 1 - α < z.re) :
    mellin (fun x ↦ (ProbabilityTheory.gammaPDFReal α β x : ℂ)) z =
      ((β : ℂ)⁻¹) ^ (z - 1) * Complex.Gamma (α + z - 1) / Complex.Gamma (α : ℂ) := by
  have hcongr : ∫ x in Ioi (0 : ℝ),
        (x : ℂ) ^ (z - 1) • (ProbabilityTheory.gammaPDFReal α β x : ℂ) =
      ((β : ℂ) ^ (α : ℂ) / Complex.Gamma (α : ℂ)) *
        ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((α : ℂ) + z - 1 - 1) *
          Complex.exp (-((β : ℂ) * (x : ℂ))) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
      by simpa only [smul_eq_mul] using gammaPDFReal_mellin_integrand_eq hβ z hx
  rw [mellin, hcongr, Complex.integral_cpow_mul_exp_neg_mul_Ioi
    (a := (α : ℂ) + z - 1) (r := β) (by simp; linarith) hβ]
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have h1div : (1 / (β : ℂ)) ^ ((α : ℂ) + z - 1) =
      ((β : ℂ)⁻¹) ^ (α : ℂ) * ((β : ℂ)⁻¹) ^ (z - 1) := by
    rw [one_div, show (α : ℂ) + z - 1 = (α : ℂ) + (z - 1) by ring,
      Complex.cpow_add _ _ (inv_ne_zero hβc)]
  have hpow_cancel : (β : ℂ) ^ (α : ℂ) * ((β : ℂ)⁻¹) ^ (α : ℂ) = 1 := by
    have hpow_ne : (β : ℂ) ^ (α : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hβc)
    rw [Complex.inv_cpow_ofReal_nonneg hβ.le, mul_inv_cancel₀ hpow_ne]
  rw [h1div]
  calc
    (β : ℂ) ^ (α : ℂ) / Complex.Gamma (α : ℂ) *
        (((β : ℂ)⁻¹) ^ (α : ℂ) * ((β : ℂ)⁻¹) ^ (z - 1) * Complex.Gamma ((α : ℂ) + z - 1))
      = ((β : ℂ) ^ (α : ℂ) * ((β : ℂ)⁻¹) ^ (α : ℂ)) *
          (((β : ℂ)⁻¹) ^ (z - 1) * Complex.Gamma ((α : ℂ) + z - 1) / Complex.Gamma (α : ℂ)) := by
        ring
    _ = ((β : ℂ)⁻¹) ^ (z - 1) * Complex.Gamma ((α : ℂ) + z - 1) / Complex.Gamma (α : ℂ) := by
        rw [hpow_cancel, one_mul]

private lemma b2PDFReal_hasMellin {b p q : ℝ} (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    {z : ℂ} (hz1 : 1 - p < z.re) (hz2 : z.re < 1 + q) :
    HasMellin (fun y ↦ (b2PDFReal b p q y : ℂ)) z
      ((b : ℂ) ^ (z - 1) * Complex.Gamma (p + z - 1) * Complex.Gamma (q - z + 1) /
        (Complex.Gamma p * Complex.Gamma q)) := by
  let g : ℝ → ℂ := fun t ↦ (1 + (t : ℂ)) ^ (-((p + q : ℝ) : ℂ))
  have hs_re : 0 < ((p : ℂ) + z - 1).re := by simp; linarith
  have hsw_re : ((p : ℂ) + z - 1).re < ((p + q : ℝ) : ℂ).re := by simp; linarith
  have hg := MeasureTheory.hasMellin_one_add_cpow_neg hs_re hsw_re
  have hsub : ((p + q : ℝ) : ℂ) - ((p : ℂ) + z - 1) = (q : ℂ) - z + 1 := by
    push_cast; ring
  rw [hsub] at hg
  let h : ℝ → ℂ := fun t ↦ (t : ℂ) ^ ((p : ℂ) - 1) • g t
  have hh_conv : MellinConvergent h z :=
    MellinConvergent.cpow_smul.mpr
      (by simpa only [show z + ((p : ℂ) - 1) = (p : ℂ) + z - 1 by ring] using hg.1)
  have hh_val : mellin h z =
      Complex.Gamma (p + z - 1) * Complex.Gamma (q - z + 1) /
        Complex.Gamma ((p + q : ℝ) : ℂ) := by
    rw [mellin_cpow_smul, show z + ((p : ℂ) - 1) = (p : ℂ) + z - 1 by ring, hg.2]
  let h' : ℝ → ℂ := fun y ↦ h (b⁻¹ * y)
  have hh'_conv : MellinConvergent h' z :=
    (MellinConvergent.comp_mul_left (inv_pos.mpr hb)).mpr hh_conv
  have hh'_val : mellin h' z = (b : ℂ) ^ z * mellin h z := by
    rw [mellin_comp_mul_left h z (inv_pos.mpr hb), smul_eq_mul, Complex.ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg hb.le, Complex.cpow_neg, inv_inv]
  let c : ℂ := ((b * ProbabilityTheory.beta p q : ℝ) : ℂ)⁻¹
  have hc_conv : MellinConvergent (fun y ↦ c • h' y) z := hh'_conv.const_smul c
  have hc_val : mellin (fun y ↦ c • h' y) z = c * mellin h' z := by
    rw [mellin_const_smul, smul_eq_mul]
  have heq_Ioi : EqOn (fun y : ℝ ↦ (b2PDFReal b p q y : ℂ)) (fun y ↦ c • h' y) (Ioi 0) := by
    intro y hy
    have hy0 : 0 < y := mem_Ioi.mp hy
    dsimp only [c, h', h, g, smul_eq_mul]
    rw [b2PDFReal_of_pos hb hp hq hy0, ← div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_div]
    have h1 : (((y / b) ^ (p - 1) : ℝ) : ℂ) = ((b⁻¹ * y : ℝ) : ℂ) ^ ((p : ℂ) - 1) := by
      rw [Complex.ofReal_cpow (div_pos hy0 hb).le, div_eq_inv_mul]; push_cast; rfl
    have h2 : ((((1 + y / b) ^ (p + q) : ℝ) : ℂ))⁻¹ =
        (1 + ((b⁻¹ * y : ℝ) : ℂ)) ^ (-((p + q : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_inv, ← Real.rpow_neg (by positivity : 0 ≤ 1 + y / b),
        Complex.ofReal_cpow (by positivity : 0 ≤ 1 + y / b), div_eq_inv_mul]
      push_cast; rfl
    rw [h1, div_eq_mul_inv _ (((1 + y / b) ^ (p + q) : ℝ) : ℂ), h2]
    simp only [Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  have hconv : MellinConvergent (fun y ↦ (b2PDFReal b p q y : ℂ)) z := by
    rw [MellinConvergent]
    refine hc_conv.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    have hy_eq : (b2PDFReal b p q y : ℂ) = c • h' y := heq_Ioi hy
    rw [hy_eq]
  have hval : mellin (fun y ↦ (b2PDFReal b p q y : ℂ)) z =
      (b : ℂ) ^ (z - 1) * Complex.Gamma (p + z - 1) * Complex.Gamma (q - z + 1) /
        (Complex.Gamma p * Complex.Gamma q) := by
    have hm_eq : mellin (fun y ↦ (b2PDFReal b p q y : ℂ)) z = mellin (fun y ↦ c • h' y) z :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
        simp only [smul_eq_mul, heq_Ioi hy]
    rw [hm_eq, hc_val, hh'_val, hh_val]
    have hbeta : ((ProbabilityTheory.beta p q : ℝ) : ℂ) =
        Complex.Gamma p * Complex.Gamma q / Complex.Gamma ((p + q : ℝ) : ℂ) := by
      rw [ProbabilityTheory.beta]; push_cast
      rw [← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
        Complex.ofReal_add]
    have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    have hGp : Complex.Gamma (p : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa)
    have hGq : Complex.Gamma (q : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa)
    have hGpq : Complex.Gamma ((p + q : ℝ) : ℂ) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by
        simp only [Complex.ofReal_add, Complex.add_re, Complex.ofReal_re]
        positivity)
    have hbz : (b : ℂ)⁻¹ * (b : ℂ) ^ z = (b : ℂ) ^ (z - 1) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hbc, Complex.cpow_neg_one, mul_comm]
    dsimp only [c]
    rw [Complex.ofReal_mul, hbeta]
    calc
      ((b : ℂ) * (Complex.Gamma p * Complex.Gamma q / Complex.Gamma ((p + q : ℝ) : ℂ)))⁻¹ *
          ((b : ℂ) ^ z * (Complex.Gamma (p + z - 1) * Complex.Gamma (q - z + 1) /
            Complex.Gamma ((p + q : ℝ) : ℂ)))
        = ((b : ℂ)⁻¹ * (b : ℂ) ^ z) *
            (Complex.Gamma (p + z - 1) * Complex.Gamma (q - z + 1) /
              (Complex.Gamma p * Complex.Gamma q)) := by
          field_simp
      _ = (b : ℂ) ^ (z - 1) * Complex.Gamma (p + z - 1) * Complex.Gamma (q - z + 1) /
            (Complex.Gamma p * Complex.Gamma q) := by
          rw [hbz]; ring
  exact ⟨hconv, hval⟩

/-- Mellin transform convergence of `b2PDFReal b p q` on the strip `1 - p < Re(z) < 1 + q`. -/
theorem mellinConvergent_b2PDFReal {b p q : ℝ} (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    {z : ℂ} (hz1 : 1 - p < z.re) (hz2 : z.re < 1 + q) :
    MellinConvergent (fun y ↦ (b2PDFReal b p q y : ℂ)) z :=
  (b2PDFReal_hasMellin hb hp hq hz1 hz2).1

/-- Closed-form Mellin transform (`\eqref{eq:mellin_B2}`) of the `B2(b, p, q)` density. -/
theorem mellin_b2PDFReal {b p q : ℝ} (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    {z : ℂ} (hz1 : 1 - p < z.re) (hz2 : z.re < 1 + q) :
    mellin (fun y ↦ (b2PDFReal b p q y : ℂ)) z =
      (b : ℂ) ^ (z - 1) * Complex.Gamma (p + z - 1) * Complex.Gamma (q - z + 1) /
        (Complex.Gamma p * Complex.Gamma q) :=
  (b2PDFReal_hasMellin hb hp hq hz1 hz2).2

/-- Multiplicative convolution identity for Mellin transforms (`\eqref{eq:mellin_rel}`). -/
theorem mellin_mulConv_eq_mul {f g : ℝ → ℂ} {z : ℂ}
    (hf : MellinConvergent f z) (hg : MellinConvergent g z) :
    mellin (MeasureTheory.mellinMulConv f g) z = mellin f z * mellin g z :=
  MeasureTheory.mellin_mellinMulConv hf hg

end Papers.arxiv_2212_09544
