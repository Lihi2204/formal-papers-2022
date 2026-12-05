module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Correa, Andreas Fring, Takanobu
   Taira, "Moduli spaces for PT-regularized solitons", arXiv:2208.03199 (v1),
   https://arxiv.org/abs/2208.03199, DOI: https://doi.org/10.1007/JHEP10(2022)109. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03199.TwoSolitonProfile

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two-Soliton Superposition, PT Symmetry, and Moduli Integrand Derivations

Formalization of Section 3.4 of `arXiv:2208.03199v1` under standard Lean axioms: two-soliton
superposition identities (`\phi_\pm^{(2)}` vs `\phi_I^\pm`), `\mathcal{PT}` symmetry, bright-dark
`\beta \mapsto \beta + \pi` conversion, 6-pole denominator characterization, a.e.
`Complex.slitPlane` regularity of the logarithmic argument, and pointwise and integral
`moduliMetric1D` and `reducedPotential1D` integrand identities.

## Main declarations

- **Superposition, `\mathcal{PT}` symmetry & bright-dark shift**:
  `phiOneRatioPlus_mul_eq`, `phiOneRatioMinus_mul_eq`, `exp_phiTwoSuperposPlus_eq`,
  `exp_phiTwoSuperposMinus_eq`, `phiTwoSuperposPlus_eq_add_phiOneStaticPlus`,
  `phiTwoSuperposMinus_eq_add_phiOneStaticMinus`, `phiTwoSuperposMinus_add_pi`,
  `exp_ptTransform_phiTwoSuperposPlus`, `exp_ptTransform_phiTwoSuperposMinus`,
  `ptTransform_phiTwoSuperposPlus`, `ptTransform_phiTwoSuperposMinus`,
  `not_isStaticFieldSolution_phiTwoSuperposPlus`.
- **Six-pole denominator, a.e. `slitPlane` regularity & integrand identities**:
  `twoSolitonDenomFactor`, `twoSolitonDenomFactor_def`, `twoSolitonDenomFactor_apply`,
  `twoSolitonDenom_eq_zero_iff`, `twoSolitonStripPole_im_eq`, `twoSolitonDenom_ne_zero_of_real`,
  `twoSolitonRatioPlus_ne_zero_of_real`, `tendsto_exp_mul_cosh_add_mul_I`,
  `ae_slitPlane_twoSolitonRatioPlus`, `deriv_u_phiTwoSuperposPlus_sq`,
  `potentialDensity_phiTwoSuperposPlus`, `moduliMetric1D_phiTwoSuperposPlus`,
  `reducedPotential1D_phiTwoSuperposPlus`.

## Source correspondence

Corresponds to `NHModuli.tex` (`arXiv:2208.03199v1`):
- Section 3.4 (`NHModuli.tex:243-270`): , , ,
  .
- Appendix A (`NHModuli.tex:491-500`): –.

## Formalization Notes

None for the results in this module; see `README.md#formalization-notes` for Appendix A
errata in `Papers/arxiv_2208_03199/TwoSolitonContour.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_03199

open Complex Filter MeasureTheory Set
open scoped Real Topology

/-! ### Section 3.4: Two-soliton superposition, `\mathcal{PT}` symmetry & bright-dark shift -/

private lemma cosh_pm_mul_eq (s : ℂ) (u : ℝ) (w : ℂ) :
    (2 + s * Complex.cosh ((u : ℂ) - w)) * (2 + s * Complex.cosh ((u : ℂ) + w)) =
      s ^ 2 * Complex.cosh w ^ 2 + 4 * s * (Real.cosh u : ℂ) * Complex.cosh w +
        s ^ 2 * (Real.cosh u : ℂ) ^ 2 + 4 - s ^ 2 := by
  rw [Complex.cosh_sub, Complex.cosh_add, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  have hu : (Real.sinh u : ℂ) ^ 2 = (Real.cosh u : ℂ) ^ 2 - 1 := by
    norm_cast; linarith [Real.cosh_sq_sub_sinh_sq u]
  have hw : Complex.sinh w ^ 2 = Complex.cosh w ^ 2 - 1 := Complex.sinh_sq w
  linear_combination (-s ^ 2 * Complex.sinh w ^ 2) * hu +
    (s ^ 2 * (1 - (Real.cosh u : ℂ) ^ 2)) * hw

private lemma twoSolRatio_eq_prod_quot (s : ℂ) (hs : s ^ 2 = 1) (u : ℝ) (w : ℂ)
    (h : (Real.cosh u : ℂ) - s * Complex.cosh w ≠ 0) :
    1 + (3 + 6 * s * (Real.cosh u : ℂ) * Complex.cosh w) /
        ((Real.cosh u : ℂ) - s * Complex.cosh w) ^ 2 =
      (2 + s * Complex.cosh ((u : ℂ) - w)) * (2 + s * Complex.cosh ((u : ℂ) + w)) /
        ((Real.cosh u : ℂ) - s * Complex.cosh w) ^ 2 := by
  rw [cosh_pm_mul_eq, one_add_div (pow_ne_zero 2 h)]
  congr 1; linear_combination (1 - (Real.cosh u : ℂ) ^ 2) * hs

private lemma cosh_add_sub_mul (σ : ℂ) (u : ℝ) (w : ℂ) :
    (Complex.cosh (w + (u : ℂ)) - σ) * (Complex.cosh (w - (u : ℂ)) - σ) =
      (Complex.cosh w - σ * (Real.cosh u : ℂ)) ^ 2 - (σ ^ 2 - 1) * (Real.sinh u : ℂ) ^ 2 := by
  rw [Complex.cosh_add, Complex.cosh_sub, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  have hw : Complex.sinh w ^ 2 = Complex.cosh w ^ 2 - 1 := Complex.sinh_sq w
  have hu : (Real.sinh u : ℂ) ^ 2 = (Real.cosh u : ℂ) ^ 2 - 1 := by
    norm_cast; linarith [Real.cosh_sq_sub_sinh_sq u]
  linear_combination -(Real.sinh u : ℂ) ^ 2 * hw + (σ ^ 2 - Complex.cosh w ^ 2) * hu

/-- Bright one-soliton ratio product identity matching  and :
`\phi_{\mathrm{ratio}}^+(w + u)\,\phi_{\mathrm{ratio}}^+(w - u) =
1 + (3 + 6\cosh u \cosh w) / (\cosh u - \cosh w)^2`. -/
theorem phiOneRatioPlus_mul_eq (u : ℝ) (w : ℂ) (h : (Real.cosh u : ℂ) ≠ Complex.cosh w) :
    phiOneRatioPlus (w + (u : ℂ)) * phiOneRatioPlus (w - (u : ℂ)) =
      1 + (3 + 6 * (Real.cosh u : ℂ) * Complex.cosh w) /
        ((Real.cosh u : ℂ) - Complex.cosh w) ^ 2 := by
  have hcw : (Real.cosh u : ℂ) - 1 * Complex.cosh w ≠ 0 := by
    simpa [one_mul] using sub_ne_zero.mpr h
  have hd : (Complex.cosh (w + (u : ℂ)) - 1) * (Complex.cosh (w - (u : ℂ)) - 1) =
      ((Real.cosh u : ℂ) - Complex.cosh w) ^ 2 := by
    linear_combination cosh_add_sub_mul 1 u w
  have hn : (Complex.cosh (w + (u : ℂ)) + 2) * (Complex.cosh (w - (u : ℂ)) + 2) =
      (2 + Complex.cosh ((u : ℂ) - w)) * (2 + Complex.cosh ((u : ℂ) + w)) := by
    rw [← Complex.cosh_neg ((u : ℂ) - w), show -((u : ℂ) - w) = w - (u : ℂ) by ring,
      show (u : ℂ) + w = w + (u : ℂ) by ring]; ring
  rw [phiOneRatioPlus_apply, phiOneRatioPlus_apply, div_mul_div_comm, hn, hd]
  simpa using (twoSolRatio_eq_prod_quot 1 (by norm_num) u w hcw).symm

/-- Dark one-soliton ratio product identity:
`\phi_{\mathrm{ratio}}^-(w + u)\,\phi_{\mathrm{ratio}}^-(w - u) =
1 + (3 - 6\cosh u \cosh w) / (\cosh u + \cosh w)^2`. -/
theorem phiOneRatioMinus_mul_eq (u : ℝ) (w : ℂ) (h : (Real.cosh u : ℂ) + Complex.cosh w ≠ 0) :
    phiOneRatioMinus (w + (u : ℂ)) * phiOneRatioMinus (w - (u : ℂ)) =
      1 + (3 - 6 * (Real.cosh u : ℂ) * Complex.cosh w) /
        ((Real.cosh u : ℂ) + Complex.cosh w) ^ 2 := by
  have hcw : (Real.cosh u : ℂ) - (-1) * Complex.cosh w ≠ 0 := by simpa using h
  have hd : (Complex.cosh (w + (u : ℂ)) + 1) * (Complex.cosh (w - (u : ℂ)) + 1) =
      ((Real.cosh u : ℂ) + Complex.cosh w) ^ 2 := by
    linear_combination cosh_add_sub_mul (-1) u w
  have hn : (Complex.cosh (w + (u : ℂ)) - 2) * (Complex.cosh (w - (u : ℂ)) - 2) =
      (2 - Complex.cosh ((u : ℂ) - w)) * (2 - Complex.cosh ((u : ℂ) + w)) := by
    rw [← Complex.cosh_neg ((u : ℂ) - w), show -((u : ℂ) - w) = w - (u : ℂ) by ring,
      show (u : ℂ) + w = w + (u : ℂ) by ring]; ring
  rw [phiOneRatioMinus_apply, phiOneRatioMinus_apply, div_mul_div_comm, hn, hd]
  simpa [sub_neg_eq_add, neg_one_mul, sub_eq_add_neg] using
    (twoSolRatio_eq_prod_quot (-1) (by norm_num) u w hcw).symm

private lemma staticPlus_arg_eq (k x u : ℝ) (β : ℂ) :
    β + ((√3 * (k * x / √3 + u / √3) : ℝ) : ℂ) = β + ((k * x : ℝ) : ℂ) + (u : ℂ) ∧
      β + ((√3 * (k * x / √3 - u / √3) : ℝ) : ℂ) = β + ((k * x : ℝ) : ℂ) - (u : ℂ) := by
  have h3 : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨?_, ?_⟩
  · rw [add_assoc, ← Complex.ofReal_add]; congr 2; field_simp [h3]
  · rw [show β + ((k * x : ℝ) : ℂ) - (u : ℂ) = β + ((k * x - u : ℝ) : ℂ) by
      push_cast; ring]
    congr 2; field_simp [h3]

/-- Exponential superposition identity for `\phi_+^{(2)}` matching  =
 globally modulo `2\pi i \mathbb{Z}` away from zeros and poles. -/
theorem exp_phiTwoSuperposPlus_eq {k β x u : ℝ}
    (h₁ : Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ) + (u : ℂ)) - 1 ≠ 0)
    (h₂ : Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ) - (u : ℂ)) - 1 ≠ 0)
    (hn₁ : Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ) + (u : ℂ)) + 2 ≠ 0)
    (hn₂ : Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ) - (u : ℂ)) + 2 ≠ 0)
    (hc : (Real.cosh u : ℂ) ≠ Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) :
    Complex.exp (phiTwoSuperposPlus k β x u) =
      Complex.exp (phiOneStaticPlus (k * x / √3 + u / √3) (Complex.I * (β : ℂ)) +
        phiOneStaticPlus (k * x / √3 - u / √3) (Complex.I * (β : ℂ))) := by
  have hr₁ : phiOneRatioPlus (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ) + (u : ℂ)) ≠ 0 := by
    rw [phiOneRatioPlus_apply]; exact div_ne_zero hn₁ h₁
  have hr₂ : phiOneRatioPlus (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ) - (u : ℂ)) ≠ 0 := by
    rw [phiOneRatioPlus_apply]; exact div_ne_zero hn₂ h₂
  have hprod := phiOneRatioPlus_mul_eq u (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ)) hc
  have hrp : 1 + (3 + 6 * (Real.cosh u : ℂ) *
      Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) /
      ((Real.cosh u : ℂ) - Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) ^ 2 ≠ 0 := by
    rw [← hprod]; exact mul_ne_zero hr₁ hr₂
  obtain ⟨ha₁, ha₂⟩ := staticPlus_arg_eq k x u (Complex.I * (β : ℂ))
  rw [phiTwoSuperposPlus_apply, Complex.exp_log hrp, Complex.exp_add, phiOneStaticPlus_apply,
    phiOneStaticPlus_apply, ha₁, ha₂, Complex.exp_log hr₁, Complex.exp_log hr₂, hprod]

/-- Exponential superposition identity for `\phi_-^{(2)}` globally modulo `2\pi i \mathbb{Z}` away
from zeros and poles. -/
theorem exp_phiTwoSuperposMinus_eq {k β x u : ℝ}
    (h₁ : Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ) + (u : ℂ)) + 1 ≠ 0)
    (h₂ : Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ) - (u : ℂ)) + 1 ≠ 0)
    (hn₁ : Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ) + (u : ℂ)) - 2 ≠ 0)
    (hn₂ : Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ) - (u : ℂ)) - 2 ≠ 0)
    (hc : (Real.cosh u : ℂ) + Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ)) ≠ 0) :
    Complex.exp (phiTwoSuperposMinus k β x u) =
      Complex.exp (phiOneStaticMinus (k * x / √3 + u / √3) (Complex.I * (β : ℂ)) +
        phiOneStaticMinus (k * x / √3 - u / √3) (Complex.I * (β : ℂ))) := by
  have hr₁ : phiOneRatioMinus (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ) + (u : ℂ)) ≠ 0 := by
    rw [phiOneRatioMinus_apply]; exact div_ne_zero hn₁ h₁
  have hr₂ : phiOneRatioMinus (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ) - (u : ℂ)) ≠ 0 := by
    rw [phiOneRatioMinus_apply]; exact div_ne_zero hn₂ h₂
  have hprod := phiOneRatioMinus_mul_eq u (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ)) hc
  have hrp : 1 + (3 - 6 * (Real.cosh u : ℂ) *
      Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) /
      ((Real.cosh u : ℂ) + Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) ^ 2 ≠ 0 := by
    rw [← hprod]; exact mul_ne_zero hr₁ hr₂
  obtain ⟨ha₁, ha₂⟩ := staticPlus_arg_eq k x u (Complex.I * (β : ℂ))
  rw [phiTwoSuperposMinus_apply, Complex.exp_log hrp, Complex.exp_add, phiOneStaticMinus_apply,
    phiOneStaticMinus_apply, ha₁, ha₂, Complex.exp_log hr₁, Complex.exp_log hr₂, hprod]

/-- Principal-branch superposition identity `\phi_+^{(2)}(x, u) = \phi_I^+(kx/\sqrt{3}+u/\sqrt{3})
+ \phi_I^+(kx/\sqrt{3}-u/\sqrt{3})` when the individual phase arguments sum into `(-\pi, \pi]`. -/
theorem phiTwoSuperposPlus_eq_add_phiOneStaticPlus {k β x u : ℝ}
    (hr₁ : phiOneRatioPlus (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ) + (u : ℂ)) ≠ 0)
    (hr₂ : phiOneRatioPlus (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ) - (u : ℂ)) ≠ 0)
    (hc : (Real.cosh u : ℂ) ≠ Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ)))
    (harg : (phiOneRatioPlus (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ) + (u : ℂ))).arg +
      (phiOneRatioPlus (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ) - (u : ℂ))).arg ∈
      Set.Ioc (-Real.pi) Real.pi) :
    phiTwoSuperposPlus k β x u =
      phiOneStaticPlus (k * x / √3 + u / √3) (Complex.I * (β : ℂ)) +
        phiOneStaticPlus (k * x / √3 - u / √3) (Complex.I * (β : ℂ)) := by
  obtain ⟨ha₁, ha₂⟩ := staticPlus_arg_eq k x u (Complex.I * (β : ℂ))
  rw [phiTwoSuperposPlus_apply,
    ← phiOneRatioPlus_mul_eq u (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ)) hc,
    Complex.log_mul hr₁ hr₂ harg, phiOneStaticPlus_apply, phiOneStaticPlus_apply, ha₁, ha₂]

/-- Principal-branch superposition identity for `\phi_-^{(2)}` when the individual phase arguments
sum into `(-\pi, \pi]`. -/
theorem phiTwoSuperposMinus_eq_add_phiOneStaticMinus {k β x u : ℝ}
    (hr₁ : phiOneRatioMinus (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ) + (u : ℂ)) ≠ 0)
    (hr₂ : phiOneRatioMinus (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ) - (u : ℂ)) ≠ 0)
    (hc : (Real.cosh u : ℂ) + Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ)) ≠ 0)
    (harg : (phiOneRatioMinus (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ) + (u : ℂ))).arg +
      (phiOneRatioMinus (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ) - (u : ℂ))).arg ∈
      Set.Ioc (-Real.pi) Real.pi) :
    phiTwoSuperposMinus k β x u =
      phiOneStaticMinus (k * x / √3 + u / √3) (Complex.I * (β : ℂ)) +
        phiOneStaticMinus (k * x / √3 - u / √3) (Complex.I * (β : ℂ)) := by
  obtain ⟨ha₁, ha₂⟩ := staticPlus_arg_eq k x u (Complex.I * (β : ℂ))
  rw [phiTwoSuperposMinus_apply,
    ← phiOneRatioMinus_mul_eq u (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ)) hc,
    Complex.log_mul hr₁ hr₂ harg, phiOneStaticMinus_apply, phiOneStaticMinus_apply, ha₁, ha₂]

/-- Exact bright–dark conversion `\phi_-^{(2)}(x, u, \beta + \pi) = \phi_+^{(2)}(x, u, \beta)`. -/
theorem phiTwoSuperposMinus_add_pi (k β x u : ℝ) :
    phiTwoSuperposMinus k (β + Real.pi) x u = phiTwoSuperposPlus k β x u := by
  have hc : Complex.cosh (Complex.I * ((β + Real.pi : ℝ) : ℂ) + ((k * x : ℝ) : ℂ)) =
      -Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ)) := by
    rw [show Complex.I * ((β + Real.pi : ℝ) : ℂ) + ((k * x : ℝ) : ℂ) =
        (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ)) + (Real.pi : ℂ) * Complex.I by
      push_cast; ring, Complex.cosh_add_pi_mul_I]
  rw [phiTwoSuperposMinus_apply, phiTwoSuperposPlus_apply, hc]
  congr 2; ring_nf

private lemma twoSolRatio_pt_conj (s : ℝ) (k β x u : ℝ) :
    1 + (3 + 6 * (s : ℂ) * (Real.cosh u : ℂ) *
        Complex.cosh (Complex.I * (β : ℂ) + ((k * (-x) : ℝ) : ℂ))) /
      ((Real.cosh u : ℂ) - (s : ℂ) *
        Complex.cosh (Complex.I * (β : ℂ) + ((k * (-x) : ℝ) : ℂ))) ^ 2 =
    starRingEnd ℂ (1 + (3 + 6 * (s : ℂ) * (Real.cosh u : ℂ) *
        Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) /
      ((Real.cosh u : ℂ) - (s : ℂ) *
        Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) ^ 2) := by
  have hc : Complex.cosh (Complex.I * (β : ℂ) + ((k * (-x) : ℝ) : ℂ)) =
      starRingEnd ℂ (Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) := by
    rw [← Complex.cosh_conj, ← Complex.cosh_neg]
    congr 1; simp only [map_add, map_mul, conj_I, conj_ofReal]; push_cast; ring
  rw [hc]
  simp only [map_add, map_div₀, map_mul, map_sub, map_pow, map_one, map_ofNat, conj_ofReal]

private lemma twoSolRatioMinus_pt_conj (k β x u : ℝ) :
    1 + (3 - 6 * (Real.cosh u : ℂ) *
        Complex.cosh (Complex.I * (β : ℂ) + ((k * (-x) : ℝ) : ℂ))) /
      ((Real.cosh u : ℂ) +
        Complex.cosh (Complex.I * (β : ℂ) + ((k * (-x) : ℝ) : ℂ))) ^ 2 =
    starRingEnd ℂ (1 + (3 - 6 * (Real.cosh u : ℂ) *
        Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) /
      ((Real.cosh u : ℂ) +
        Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) ^ 2) := by
  have h := twoSolRatio_pt_conj (-1) k β x u
  simp only [ofReal_neg, ofReal_one] at h
  convert h using 2 <;> ring

private lemma exp_log_conj_eq_conj_exp_log (z : ℂ) :
    starRingEnd ℂ (Complex.exp (Complex.log (starRingEnd ℂ z))) =
      Complex.exp (Complex.log z) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hcz : starRingEnd ℂ z ≠ 0 := by simp [hz]
    rw [Complex.exp_log hcz, conj_conj, Complex.exp_log hz]

/-- Unconditional `\mathcal{PT}`-invariance of `e^{\phi_+^{(2)}}`. -/
theorem exp_ptTransform_phiTwoSuperposPlus (k β x t u : ℝ) :
    Complex.exp (ptTransform (fun y _ ↦ phiTwoSuperposPlus k β y u) x t) =
      Complex.exp (phiTwoSuperposPlus k β x u) := by
  rw [ptTransform_apply, phiTwoSuperposPlus_apply, phiTwoSuperposPlus_apply]
  have h := twoSolRatio_pt_conj 1 k β x u
  simp only [ofReal_one, mul_one, one_mul] at h
  rw [h, Complex.exp_conj, exp_log_conj_eq_conj_exp_log]

/-- Unconditional `\mathcal{PT}`-invariance of `e^{\phi_-^{(2)}}`. -/
theorem exp_ptTransform_phiTwoSuperposMinus (k β x t u : ℝ) :
    Complex.exp (ptTransform (fun y _ ↦ phiTwoSuperposMinus k β y u) x t) =
      Complex.exp (phiTwoSuperposMinus k β x u) := by
  rw [ptTransform_apply, phiTwoSuperposMinus_apply, phiTwoSuperposMinus_apply]
  rw [twoSolRatioMinus_pt_conj k β x u, Complex.exp_conj, exp_log_conj_eq_conj_exp_log]

/-- Pointwise `\mathcal{PT}`-invariance of `\phi_+^{(2)}` off the negative real branch cut. -/
theorem ptTransform_phiTwoSuperposPlus {k β x t u : ℝ}
    (hslit : 1 + (3 + 6 * (Real.cosh u : ℂ) *
        Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) /
      ((Real.cosh u : ℂ) - Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) ^ 2 ∈
      Complex.slitPlane) :
    ptTransform (fun y _ ↦ phiTwoSuperposPlus k β y u) x t = phiTwoSuperposPlus k β x u := by
  rw [ptTransform_apply, phiTwoSuperposPlus_apply, phiTwoSuperposPlus_apply]
  have h := twoSolRatio_pt_conj 1 k β x u
  simp only [ofReal_one, mul_one, one_mul] at h
  rw [h, Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hslit), conj_conj]

/-- Pointwise `\mathcal{PT}`-invariance of `\phi_-^{(2)}` off the negative real branch cut. -/
theorem ptTransform_phiTwoSuperposMinus {k β x t u : ℝ}
    (hslit : 1 + (3 - 6 * (Real.cosh u : ℂ) *
        Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) /
      ((Real.cosh u : ℂ) + Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) ^ 2 ∈
      Complex.slitPlane) :
    ptTransform (fun y _ ↦ phiTwoSuperposMinus k β y u) x t = phiTwoSuperposMinus k β x u := by
  rw [ptTransform_apply, phiTwoSuperposMinus_apply, phiTwoSuperposMinus_apply]
  rw [twoSolRatioMinus_pt_conj k β x u, Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hslit),
    conj_conj]

private lemma deriv_x_phiTwoSuperposPlus {k β x u : ℝ}
    (hslit : 1 + (3 + 6 * (Real.cosh u : ℂ) *
        Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) /
      ((Real.cosh u : ℂ) - Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) ^ 2 ∈
      Complex.slitPlane)
    (hden : ((Real.cosh u : ℂ) - Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) ≠ 0) :
    let w : ℂ := Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ)
    deriv (fun y ↦ phiTwoSuperposPlus k β y u) x =
      6 * (k : ℂ) * Complex.sinh w * (1 + (Real.cosh u : ℂ) * ((Real.cosh u : ℂ) +
        Complex.cosh w)) /
      ((2 + Complex.cosh ((u : ℂ) - w)) * ((Real.cosh u : ℂ) - Complex.cosh w) *
        (2 + Complex.cosh ((u : ℂ) + w))) := by
  set w : ℂ := Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ)
  let wf : ℝ → ℂ := fun y ↦ Complex.I * (β : ℂ) + ((k * y : ℝ) : ℂ)
  have hwa : HasDerivAt wf (k : ℂ) x := by
    simp_rw [wf, Complex.ofReal_mul]
    exact (((hasDerivAt_id x).ofReal_comp.const_mul (k : ℂ)).congr_deriv (mul_one _)).const_add _
  have hcw_d : HasDerivAt (fun y : ℝ ↦ Complex.cosh (wf y)) ((k : ℂ) * Complex.sinh w) x := by
    have h := (Complex.hasDerivAt_cosh (wf x)).comp x hwa
    exact h.congr_deriv (by simp [wf, w, mul_comm])
  have hnum_d : HasDerivAt (fun y : ℝ ↦ 3 + 6 * (Real.cosh u : ℂ) * Complex.cosh (wf y))
      (6 * (Real.cosh u : ℂ) * ((k : ℂ) * Complex.sinh w)) x :=
    (hcw_d.const_mul _).const_add 3
  have hden_d : HasDerivAt (fun y : ℝ ↦ ((Real.cosh u : ℂ) - Complex.cosh (wf y)) ^ 2)
      (2 * ((Real.cosh u : ℂ) - Complex.cosh w) * -((k : ℂ) * Complex.sinh w)) x := by
    simpa [wf, w] using ((hasDerivAt_const x (Real.cosh u : ℂ)).fun_sub hcw_d).fun_pow 2
  have hphi_d := (Complex.hasDerivAt_log hslit).comp x
    ((hnum_d.div hden_d (pow_ne_zero 2 hden)).const_add 1)
  have hphi_eq : (fun y ↦ phiTwoSuperposPlus k β y u) =
      Complex.log ∘ fun y : ℝ ↦
        1 + ((fun y ↦ 3 + 6 * (Real.cosh u : ℂ) * Complex.cosh (wf y)) /
          fun y ↦ ((Real.cosh u : ℂ) - Complex.cosh (wf y)) ^ 2) y := by
    ext y; simp [phiTwoSuperposPlus_apply, wf]
  have hR_eq : 1 + (3 + 6 * (Real.cosh u : ℂ) * Complex.cosh w) /
      ((Real.cosh u : ℂ) - Complex.cosh w) ^ 2 =
      (2 + Complex.cosh ((u : ℂ) - w)) * (2 + Complex.cosh ((u : ℂ) + w)) /
        ((Real.cosh u : ℂ) - Complex.cosh w) ^ 2 := by
    simpa using twoSolRatio_eq_prod_quot 1 (by norm_num) u w (by simpa using hden)
  have hRne : 1 + (3 + 6 * (Real.cosh u : ℂ) * Complex.cosh w) /
      ((Real.cosh u : ℂ) - Complex.cosh w) ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hslit
  have h2pm : (2 + Complex.cosh ((u : ℂ) - w)) * (2 + Complex.cosh ((u : ℂ) + w)) ≠ 0 := by
    intro h0; apply hRne; rw [hR_eq, h0, zero_div]
  rw [hphi_eq, hphi_d.deriv]
  simp only [wf, show Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ) = w from rfl]
  rw [hR_eq, inv_div]
  have h2m := left_ne_zero_of_mul h2pm
  have h2p := right_ne_zero_of_mul h2pm
  field_simp [h2m, hden, h2p]; ring

/-- A two-soliton superposition `\phi_+^{(2)}` is not in general a static solution of the
nonlinear Bullough–Dodd equation (`k = \sqrt{3}`, `\beta = \pi/2`, `u = 1` witness). -/
theorem not_isStaticFieldSolution_phiTwoSuperposPlus :
    ¬ IsStaticFieldSolution bulloughDoddForce
      (fun x ↦ phiTwoSuperposPlus √3 (Real.pi / 2) x 1) := by
  intro hsol
  have h0 := (isStaticFieldSolution_iff _ _).mp hsol 0
  set C : ℝ := Real.cosh 1
  let wf : ℝ → ℂ := fun y ↦ Complex.I * ((Real.pi / 2 : ℝ) : ℂ) + ((√3 * y : ℝ) : ℂ)
  let R : ℝ → ℂ := fun y ↦ 1 + (3 + 6 * (C : ℂ) * Complex.cosh (wf y)) /
    ((C : ℂ) - Complex.cosh (wf y)) ^ 2
  have hden0 : ∀ y : ℝ, (C : ℂ) - Complex.cosh (wf y) ≠ 0 := fun y hy ↦ by
    have hce : Complex.cosh (wf y) = Complex.I * (Real.sinh (√3 * y) : ℂ) := by
      dsimp only [wf]
      rw [Complex.cosh_add, mul_comm Complex.I, Complex.cosh_mul_I, Complex.sinh_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; push_cast; ring
    have hre := congrArg re hy; rw [hce] at hre
    simp only [sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
      sub_self, sub_zero, zero_re] at hre
    linarith [Real.cosh_pos 1]
  have hcw0 : Complex.cosh (wf 0) = 0 := by
    simp [wf, mul_comm Complex.I, Complex.cosh_mul_I]
  have hsw0 : Complex.sinh (wf 0) = Complex.I := by
    simp [wf, mul_comm Complex.I, Complex.sinh_mul_I]
  have hR0 : R 0 = ((1 + 3 / C ^ 2 : ℝ) : ℂ) := by simp [R, hcw0]
  have hR_slit : ∀ᶠ y in 𝓝 (0 : ℝ), R y ∈ Complex.slitPlane := by
    have hcont : Continuous R := continuous_const.add
      (Continuous.div (by fun_prop) (by fun_prop) fun y ↦ pow_ne_zero 2 (hden0 y))
    exact hcont.continuousAt.tendsto.eventually (Complex.isOpen_slitPlane.mem_nhds
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [hR0, ofReal_re]; positivity))))
  let Gf : ℝ → ℂ := fun y ↦ 6 * (√3 : ℂ) * Complex.sinh (wf y) *
    (1 + (C : ℂ) * ((C : ℂ) + Complex.cosh (wf y)))
  let Hf : ℝ → ℂ := fun y ↦ ((C : ℂ) - Complex.cosh (wf y)) *
    (Complex.cosh (wf y) ^ 2 + 4 * (C : ℂ) * Complex.cosh (wf y) + ((C : ℂ) ^ 2 + 3))
  have hd1_ev : deriv (fun y ↦ phiTwoSuperposPlus √3 (Real.pi / 2) y 1) =ᶠ[𝓝 (0 : ℝ)]
      fun y ↦ Gf y / Hf y := by
    filter_upwards [hR_slit] with y hy
    have hdx := deriv_x_phiTwoSuperposPlus (k := √3) (β := Real.pi / 2) (x := y) (u := 1) hy
      (hden0 y)
    dsimp only at hdx
    have hden_f : (2 + Complex.cosh ((1 : ℂ) - wf y)) * ((C : ℂ) - Complex.cosh (wf y)) *
        (2 + Complex.cosh ((1 : ℂ) + wf y)) = Hf y := by
      have hm := cosh_pm_mul_eq 1 1 (wf y)
      simp only [one_pow, one_mul, mul_one, Complex.ofReal_one] at hm
      rw [show (2 + Complex.cosh ((1 : ℂ) - wf y)) * ((C : ℂ) - Complex.cosh (wf y)) *
          (2 + Complex.cosh ((1 : ℂ) + wf y)) = ((C : ℂ) - Complex.cosh (wf y)) *
          ((2 + Complex.cosh ((1 : ℂ) - wf y)) * (2 + Complex.cosh ((1 : ℂ) + wf y))) by ring,
        hm]
      simp only [Hf, C]; ring
    rw [hdx]
    dsimp only [Gf]
    rw [← hden_f]
    simp only [wf, C, Complex.ofReal_one]
  have hwa : ∀ y : ℝ, HasDerivAt wf (√3 : ℂ) y := fun y ↦ by
    simp_rw [wf, ofReal_mul]
    exact (((hasDerivAt_id y).ofReal_comp.const_mul (√3 : ℂ)).congr_deriv
      (mul_one _)).const_add _
  have hw0 : HasDerivAt (fun r ↦ Complex.cosh (wf r)) ((√3 : ℂ) * Complex.I) 0 := by
    have h := (Complex.hasDerivAt_cosh (wf 0)).comp 0 (hwa 0)
    exact h.congr_deriv (by simp [hsw0, mul_comm])
  have hs0 : HasDerivAt (fun r ↦ Complex.sinh (wf r)) 0 0 := by
    have h := (Complex.hasDerivAt_sinh (wf 0)).comp 0 (hwa 0)
    exact h.congr_deriv (by simp [hcw0])
  have hGf_d : HasDerivAt Gf (-18 * (C : ℂ)) 0 := by
    have h2 : HasDerivAt (fun y ↦ 1 + (C : ℂ) * ((C : ℂ) + Complex.cosh (wf y)))
        ((C : ℂ) * ((√3 : ℂ) * Complex.I)) 0 :=
      (((hw0.const_add (C : ℂ)).const_mul (C : ℂ)).const_add 1)
    refine ((hs0.const_mul (6 * (√3 : ℂ))).fun_mul h2).congr_deriv ?_
    have h3 : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    rw [hsw0]; ring_nf; rw [Complex.I_sq, h3]; ring
  have hHf_d : HasDerivAt Hf ((√3 : ℂ) * Complex.I * (3 * (C : ℂ) ^ 2 - 3)) 0 := by
    have h1 : HasDerivAt (fun y ↦ (C : ℂ) - Complex.cosh (wf y)) (-((√3 : ℂ) * Complex.I)) 0 :=
      ((hasDerivAt_const 0 (C : ℂ)).fun_sub hw0).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y ↦ Complex.cosh (wf y) ^ 2 + 4 * (C : ℂ) * Complex.cosh (wf y) +
        ((C : ℂ) ^ 2 + 3)) (4 * (C : ℂ) * ((√3 : ℂ) * Complex.I)) 0 := by
      refine (((hw0.fun_pow 2).fun_add (hw0.const_mul (4 * (C : ℂ)))).add_const _).congr_deriv ?_
      rw [hcw0]; ring
    refine (h1.fun_mul h2).congr_deriv ?_; rw [hcw0]; ring
  have hH0 : Hf 0 = (C : ℂ) * ((C : ℂ) ^ 2 + 3) := by simp [Hf, hcw0]
  have hH0_ne : Hf 0 ≠ 0 := by rw [hH0]; norm_cast; positivity
  have hd2_real : deriv (deriv (fun y ↦ phiTwoSuperposPlus √3 (Real.pi / 2) y 1)) 0 =
      (((18 * ((C : ℝ) ^ 2 + 1) * (3 * C ^ 2 - 3) - 18 * C ^ 2 * (C ^ 2 + 3)) /
        (C * (C ^ 2 + 3)) ^ 2 : ℝ) : ℂ) := by
    rw [hd1_ev.deriv_eq, (hGf_d.fun_div hHf_d hH0_ne).deriv, hH0]
    have hGf0 : Gf 0 = 6 * (√3 : ℂ) * Complex.I * (1 + (C : ℂ) ^ 2) := by
      simp [Gf, hcw0, hsw0]; ring
    rw [hGf0]
    have h3 : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hCneC : (C : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos 1).ne'
    have hC3C : (C : ℂ) ^ 2 + 3 ≠ 0 := by exact_mod_cast (by positivity : 0 < C ^ 2 + 3).ne'
    push_cast; field_simp [hCneC, hC3C]
    linear_combination -18 * (1 + (C : ℂ) ^ 2) * (3 * (C : ℂ) ^ 2 - 3) * (Complex.I_sq) +
      (-6 * Complex.I ^ 2 * (1 + (C : ℂ) ^ 2) * (3 * (C : ℂ) ^ 2 - 3)) * h3
  have hforce : bulloughDoddForce (phiTwoSuperposPlus √3 (Real.pi / 2) 0 1) =
      (((1 + 3 / C ^ 2) - (1 + 3 / C ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) := by
    have hpos : 0 < 1 + 3 / C ^ 2 := by positivity
    rw [phiTwoSuperposPlus_apply, show 1 + (3 + 6 * (Real.cosh 1 : ℂ) *
        Complex.cosh (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) + ((√3 * (0 : ℝ) : ℝ) : ℂ))) /
        ((Real.cosh 1 : ℂ) - Complex.cosh (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) +
          ((√3 * (0 : ℝ) : ℝ) : ℂ))) ^ 2 = R 0 from rfl, hR0, bulloughDoddForce_apply,
      Complex.exp_log (by exact_mod_cast hpos.ne'), show -2 * Complex.log ((1 + 3 / C ^ 2 : ℝ) : ℂ)
        = -(2 * Complex.log ((1 + 3 / C ^ 2 : ℝ) : ℂ)) from by ring, Complex.exp_neg,
      show (2 : ℂ) * Complex.log ((1 + 3 / C ^ 2 : ℝ) : ℂ) =
        ((2 : ℕ) : ℂ) * Complex.log ((1 + 3 / C ^ 2 : ℝ) : ℂ) from by norm_num,
      Complex.exp_nat_mul, Complex.exp_log (by exact_mod_cast hpos.ne'), ← inv_pow]
    push_cast; rfl
  rw [hd2_real, hforce] at h0
  have hreal := congrArg re h0
  simp only [sub_re, ofReal_re, zero_re] at hreal
  have hCne : C ≠ 0 := (Real.cosh_pos 1).ne'
  have hC3 : C ^ 2 + 3 ≠ 0 := by positivity
  have hpoly : 27 * C ^ 4 - 81 * C ^ 2 - 81 = 0 := by
    have hq : (18 * (C ^ 2 + 1) * (3 * C ^ 2 - 3) - 18 * C ^ 2 * (C ^ 2 + 3)) /
        (C * (C ^ 2 + 3)) ^ 2 - ((1 + 3 / C ^ 2) - (1 + 3 / C ^ 2)⁻¹ ^ 2) = 0 := hreal
    field_simp [hCne, hC3] at hq; linear_combination hq
  have hC_ub : C < 1.6 := by
    have he1 : (2.5 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have heu : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
    have hex1 : Real.exp (-1) < 0.4 := by
      rw [Real.exp_neg, inv_lt_comm₀ (by positivity) (by positivity)]; linarith
    dsimp only [C]; rw [Real.cosh_eq]; linarith
  have hC0 : 0 < C := Real.cosh_pos 1
  have hC2_ub : C ^ 2 < 3 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hC2_ub.le (sq_nonneg C)]

/-! ### Section 3.4: 6-pole denominator, a.e. slitPlane & integrand identities -/

/-- Common 6-pole denominator factor `(2 + \cosh(u - w))(\cosh u - \cosh w)(2 + \cosh(u + w))`
whose square appears in `twoSolitonMetricIntegrand` and `twoSolitonPotentialIntegrand`. -/
def twoSolitonDenomFactor (u k β : ℝ) (z : ℂ) : ℂ :=
  (2 + Complex.cosh ((u : ℂ) - ((k : ℂ) * z + Complex.I * (β : ℂ)))) *
    ((Real.cosh u : ℂ) - Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ))) *
    (2 + Complex.cosh ((u : ℂ) + ((k : ℂ) * z + Complex.I * (β : ℂ))))

/-- Definitional equation for `twoSolitonDenomFactor`. -/
theorem twoSolitonDenomFactor_def (u k β : ℝ) :
    twoSolitonDenomFactor u k β = fun z ↦
      (2 + Complex.cosh ((u : ℂ) - ((k : ℂ) * z + Complex.I * (β : ℂ)))) *
        ((Real.cosh u : ℂ) - Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ))) *
        (2 + Complex.cosh ((u : ℂ) + ((k : ℂ) * z + Complex.I * (β : ℂ)))) := by rfl

/-- Evaluation lemma for `twoSolitonDenomFactor`. -/
@[simp]
theorem twoSolitonDenomFactor_apply (u k β : ℝ) (z : ℂ) :
    twoSolitonDenomFactor u k β z =
      (2 + Complex.cosh ((u : ℂ) - ((k : ℂ) * z + Complex.I * (β : ℂ)))) *
        ((Real.cosh u : ℂ) - Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ))) *
        (2 + Complex.cosh ((u : ℂ) + ((k : ℂ) * z + Complex.I * (β : ℂ)))) := by rfl

private lemma cosh_eq_cosh_iff (w v : ℂ) :
    Complex.cosh w = Complex.cosh v ↔
      ∃ n : ℤ, w = v + 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) ∨
        w = -v + 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) := by
  have hc : ∀ z : ℂ, Complex.cosh z = Complex.cos (z * Complex.I) := fun z ↦
    (Complex.cos_mul_I z).symm
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [hc w, hc v, Complex.cos_eq_cos_iff]
  constructor
  · rintro ⟨m, hm | hm⟩
    · refine ⟨m, Or.inl ?_⟩
      apply mul_right_cancel₀ Complex.I_ne_zero
      linear_combination -hm - 2 * (Real.pi : ℂ) * (m : ℂ) * hI2
    · refine ⟨-m, Or.inr ?_⟩
      apply mul_right_cancel₀ Complex.I_ne_zero
      push_cast; linear_combination hm + 2 * (Real.pi : ℂ) * (m : ℂ) * hI2
  · rintro ⟨n, hn | hn⟩
    · refine ⟨n, Or.inl ?_⟩
      have hmul := congrArg (· * Complex.I) hn
      linear_combination -hmul - 2 * (Real.pi : ℂ) * (n : ℂ) * hI2
    · refine ⟨-n, Or.inr ?_⟩
      have hmul := congrArg (· * Complex.I) hn
      push_cast; linear_combination hmul + 2 * (Real.pi : ℂ) * (n : ℂ) * hI2

private lemma cosh_eq_neg_two_iff (w : ℂ) :
    2 + Complex.cosh w = 0 ↔
      ∃ n : ℤ, w = (Real.arcosh 2 : ℂ) + Complex.I * (Real.pi : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) ∨
        w = -(Real.arcosh 2 : ℂ) + Complex.I * (Real.pi : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) := by
  have hneg2 : (-2 : ℂ) = Complex.cosh ((Real.arcosh 2 : ℂ) + (Real.pi : ℂ) * Complex.I) := by
    rw [Complex.cosh_add_pi_mul_I, ← Complex.ofReal_cosh,
      Real.cosh_arcosh (by norm_num : (1 : ℝ) ≤ 2)]; norm_num
  rw [add_comm, add_eq_zero_iff_eq_neg, hneg2, cosh_eq_cosh_iff]
  constructor
  · rintro ⟨n, hn | hn⟩
    · exact ⟨n, Or.inl (by linear_combination hn)⟩
    · refine ⟨n - 1, Or.inr ?_⟩
      push_cast; linear_combination hn
  · rintro ⟨n, hn | hn⟩
    · exact ⟨n, Or.inl (by linear_combination hn)⟩
    · refine ⟨n + 1, Or.inr ?_⟩
      push_cast; linear_combination hn

/-- Complete 6-pole zero-set characterization of `twoSolitonDenomFactor` matching
– (`NHModuli.tex:492-500`). -/
theorem twoSolitonDenom_eq_zero_iff {u k β : ℝ} (hk : k ≠ 0) (z : ℂ) :
    twoSolitonDenomFactor u k β z = 0 ↔
      ∃ (j : Fin 6) (n : ℤ), z = twoSolitonStripPole u k β j n := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  set w : ℂ := (k : ℂ) * z + Complex.I * (β : ℂ)
  have hzw : ∀ rhs : ℂ, z = rhs ↔ w = (k : ℂ) * rhs + Complex.I * (β : ℂ) := fun rhs ↦
    ⟨fun h ↦ by simp [w, h], fun h ↦ by apply mul_left_cancel₀ hkC; linear_combination h⟩
  rw [twoSolitonDenomFactor_apply, mul_eq_zero, mul_eq_zero]
  have h01 : (Real.cosh u : ℂ) - Complex.cosh w = 0 ↔
      ∃ n : ℤ, z = twoSolitonStripPole u k β 0 n ∨ z = twoSolitonStripPole u k β 1 n := by
    rw [sub_eq_zero, eq_comm, Complex.ofReal_cosh, cosh_eq_cosh_iff]
    refine exists_congr fun n ↦ ?_
    simp only [hzw, twoSolitonStripPole_zero, twoSolitonStripPole_one, mul_div_cancel₀ _ hkC]
    constructor <;> rintro (h | h) <;> [exact Or.inl (by linear_combination h);
      exact Or.inr (by linear_combination h); exact Or.inl (by linear_combination h);
      exact Or.inr (by linear_combination h)]
  have h24 : 2 + Complex.cosh ((u : ℂ) - w) = 0 ↔
      ∃ n : ℤ, z = twoSolitonStripPole u k β 2 n ∨ z = twoSolitonStripPole u k β 4 n := by
    rw [cosh_eq_neg_two_iff]
    constructor
    · rintro ⟨n, hn | hn⟩
      · refine ⟨-n - 1, Or.inl ?_⟩
        rw [hzw, twoSolitonStripPole_two, mul_div_cancel₀ _ hkC]
        push_cast; linear_combination -hn
      · refine ⟨-n - 1, Or.inr ?_⟩
        rw [hzw, twoSolitonStripPole_four, mul_div_cancel₀ _ hkC]
        push_cast; linear_combination -hn
    · rintro ⟨n, hn | hn⟩
      · refine ⟨-n - 1, Or.inl ?_⟩
        rw [hzw, twoSolitonStripPole_two, mul_div_cancel₀ _ hkC] at hn
        push_cast; linear_combination -hn
      · refine ⟨-n - 1, Or.inr ?_⟩
        rw [hzw, twoSolitonStripPole_four, mul_div_cancel₀ _ hkC] at hn
        push_cast; linear_combination -hn
  have h35 : 2 + Complex.cosh ((u : ℂ) + w) = 0 ↔
      ∃ n : ℤ, z = twoSolitonStripPole u k β 3 n ∨ z = twoSolitonStripPole u k β 5 n := by
    rw [cosh_eq_neg_two_iff]
    constructor
    · rintro ⟨n, hn | hn⟩
      · refine ⟨n, Or.inl ?_⟩
        rw [hzw, twoSolitonStripPole_three, mul_div_cancel₀ _ hkC]; linear_combination hn
      · refine ⟨n, Or.inr ?_⟩
        rw [hzw, twoSolitonStripPole_five, mul_div_cancel₀ _ hkC]; linear_combination hn
    · rintro ⟨n, hn | hn⟩
      · refine ⟨n, Or.inl ?_⟩
        rw [hzw, twoSolitonStripPole_three, mul_div_cancel₀ _ hkC] at hn; linear_combination hn
      · refine ⟨n, Or.inr ?_⟩
        rw [hzw, twoSolitonStripPole_five, mul_div_cancel₀ _ hkC] at hn; linear_combination hn
  rw [h24, h01, h35]
  constructor
  · rintro ((⟨n, h | h⟩ | ⟨n, h | h⟩) | ⟨n, h | h⟩)
    · exact ⟨2, n, h⟩
    · exact ⟨4, n, h⟩
    · exact ⟨0, n, h⟩
    · exact ⟨1, n, h⟩
    · exact ⟨3, n, h⟩
    · exact ⟨5, n, h⟩
  · rintro ⟨j, n, hj⟩
    fin_cases j <;> simp only at hj
    · exact Or.inl (Or.inr ⟨n, Or.inl hj⟩)
    · exact Or.inl (Or.inr ⟨n, Or.inr hj⟩)
    · exact Or.inl (Or.inl ⟨n, Or.inl hj⟩)
    · exact Or.inr ⟨n, Or.inl hj⟩
    · exact Or.inl (Or.inl ⟨n, Or.inr hj⟩)
    · exact Or.inr ⟨n, Or.inr hj⟩

/-- Imaginary part of each strip-pole branch `twoSolitonStripPole u k β j n`. -/
theorem twoSolitonStripPole_im_eq {u k β : ℝ} (j : Fin 6) (n : ℤ) :
    ∃ m : ℤ, (twoSolitonStripPole u k β j n).im = (m * Real.pi - β) / k := by
  fin_cases j
  · refine ⟨2 * n, ?_⟩
    simp only [Fin.zero_eta, twoSolitonStripPole_zero, Complex.div_ofReal_im, Complex.add_im,
      Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
      Complex.ofReal_re, Complex.intCast_im, Complex.intCast_re, Complex.re_ofNat]
    push_cast; ring
  · refine ⟨2 * n, ?_⟩
    simp only [Fin.mk_one, twoSolitonStripPole_one, Complex.div_ofReal_im, Complex.add_im,
      Complex.sub_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
      Complex.ofReal_re, Complex.intCast_im, Complex.intCast_re, Complex.re_ofNat]
    push_cast; ring
  · refine ⟨2 * n + 1, ?_⟩
    simp only [Fin.reduceFinMk, twoSolitonStripPole_two, Complex.div_ofReal_im, Complex.add_im,
      Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
      Complex.ofReal_re, Complex.intCast_im, Complex.intCast_re, Complex.re_ofNat]
    push_cast; ring
  · refine ⟨2 * n + 1, ?_⟩
    simp only [Fin.reduceFinMk, twoSolitonStripPole_three, Complex.div_ofReal_im, Complex.add_im,
      Complex.sub_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
      Complex.ofReal_re, Complex.intCast_im, Complex.intCast_re, Complex.re_ofNat]
    push_cast; ring
  · refine ⟨2 * n + 1, ?_⟩
    simp only [Fin.reduceFinMk, twoSolitonStripPole_four, Complex.div_ofReal_im, Complex.add_im,
      Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
      Complex.ofReal_re, Complex.intCast_im, Complex.intCast_re, Complex.re_ofNat]
    push_cast; ring
  · refine ⟨2 * n + 1, ?_⟩
    simp only [Fin.reduceFinMk, twoSolitonStripPole_five, Complex.div_ofReal_im, Complex.add_im,
      Complex.sub_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
      Complex.ofReal_re, Complex.intCast_im, Complex.intCast_re, Complex.re_ofNat]
    push_cast; ring

private lemma twoSolitonStripPole_im_ne_zero {u k β : ℝ} (hk : k ≠ 0) (hβ : Real.sin β ≠ 0)
    (j : Fin 6) (n : ℤ) : (twoSolitonStripPole u k β j n).im ≠ 0 := by
  obtain ⟨m, hm⟩ := twoSolitonStripPole_im_eq (u := u) (k := k) (β := β) j n
  rw [hm]; exact div_ne_zero (sub_ne_zero.mpr (Real.sin_ne_zero_iff.mp hβ m)) hk

/-- For `k ≠ 0` and `\sin \beta \neq 0`, the denominator `twoSolitonDenomFactor u k \beta x`
never vanishes on the real axis. -/
theorem twoSolitonDenom_ne_zero_of_real {u k β : ℝ} (hk : k ≠ 0) (hβ : Real.sin β ≠ 0) (x : ℝ) :
    twoSolitonDenomFactor u k β (x : ℂ) ≠ 0 := by
  intro hz
  obtain ⟨j, n, hx⟩ := (twoSolitonDenom_eq_zero_iff hk (x : ℂ)).mp hz
  have h0 := congrArg Complex.im hx
  rw [Complex.ofReal_im] at h0
  exact twoSolitonStripPole_im_ne_zero hk hβ j n h0.symm

/-- For `k ≠ 0` and `\sin \beta \neq 0`, the logarithmic argument of `\phi_+^{(2)}(x, u)` is
everywhere nonzero on `ℝ` and its denominator `\cosh u - \cosh(i\beta + kx)` is nonzero. -/
theorem twoSolitonRatioPlus_ne_zero_of_real {u k β : ℝ} (hk : k ≠ 0) (hβ : Real.sin β ≠ 0)
    (x : ℝ) :
    (Real.cosh u : ℂ) - Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ)) ≠ 0 ∧
      1 + (3 + 6 * (Real.cosh u : ℂ) *
          Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) /
        ((Real.cosh u : ℂ) - Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) ^ 2 ≠ 0 := by
  have hden := twoSolitonDenom_ne_zero_of_real (u := u) hk hβ x
  rw [twoSolitonDenomFactor_apply,
    show (k : ℂ) * (x : ℂ) + Complex.I * (β : ℂ) =
      Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ) by push_cast; ring] at hden
  have h2m := left_ne_zero_of_mul (left_ne_zero_of_mul hden)
  have hcu := right_ne_zero_of_mul (left_ne_zero_of_mul hden)
  have h2p := right_ne_zero_of_mul hden
  refine ⟨hcu, ?_⟩
  have hq : 1 + (3 + 6 * (Real.cosh u : ℂ) *
      Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) /
      ((Real.cosh u : ℂ) - Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) ^ 2 =
      (2 + Complex.cosh ((u : ℂ) - (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ)))) *
        (2 + Complex.cosh ((u : ℂ) + (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ)))) /
        ((Real.cosh u : ℂ) - Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) ^ 2 := by
    simpa using twoSolRatio_eq_prod_quot 1 (by norm_num) u _ (by simpa using hcu)
  rw [hq]; exact div_ne_zero (mul_ne_zero h2m h2p) (pow_ne_zero 2 hcu)

/-- Exponential normalization limit of `\cosh(k(x + i y) + i\beta)` as `x → +∞` (`k > 0`). -/
theorem tendsto_exp_mul_cosh_add_mul_I (k β y : ℝ) (hk : 0 < k) :
    Filter.Tendsto
      (fun x : ℝ ↦ Complex.exp (-((k * x : ℝ) : ℂ)) *
        Complex.cosh ((k : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + Complex.I * (β : ℂ)))
      Filter.atTop (nhds ((1 / 2 : ℂ) * Complex.exp (Complex.I * ((k * y + β : ℝ) : ℂ)))) := by
  have heq : (fun x : ℝ ↦ Complex.exp (-((k * x : ℝ) : ℂ)) *
      Complex.cosh ((k : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + Complex.I * (β : ℂ))) =
      fun x : ℝ ↦ (1 / 2 : ℂ) * Complex.exp (Complex.I * ((k * y + β : ℝ) : ℂ)) +
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * ((k * y + β : ℝ) : ℂ)) *
          ((Real.exp (-2 * k * x) : ℝ) : ℂ) := by
    ext x
    have hsplit : (k : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + Complex.I * (β : ℂ) =
        ((k * x : ℝ) : ℂ) + Complex.I * ((k * y + β : ℝ) : ℂ) := by push_cast; ring
    have hcosh : ∀ z : ℂ, Complex.cosh z = (Complex.exp z + Complex.exp (-z)) / 2 := fun z ↦ by
      linear_combination (Complex.cosh_add_sinh z + Complex.cosh_sub_sinh z) / 2
    have hexp2 : ((Real.exp (-2 * k * x) : ℝ) : ℂ) =
        Complex.exp (-((k * x : ℝ) : ℂ)) * Complex.exp (-((k * x : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, Complex.ofReal_exp]; push_cast; congr 1; ring
    rw [hsplit, hcosh, Complex.exp_add, show -(((k * x : ℝ) : ℂ) + Complex.I *
        ((k * y + β : ℝ) : ℂ)) = -((k * x : ℝ) : ℂ) + -Complex.I * ((k * y + β : ℝ) : ℂ) by
      ring, Complex.exp_add, hexp2, Complex.exp_neg]
    have hexp_ne : Complex.exp ((k * x : ℝ) : ℂ) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hexp_ne]
  rw [heq]
  have h0 : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-2 * k * x)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      ((Filter.Tendsto.atTop_mul_const_of_neg (by linarith : (-2 * k : ℝ) < 0) tendsto_id).congr
        fun x ↦ by dsimp only [id_eq]; ring)
  have hlim : Filter.Tendsto (fun x : ℝ ↦ ((Real.exp (-2 * k * x) : ℝ) : ℂ))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp h0
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hlim)

/-- For `0 < k` and `\sin \beta \neq 0`, the two-soliton logarithmic argument lies in
`Complex.slitPlane` almost everywhere on `ℝ` (in fact outside a countable set). -/
theorem ae_slitPlane_twoSolitonRatioPlus {u k β : ℝ} (hk : 0 < k) (hβ : Real.sin β ≠ 0) :
    ∀ᵐ x : ℝ, 1 + (3 + 6 * (Real.cosh u : ℂ) *
        Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) /
      ((Real.cosh u : ℂ) - Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) ^ 2 ∈
      Complex.slitPlane := by
  let w : ℂ → ℂ := fun z ↦ (k : ℂ) * z + Complex.I * (β : ℂ)
  let Rℂ : ℂ → ℂ := fun z ↦ 1 + (3 + 6 * (Real.cosh u : ℂ) * Complex.cosh (w z)) /
    ((Real.cosh u : ℂ) - Complex.cosh (w z)) ^ 2
  have hR_eq : ∀ x : ℝ, Rℂ (x : ℂ) = 1 + (3 + 6 * (Real.cosh u : ℂ) *
      Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) /
    ((Real.cosh u : ℂ) - Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) ^ 2 :=
    fun x ↦ by simp only [Rℂ, w, Complex.ofReal_mul]; ring_nf
  have hden_ne : ∀ x : ℝ, (Real.cosh u : ℂ) - Complex.cosh (w (x : ℂ)) ≠ 0 := fun x ↦ by
    have h := (twoSolitonRatioPlus_ne_zero_of_real (u := u) hk.ne' hβ x).1
    simpa only [w, Complex.ofReal_mul, add_comm (Complex.I * (β : ℂ))] using h
  have hR_an : AnalyticOnNhd ℝ (fun x : ℝ ↦ (Rℂ (x : ℂ)).im) Set.univ := fun x _ ↦ by
    have hk_an : AnalyticAt ℂ (fun _ : ℂ ↦ (k : ℂ)) (x : ℂ) := analyticAt_const
    have hcw : AnalyticAt ℂ (fun z : ℂ ↦ Complex.cosh (w z)) (x : ℂ) :=
      Complex.analyticAt_cosh.comp ((hk_an.mul analyticAt_id).add analyticAt_const)
    have hnum : AnalyticAt ℂ (fun z : ℂ ↦ 3 + 6 * (Real.cosh u : ℂ) * Complex.cosh (w z))
        (x : ℂ) := analyticAt_const.add (analyticAt_const.mul hcw)
    have hden : AnalyticAt ℂ (fun z : ℂ ↦ ((Real.cosh u : ℂ) - Complex.cosh (w z)) ^ 2)
        (x : ℂ) := (analyticAt_const.sub hcw).pow 2
    exact (analyticAt_const.add (hnum.div hden (pow_ne_zero 2 (hden_ne x)))).im_ofReal
  have hsc : Filter.Tendsto
      (fun x : ℝ ↦ Complex.exp (-((k * x : ℝ) : ℂ)) * Complex.cosh (w (x : ℂ)))
      Filter.atTop (nhds ((1 / 2 : ℂ) * Complex.exp (Complex.I * (β : ℂ)))) := by
    simpa [w] using tendsto_exp_mul_cosh_add_mul_I k β 0 hk
  have hexp_mul : Filter.Tendsto (fun x : ℝ ↦ Complex.exp (-((k * x : ℝ) : ℂ)))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-k * x)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        ((Filter.Tendsto.atTop_mul_const_of_neg (neg_lt_zero.mpr hk) tendsto_id).congr
          fun x ↦ by dsimp only [id_eq]; ring)
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).congr
      fun x ↦ by simp [Complex.ofReal_exp]
  have hsub_tend : Filter.Tendsto
      (fun x : ℝ ↦ Complex.exp (-((k * x : ℝ) : ℂ)) *
        ((Real.cosh u : ℂ) - Complex.cosh (w (x : ℂ))))
      Filter.atTop (nhds (-((1 / 2 : ℂ) * Complex.exp (Complex.I * (β : ℂ))))) := by
    simpa [mul_sub] using (hexp_mul.mul tendsto_const_nhds).sub hsc
  have hnum_lim : Filter.Tendsto
      (fun x : ℝ ↦ Complex.exp (-((k * x : ℝ) : ℂ)) *
        (3 + 6 * (Real.cosh u : ℂ) * Complex.cosh (w (x : ℂ))))
      Filter.atTop
      (nhds (6 * (Real.cosh u : ℂ) * ((1 / 2 : ℂ) * Complex.exp (Complex.I * (β : ℂ))))) := by
    have heq : (fun x : ℝ ↦ Complex.exp (-((k * x : ℝ) : ℂ)) *
        (3 + 6 * (Real.cosh u : ℂ) * Complex.cosh (w (x : ℂ)))) =
        fun x : ℝ ↦ (3 : ℂ) * Complex.exp (-((k * x : ℝ) : ℂ)) +
          6 * (Real.cosh u : ℂ) *
            (Complex.exp (-((k * x : ℝ) : ℂ)) * Complex.cosh (w (x : ℂ))) := by
      ext x; ring
    rw [heq]; simpa using (tendsto_const_nhds.mul hexp_mul).add (tendsto_const_nhds.mul hsc)
  have hdiv_lim := hnum_lim.div (hsub_tend.pow 2)
    (pow_ne_zero 2 (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))))
  have htarget : 6 * (Real.cosh u : ℂ) * ((1 / 2 : ℂ) * Complex.exp (Complex.I * (β : ℂ))) /
      (-((1 / 2 : ℂ) * Complex.exp (Complex.I * (β : ℂ)))) ^ 2 =
      12 * (Real.cosh u : ℂ) * Complex.exp (-Complex.I * (β : ℂ)) := by
    rw [neg_sq, sq, show -Complex.I * (β : ℂ) = -(Complex.I * (β : ℂ)) by ring, Complex.exp_neg]
    have hexp_ne := Complex.exp_ne_zero (Complex.I * (β : ℂ))
    field_simp [hexp_ne]; ring
  have hlim_ratio : Filter.Tendsto
      (fun x : ℝ ↦ Complex.exp ((k * x : ℝ) : ℂ) * (Rℂ (x : ℂ) - 1))
      Filter.atTop (nhds (12 * (Real.cosh u : ℂ) * Complex.exp (-Complex.I * (β : ℂ)))) := by
    rw [htarget] at hdiv_lim
    refine hdiv_lim.congr fun x ↦ ?_
    have hexp_ne := Complex.exp_ne_zero ((k * x : ℝ) : ℂ)
    change (Complex.exp (-((k * x : ℝ) : ℂ)) * (3 + 6 * (Real.cosh u : ℂ) *
        Complex.cosh (w (x : ℂ)))) /
        (Complex.exp (-((k * x : ℝ) : ℂ)) * ((Real.cosh u : ℂ) - Complex.cosh (w (x : ℂ)))) ^ 2 =
      Complex.exp ((k * x : ℝ) : ℂ) * (Rℂ (x : ℂ) - 1)
    dsimp only [Rℂ]; rw [add_sub_cancel_left, Complex.exp_neg]
    field_simp [hexp_ne]
  have him_tend : Filter.Tendsto (fun x : ℝ ↦ Real.exp (k * x) * (Rℂ (x : ℂ)).im)
      Filter.atTop (nhds (-12 * Real.cosh u * Real.sin β)) := by
    have h0 : Filter.Tendsto (fun x : ℝ ↦ Real.exp (k * x) * (Rℂ (x : ℂ)).im)
        Filter.atTop
        (nhds ((12 * (Real.cosh u : ℂ) * Complex.exp (-Complex.I * (β : ℂ))).im)) :=
      (Complex.continuous_im.continuousAt.tendsto.comp hlim_ratio).congr fun x ↦ by
        simp only [Function.comp_def, ← Complex.ofReal_exp, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im, Complex.one_im, sub_zero]
    have him_t : (12 * (Real.cosh u : ℂ) * Complex.exp (-Complex.I * (β : ℂ))).im =
        -12 * Real.cosh u * Real.sin β := by
      rw [show -Complex.I * (β : ℂ) = ((-β : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_im, Complex.add_re, Complex.I_im, Complex.I_re,
        mul_zero, mul_one, add_zero, sub_zero, zero_add, Complex.re_ofNat, Complex.im_ofNat]
      ring
    rwa [him_t] at h0
  have hne_zero : ∃ x ∈ (Set.univ : Set ℝ), (Rℂ (x : ℂ)).im ≠ 0 := by
    have hne0 : (-12 * Real.cosh u * Real.sin β : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Real.cosh_pos u).ne') hβ
    obtain ⟨x, hx⟩ := (him_tend.eventually_ne hne0).exists
    exact ⟨x, trivial, fun hz ↦ hx (by simp [hz])⟩
  have hnull : volume {x : ℝ | (Rℂ (x : ℂ)).im = 0} = 0 := by
    simpa only [Set.mem_univ, true_and] using
      (hR_an.countable_setOf_eq_zero isPreconnected_univ hne_zero).measure_zero volume
  rw [MeasureTheory.ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hnull
  rw [Set.mem_ofPred_eq, ← hR_eq x] at hx
  by_contra him_ne; exact hx (Complex.mem_slitPlane_iff.mpr (Or.inr him_ne))

/-- Pointwise `u`-derivative identity matching  (`NHModuli.tex:255-258`). -/
theorem deriv_u_phiTwoSuperposPlus_sq {k β x u : ℝ}
    (hslit : 1 + (3 + 6 * (Real.cosh u : ℂ) *
        Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) /
      ((Real.cosh u : ℂ) - Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) ^ 2 ∈
      Complex.slitPlane)
    (hden : twoSolitonDenomFactor u k β (x : ℂ) ≠ 0) :
    (deriv (fun v ↦ phiTwoSuperposPlus k β x v) u) ^ 2 =
      twoSolitonMetricIntegrand u k β (x : ℂ) := by
  set w : ℂ := Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ)
  have hw' : (k : ℂ) * (x : ℂ) + Complex.I * (β : ℂ) = w := by dsimp only [w]; push_cast; ring
  have hden' := hden; rw [twoSolitonDenomFactor_apply, hw'] at hden'
  have h2m := left_ne_zero_of_mul (left_ne_zero_of_mul hden')
  have hcu := right_ne_zero_of_mul (left_ne_zero_of_mul hden')
  have h2p := right_ne_zero_of_mul hden'
  have hch_d : HasDerivAt (fun v : ℝ ↦ (Real.cosh v : ℂ)) (Real.sinh u : ℂ) u := by
    simpa [← Complex.ofReal_sinh] using (Real.hasDerivAt_cosh u).ofReal_comp
  have hnum_d := ((hch_d.const_mul 6).mul_const (Complex.cosh w)).const_add 3
  have hden_d : HasDerivAt (fun v : ℝ ↦ ((Real.cosh v : ℂ) - Complex.cosh w) ^ 2)
      (2 * ((Real.cosh u : ℂ) - Complex.cosh w) * (Real.sinh u : ℂ)) u := by
    simpa using (hch_d.sub_const (Complex.cosh w)).fun_pow 2
  have hphi_d := (Complex.hasDerivAt_log hslit).comp u
    ((hnum_d.div hden_d (pow_ne_zero 2 hcu)).const_add 1)
  have hphi_eq : (fun v ↦ phiTwoSuperposPlus k β x v) =
      Complex.log ∘ fun v : ℝ ↦ 1 + ((fun v ↦ 3 + 6 * (Real.cosh v : ℂ) * Complex.cosh w) /
        fun v ↦ ((Real.cosh v : ℂ) - Complex.cosh w) ^ 2) v := by
    ext v; simp [phiTwoSuperposPlus_apply, w]
  have hR_eq : 1 + (3 + 6 * (Real.cosh u : ℂ) * Complex.cosh w) /
      ((Real.cosh u : ℂ) - Complex.cosh w) ^ 2 =
      (2 + Complex.cosh ((u : ℂ) - w)) * (2 + Complex.cosh ((u : ℂ) + w)) /
        ((Real.cosh u : ℂ) - Complex.cosh w) ^ 2 := by
    simpa using twoSolRatio_eq_prod_quot 1 (by norm_num) u w (by simpa using hcu)
  rw [hphi_eq, hphi_d.deriv, hR_eq, inv_div, twoSolitonMetricIntegrand_apply, hw']
  field_simp [hcu, h2m, h2p]; ring

/-- Pointwise reduced-potential density identity matching
(`NHModuli.tex:263-267`). -/
theorem potentialDensity_phiTwoSuperposPlus {k β x u : ℝ}
    (hslit : 1 + (3 + 6 * (Real.cosh u : ℂ) *
        Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) /
      ((Real.cosh u : ℂ) - Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) ^ 2 ∈
      Complex.slitPlane)
    (hden : twoSolitonDenomFactor u k β (x : ℂ) ≠ 0) :
    (1 / 2 : ℂ) * (deriv (fun y ↦ phiTwoSuperposPlus k β y u) x) ^ 2 +
        bulloughDoddPotential (phiTwoSuperposPlus k β x u) =
      twoSolitonPotentialIntegrand u k β (x : ℂ) := by
  set w : ℂ := Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ)
  have hw' : (k : ℂ) * (x : ℂ) + Complex.I * (β : ℂ) = w := by dsimp only [w]; push_cast; ring
  have hden' := hden; rw [twoSolitonDenomFactor_apply, hw'] at hden'
  have h2m := left_ne_zero_of_mul (left_ne_zero_of_mul hden')
  have hcu := right_ne_zero_of_mul (left_ne_zero_of_mul hden')
  have h2p := right_ne_zero_of_mul hden'
  have hRne : 1 + (3 + 6 * (Real.cosh u : ℂ) * Complex.cosh w) /
      ((Real.cosh u : ℂ) - Complex.cosh w) ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hR_eq : 1 + (3 + 6 * (Real.cosh u : ℂ) * Complex.cosh w) /
      ((Real.cosh u : ℂ) - Complex.cosh w) ^ 2 =
      (2 + Complex.cosh ((u : ℂ) - w)) * (2 + Complex.cosh ((u : ℂ) + w)) /
        ((Real.cosh u : ℂ) - Complex.cosh w) ^ 2 := by
    simpa using twoSolRatio_eq_prod_quot 1 (by norm_num) u w (by simpa using hcu)
  have hexp1 : Complex.exp (phiTwoSuperposPlus k β x u) =
      (2 + Complex.cosh ((u : ℂ) - w)) * (2 + Complex.cosh ((u : ℂ) + w)) /
        ((Real.cosh u : ℂ) - Complex.cosh w) ^ 2 := by
    rw [phiTwoSuperposPlus_apply, Complex.exp_log hRne, hR_eq]
  have hexp_neg2 : Complex.exp (-2 * phiTwoSuperposPlus k β x u) =
      ((Real.cosh u : ℂ) - Complex.cosh w) ^ 4 /
        ((2 + Complex.cosh ((u : ℂ) - w)) ^ 2 * (2 + Complex.cosh ((u : ℂ) + w)) ^ 2) := by
    rw [show -2 * phiTwoSuperposPlus k β x u = -(2 * phiTwoSuperposPlus k β x u) by ring,
      Complex.exp_neg, show (2 : ℂ) * phiTwoSuperposPlus k β x u =
        ((2 : ℕ) : ℂ) * phiTwoSuperposPlus k β x u by norm_num,
      Complex.exp_nat_mul, hexp1, div_pow, inv_div]; ring
  have hpot : bulloughDoddPotential (phiTwoSuperposPlus k β x u) =
      ((27 / 2 : ℂ) * (1 + 2 * (Real.cosh u : ℂ) * Complex.cosh w) ^ 2 *
        (2 + ((Real.cosh u : ℂ) + Complex.cosh w) ^ 2)) /
        ((2 + Complex.cosh ((u : ℂ) - w)) ^ 2 * ((Real.cosh u : ℂ) - Complex.cosh w) ^ 2 *
          (2 + Complex.cosh ((u : ℂ) + w)) ^ 2) := by
    rw [bulloughDoddPotential_apply, hexp1, hexp_neg2]
    set C0 : ℂ := (Real.cosh u : ℂ)
    set W0 : ℂ := Complex.cosh w
    have hprod : (2 + Complex.cosh ((u : ℂ) - w)) * (2 + Complex.cosh ((u : ℂ) + w)) =
        (C0 - W0) ^ 2 + (3 + 6 * C0 * W0) := by
      have hm := cosh_pm_mul_eq 1 u w; simp only [one_pow, one_mul, mul_one] at hm
      rw [hm]; ring
    field_simp [h2m, hcu, h2p]
    have hmul3 : (2 + Complex.cosh ((u : ℂ) - w)) ^ 3 * (2 + Complex.cosh ((u : ℂ) + w)) ^ 3 =
        ((C0 - W0) ^ 2 + (3 + 6 * C0 * W0)) ^ 3 := by rw [← mul_pow, hprod]
    have hmul2 : (2 + Complex.cosh ((u : ℂ) - w)) ^ 2 * (2 + Complex.cosh ((u : ℂ) + w)) ^ 2 =
        ((C0 - W0) ^ 2 + (3 + 6 * C0 * W0)) ^ 2 := by rw [← mul_pow, hprod]
    linear_combination 2 * hmul3 - 3 * (C0 - W0) ^ 2 * hmul2
  rw [deriv_x_phiTwoSuperposPlus hslit hcu, div_pow, hpot, twoSolitonPotentialIntegrand_apply, hw']
  ring

/-- Integral moduli-metric identity (, `NHModuli.tex:255-258`) for `0 < k` and
`\sin \beta \neq 0`. -/
theorem moduliMetric1D_phiTwoSuperposPlus {k β u : ℝ} (hk : 0 < k) (hβ : Real.sin β ≠ 0) :
    moduliMetric1D (phiTwoSuperposPlus k β) u =
      ∫ x : ℝ, twoSolitonMetricIntegrand u k β (x : ℂ) := by
  rw [moduliMetric1D_apply]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ae_slitPlane_twoSolitonRatioPlus (u := u) hk hβ] with x hx
  exact deriv_u_phiTwoSuperposPlus_sq hx (twoSolitonDenom_ne_zero_of_real hk.ne' hβ x)

/-- Integral reduced-potential identity (, `NHModuli.tex:263-267`) for `0 < k` and
`\sin \beta \neq 0`. -/
theorem reducedPotential1D_phiTwoSuperposPlus {k β u : ℝ} (hk : 0 < k) (hβ : Real.sin β ≠ 0) :
    reducedPotential1D bulloughDoddPotential (phiTwoSuperposPlus k β) u =
      ∫ x : ℝ, twoSolitonPotentialIntegrand u k β (x : ℂ) := by
  rw [reducedPotential1D_apply]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ae_slitPlane_twoSolitonRatioPlus (u := u) hk hβ] with x hx
  exact potentialDensity_phiTwoSuperposPlus hx (twoSolitonDenom_ne_zero_of_real hk.ne' hβ x)

end Papers.arxiv_2208_03199
