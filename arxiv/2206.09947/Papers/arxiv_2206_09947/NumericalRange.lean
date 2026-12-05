module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, Nathan Walsh, "Norms of
   polynomials of the Volterra operator", arXiv:2206.09947, https://arxiv.org/abs/2206.09947,
   DOI: https://doi.org/10.1016/j.jmaa.2022.126626. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09947.NumericalRangeCurve

import PaperLib.Analysis.CrouzeixPalencia.SpectralSet
import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Numerical Range of the Volterra Operator and Crouzeix's Conjecture

Exact geometric identification of the numerical range $W(V)$ and its topological frontier,
boundary maximum modulus principle, unconditional Crouzeix–Palencia
$(1 + \sqrt{2})$ bound, unconditional degree-$\le 1$ Crouzeix bound, and conditional Crouzeix
bounds (`\eqref{E:Crouzeix}`) in Section 4 of Thomas Ransford and Nathan Walsh,
*Norms of polynomials of the Volterra operator* (`arXiv:2206.09947v2`,
`manuscript2.tex`).

## Main declarations

- `Papers.arxiv_2206_09947.mem_numericalRange_volterraL2CLM_iff_forall_re_le`,
  `Papers.arxiv_2206_09947.mem_numericalRange_volterraL2CLM_iff`,
  `Papers.arxiv_2206_09947.numericalRange_volterraL2CLM_eq_convexHull`,
  `Papers.arxiv_2206_09947.isCompact_convexHull_volterraNRBoundary`,
  `Papers.arxiv_2206_09947.frontier_numericalRange_volterraL2CLM_eq`.
- `Papers.arxiv_2206_09947.exists_mem_volterraNRBoundary_isMaxOn_eval`,
  `Papers.arxiv_2206_09947.sSup_eval_numericalRange_volterraL2CLM_eq_boundary`,
  `Papers.arxiv_2206_09947.sSup_eval_numericalRange_volterraL2CLM_pos`.
- `Papers.arxiv_2206_09947.hasNumericalRangeSpectralBound_volterraL2CLM_one_add_sqrt_two`,
  `Papers.arxiv_2206_09947.norm_aeval_volterraL2CLM_le_one_add_sqrt_two_mul_sSup`,
  `Papers.arxiv_2206_09947.norm_aeval_volterraL2CLM_div_sSup_le_one_add_sqrt_two`,
  `Papers.arxiv_2206_09947.norm_aeval_volterraL2CLM_le_two_mul_sSup_of_natDegree_le_one`,
  `Papers.arxiv_2206_09947.norm_aeval_volterraL2CLM_div_sSup_le_two_of_natDegree_le_one`,
  `Papers.arxiv_2206_09947.hasNumericalRangeSpectralBound_volterraL2CLM_iff_div_le`,
  `hasNumericalRangeSpectralBound_volterraL2CLM_two_of_crouzeixConjectureOn`,
  `Papers.arxiv_2206_09947.norm_aeval_volterraL2CLM_le_two_mul_sSup_of_crouzeixConjectureOn`,
  `Papers.arxiv_2206_09947.norm_aeval_volterraL2CLM_div_sSup_le_two_of_crouzeixConjectureOn`,
  `hasNumericalRangeSpectralBound_volterraL2CLM_two_of_crouzeixConjecture`,
  `Papers.arxiv_2206_09947.norm_aeval_volterraL2CLM_le_two_mul_sSup_of_crouzeixConjecture`,
  `Papers.arxiv_2206_09947.norm_aeval_volterraL2CLM_div_sSup_le_two_of_crouzeixConjecture`.

## Source correspondence

- `manuscript2.tex`, Section 4 (, lines 737–810):
  - `\eqref{E:Crouzeix}` & Crouzeix–Palencia `(1 + √2)` theorem (lines 749–754):
    `ContinuousLinearMap.CrouzeixConjecture`, `ContinuousLinearMap.CrouzeixConjectureOn`,
    `Papers.arxiv_2206_09947.hasNumericalRangeSpectralBound_volterraL2CLM_one_add_sqrt_two`,
    `Papers.arxiv_2206_09947.norm_aeval_volterraL2CLM_le_one_add_sqrt_two_mul_sSup`,
    `Papers.arxiv_2206_09947.norm_aeval_volterraL2CLM_div_sSup_le_one_add_sqrt_two`,
    `Papers.arxiv_2206_09947.hasNumericalRangeSpectralBound_volterraL2CLM_iff_div_le`,
    `hasNumericalRangeSpectralBound_volterraL2CLM_two_of_crouzeixConjectureOn`,
    `Papers.arxiv_2206_09947.norm_aeval_volterraL2CLM_le_two_mul_sSup_of_crouzeixConjectureOn`,
    `Papers.arxiv_2206_09947.norm_aeval_volterraL2CLM_div_sSup_le_two_of_crouzeixConjectureOn`,
    `hasNumericalRangeSpectralBound_volterraL2CLM_two_of_crouzeixConjecture`,
    `Papers.arxiv_2206_09947.norm_aeval_volterraL2CLM_le_two_mul_sSup_of_crouzeixConjecture`,
    `Papers.arxiv_2206_09947.norm_aeval_volterraL2CLM_div_sSup_le_two_of_crouzeixConjecture`.
  - : `Papers.arxiv_2206_09947.mem_numericalRange_volterraL2CLM_iff`,
    `Papers.arxiv_2206_09947.numericalRange_volterraL2CLM_eq_convexHull`,
    `Papers.arxiv_2206_09947.frontier_numericalRange_volterraL2CLM_eq`.
  - Boundary maximum modulus principle (line 802):
    `Papers.arxiv_2206_09947.exists_mem_volterraNRBoundary_isMaxOn_eval`,
    `Papers.arxiv_2206_09947.sSup_eval_numericalRange_volterraL2CLM_eq_boundary`.
  - Linear Crouzeix bound (line 805):
    `Papers.arxiv_2206_09947.sSup_eval_numericalRange_volterraL2CLM_pos`,
    `Papers.arxiv_2206_09947.norm_aeval_volterraL2CLM_le_two_mul_sSup_of_natDegree_le_one`,
    `Papers.arxiv_2206_09947.norm_aeval_volterraL2CLM_div_sSup_le_two_of_natDegree_le_one`.

## Formalization notes

None.
-/

public section

open Filter Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2206_09947

open MeasureTheory

attribute [local instance] nontrivial_lp_complex_unitIcc

section ComplexHelpers

private lemma I_div_two_pi_re : (Complex.I / ((2 * Real.pi : ℝ) : ℂ)).re = 0 := by
  rw [Complex.div_ofReal_re, Complex.I_re, zero_div]

private lemma I_div_two_pi_im : (Complex.I / ((2 * Real.pi : ℝ) : ℂ)).im = (2 * Real.pi)⁻¹ := by
  rw [Complex.div_ofReal_im, Complex.I_im, one_div]

private lemma neg_I_div_two_pi_re : (-Complex.I / ((2 * Real.pi : ℝ) : ℂ)).re = 0 := by
  rw [neg_div, Complex.neg_re, I_div_two_pi_re, neg_zero]

private lemma neg_I_div_two_pi_im :
    (-Complex.I / ((2 * Real.pi : ℝ) : ℂ)).im = -(2 * Real.pi)⁻¹ := by
  rw [neg_div, Complex.neg_im, I_div_two_pi_im]

private lemma exp_I_mul_ofReal (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_ofReal_mul_I]

private lemma re_exp_I_mul_mul (θ : ℝ) (z : ℂ) :
    (Complex.exp (Complex.I * (θ : ℂ)) * z).re = Real.cos θ * z.re - Real.sin θ * z.im := by
  rw [exp_I_mul_ofReal]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_add,
    mul_one]

end ComplexHelpers

section NumericalRangeIdentification

private lemma coe_numericalRangeConvexBody_volterraL2CLM :
    ((volterraL2CLM ℂ).numericalRangeConvexBody : Set ℂ) = (volterraL2CLM ℂ).numericalRange := by
  rw [ContinuousLinearMap.coe_numericalRangeConvexBody]
  exact isCompact_numericalRange_volterraL2CLM.isClosed.closure_eq

/-- Support-halfspace characterization of `(volterraL2CLM ℂ).numericalRange`:
`z ∈ W(V)` iff `Re (e^{iθ} z) ≤ sinc θ / 2` for all `θ ∈ [-π, π]`. -/
theorem mem_numericalRange_volterraL2CLM_iff_forall_re_le {z : ℂ} :
    z ∈ (volterraL2CLM ℂ).numericalRange ↔
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
        (Complex.exp (Complex.I * (θ : ℂ)) * z).re ≤ Real.sinc θ / 2 := by
  let Kz : ConvexBody ℂ :=
    ⟨{z}, convex_singleton z, isCompact_singleton, Set.singleton_nonempty z⟩
  have hKz_sup : ∀ θ : ℝ, Kz.supportFun (Complex.reMulDual (Complex.exp (Complex.I * (θ : ℂ)))) =
      (Complex.exp (Complex.I * (θ : ℂ)) * z).re := fun θ ↦ by
    rw [ConvexBody.supportFun_def]
    change sSup ((Complex.reMulDual (Complex.exp (Complex.I * (θ : ℂ)))) '' ({z} : Set ℂ)) = _
    rw [Set.image_singleton, csSup_singleton, Complex.reMulDual_apply]
  rw [← coe_numericalRangeConvexBody_volterraL2CLM]
  constructor
  · intro hz θ hθ
    rw [← supportFun_numericalRangeConvexBody_volterraL2CLM hθ, ← Complex.reMulDual_apply]
    exact (volterraL2CLM ℂ).numericalRangeConvexBody.apply_le_supportFun _ hz
  · intro h
    have hsub : (Kz : Set ℂ) ⊆ ((volterraL2CLM ℂ).numericalRangeConvexBody : Set ℂ) := by
      refine ConvexBody.coe_subset_of_forall_supportFun_reMulDual_exp_le fun θ hθ ↦ ?_
      rw [hKz_sup θ, supportFun_numericalRangeConvexBody_volterraL2CLM hθ]
      exact h θ hθ
    exact hsub (Set.mem_singleton z)

private lemma re_exp_mul_volterraNRCurvePos_neg_half {t : ℝ} :
    (Complex.exp (Complex.I * ((-t / 2 : ℝ) : ℂ)) * volterraNRCurvePos t).re =
      Real.sinc (-t / 2) / 2 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [re_exp_I_mul_mul, show -t / 2 = -(t / 2) by ring, Real.cos_neg, Real.sin_neg,
      volterraNRCurvePos_eq_of_ne_zero ht]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      one_mul, zero_add]
    have hid : Real.cos (t / 2) * (1 - Real.cos t) + Real.sin (t / 2) * (t - Real.sin t) =
        t * Real.sin (t / 2) := by
      have hcos_sub := Real.cos_sub t (t / 2)
      rw [show t - t / 2 = t / 2 by ring] at hcos_sub
      linarith
    have htrig : Real.cos (t / 2) * ((1 - Real.cos t) / t ^ 2) -
        -(Real.sin (t / 2)) * ((t - Real.sin t) / t ^ 2) =
        (Real.cos (t / 2) * (1 - Real.cos t) + Real.sin (t / 2) * (t - Real.sin t)) / t ^ 2 := by
      ring
    rw [htrig, hid, Real.sinc_of_ne_zero (neg_ne_zero.2 (div_ne_zero ht two_ne_zero)),
      Real.sin_neg]
    field_simp [ht]

private lemma re_exp_mul_volterraNRCurveNeg_half (t : ℝ) :
    (Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) * volterraNRCurveNeg t).re =
      Real.sinc (t / 2) / 2 := by
  have hconj : (Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) * volterraNRCurveNeg t).re =
      (Complex.exp (Complex.I * ((-t / 2 : ℝ) : ℂ)) * volterraNRCurvePos t).re := by
    have h1 : star (Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) * volterraNRCurveNeg t) =
        Complex.exp (Complex.I * ((-t / 2 : ℝ) : ℂ)) * volterraNRCurvePos t := by
      rw [Complex.star_def, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal,
        show -Complex.I * ((t / 2 : ℝ) : ℂ) = Complex.I * ((-t / 2 : ℝ) : ℂ) by push_cast; ring,
        volterraNRCurveNeg_apply, Complex.star_def, Complex.conj_conj]
    rw [← h1, Complex.star_def, Complex.conj_re]
  rw [hconj, re_exp_mul_volterraNRCurvePos_neg_half, show -t / 2 = -(t / 2) by ring, Real.sinc_neg]

private lemma volterraNRCurvePos_re_strictAntiOn :
    StrictAntiOn (fun t : ℝ ↦ (volterraNRCurvePos t).re) (Set.Icc 0 (2 * Real.pi)) := by
  intro a ha b hb hab
  have ha' : a / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hb' : b / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hsinc : Real.sinc (b / 2) < Real.sinc (a / 2) :=
    Real.strictAntiOn_sinc_Icc ha' hb' (by linarith)
  have hnn : 0 ≤ Real.sinc (b / 2) :=
    Real.sinc_nonneg_of_abs_le_pi (abs_le.2 ⟨by linarith [hb'.1, Real.pi_pos], hb'.2⟩)
  dsimp only
  rw [volterraNRCurvePos_re, volterraNRCurvePos_re]
  nlinarith

private lemma volterraNRCurvePos_im_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo 0 (2 * Real.pi)) :
    0 < (volterraNRCurvePos t).im := by
  simp only [volterraNRCurvePos_im, ht.1.ne', ↓reduceIte]
  exact div_pos (sub_pos.2 (Real.sin_lt ht.1)) (sq_pos_of_pos ht.1)

private lemma mem_numericalRange_volterraL2CLM_bounds {z : ℂ}
    (hz : z ∈ (volterraL2CLM ℂ).numericalRange) :
    0 ≤ z.re ∧ z.re ≤ 1 / 2 ∧
      (z.re = 0 → |z.im| ≤ (2 * Real.pi)⁻¹) ∧
      (z.re = 1 / 2 → z.im = 0) ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
        (volterraNRCurvePos t).re = z.re →
          -(volterraNRCurvePos t).im ≤ z.im ∧ z.im ≤ (volterraNRCurvePos t).im := by
  have hsup := mem_numericalRange_volterraL2CLM_iff_forall_re_le.1 hz
  have hre_ge : 0 ≤ z.re := by
    have hpi := hsup Real.pi ⟨by linarith [Real.pi_pos], le_rfl⟩
    rw [re_exp_I_mul_mul, Real.cos_pi, Real.sin_pi, Real.sinc_pi, zero_div] at hpi
    linarith
  have hre_le : z.re ≤ 1 / 2 := by
    have h0 := hsup 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
    rw [re_exp_I_mul_mul, Real.cos_zero, Real.sin_zero, Real.sinc_zero] at h0
    linarith
  have hzero : z.re = 0 → |z.im| ≤ (2 * Real.pi)⁻¹ := by
    intro hzre
    have hle_pos : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, -z.im ≤ 1 / (2 * θ) := by
      intro θ hθ
      have hθ_icc : θ ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
      have h1 := hsup θ hθ_icc
      rw [re_exp_I_mul_mul, hzre, mul_zero, zero_sub, Real.sinc_of_ne_zero hθ.1.ne'] at h1
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have hmul : (-z.im) * Real.sin θ ≤ (1 / (2 * θ)) * Real.sin θ := by
        linarith [show Real.sin θ / θ / 2 = (1 / (2 * θ)) * Real.sin θ by ring]
      exact le_of_mul_le_mul_right hmul hsin_pos
    have hle_neg : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, z.im ≤ 1 / (2 * θ) := by
      intro θ hθ
      have hθ_icc : -θ ∈ Set.Icc (-Real.pi) Real.pi :=
        ⟨by linarith [hθ.2], by linarith [hθ.1, Real.pi_pos]⟩
      have h1 := hsup (-θ) hθ_icc
      rw [re_exp_I_mul_mul, hzre, mul_zero, zero_sub, Real.sin_neg, Real.sinc_neg,
        Real.sinc_of_ne_zero hθ.1.ne'] at h1
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have hmul : z.im * Real.sin θ ≤ (1 / (2 * θ)) * Real.sin θ := by
        linarith [show Real.sin θ / θ / 2 = (1 / (2 * θ)) * Real.sin θ by ring]
      exact le_of_mul_le_mul_right hmul hsin_pos
    have htend : Tendsto (fun θ : ℝ ↦ 1 / (2 * θ)) (𝓝[<] Real.pi) (𝓝 (1 / (2 * Real.pi))) :=
      (tendsto_const_nhds.div (tendsto_const_nhds.mul tendsto_id)
        (by positivity : 2 * Real.pi ≠ 0)).mono_left nhdsWithin_le_nhds
    have hmem : ∀ᶠ θ : ℝ in 𝓝[<] Real.pi, θ ∈ Set.Ioo (0 : ℝ) Real.pi := by
      filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ; exact hθ
    have hlow : -z.im ≤ 1 / (2 * Real.pi) :=
      ge_of_tendsto htend (hmem.mono fun θ hθ ↦ hle_pos θ hθ)
    have hhigh : z.im ≤ 1 / (2 * Real.pi) :=
      ge_of_tendsto htend (hmem.mono fun θ hθ ↦ hle_neg θ hθ)
    rw [one_div] at hlow hhigh
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hhalf : z.re = 1 / 2 → z.im = 0 := by
    intro hzre
    have h_abs : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, |z.im| ≤ (Real.pi / 8) * θ := by
      intro θ hθ
      have hθ_pi2 : θ ≤ Real.pi / 2 := by linarith [hθ.2, Real.pi_gt_three]
      have hθ_pi : θ < Real.pi := by linarith [hθ.2, Real.pi_gt_three]
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ_pi
      have hsin_ge : (2 / Real.pi) * θ ≤ Real.sin θ := Real.mul_le_sin hθ.1.le hθ_pi2
      have hnum_le : Real.sin θ - θ * Real.cos θ ≤ θ ^ 3 / 2 := by
        have hcos := Real.one_sub_sq_div_two_le_cos (x := θ)
        have hsin := Real.sin_le hθ.1.le
        nlinarith [hθ.1]
      have hden_ge : (4 / Real.pi) * θ ^ 2 ≤ 2 * θ * Real.sin θ := by
        have hmul := mul_le_mul_of_nonneg_left hsin_ge (mul_nonneg two_pos.le hθ.1.le)
        linarith [show 2 * θ * ((2 / Real.pi) * θ) = (4 / Real.pi) * θ ^ 2 by ring]
      have hquad : ∀ s : ℝ, 2 * θ * Real.sin θ * s ≤ Real.sin θ - θ * Real.cos θ →
          s ≤ (Real.pi / 8) * θ := by
        intro s hs
        have hp : 0 < (Real.pi / 8) * θ := mul_pos (div_pos Real.pi_pos (by norm_num)) hθ.1
        have hs1 : s * (2 * θ * Real.sin θ) ≤ θ ^ 3 / 2 := by linarith [hs.trans hnum_le]
        by_cases hs0 : 0 ≤ s
        · have h1 : s * ((4 / Real.pi) * θ ^ 2) ≤ s * (2 * θ * Real.sin θ) :=
            mul_le_mul_of_nonneg_left hden_ge hs0
          have h2 : s * ((4 / Real.pi) * θ ^ 2) ≤ θ ^ 3 / 2 := h1.trans hs1
          have hθ2_pos : 0 < θ ^ 2 := sq_pos_of_pos hθ.1
          have h4 : s * (4 / Real.pi) ≤ θ / 2 := by nlinarith [hθ2_pos]
          have h5 := mul_le_mul_of_nonneg_right h4
            (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4)).le
          have h6 : s * ((4 / Real.pi) * (Real.pi / 4)) ≤ (Real.pi / 8) * θ := by linarith
          rw [show (4 / Real.pi) * (Real.pi / 4) = 1 by field_simp [Real.pi_pos.ne'],
            mul_one] at h6
          exact h6
        · linarith
      have h1_pos := hsup θ ⟨by linarith [hθ.1, Real.pi_pos], hθ_pi.le⟩
      have h1_neg := hsup (-θ) ⟨by linarith [hθ_pi], by linarith [hθ.1, Real.pi_pos]⟩
      rw [re_exp_I_mul_mul, hzre, Real.sinc_of_ne_zero hθ.1.ne'] at h1_pos
      rw [re_exp_I_mul_mul, hzre, Real.cos_neg, Real.sin_neg, Real.sinc_neg,
        Real.sinc_of_ne_zero hθ.1.ne'] at h1_neg
      have hmul_pos : θ * Real.cos θ - 2 * θ * Real.sin θ * z.im ≤ Real.sin θ := by
        have h := mul_le_mul_of_nonneg_left h1_pos (mul_nonneg two_pos.le hθ.1.le)
        have hdiv : 2 * θ * (Real.sin θ / θ / 2) = Real.sin θ := by field_simp [hθ.1.ne']
        linarith
      have hmul_neg : θ * Real.cos θ + 2 * θ * Real.sin θ * z.im ≤ Real.sin θ := by
        have h := mul_le_mul_of_nonneg_left h1_neg (mul_nonneg two_pos.le hθ.1.le)
        have hdiv : 2 * θ * (Real.sin θ / θ / 2) = Real.sin θ := by field_simp [hθ.1.ne']
        linarith
      have hneg_bd : -z.im ≤ (Real.pi / 8) * θ := hquad (-z.im) (by linarith)
      have hpos_bd : z.im ≤ (Real.pi / 8) * θ := hquad z.im (by linarith)
      exact abs_le.2 ⟨by linarith, hpos_bd⟩
    by_contra him
    have him_pos : 0 < |z.im| := abs_pos.2 him
    let θ : ℝ := min (1 / 2) (4 * |z.im| / Real.pi)
    have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨lt_min (by norm_num) (by positivity),
        (min_le_left _ _).trans_lt (by norm_num)⟩
    have hbd := h_abs θ hθ_mem
    have hθ_le : (Real.pi / 8) * θ ≤ |z.im| / 2 := by
      have hle : θ ≤ 4 * |z.im| / Real.pi := min_le_right _ _
      calc (Real.pi / 8) * θ
          ≤ (Real.pi / 8) * (4 * |z.im| / Real.pi) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = |z.im| / 2 := by field_simp [Real.pi_pos.ne']; ring
    linarith
  refine ⟨hre_ge, hre_le, hzero, hhalf, ?_⟩
  intro t ht hre_eq
  have hsin_pos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos ht.1) (by linarith [ht.2])
  have hpos_re : (Complex.exp (Complex.I * ((-t / 2 : ℝ) : ℂ)) * z).re ≤
      (Complex.exp (Complex.I * ((-t / 2 : ℝ) : ℂ)) * volterraNRCurvePos t).re := by
    rw [re_exp_mul_volterraNRCurvePos_neg_half]
    exact hsup (-t / 2) ⟨by linarith [ht.2], by linarith [ht.1, Real.pi_pos]⟩
  rw [re_exp_I_mul_mul, re_exp_I_mul_mul, show -t / 2 = -(t / 2) by ring, Real.cos_neg,
    Real.sin_neg] at hpos_re
  have hup : z.im ≤ (volterraNRCurvePos t).im := by
    rw [← hre_eq] at hpos_re
    have h1 : Real.sin (t / 2) * z.im ≤ Real.sin (t / 2) * (volterraNRCurvePos t).im := by
      linarith
    exact le_of_mul_le_mul_left h1 hsin_pos
  have hneg_re : (Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) * z).re ≤
      (Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) * volterraNRCurveNeg t).re := by
    rw [re_exp_mul_volterraNRCurveNeg_half]
    exact hsup (t / 2) ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
  rw [re_exp_I_mul_mul, re_exp_I_mul_mul, volterraNRCurveNeg_apply, Complex.star_def,
    Complex.conj_re, Complex.conj_im] at hneg_re
  have hlow : -(volterraNRCurvePos t).im ≤ z.im := by
    rw [← hre_eq] at hneg_re
    have h1 : Real.sin (t / 2) * (-(volterraNRCurvePos t).im) ≤ Real.sin (t / 2) * z.im := by
      linarith
    exact le_of_mul_le_mul_left h1 hsin_pos
  exact ⟨hlow, hup⟩

private lemma segment_curveNeg_curvePos_mem {t : ℝ} {z : ℂ}
    (ht : t ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
    (hre : z.re = (volterraNRCurvePos t).re) (him : |z.im| ≤ (volterraNRCurvePos t).im) :
    z ∈ segment ℝ (volterraNRCurveNeg t) (volterraNRCurvePos t) := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · have him0 : z.im = 0 := by simpa [volterraNRCurvePos_zero] using him
    have hz_eq : z = volterraNRCurvePos 0 := Complex.ext hre (by simpa [volterraNRCurvePos_zero])
    rw [hz_eq, volterraNRCurvePos_zero, volterraNRCurveNeg_zero]
    exact left_mem_segment ℝ _ _
  · have hy_pos : 0 < (volterraNRCurvePos t).im := by
      rcases ht.2.eq_or_lt with rfl | ht_lt
      · rw [volterraNRCurvePos_two_pi, I_div_two_pi_im]
        exact inv_pos.2 Real.two_pi_pos
      · exact volterraNRCurvePos_im_pos_of_mem_Ioo ⟨ht_pos, ht_lt⟩
    let y₀ : ℝ := (volterraNRCurvePos t).im
    have him_bounds := abs_le.1 him
    refine ⟨(y₀ - z.im) / (2 * y₀), (z.im + y₀) / (2 * y₀),
      div_nonneg (by linarith) (by positivity), div_nonneg (by linarith) (by positivity), ?_, ?_⟩
    · dsimp only [y₀]; field_simp [hy_pos.ne']; ring
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, volterraNRCurveNeg_apply, Complex.star_def,
          Complex.conj_re]
        dsimp only [y₀]; rw [hre]; field_simp [hy_pos.ne']; ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, volterraNRCurveNeg_apply, Complex.star_def,
          Complex.conj_im]
        dsimp only [y₀]; field_simp [hy_pos.ne']; ring

/-- Exact slice characterization of `(volterraL2CLM ℂ).numericalRange`:
`z ∈ W(V)` if and only if there exists `t ∈ [0, 2π]` such that `z.re = (volterraNRCurvePos t).re`
and `|z.im| ≤ (volterraNRCurvePos t).im`. -/
theorem mem_numericalRange_volterraL2CLM_iff {z : ℂ} :
    z ∈ (volterraL2CLM ℂ).numericalRange ↔
      ∃ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        z.re = (volterraNRCurvePos t).re ∧ |z.im| ≤ (volterraNRCurvePos t).im := by
  constructor
  · intro hz
    obtain ⟨hre_ge, hre_le, hzero, hhalf, hmid⟩ := mem_numericalRange_volterraL2CLM_bounds hz
    have hcont : ContinuousOn (fun t : ℝ ↦ (volterraNRCurvePos t).re) (Set.Icc 0 (2 * Real.pi)) :=
      (Complex.continuous_re.comp continuous_volterraNRCurvePos).continuousOn
    have hmem_ivt : z.re ∈ Set.Icc (volterraNRCurvePos (2 * Real.pi)).re
        (volterraNRCurvePos 0).re := by
      rw [volterraNRCurvePos_two_pi, I_div_two_pi_re, volterraNRCurvePos_zero,
        show ((1 / 2 : ℂ)).re = 1 / 2 by simp]
      exact ⟨hre_ge, hre_le⟩
    obtain ⟨t, ht, hre_eq⟩ :=
      intermediate_value_Icc' Real.two_pi_pos.le hcont hmem_ivt
    refine ⟨t, ht, hre_eq.symm, ?_⟩
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · have hzre : z.re = 1 / 2 := by simpa [volterraNRCurvePos_zero] using hre_eq.symm
      rw [hhalf hzre, volterraNRCurvePos_zero]; simp
    · rcases ht.2.eq_or_lt with rfl | ht_lt
      · have hzre : z.re = 0 := by
          dsimp only at hre_eq
          rw [volterraNRCurvePos_two_pi, I_div_two_pi_re] at hre_eq
          exact hre_eq.symm
        rw [volterraNRCurvePos_two_pi, I_div_two_pi_im]
        exact hzero hzre
      · exact abs_le.2 (hmid t ⟨ht_pos, ht_lt⟩ hre_eq)
  · rintro ⟨t, ht, hre, him⟩
    exact (volterraL2CLM ℂ).convex_numericalRange.segment_subset
      (volterraNRCurveNeg_mem_numericalRange t) (volterraNRCurvePos_mem_numericalRange t)
      (segment_curveNeg_curvePos_mem ht hre him)

/-- **Ransford–Walsh / Brown identification of `W(V)`**:
`(volterraL2CLM ℂ).numericalRange` equals the convex hull of `volterraNRBoundary`. -/
theorem numericalRange_volterraL2CLM_eq_convexHull :
    (volterraL2CLM ℂ).numericalRange = convexHull ℝ volterraNRBoundary := by
  refine Set.Subset.antisymm ?_
    (convexHull_min volterraNRBoundary_subset_numericalRange_volterraL2CLM
      convex_numericalRange_volterraL2CLM)
  intro z hz
  obtain ⟨t, ht, hre, him⟩ := mem_numericalRange_volterraL2CLM_iff.1 hz
  have hpos_mem : volterraNRCurvePos t ∈ volterraNRBoundary := by
    rw [volterraNRBoundary_def]
    exact Set.mem_union_left _ (Set.mem_union_right _ ⟨t, ht, rfl⟩)
  have hneg_mem : volterraNRCurveNeg t ∈ volterraNRBoundary := by
    rw [volterraNRBoundary_def]
    exact Set.mem_union_right _ ⟨t, ht, rfl⟩
  exact segment_subset_convexHull hneg_mem hpos_mem
    (segment_curveNeg_curvePos_mem ht hre him)

/-- Compactness of `convexHull ℝ volterraNRBoundary`. -/
theorem isCompact_convexHull_volterraNRBoundary :
    IsCompact (convexHull ℝ volterraNRBoundary) := by
  rw [← numericalRange_volterraL2CLM_eq_convexHull]
  exact isCompact_numericalRange_volterraL2CLM

private lemma notMem_interior_numericalRange_of_mem_volterraNRBoundary {z : ℂ}
    (hz : z ∈ volterraNRBoundary) : z ∉ interior (volterraL2CLM ℂ).numericalRange := by
  intro hz_int
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz_int)
  have hstep : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      (Complex.exp (Complex.I * (θ : ℂ)) * z).re = Real.sinc θ / 2 → False := by
    intro θ hθ hmax
    let w : ℂ := z + ((r / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))
    have hw_ball : w ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (half_pos hr),
        show -Complex.I * (θ : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) by simp,
        Complex.norm_exp_I_mul_ofReal, mul_one]
      linarith
    have hw_sup := (mem_numericalRange_volterraL2CLM_iff_forall_re_le.1 (hball hw_ball)) θ hθ
    have hcalc : (Complex.exp (Complex.I * (θ : ℂ)) * w).re = Real.sinc θ / 2 + r / 2 := by
      have hexp : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        simp
      calc (Complex.exp (Complex.I * (θ : ℂ)) * w).re
          = (Complex.exp (Complex.I * (θ : ℂ)) * z +
              ((r / 2 : ℝ) : ℂ) *
                (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)))).re := by
            congr 1; dsimp only [w]; ring
        _ = (Complex.exp (Complex.I * (θ : ℂ)) * z).re + r / 2 := by
            rw [hexp, mul_one, Complex.add_re, Complex.ofReal_re]
        _ = Real.sinc θ / 2 + r / 2 := by rw [hmax]
    linarith
  rw [volterraNRBoundary_def] at hz
  rcases hz with (hz_seg | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
  · have hz_re : z.re = 0 := by
      obtain ⟨a, b, _, _, _, hcomb⟩ := hz_seg
      rw [← hcomb]
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, neg_I_div_two_pi_re, I_div_two_pi_re, mul_zero,
        add_zero]
    refine hstep Real.pi ⟨by linarith [Real.pi_pos], le_rfl⟩ ?_
    rw [mul_comm Complex.I, Complex.exp_pi_mul_I]
    simp [hz_re, Real.sinc_pi]
  · refine hstep (-t / 2) ⟨by linarith [ht.2], by linarith [ht.1, Real.pi_pos]⟩ ?_
    exact re_exp_mul_volterraNRCurvePos_neg_half
  · refine hstep (t / 2) ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩ ?_
    exact re_exp_mul_volterraNRCurveNeg_half t

private lemma mem_interior_numericalRange_of_diff {z : ℂ}
    (hz : z ∈ (volterraL2CLM ℂ).numericalRange) (hz_not : z ∉ volterraNRBoundary) :
    z ∈ interior (volterraL2CLM ℂ).numericalRange := by
  obtain ⟨hre_ge, hre_le, hzero, hhalf, hmid⟩ := mem_numericalRange_volterraL2CLM_bounds hz
  have hzre_ne0 : z.re ≠ 0 := by
    intro hre0
    apply hz_not
    rw [volterraNRBoundary_def]
    refine Set.mem_union_left _ (Set.mem_union_left _ ?_)
    have him := hzero hre0
    have him_bounds := abs_le.1 him
    let p : ℝ := (2 * Real.pi)⁻¹
    have hp : 0 < p := inv_pos.2 Real.two_pi_pos
    refine ⟨(p - z.im) / (2 * p), (z.im + p) / (2 * p),
      div_nonneg (by linarith) (by positivity), div_nonneg (by linarith) (by positivity),
      by field_simp [hp.ne']; ring, ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, neg_I_div_two_pi_re, I_div_two_pi_re, mul_zero,
        add_zero, hre0]
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, neg_I_div_two_pi_im, I_div_two_pi_im]
      dsimp only [p]; field_simp [hp.ne']; ring
  have hzre_ne_half : z.re ≠ 1 / 2 := by
    intro hre_half
    apply hz_not
    have hz_eq : z = volterraNRCurvePos 0 := Complex.ext
      (by simpa [volterraNRCurvePos_zero] using hre_half)
      (by simpa [volterraNRCurvePos_zero] using hhalf hre_half)
    rw [hz_eq, volterraNRBoundary_def]
    exact Set.mem_union_left _ (Set.mem_union_right _ ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, rfl⟩)
  have hx₀_pos : 0 < z.re := lt_of_le_of_ne hre_ge hzre_ne0.symm
  have hx₀_lt : z.re < 1 / 2 := lt_of_le_of_ne hre_le hzre_ne_half
  have hcont : ContinuousOn (fun t : ℝ ↦ (volterraNRCurvePos t).re) (Set.Icc 0 (2 * Real.pi)) :=
    (Complex.continuous_re.comp continuous_volterraNRCurvePos).continuousOn
  have hmem_ivt : z.re ∈ Set.Icc (volterraNRCurvePos (2 * Real.pi)).re
        (volterraNRCurvePos 0).re := by
    rw [volterraNRCurvePos_two_pi, I_div_two_pi_re, volterraNRCurvePos_zero,
      show ((1 / 2 : ℂ)).re = 1 / 2 by simp]
    exact ⟨hre_ge, hre_le⟩
  obtain ⟨t₀, ht₀_icc, ht₀_re⟩ := intermediate_value_Icc' Real.two_pi_pos.le hcont hmem_ivt
  dsimp only at ht₀_re
  have ht₀_ne0 : t₀ ≠ 0 := by
    rintro rfl
    rw [volterraNRCurvePos_zero] at ht₀_re
    exact hzre_ne_half (by simpa using ht₀_re.symm)
  have ht₀_ne2pi : t₀ ≠ 2 * Real.pi := by
    rintro rfl
    rw [volterraNRCurvePos_two_pi, I_div_two_pi_re] at ht₀_re
    exact hzre_ne0 ht₀_re.symm
  have ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
    ⟨lt_of_le_of_ne ht₀_icc.1 ht₀_ne0.symm, lt_of_le_of_ne ht₀_icc.2 ht₀_ne2pi⟩
  let x₀ : ℝ := z.re
  let y₀ : ℝ := (volterraNRCurvePos t₀).im
  have hy₀_pos : 0 < y₀ := volterraNRCurvePos_im_pos_of_mem_Ioo ht₀
  obtain ⟨hy_ge, hy_le⟩ := hmid t₀ ht₀ ht₀_re
  have hy_ne_top : z.im ≠ y₀ := by
    intro him_eq
    apply hz_not
    have hz_eq : z = volterraNRCurvePos t₀ := Complex.ext ht₀_re.symm him_eq
    rw [hz_eq, volterraNRBoundary_def]
    exact Set.mem_union_left _ (Set.mem_union_right _ ⟨t₀, ht₀_icc, rfl⟩)
  have hy_ne_bot : z.im ≠ -y₀ := by
    intro him_eq
    apply hz_not
    have hz_eq : z = volterraNRCurveNeg t₀ := Complex.ext
      (by rw [volterraNRCurveNeg_apply, Complex.star_def, Complex.conj_re]; exact ht₀_re.symm)
      (by rw [volterraNRCurveNeg_apply, Complex.star_def, Complex.conj_im]; exact him_eq)
    rw [hz_eq, volterraNRBoundary_def]
    exact Set.mem_union_right _ ⟨t₀, ht₀_icc, rfl⟩
  have hy_abs_lt : |z.im| < y₀ := abs_lt.2
    ⟨lt_of_le_of_ne hy_ge hy_ne_bot.symm, lt_of_le_of_ne hy_le hy_ne_top⟩
  let s₀ : ℝ := (1 + |z.im| / y₀) / 2
  have hs₀_gt : |z.im| / y₀ < s₀ := by
    have hlt1 : |z.im| / y₀ < 1 := (div_lt_one hy₀_pos).2 hy_abs_lt
    dsimp only [s₀]; linarith
  have hs₀_lt1 : s₀ < 1 := by
    have hlt1 : |z.im| / y₀ < 1 := (div_lt_one hy₀_pos).2 hy_abs_lt
    dsimp only [s₀]; linarith
  have hs₀_pos : 0 < s₀ := lt_of_le_of_lt (div_nonneg (abs_nonneg _) hy₀_pos.le) hs₀_gt
  have h1ms₀ : 0 < 1 - s₀ := sub_pos.2 hs₀_lt1
  let ε : ℝ := min (min (x₀ * (1 - s₀)) ((1 - 2 * x₀) * (1 - s₀) / 2))
    (y₀ * (1 - |z.im| / y₀) / 2)
  have hε : 0 < ε := by
    have h1 : 0 < x₀ * (1 - s₀) := mul_pos hx₀_pos h1ms₀
    have h2 : 0 < (1 - 2 * x₀) * (1 - s₀) / 2 :=
      div_pos (mul_pos (by linarith) h1ms₀) two_pos
    have h3 : 0 < y₀ * (1 - |z.im| / y₀) / 2 := by
      have : 0 < 1 - |z.im| / y₀ := sub_pos.2 ((div_lt_one hy₀_pos).2 hy_abs_lt)
      positivity
    exact lt_min (lt_min h1 h2) h3
  refine mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨ε, hε, fun w hw ↦ ?_⟩)
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hdx : |w.re - x₀| < ε := (Complex.abs_re_le_norm (w - z)).trans_lt hw
  have hdy : |w.im - z.im| < ε := (Complex.abs_im_le_norm (w - z)).trans_lt hw
  have hdx_bounds := abs_lt.1 hdx
  have hdy_bounds := abs_lt.1 hdy
  let c₁ : ℝ := 1 - s₀ - 2 * (w.re - x₀ * s₀)
  let c₂ : ℝ := 2 * (w.re - x₀ * s₀)
  let c₃ : ℝ := (s₀ + w.im / y₀) / 2
  let c₄ : ℝ := (s₀ - w.im / y₀) / 2
  have hc₁ : 0 ≤ c₁ := by
    have hε1 : ε ≤ (1 - 2 * x₀) * (1 - s₀) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [c₁]; linarith
  have hc₂ : 0 ≤ c₂ := by
    have hε2 : ε ≤ x₀ * (1 - s₀) := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [c₂]; linarith
  have hs0_y : y₀ * s₀ = (y₀ + |z.im|) / 2 := by
    dsimp only [s₀]; field_simp [hy₀_pos.ne']
  have hε3_bd : 2 * ε ≤ y₀ - |z.im| := by
    have hε3 : ε ≤ y₀ * (1 - |z.im| / y₀) / 2 := min_le_right _ _
    have := mul_le_mul_of_nonneg_left hε3 two_pos.le
    have hr : 2 * (y₀ * (1 - |z.im| / y₀) / 2) = y₀ - |z.im| := by
      field_simp [hy₀_pos.ne']
    linarith
  have hc₃ : 0 ≤ c₃ := by
    have him_ge : -|z.im| ≤ z.im := neg_abs_le z.im
    have hnum : 0 ≤ y₀ * s₀ + w.im := by linarith [hdy_bounds.1]
    have hdiv : 0 ≤ s₀ + w.im / y₀ := by
      rw [show s₀ + w.im / y₀ = (y₀ * s₀ + w.im) / y₀ by field_simp [hy₀_pos.ne']]
      exact div_nonneg hnum hy₀_pos.le
    dsimp only [c₃]; linarith
  have hc₄ : 0 ≤ c₄ := by
    have him_le : z.im ≤ |z.im| := le_abs_self z.im
    have hnum : 0 ≤ y₀ * s₀ - w.im := by linarith [hdy_bounds.2]
    have hdiv : 0 ≤ s₀ - w.im / y₀ := by
      rw [show s₀ - w.im / y₀ = (y₀ * s₀ - w.im) / y₀ by field_simp [hy₀_pos.ne']]
      exact div_nonneg hnum hy₀_pos.le
    dsimp only [c₄]; linarith
  have hhalf_mem : (1 / 2 : ℂ) ∈ (volterraL2CLM ℂ).numericalRange := by
    simpa [volterraNRCurvePos_zero] using volterraNRCurvePos_mem_numericalRange 0
  let u : ℂ := (c₁ / (1 - s₀)) • (0 : ℂ) + (c₂ / (1 - s₀)) • (1 / 2 : ℂ)
  let v : ℂ := (c₃ / s₀) • volterraNRCurvePos t₀ + (c₄ / s₀) • volterraNRCurveNeg t₀
  have hu : u ∈ (volterraL2CLM ℂ).numericalRange :=
    (volterraL2CLM ℂ).convex_numericalRange zero_mem_numericalRange_volterraL2CLM hhalf_mem
      (div_nonneg hc₁ h1ms₀.le) (div_nonneg hc₂ h1ms₀.le) (by
        dsimp only [c₁, c₂]; field_simp [h1ms₀.ne']; ring)
  have hv : v ∈ (volterraL2CLM ℂ).numericalRange :=
    (volterraL2CLM ℂ).convex_numericalRange (volterraNRCurvePos_mem_numericalRange t₀)
      (volterraNRCurveNeg_mem_numericalRange t₀)
      (div_nonneg hc₃ hs₀_pos.le) (div_nonneg hc₄ hs₀_pos.le) (by
        dsimp only [c₃, c₄]; field_simp [hs₀_pos.ne']; ring)
  have hw_comb : (1 - s₀) • u + s₀ • v = w := by
    apply Complex.ext
    · simp only [u, v, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re, mul_zero,
        show ((1 / 2 : ℂ)).re = 1 / 2 by simp, volterraNRCurveNeg_apply, Complex.star_def,
        Complex.conj_re]
      rw [ht₀_re]
      dsimp only [c₁, c₂, c₃, c₄, x₀]
      field_simp [h1ms₀.ne', hs₀_pos.ne']
      ring
    · simp only [u, v, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im, mul_zero,
        show ((1 / 2 : ℂ)).im = 0 by simp, volterraNRCurveNeg_apply, Complex.star_def,
        Complex.conj_im]
      have hy₀_im : (volterraNRCurvePos t₀).im = y₀ := by
        simp [y₀, ht₀.1.ne']
      rw [hy₀_im]
      dsimp only [c₁, c₂, c₃, c₄]
      field_simp [h1ms₀.ne', hs₀_pos.ne', hy₀_pos.ne']
      ring
  rw [← hw_comb]
  exact (volterraL2CLM ℂ).convex_numericalRange hu hv h1ms₀.le hs₀_pos.le (sub_add_cancel 1 s₀)

/-- **Topological boundary of `W(V)`**:
`frontier (volterraL2CLM ℂ).numericalRange = volterraNRBoundary`. -/
theorem frontier_numericalRange_volterraL2CLM_eq :
    frontier (volterraL2CLM ℂ).numericalRange = volterraNRBoundary := by
  rw [frontier, isCompact_numericalRange_volterraL2CLM.isClosed.closure_eq]
  ext z
  refine ⟨fun ⟨hz, hz_int⟩ ↦ by_contra fun hz_not ↦
      hz_int (mem_interior_numericalRange_of_diff hz hz_not),
    fun hz ↦ ⟨volterraNRBoundary_subset_numericalRange_volterraL2CLM hz,
      notMem_interior_numericalRange_of_mem_volterraNRBoundary hz⟩⟩

end NumericalRangeIdentification

section CrouzeixVolterra

/-- **Maximum modulus principle on `W(V)`**: for every complex polynomial `p`,
`‖p(z)‖` attains its maximum over `(volterraL2CLM ℂ).numericalRange` at a point of
`volterraNRBoundary`. -/
theorem exists_mem_volterraNRBoundary_isMaxOn_eval (p : Polynomial ℂ) :
    ∃ z ∈ volterraNRBoundary,
      IsMaxOn (fun w : ℂ ↦ ‖Polynomial.eval w p‖) (volterraL2CLM ℂ).numericalRange z := by
  have hb : Bornology.IsBounded (volterraL2CLM ℂ).numericalRange :=
    isCompact_numericalRange_volterraL2CLM.isBounded
  have hne : (volterraL2CLM ℂ).numericalRange.Nonempty :=
    ⟨0, zero_mem_numericalRange_volterraL2CLM⟩
  have hd : DiffContOnCl ℂ (fun w : ℂ ↦ Polynomial.eval w p) (volterraL2CLM ℂ).numericalRange :=
    p.differentiable.diffContOnCl
  obtain ⟨z, hz_fr, hz_max⟩ := Complex.exists_mem_frontier_isMaxOn_norm hb hne hd
  rw [frontier_numericalRange_volterraL2CLM_eq] at hz_fr
  rw [isCompact_numericalRange_volterraL2CLM.isClosed.closure_eq] at hz_max
  exact ⟨z, hz_fr, hz_max⟩

/-- For every complex polynomial `p`, the supremum of `|p(z)|` over
`(volterraL2CLM ℂ).numericalRange` equals its supremum over `volterraNRBoundary`. -/
theorem sSup_eval_numericalRange_volterraL2CLM_eq_boundary (p : Polynomial ℂ) :
    sSup ((fun z : ℂ ↦ ‖Polynomial.eval z p‖) '' (volterraL2CLM ℂ).numericalRange) =
      sSup ((fun z : ℂ ↦ ‖Polynomial.eval z p‖) '' volterraNRBoundary) := by
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := exists_mem_volterraNRBoundary_isMaxOn_eval p
  have hbd_W :
      BddAbove ((fun z : ℂ ↦ ‖Polynomial.eval z p‖) '' (volterraL2CLM ℂ).numericalRange) :=
    (isCompact_numericalRange_volterraL2CLM.image p.differentiable.continuous.norm).bddAbove
  have hne_W :
      ((fun z : ℂ ↦ ‖Polynomial.eval z p‖) '' (volterraL2CLM ℂ).numericalRange).Nonempty :=
    ⟨‖Polynomial.eval 0 p‖, 0, zero_mem_numericalRange_volterraL2CLM, rfl⟩
  have hbd_B : BddAbove ((fun z : ℂ ↦ ‖Polynomial.eval z p‖) '' volterraNRBoundary) :=
    (isCompact_volterraNRBoundary.image p.differentiable.continuous.norm).bddAbove
  refine le_antisymm ?_ ?_
  · refine csSup_le hne_W ?_
    rintro _ ⟨w, hw, rfl⟩
    exact le_trans (hz₀_max hw) (le_csSup hbd_B ⟨z₀, hz₀_mem, rfl⟩)
  · exact csSup_le_csSup hbd_W
      ⟨‖Polynomial.eval z₀ p‖, z₀, hz₀_mem, rfl⟩
      (Set.image_mono volterraNRBoundary_subset_numericalRange_volterraL2CLM)

/-- Strict positivity of the denominator `sup_{z ∈ W(V)} |p(z)|` for every nonzero complex
polynomial `p`. -/
theorem sSup_eval_numericalRange_volterraL2CLM_pos {p : Polynomial ℂ} (hp : p ≠ 0) :
    0 < sSup ((fun z : ℂ ↦ ‖Polynomial.eval z p‖) '' (volterraL2CLM ℂ).numericalRange) := by
  have hhalf_mem : (1 / 2 : ℂ) ∈ (volterraL2CLM ℂ).numericalRange := by
    simpa [volterraNRCurvePos_zero] using volterraNRCurvePos_mem_numericalRange 0
  have hseg_sub :
      (Complex.ofReal '' Set.Icc (0 : ℝ) (1 / 2)) ⊆ (volterraL2CLM ℂ).numericalRange := by
    rintro _ ⟨t, ht, rfl⟩
    refine (volterraL2CLM ℂ).convex_numericalRange.segment_subset
      zero_mem_numericalRange_volterraL2CLM hhalf_mem ?_
    refine ⟨1 - 2 * t, 2 * t, by linarith [ht.2], by linarith [ht.1], by ring, ?_⟩
    apply Complex.ext <;> simp [Complex.real_smul]; ring
  have hinf : (Complex.ofReal '' Set.Icc (0 : ℝ) (1 / 2)).Infinite :=
    (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1 / 2)).image Complex.ofReal_injective.injOn
  obtain ⟨z, hz_mem, hz_not_root⟩ :=
    (hinf.sdiff (p.roots.toFinset : Set ℂ).toFinite).nonempty
  have hpz : Polynomial.eval z p ≠ 0 := by
    intro h0
    apply hz_not_root
    simp [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def, h0]
  have hbd : BddAbove ((fun w : ℂ ↦ ‖Polynomial.eval w p‖) '' (volterraL2CLM ℂ).numericalRange) :=
    (isCompact_numericalRange_volterraL2CLM.image p.differentiable.continuous.norm).bddAbove
  exact (norm_pos_iff.2 hpz).trans_le (le_csSup hbd ⟨z, hseg_sub hz_mem, rfl⟩)

/-- **Unconditional linear Crouzeix bound for `volterraL2CLM ℂ`**: for every complex
polynomial `p` of degree at most `1`,
`‖p(V)‖ ≤ 2 * sup_{z ∈ W(V)} |p(z)|`. -/
theorem norm_aeval_volterraL2CLM_le_two_mul_sSup_of_natDegree_le_one {p : Polynomial ℂ}
    (hp : p.natDegree ≤ 1) :
    ‖Polynomial.aeval (volterraL2CLM ℂ) p‖ ≤
      2 * sSup ((fun z : ℂ ↦ ‖Polynomial.eval z p‖) '' (volterraL2CLM ℂ).numericalRange) :=
  ContinuousLinearMap.norm_aeval_le_two_mul_sSup_numericalRange_of_natDegree_le_one
    (volterraL2CLM ℂ) hp

/-- **Unconditional linear Crouzeix quotient bound for `volterraL2CLM ℂ`**: for every
nonzero complex polynomial `p` of degree at most `1`,
`‖p(V)‖ / sup_{z ∈ W(V)} |p(z)| ≤ 2`. -/
theorem norm_aeval_volterraL2CLM_div_sSup_le_two_of_natDegree_le_one {p : Polynomial ℂ}
    (hp0 : p ≠ 0) (hp1 : p.natDegree ≤ 1) :
    ‖Polynomial.aeval (volterraL2CLM ℂ) p‖ /
        sSup ((fun z : ℂ ↦ ‖Polynomial.eval z p‖) '' (volterraL2CLM ℂ).numericalRange) ≤ 2 := by
  rw [div_le_iff₀ (sSup_eval_numericalRange_volterraL2CLM_pos hp0)]
  exact norm_aeval_volterraL2CLM_le_two_mul_sSup_of_natDegree_le_one hp1

/-- Equivalence between `(volterraL2CLM ℂ).HasNumericalRangeSpectralBound C`
and the quotient formulation `‖p(V)‖ / sup_{z ∈ W(V)} |p(z)| ≤ C` over all nonzero `p`. -/
theorem hasNumericalRangeSpectralBound_volterraL2CLM_iff_div_le (C : ℝ) :
    (volterraL2CLM ℂ).HasNumericalRangeSpectralBound C ↔
      ∀ p : Polynomial ℂ, p ≠ 0 →
        ‖Polynomial.aeval (volterraL2CLM ℂ) p‖ /
            sSup ((fun z : ℂ ↦ ‖Polynomial.eval z p‖) '' (volterraL2CLM ℂ).numericalRange) ≤
          C := by
  rw [ContinuousLinearMap.hasNumericalRangeSpectralBound_def]
  constructor
  · intro h p hp
    rw [div_le_iff₀ (sSup_eval_numericalRange_volterraL2CLM_pos hp)]
    exact h p
  · intro h p
    rcases eq_or_ne p 0 with rfl | hp
    · have hs0 : sSup ((fun _ : ℂ ↦ (0 : ℝ)) '' (volterraL2CLM ℂ).numericalRange) = 0 := by
        rw [Set.Nonempty.image_const ⟨0, zero_mem_numericalRange_volterraL2CLM⟩, csSup_singleton]
      simp [hs0]
    · have hdiv := h p hp
      rwa [div_le_iff₀ (sSup_eval_numericalRange_volterraL2CLM_pos hp)] at hdiv

/-- **Unconditional Crouzeix–Palencia `(1 + √2)` bound for `volterraL2CLM ℂ`**
(`manuscript2.tex`, lines 752–753): `(volterraL2CLM ℂ)` satisfies
`HasNumericalRangeSpectralBound (1 + √2)` unconditionally across all complex polynomials. -/
theorem hasNumericalRangeSpectralBound_volterraL2CLM_one_add_sqrt_two :
    (volterraL2CLM ℂ).HasNumericalRangeSpectralBound (1 + Real.sqrt 2) := fun p ↦ by
  simpa [Complex.uniformNormOn_def] using
    (volterraL2CLM ℂ).norm_aeval_le_crouzeixPalencia p

/-- Unconditional Crouzeix–Palencia polynomial inequality for `volterraL2CLM ℂ`: every
`p : Polynomial ℂ` satisfies `‖p(V)‖ ≤ (1 + √2) * sup_{z ∈ W(V)} |p(z)|`. -/
theorem norm_aeval_volterraL2CLM_le_one_add_sqrt_two_mul_sSup (p : Polynomial ℂ) :
    ‖Polynomial.aeval (volterraL2CLM ℂ) p‖ ≤
      (1 + Real.sqrt 2) *
        sSup ((fun z : ℂ ↦ ‖Polynomial.eval z p‖) '' (volterraL2CLM ℂ).numericalRange) :=
  hasNumericalRangeSpectralBound_volterraL2CLM_one_add_sqrt_two p

/-- Unconditional Crouzeix–Palencia quotient bound for `volterraL2CLM ℂ`: every nonzero
`p : Polynomial ℂ` satisfies `‖p(V)‖ / sup_{z ∈ W(V)} |p(z)| ≤ 1 + √2`. -/
theorem norm_aeval_volterraL2CLM_div_sSup_le_one_add_sqrt_two {p : Polynomial ℂ} (hp : p ≠ 0) :
    ‖Polynomial.aeval (volterraL2CLM ℂ) p‖ /
        sSup ((fun z : ℂ ↦ ‖Polynomial.eval z p‖) '' (volterraL2CLM ℂ).numericalRange) ≤
      1 + Real.sqrt 2 :=
  (hasNumericalRangeSpectralBound_volterraL2CLM_iff_div_le (1 + Real.sqrt 2)).1
    hasNumericalRangeSpectralBound_volterraL2CLM_one_add_sqrt_two p hp

/-- Conditional Crouzeix inequality for `volterraL2CLM ℂ`: under the open
conjecture `ContinuousLinearMap.CrouzeixConjecture`,
`‖p(V)‖ ≤ 2 * sup_{z ∈ W(V)} |p(z)|` for every `p : Polynomial ℂ`. -/
theorem norm_aeval_volterraL2CLM_le_two_mul_sSup_of_crouzeixConjecture
    (hC : ContinuousLinearMap.CrouzeixConjecture.{0}) (p : Polynomial ℂ) :
    ‖Polynomial.aeval (volterraL2CLM ℂ) p‖ ≤
      2 * sSup ((fun z : ℂ ↦ ‖Polynomial.eval z p‖) '' (volterraL2CLM ℂ).numericalRange) :=
  (hC.crouzeixConjectureOn (Lp ℂ 2 unitIccMeasure)) (volterraL2CLM ℂ) p

/-- Conditional Crouzeix quotient bound for `volterraL2CLM ℂ`: under
`ContinuousLinearMap.CrouzeixConjecture`, every nonzero `p : Polynomial ℂ` satisfies
`‖p(V)‖ / sup_{z ∈ W(V)} |p(z)| ≤ 2`. -/
theorem norm_aeval_volterraL2CLM_div_sSup_le_two_of_crouzeixConjecture
    (hC : ContinuousLinearMap.CrouzeixConjecture.{0}) {p : Polynomial ℂ} (hp : p ≠ 0) :
    ‖Polynomial.aeval (volterraL2CLM ℂ) p‖ /
        sSup ((fun z : ℂ ↦ ‖Polynomial.eval z p‖) '' (volterraL2CLM ℂ).numericalRange) ≤ 2 :=
  (hasNumericalRangeSpectralBound_volterraL2CLM_iff_div_le 2).1
    ((hC.crouzeixConjectureOn (Lp ℂ 2 unitIccMeasure)) (volterraL2CLM ℂ)) p hp

/-- Conditional Crouzeix inequality for `volterraL2CLM ℂ` specialized to `Lp ℂ 2 unitIccMeasure`:
under `ContinuousLinearMap.CrouzeixConjectureOn (Lp ℂ 2 unitIccMeasure)`,
`‖p(V)‖ ≤ 2 * sup_{z ∈ W(V)} |p(z)|` for every `p : Polynomial ℂ`. -/
theorem norm_aeval_volterraL2CLM_le_two_mul_sSup_of_crouzeixConjectureOn
    (hC : ContinuousLinearMap.CrouzeixConjectureOn (Lp ℂ 2 unitIccMeasure)) (p : Polynomial ℂ) :
    ‖Polynomial.aeval (volterraL2CLM ℂ) p‖ ≤
      2 * sSup ((fun z : ℂ ↦ ‖Polynomial.eval z p‖) '' (volterraL2CLM ℂ).numericalRange) :=
  hC (volterraL2CLM ℂ) p

/-- Conditional Crouzeix quotient bound for `volterraL2CLM ℂ` under
`ContinuousLinearMap.CrouzeixConjectureOn (Lp ℂ 2 unitIccMeasure)`. -/
theorem norm_aeval_volterraL2CLM_div_sSup_le_two_of_crouzeixConjectureOn
    (hC : ContinuousLinearMap.CrouzeixConjectureOn (Lp ℂ 2 unitIccMeasure))
    {p : Polynomial ℂ} (hp : p ≠ 0) :
    ‖Polynomial.aeval (volterraL2CLM ℂ) p‖ /
        sSup ((fun z : ℂ ↦ ‖Polynomial.eval z p‖) '' (volterraL2CLM ℂ).numericalRange) ≤ 2 :=
  (hasNumericalRangeSpectralBound_volterraL2CLM_iff_div_le 2).1 (hC (volterraL2CLM ℂ)) p hp

/-- Conditional Crouzeix spectral bound with constant `2` for `volterraL2CLM ℂ` under
`ContinuousLinearMap.CrouzeixConjecture`. -/
theorem hasNumericalRangeSpectralBound_volterraL2CLM_two_of_crouzeixConjecture
    (hC : ContinuousLinearMap.CrouzeixConjecture.{0}) :
    (volterraL2CLM ℂ).HasNumericalRangeSpectralBound 2 :=
  norm_aeval_volterraL2CLM_le_two_mul_sSup_of_crouzeixConjecture hC

/-- Conditional Crouzeix spectral bound with constant `2` for `volterraL2CLM ℂ` under
`ContinuousLinearMap.CrouzeixConjectureOn (Lp ℂ 2 unitIccMeasure)`. -/
theorem hasNumericalRangeSpectralBound_volterraL2CLM_two_of_crouzeixConjectureOn
    (hC : ContinuousLinearMap.CrouzeixConjectureOn (Lp ℂ 2 unitIccMeasure)) :
    (volterraL2CLM ℂ).HasNumericalRangeSpectralBound 2 :=
  norm_aeval_volterraL2CLM_le_two_mul_sSup_of_crouzeixConjectureOn hC

end CrouzeixVolterra

end Papers.arxiv_2206_09947

end
