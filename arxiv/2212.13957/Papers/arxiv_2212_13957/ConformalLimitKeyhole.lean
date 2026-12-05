module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Aramini, Nicolò Brizio, Stefano
   Negro, Roberto Tateo, "Deforming the ODE/IM correspondence with
   $\mathrm{T}\bar{\mathrm{T}}$", arXiv:2212.13957 (v1), https://arxiv.org/abs/2212.13957, DOI:
   https://doi.org/10.1007/JHEP03(2023)084. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13957.ConformalLimitWKB
public import Papers.arxiv_2212_13957.ContoursCircumference

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Contour.Curve.Concat
import TauCeti.Analysis.Contour.Curve.Integrability
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Complex Keyhole Contour Limit for the WKB Chiral Charge

Formalization of the complex keyhole contour limit for Eq. `(A.15)` (`\eqref{eq:WKBC}`) of
`arXiv:2212.13957v1`: `wkbSqrtQC`, `wkbExactPrimC`, `wkbS2RegIntegrandC`, and `wkbS2DerivC`
on `cutSector (α / (2λ)) 1 ∩ {Re z > 0}`, holomorphy (`differentiableAt_wkbS2DerivC`),
shore limits across `(1, ∞) ± i0⁺` (`tendsto_wkbS2DerivC_upperHalf`,
`tendsto_wkbS2DerivC_lowerHalf`), vanishing of the exact primitive integral
(`tendsto_wkbKeyhole_wkbExactPrimC_zero`), Cauchy-rectangle and dominated-convergence proof of
`tendsto_wkbKeyhole_wkbS2DerivC`, and turning-circle cutoff shore limits
(`tendsto_wkbKeyhole_shore_truncated`, `tendsto_wkbKeyhole_shore_limit`).

## Source correspondence
`main.tex` (`arXiv:2212.13957v1`), Appendix A, `\eqref{eq:WKBC}`
(`(A.15)`).
-/

public section

open Complex Filter MeasureTheory Set TauCeti
open scoped ComplexConjugate Topology Interval

namespace Papers.arxiv_2212_13957

/-! ### Complex keyhole contour limit of {S_2^{(L)}}' to `\mathcal{E}` -/

section KeyholeComplex

/-- Holomorphic branch of `\sqrt{q(\hat{y})}` on `cutSector (α / (2λ)) 1 ∩ {Re z > 0}`. -/
noncomputable def wkbSqrtQC (α lam : ℝ) (z : ℂ) : ℂ :=
  ((1 / (2 * lam) : ℝ) : ℂ) * z ^ ((1 / (2 * lam) - 1 : ℝ) : ℂ) *
    sqrtMShGPot (α / (2 * lam)) 1 z

/-- Holomorphic complexification of `wkbExactPrim` on `cutSector (α / (2λ)) 1 ∩ {Re z > 0}`. -/
noncomputable def wkbExactPrimC (α lam : ℝ) (z : ℂ) : ℂ :=
  -(1 / 48 : ℂ) * (-4 * (lam : ℂ) * (((α + 2) / lam - 5 : ℝ) : ℂ) *
      (z ^ ((-1 / (2 * lam) : ℝ) : ℂ) * (sqrtMShGPot (α / (2 * lam)) 1 z)⁻¹) +
    5 * (2 * (lam : ℂ) * z ^ ((-1 / (2 * lam) : ℝ) : ℂ) *
      ((((α + 1) / lam - 2 : ℝ) : ℂ) * z ^ ((α / lam : ℝ) : ℂ) - ((1 / lam - 2 : ℝ) : ℂ)) *
      (sqrtMShGPot (α / (2 * lam)) 1 z)⁻¹ ^ 3))

/-- Holomorphic complexification of the regularized integrand `wkbS2RegIntegrand`. -/
noncomputable def wkbS2RegIntegrandC (α l : ℝ) (L : ℕ) (z : ℂ) : ℂ :=
  -(1 / 48 : ℂ) * ((6 - (α + 1) / (wkbLambda l) ^ 2 : ℝ) : ℂ) *
      (z ^ 2 * wkbSqrtQC α (wkbLambda l) z)⁻¹ -
    (((L : ℝ) * (α + 1) / (wkbLambda l) ^ 2 : ℝ) : ℂ) / z ^ 2 /
      (2 * wkbSqrtQC α (wkbLambda l) z)

/-- Full holomorphic complexification of `{S_2^{(L)}}'` on `cutSector (α / (2λ)) 1 ∩ {Re z > 0}`. -/
noncomputable def wkbS2DerivC (α l : ℝ) (L : ℕ) (z : ℂ) : ℂ :=
  wkbS2RegIntegrandC α l L z + deriv (wkbExactPrimC α (wkbLambda l)) z

lemma wkbSqrtQC_def (α lam : ℝ) (z : ℂ) : wkbSqrtQC α lam z =
    ((1 / (2 * lam) : ℝ) : ℂ) * z ^ ((1 / (2 * lam) - 1 : ℝ) : ℂ) *
      sqrtMShGPot (α / (2 * lam)) 1 z := by rfl
lemma wkbExactPrimC_def (α lam : ℝ) (z : ℂ) : wkbExactPrimC α lam z =
    -(1 / 48 : ℂ) * (-4 * (lam : ℂ) * (((α + 2) / lam - 5 : ℝ) : ℂ) *
        (z ^ ((-1 / (2 * lam) : ℝ) : ℂ) * (sqrtMShGPot (α / (2 * lam)) 1 z)⁻¹) +
      5 * (2 * (lam : ℂ) * z ^ ((-1 / (2 * lam) : ℝ) : ℂ) *
        ((((α + 1) / lam - 2 : ℝ) : ℂ) * z ^ ((α / lam : ℝ) : ℂ) - ((1 / lam - 2 : ℝ) : ℂ)) *
        (sqrtMShGPot (α / (2 * lam)) 1 z)⁻¹ ^ 3)) := by rfl
lemma wkbS2RegIntegrandC_def (α l : ℝ) (L : ℕ) (z : ℂ) : wkbS2RegIntegrandC α l L z =
    -(1 / 48 : ℂ) * ((6 - (α + 1) / (wkbLambda l) ^ 2 : ℝ) : ℂ) *
        (z ^ 2 * wkbSqrtQC α (wkbLambda l) z)⁻¹ -
      (((L : ℝ) * (α + 1) / (wkbLambda l) ^ 2 : ℝ) : ℂ) / z ^ 2 /
        (2 * wkbSqrtQC α (wkbLambda l) z) := by rfl
lemma wkbS2DerivC_def (α l : ℝ) (L : ℕ) (z : ℂ) : wkbS2DerivC α l L z =
    wkbS2RegIntegrandC α l L z + deriv (wkbExactPrimC α (wkbLambda l)) z := by rfl

private lemma mShGPotQuot_mem_slitPlane_of_re_pos {β : ℝ} (hβ : 0 < β) {z : ℂ}
    (hre : 0 < z.re) (hzarg : |z.arg| < Real.pi / (2 * β)) :
    mShGPotQuot β 1 z ∈ Complex.slitPlane := by
  have hzslit := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have harg_ne_pi : z.arg ≠ Real.pi := fun h ↦ by linarith [(Complex.arg_eq_pi_iff.mp h).1]
  by_cases hzs : z = 1
  · subst hzs; rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, mShGPotQuot_at, Complex.ofReal_one,
      Complex.one_cpow, mul_one, show 2 * (β : ℂ) = ((2 * β : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_mem_slitPlane]; positivity
  · have him_pos_fn : ∀ {w : ℂ}, 0 < w.im → |w.arg| < Real.pi / (2 * β) → w ≠ 1 →
        mShGPotQuot β 1 w ∈ Complex.slitPlane := fun {w} hwim hwarg hwne ↦ by
      have harg_pos : 0 < w.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hwim.le)
        fun h ↦ hwim.ne' (Complex.arg_eq_zero_iff.mp h.symm).2
      have hpow_im : 0 < (w ^ (2 * (β : ℂ))).im := by
        rw [show 2 * (β : ℂ) = ((2 * β : ℝ) : ℂ) by push_cast; rfl]
        refine Complex.im_cpow_ofReal_pos (mul_pos harg_pos (by linarith)) ?_
        have h1 := mul_lt_mul_of_pos_right (abs_lt.mp hwarg).2 (show 0 < 2 * β by linarith)
        rwa [div_mul_cancel₀ _ (by linarith)] at h1
      rw [mShGPotQuot_of_ne hwne]
      exact TauCeti.div_mem_slitPlane_of_im_pos (by simpa using hwim)
        (by rw [mShGPotential_def]; simpa using hpow_im)
    rcases lt_trichotomy z.im 0 with him_neg | him_zero | him_pos
    · have hc_slit := him_pos_fn (w := conj z) (by simpa using neg_pos.mpr him_neg)
        (by rwa [Complex.arg_conj, ite_eq_right harg_ne_pi, abs_neg])
        (fun hc ↦ hzs (by simpa using congrArg conj hc))
      rw [mShGPotQuot_conj β zero_le_one hzslit] at hc_slit
      exact Complex.mem_slitPlane_iff.mpr <| (Complex.mem_slitPlane_iff.mp hc_slit).imp
        (by simpa using ·) (by simpa using ·)
    · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him_zero
      have hne_real : z.re ≠ 1 := fun h ↦ hzs (hz_eq.trans (congrArg ((↑) : ℝ → ℂ) h))
      have hquot_real : mShGPotQuot β 1 z = (((z.re ^ (2 * β) - 1) / (z.re - 1) : ℝ) : ℂ) := by
        rw [mShGPotQuot_of_ne hzs, mShGPotential_def, hz_eq,
          show 2 * (β : ℂ) = ((2 * β : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow hre.le (2 * β)]; push_cast; simp
      rw [hquot_real, Complex.ofReal_mem_slitPlane]
      rcases lt_or_gt_of_ne hne_real with hlt_1 | hgt_1
      · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.rpow_lt_one hre.le hlt_1 (by linarith)))
          (sub_neg.mpr hlt_1)
      · exact div_pos (sub_pos.mpr (Real.one_lt_rpow hgt_1 (by linarith))) (sub_pos.mpr hgt_1)
    · exact him_pos_fn him_pos hzarg hzs

private lemma differentiableAt_sqrtMShGPot_of_re_pos {β : ℝ} (hβ : 0 < β) {z : ℂ}
    (hz : z ∈ cutSector β 1) (hre : 0 < z.re) : DifferentiableAt ℂ (sqrtMShGPot β 1) z := by
  have hz_slit := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  rw [cutSector_def, Set.mem_ofPred_eq] at hz
  have hzs : z ≠ 1 := fun h ↦ Complex.zero_notMem_slitPlane (by simp [h] at hz)
  rw [show sqrtMShGPot β 1 = fun w : ℂ ↦
      I * (1 - w) ^ ((1 / 2 : ℝ) : ℂ) * (mShGPotQuot β 1 w) ^ ((1 / 2 : ℝ) : ℂ) from
    funext fun w ↦ by rw [sqrtMShGPot_def]; simp]
  exact ((differentiableAt_const I).mul
    (((differentiableAt_const 1).sub differentiableAt_id).cpow_const hz.2.2)).mul
    ((differentiableAt_mShGPotQuot hz_slit hzs).cpow_const
      (mShGPotQuot_mem_slitPlane_of_re_pos hβ hre hz.2.1))

private lemma sqrtMShGPot_ne_zero_of_re_pos {β : ℝ} (hβ : 0 < β) {z : ℂ}
    (hz : z ∈ cutSector β 1) (hre : 0 < z.re) : sqrtMShGPot β 1 z ≠ 0 := by
  rw [cutSector_def, Set.mem_ofPred_eq] at hz
  have hzs : z - 1 ≠ 0 := fun h ↦ Complex.zero_notMem_slitPlane
    (by have h1 := hz.2.2; rw [Complex.ofReal_one, show (1 : ℂ) - z = 0 by linear_combination -h]
          at h1; exact h1)
  have hq := Complex.slitPlane_ne_zero (mShGPotQuot_mem_slitPlane_of_re_pos hβ hre hz.2.1)
  intro h0; have hsq := congrArg (· ^ 2) h0
  rw [sqrtMShGPot_sq, ← mShGPotQuot_mul_sub] at hsq; simp [mul_ne_zero hq hzs] at hsq

private lemma deriv_sqrtMShGPot_of_re_pos {β : ℝ} (hβ : 0 < β) {z : ℂ}
    (hz : z ∈ cutSector β 1) (hre : 0 < z.re) :
    deriv (sqrtMShGPot β 1) z = (β : ℂ) * z ^ ((2 * β - 1 : ℝ) : ℂ) * (sqrtMShGPot β 1 z)⁻¹ := by
  have hz_slit := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hS_ne := sqrtMShGPot_ne_zero_of_re_pos hβ hz hre
  have hd_lhs : HasDerivAt (fun w : ℂ ↦ w ^ ((2 * β : ℝ) : ℂ) - 1)
      (2 * sqrtMShGPot β 1 z * deriv (sqrtMShGPot β 1) z) z := by
    rw [← show (fun w : ℂ ↦ (sqrtMShGPot β 1 w) ^ 2) = fun w : ℂ ↦ w ^ ((2 * β : ℝ) : ℂ) - 1 from
      funext fun w ↦ by rw [sqrtMShGPot_sq, mShGPotential_def]; push_cast; simp]
    convert ((differentiableAt_sqrtMShGPot_of_re_pos hβ hz hre).hasDerivAt.pow 2) using 1; ring
  have hd_rhs : HasDerivAt (fun w : ℂ ↦ w ^ ((2 * β : ℝ) : ℂ) - 1)
      (((2 * β : ℝ) : ℂ) * z ^ ((2 * β - 1 : ℝ) : ℂ)) z := by
    convert ((hasDerivAt_id z).cpow_const (c := ((2 * β : ℝ) : ℂ)) hz_slit).sub_const (1 : ℂ)
      using 1 <;> [ext w; (simp only [id_eq, mul_one]; push_cast)] <;> simp
  have hfin : deriv (sqrtMShGPot β 1) z =
      ((2 * β : ℝ) : ℂ) * z ^ ((2 * β - 1 : ℝ) : ℂ) * (2 * sqrtMShGPot β 1 z)⁻¹ :=
    calc deriv (sqrtMShGPot β 1) z
        = (2 * sqrtMShGPot β 1 z * deriv (sqrtMShGPot β 1) z) * (2 * sqrtMShGPot β 1 z)⁻¹ := by
          field_simp [hS_ne]
      _ = _ := congrArg (· * (2 * sqrtMShGPot β 1 z)⁻¹) (hd_lhs.unique hd_rhs)
  rw [hfin]; push_cast; field_simp [hS_ne]

private lemma arg_ne_pi_of_re_pos {w : ℂ} (hw : w ∈ Complex.slitPlane) : w.arg ≠ Real.pi := by
  intro hpi; rcases Complex.mem_slitPlane_iff.mp hw with hr | hi
  · linarith [(Complex.arg_eq_pi_iff.mp hpi).1]
  · exact hi (Complex.arg_eq_pi_iff.mp hpi).2

private lemma sqrtMShGPot_conj_of_re_pos {β : ℝ} (hβ : 0 < β) {z : ℂ}
    (hz : z ∈ cutSector β 1) (hre : 0 < z.re) :
    sqrtMShGPot β 1 (conj z) = -conj (sqrtMShGPot β 1 z) := by
  have hz_slit := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  rw [cutSector_def, Set.mem_ofPred_eq] at hz
  have hc1 : (1 - conj z) ^ ((1 / 2 : ℝ) : ℂ) = conj ((1 - z) ^ ((1 / 2 : ℝ) : ℂ)) := by
    rw [show (1 : ℂ) - conj z = conj (1 - z) by simp]
    have h := Complex.cpow_conj (1 - z) ((1 / 2 : ℝ) : ℂ)
      (arg_ne_pi_of_re_pos (by simpa using hz.2.2))
    rw [Complex.conj_ofReal] at h; simpa using (congrArg conj h).symm
  have hc2 : (mShGPotQuot β 1 (conj z)) ^ ((1 / 2 : ℝ) : ℂ) =
      conj ((mShGPotQuot β 1 z) ^ ((1 / 2 : ℝ) : ℂ)) := by
    rw [mShGPotQuot_conj β zero_le_one hz_slit]
    have h := Complex.cpow_conj (mShGPotQuot β 1 z) ((1 / 2 : ℝ) : ℂ)
      (arg_ne_pi_of_re_pos (mShGPotQuot_mem_slitPlane_of_re_pos hβ hre hz.2.1))
    rw [Complex.conj_ofReal] at h; simpa using (congrArg conj h).symm
  rw [sqrtMShGPot_def, sqrtMShGPot_def]; simp only [ofReal_one, hc1, hc2, map_mul, Complex.conj_I]
  ring

private lemma tendsto_sqrtMShGPot_upperHalf {β t : ℝ} (hβ : 0 < β) (ht : 1 < t) :
    Tendsto (sqrtMShGPot β 1) (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ))
      (𝓝 (Real.sqrt (t ^ (2 * β) - 1) : ℂ)) := by
  have hts : 0 < t - 1 := sub_pos.mpr ht; have ht_pos : 0 < t := zero_lt_one.trans ht
  have hts_ne : (t : ℂ) ≠ 1 := Complex.ofReal_inj.ne.mpr ht.ne'
  have hfactor1 : Tendsto (fun z : ℂ ↦ I * (1 - z) ^ ((1 / 2 : ℝ) : ℂ))
      (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) (𝓝 (Real.sqrt (t - 1) : ℂ)) := by
    have hev : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.im}] (t : ℂ),
        I * (1 - z) ^ ((1 / 2 : ℝ) : ℂ) = (z - 1) ^ ((1 / 2 : ℝ) : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z.im)
      have hw : 0 < (z - 1).im := by simpa using hz
      have hw0 : z - 1 ≠ 0 := fun h ↦ by simp [h] at hw
      have h1z : (1 : ℂ) - z ≠ 0 := fun h ↦ hw0 (by linear_combination -h)
      have hlog : Complex.log (1 - z) = Complex.log (z - 1) - (Real.pi : ℂ) * I := by
        refine Complex.ext (by simp [Complex.log_re, norm_sub_rev]) ?_
        simp only [Complex.log_im, sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
          mul_zero, add_zero]
        rw [show (1 : ℂ) - z = -(z - 1) by ring, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw]
      rw [Complex.cpow_def_of_ne_zero h1z, Complex.cpow_def_of_ne_zero hw0, hlog, sub_mul,
        Complex.exp_sub, show Complex.exp ((Real.pi : ℂ) * I * ((1 / 2 : ℝ) : ℂ)) = I by
          rw [show (Real.pi : ℂ) * I * ((1 / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * I by
            push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_pi_div_two, Real.sin_pi_div_two]; simp]
      field_simp [Complex.I_ne_zero]
    rw [show (Real.sqrt (t - 1) : ℂ) = ((t - 1 : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) by
      rw [← Complex.ofReal_cpow hts.le (1 / 2), Real.sqrt_eq_rpow] ]
    exact Tendsto.congr' (hev.mono fun _ h ↦ h.symm)
      ((Complex.continuousAt_cpow_const_of_re_pos (z := ((t - 1 : ℝ) : ℂ)) (w := ((1 / 2 : ℝ) : ℂ))
        (Or.inl (by rw [Complex.ofReal_re]; exact hts.le)) (by norm_num)).tendsto.comp
        (by simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
          ((continuous_sub_right (1 : ℂ)).tendsto (t : ℂ)).mono_left nhdsWithin_le_nhds))
  have hq_val : mShGPotQuot β 1 (t : ℂ) = (((t ^ (2 * β) - 1) / (t - 1) : ℝ) : ℂ) := by
    rw [mShGPotQuot_of_ne hts_ne, mShGPotential_def,
      show 2 * (β : ℂ) = ((2 * β : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow ht_pos.le]
    push_cast; simp
  have hq_pos : 0 < (t ^ (2 * β) - 1) / (t - 1) :=
    div_pos (sub_pos.mpr (Real.one_lt_rpow ht (by linarith))) hts
  have hfactor2 : Tendsto (fun z : ℂ ↦ (mShGPotQuot β 1 z) ^ ((1 / 2 : ℝ) : ℂ))
      (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) (𝓝 (Real.sqrt ((t ^ (2 * β) - 1) / (t - 1)) : ℂ)) := by
    rw [show (Real.sqrt ((t ^ (2 * β) - 1) / (t - 1)) : ℂ) =
        (mShGPotQuot β 1 (t : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) by
      rw [hq_val, ← Complex.ofReal_cpow hq_pos.le (1 / 2), Real.sqrt_eq_rpow] ]
    exact ((differentiableAt_id.cpow_const (by
      rw [id_eq, hq_val, Complex.ofReal_mem_slitPlane]; exact hq_pos)).continuousAt.comp
      (differentiableAt_mShGPotQuot (α := β) (Complex.ofReal_mem_slitPlane.mpr ht_pos)
        hts_ne).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hprod := hfactor1.mul hfactor2
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul hts.le, mul_div_cancel₀ _ hts.ne'] at hprod
  exact hprod.congr fun z ↦ by simp [sqrtMShGPot_def]

private lemma abs_arg_lt_of_abs_im_lt_re_mul_tan {θ₀ : ℝ} (hθ₀_pos : 0 < θ₀)
    (hθ₀_lt : θ₀ < Real.pi / 2) {z : ℂ} (hre : 0 < z.re) (htan : |z.im| < z.re * Real.tan θ₀) :
    |z.arg| < θ₀ := by
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))
  have harg : z.arg = Real.arctan (z.im / z.re) := by
    rw [← Real.arctan_tan ha.1 ha.2, Complex.tan_arg]
  have h_abs : |Real.arctan (z.im / z.re)| = Real.arctan (|z.im| / z.re) := by
    rw [show |z.im| / z.re = |z.im / z.re| by rw [abs_div, abs_of_pos hre] ]
    rcases le_total 0 (z.im / z.re) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.arctan_nonneg.mpr h)]
    · rw [abs_of_nonpos h, ← abs_neg (Real.arctan _), ← Real.arctan_neg,
        abs_of_nonneg (Real.arctan_nonneg.mpr (neg_nonneg.mpr h))]
  rw [harg, h_abs, ← Real.arctan_tan (by linarith [Real.pi_pos] : -(Real.pi / 2) < θ₀) hθ₀_lt]
  exact Real.arctan_strictMono ((div_lt_iff₀ hre).mpr (by linarith))

private lemma rect_mem_cutSector {α lam δ x y : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hδ : δ < (1 / 2) * Real.tan (min (Real.pi / 4) (Real.pi * lam / (2 * α))))
    (hx : 1 / 2 ≤ x) (hy : |y| ≤ δ) (hxy : x < 1 ∨ y ≠ 0) :
    (x : ℂ) + I * (y : ℂ) ∈ cutSector (α / (2 * lam)) 1 ∧ 0 < ((x : ℂ) + I * (y : ℂ)).re := by
  set θ₀ : ℝ := min (Real.pi / 4) (Real.pi * lam / (2 * α))
  have hθ₀_pos : 0 < θ₀ := lt_min (by positivity) (by positivity)
  have hθ₀_lt : θ₀ < Real.pi / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
  have hre : 0 < ((x : ℂ) + I * (y : ℂ)).re := by simp; linarith
  have htan : |((x : ℂ) + I * (y : ℂ)).im| < ((x : ℂ) + I * (y : ℂ)).re * Real.tan θ₀ := by
    simpa using lt_of_le_of_lt hy (lt_of_lt_of_le hδ
      (mul_le_mul_of_nonneg_right hx (Real.tan_pos_of_pos_of_lt_pi_div_two hθ₀_pos hθ₀_lt).le))
  have h2 : Real.pi * lam / (2 * α) < Real.pi / (2 * (α / (2 * lam))) := by
    rw [show Real.pi / (2 * (α / (2 * lam))) = Real.pi * lam / α by field_simp [hα.ne'] ]
    exact div_lt_div_of_pos_left (mul_pos Real.pi_pos hlam) (by positivity) (by linarith)
  exact ⟨mem_cutSector_iff.mpr ⟨fun h0 ↦ by simp [h0] at hre,
    lt_of_lt_of_le (abs_arg_lt_of_abs_im_lt_re_mul_tan hθ₀_pos hθ₀_lt hre htan)
      ((min_le_right _ _).trans h2.le),
    hxy.imp (by simpa using ·) (by simpa using ·)⟩, hre⟩

private lemma isOpen_cutSectorRight (α lam : ℝ) :
    IsOpen { w : ℂ | w ∈ cutSector (α / (2 * lam)) 1 ∧ 0 < w.re } := by
  rw [isOpen_iff_mem_nhds]; intro w ⟨hwc, hwre⟩
  rw [cutSector_def, Set.mem_ofPred_eq] at hwc
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hwre,
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl hwre))).abs.eventually
      (isOpen_Iio.mem_nhds hwc.2.1),
    (Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)).mem_nhds hwc.2.2]
    with u hu_re hu_arg hu_slit
  exact ⟨mem_cutSector_iff.mpr ⟨fun h0 ↦ by simp [h0] at hu_re, hu_arg,
    Complex.mem_slitPlane_iff.mp hu_slit |>.imp (by simpa using ·) (by simpa using ·)⟩, hu_re⟩

private lemma wkbKeyholeContour_mem_right {α lam R δ t : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hR : 1 < R) (hδ0 : 0 < δ)
    (hδ : δ < (1 / 2) * Real.tan (min (Real.pi / 4) (Real.pi * lam / (2 * α))))
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    wkbKeyholeContour R δ t ∈ cutSector (α / (2 * lam)) 1 ∧ 0 < (wkbKeyholeContour R δ t).re := by
  rw [show wkbKeyholeContour R δ t = ((1 / 2 + (R - 1 / 2) * t ^ 2 : ℝ) : ℂ) +
      I * ((-(δ * t) : ℝ) : ℂ) by rw [wkbKeyholeContour_def]; push_cast; ring]
  refine rect_mem_cutSector hα hlam hδ (by nlinarith [sq_nonneg t])
    (by rw [abs_neg, abs_mul, abs_of_pos hδ0]; have := abs_le.mpr ht; nlinarith) ?_
  by_cases ht0 : t = 0 <;> [left; right]
  · simp [ht0]; norm_num
  · exact neg_ne_zero.mpr (mul_ne_zero hδ0.ne' ht0)

private lemma wkbKeyholeContour_isPiecewiseC1On (R δ : ℝ) :
    IsPiecewiseC1On (wkbKeyholeContour R δ) (-1) 1 := by
  rw [show wkbKeyholeContour R δ = fun x : ℝ ↦
      ((1 / 2 + (R - 1 / 2) * x ^ 2 : ℝ) : ℂ) - I * (δ * x : ℝ) from
    funext (wkbKeyholeContour_def R δ)]
  exact IsPiecewiseC1On.of_contDiffOn (((Complex.ofRealCLM.contDiff.comp (contDiff_const.add
    (contDiff_const.mul (contDiff_id.pow 2)))).sub (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)))).contDiffOn)

private lemma tendsto_const_mul_rpow_neg_atTop {p : ℝ} (hp : 0 < p) (C : ℝ) :
    Tendsto (fun u : ℝ ↦ C * u ^ (-p)) atTop (𝓝 0) := by
  simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul (tendsto_rpow_neg_atTop hp)

/-- Every point of `wkbKeyholeContour R δ` on `[-1, 1]` lies in `cutSector (α / (2 * lam)) 1`
when `1 < R` and `0 < δ < (1 / 2) * tan (min (π / 4) (π * lam / (2 * α)))`. -/
theorem wkbKeyholeContour_mem_cutSector {α lam R δ t : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hR : 1 < R) (hδ0 : 0 < δ)
    (hδ : δ < (1 / 2) * Real.tan (min (Real.pi / 4) (Real.pi * lam / (2 * α))))
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    wkbKeyholeContour R δ t ∈ cutSector (α / (2 * lam)) 1 :=
  (wkbKeyholeContour_mem_right hα hlam hR hδ0 hδ ht).1

/-- Holomorphy of `wkbExactPrimC` on `cutSector (α / (2λ)) 1 ∩ {Re z > 0}`. -/
theorem differentiableAt_wkbExactPrimC {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {z : ℂ} (hz : z ∈ cutSector (α / (2 * lam)) 1) (hre : 0 < z.re) :
    DifferentiableAt ℂ (wkbExactPrimC α lam) z := by
  have hz_slit := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hS_inv := (differentiableAt_sqrtMShGPot_of_re_pos (by positivity) hz hre).inv
    (sqrtMShGPot_ne_zero_of_re_pos (by positivity) hz hre)
  have hp1 : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ ((-1 / (2 * lam) : ℝ) : ℂ)) z :=
    differentiableAt_id.cpow_const hz_slit
  rw [show wkbExactPrimC α lam = fun w : ℂ ↦ -(1 / 48 : ℂ) * (-4 * (lam : ℂ) *
      (((α + 2) / lam - 5 : ℝ) : ℂ) *
      (w ^ ((-1 / (2 * lam) : ℝ) : ℂ) * (sqrtMShGPot (α / (2 * lam)) 1 w)⁻¹) +
    5 * (2 * (lam : ℂ) * w ^ ((-1 / (2 * lam) : ℝ) : ℂ) *
      ((((α + 1) / lam - 2 : ℝ) : ℂ) * w ^ ((α / lam : ℝ) : ℂ) - ((1 / lam - 2 : ℝ) : ℂ)) *
      (sqrtMShGPot (α / (2 * lam)) 1 w)⁻¹ ^ 3)) from funext (wkbExactPrimC_def α lam)]
  exact (((hp1.mul hS_inv).const_mul _).add
    ((((((hp1.const_mul _).mul (((differentiableAt_id.cpow_const hz_slit).const_mul _).sub_const
      _)).mul (hS_inv.pow 3))).const_mul _))).const_mul _

/-- Holomorphy of `wkbS2RegIntegrandC` on `cutSector (α / (2λ)) 1 ∩ {Re z > 0}`. -/
theorem differentiableAt_wkbS2RegIntegrandC {α l : ℝ} (L : ℕ) (hα : 0 < α) (hl : -1 / 2 < l)
    {z : ℂ} (hz : z ∈ cutSector (α / (2 * wkbLambda l)) 1) (hre : 0 < z.re) :
    DifferentiableAt ℂ (wkbS2RegIntegrandC α l L) z := by
  set lam := wkbLambda l; have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  have hz_slit := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hz_ne := Complex.slitPlane_ne_zero hz_slit
  have hQ_diff : DifferentiableAt ℂ (wkbSqrtQC α lam) z := by
    rw [show wkbSqrtQC α lam = fun w : ℂ ↦ ((1 / (2 * lam) : ℝ) : ℂ) *
        w ^ ((1 / (2 * lam) - 1 : ℝ) : ℂ) * sqrtMShGPot (α / (2 * lam)) 1 w from
      funext (wkbSqrtQC_def α lam)]
    exact ((differentiableAt_id.cpow_const hz_slit).const_mul _).mul
      (differentiableAt_sqrtMShGPot_of_re_pos (by positivity) hz hre)
  have hQ_ne : wkbSqrtQC α lam z ≠ 0 := by
    rw [wkbSqrtQC_def]
    refine mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr (by positivity)) ?_)
      (sqrtMShGPot_ne_zero_of_re_pos (by positivity) hz hre)
    rw [Complex.cpow_def_of_ne_zero hz_ne]; exact Complex.exp_ne_zero _
  rw [show wkbS2RegIntegrandC α l L = fun w : ℂ ↦
      -(1 / 48 : ℂ) * ((6 - (α + 1) / lam ^ 2 : ℝ) : ℂ) * (w ^ 2 * wkbSqrtQC α lam w)⁻¹ -
        (((L : ℝ) * (α + 1) / lam ^ 2 : ℝ) : ℂ) / w ^ 2 / (2 * wkbSqrtQC α lam w) from
    funext (wkbS2RegIntegrandC_def α l L)]
  have hsq : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ 2) z := differentiableAt_id.pow 2
  exact (((hsq.mul hQ_diff).inv (mul_ne_zero (pow_ne_zero 2 hz_ne) hQ_ne)).const_mul _).sub
    (((differentiableAt_const _).div hsq (pow_ne_zero 2 hz_ne)).div (hQ_diff.const_mul 2)
      (mul_ne_zero (by norm_num) hQ_ne))

/-- Holomorphy of `wkbS2DerivC` on `cutSector (α / (2λ)) 1 ∩ {Re z > 0}`. -/
theorem differentiableAt_wkbS2DerivC {α l : ℝ} (L : ℕ) (hα : 0 < α) (hl : -1 / 2 < l)
    {z : ℂ} (hz : z ∈ cutSector (α / (2 * wkbLambda l)) 1) (hre : 0 < z.re) :
    DifferentiableAt ℂ (wkbS2DerivC α l L) z := by
  set lam := wkbLambda l; have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  have hholo : DifferentiableOn ℂ (wkbExactPrimC α lam)
      { w : ℂ | w ∈ cutSector (α / (2 * lam)) 1 ∧ 0 < w.re } := fun w hw ↦
    (differentiableAt_wkbExactPrimC hα hlam hw.1 hw.2).differentiableWithinAt
  rw [show wkbS2DerivC α l L = fun w ↦ wkbS2RegIntegrandC α l L w + deriv (wkbExactPrimC α lam) w
    from funext (wkbS2DerivC_def α l L)]
  exact (differentiableAt_wkbS2RegIntegrandC L hα hl hz hre).add
    ((hholo.analyticOnNhd (isOpen_cutSectorRight α lam)).deriv (x := z) ⟨hz, hre⟩).differentiableAt

private noncomputable def wkbExactPrimDerivExpr (α lam : ℝ) (z S : ℂ) : ℂ :=
  let β := α / (2 * lam); let p₁ := -1 / (2 * lam); let p₂ := α / lam
  let c₁ := -(1 / 48 : ℝ) * (-4 * lam * ((α + 2) / lam - 5))
  let c₂ := -(1 / 48 : ℝ) * (5 * 2 * lam * ((α + 1) / lam - 2))
  let c₃ := -(1 / 48 : ℝ) * (5 * 2 * lam * (-(1 / lam - 2)))
  (c₁ : ℂ) * ((p₁ : ℂ) * z ^ ((p₁ - 1 : ℝ) : ℂ) * S⁻¹ -
      (β : ℂ) * z ^ ((p₁ + p₂ - 1 : ℝ) : ℂ) * S⁻¹ ^ 3) +
    (c₂ : ℂ) * (((p₁ + p₂ : ℝ) : ℂ) * z ^ ((p₁ + p₂ - 1 : ℝ) : ℂ) * S⁻¹ ^ 3 -
      3 * (β : ℂ) * z ^ ((p₁ + p₂ + p₂ - 1 : ℝ) : ℂ) * S⁻¹ ^ 5) +
    (c₃ : ℂ) * ((p₁ : ℂ) * z ^ ((p₁ - 1 : ℝ) : ℂ) * S⁻¹ ^ 3 -
      3 * (β : ℂ) * z ^ ((p₁ + p₂ - 1 : ℝ) : ℂ) * S⁻¹ ^ 5)

private lemma deriv_wkbExactPrimC_eq {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {z : ℂ} (hz : z ∈ cutSector (α / (2 * lam)) 1) (hre : 0 < z.re) :
    deriv (wkbExactPrimC α lam) z =
      wkbExactPrimDerivExpr α lam z (sqrtMShGPot (α / (2 * lam)) 1 z) := by
  set β : ℝ := α / (2 * lam); set p₁ : ℝ := -1 / (2 * lam); set p₂ : ℝ := α / lam
  set S : ℂ → ℂ := sqrtMShGPot β 1
  have hz_slit := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hzne := Complex.slitPlane_ne_zero hz_slit
  have hS_ne := sqrtMShGPot_ne_zero_of_re_pos (by positivity : 0 < β) hz hre
  have hS_deriv : HasDerivAt S ((β : ℂ) * z ^ ((p₂ - 1 : ℝ) : ℂ) * (S z)⁻¹) z := by
    have hd := (differentiableAt_sqrtMShGPot_of_re_pos (by positivity) hz hre).hasDerivAt
    rwa [deriv_sqrtMShGPot_of_re_pos (by positivity) hz hre,
      show 2 * β - 1 = p₂ - 1 by simp only [β, p₂]; ring] at hd
  have hS_inv : HasDerivAt (fun w ↦ (S w)⁻¹)
      (-(β : ℂ) * z ^ ((p₂ - 1 : ℝ) : ℂ) * (S z)⁻¹ ^ 3) z := by
    convert hS_deriv.inv hS_ne using 1; field_simp [hS_ne]
  have hS_inv3 : HasDerivAt (fun w ↦ (S w)⁻¹ ^ 3)
      (-3 * (β : ℂ) * z ^ ((p₂ - 1 : ℝ) : ℂ) * (S z)⁻¹ ^ 5) z := by
    convert (hS_inv.pow 3) using 1; ring
  have hterm : ∀ (q : ℝ) (g : ℂ → ℂ) (g' : ℂ), HasDerivAt g g' z →
      HasDerivAt (fun w ↦ w ^ (q : ℂ) * g w)
        ((q : ℂ) * z ^ ((q - 1 : ℝ) : ℂ) * g z + z ^ (q : ℂ) * g') z := fun q g g' hg ↦ by
    have hp := ((hasDerivAt_id z).cpow_const (c := (q : ℂ)) hz_slit).mul hg
    change HasDerivAt (fun w ↦ w ^ (q : ℂ) * g w) _ z
    convert hp using 1
    · ext w; simp
    · simp only [id_eq]; push_cast; ring
  have hev : wkbExactPrimC α lam =ᶠ[𝓝 z] fun w ↦
      (((-(1 / 48 : ℝ) * (-4 * lam * ((α + 2) / lam - 5)) : ℝ) : ℂ) * (w ^ (p₁ : ℂ) * (S w)⁻¹) +
        ((-(1 / 48 : ℝ) * (5 * 2 * lam * ((α + 1) / lam - 2)) : ℝ) : ℂ) *
          (w ^ ((p₁ + p₂ : ℝ) : ℂ) * (S w)⁻¹ ^ 3)) +
      ((-(1 / 48 : ℝ) * (5 * 2 * lam * (-(1 / lam - 2))) : ℝ) : ℂ) *
        (w ^ (p₁ : ℂ) * (S w)⁻¹ ^ 3) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre] with w hwre
    rw [wkbExactPrimC_def, show (w ^ ((p₁ + p₂ : ℝ) : ℂ)) = w ^ (p₁ : ℂ) * w ^ (p₂ : ℂ) by
      rw [← Complex.cpow_add _ _ (fun h0 ↦ by simp [h0] at hwre), Complex.ofReal_add] ]
    simp only [p₁, p₂, S, β]; push_cast; ring
  rw [(((((hterm p₁ _ _ hS_inv).const_mul _).add
    ((hterm (p₁ + p₂) _ _ hS_inv3).const_mul _)).add
    ((hterm p₁ _ _ hS_inv3).const_mul _)).congr_of_eventuallyEq hev).deriv]
  simp only [wkbExactPrimDerivExpr]
  have hp1 : z ^ (p₁ : ℂ) * z ^ ((p₂ - 1 : ℝ) : ℂ) = z ^ ((p₁ + p₂ - 1 : ℝ) : ℂ) := by
    rw [← Complex.cpow_add _ _ hzne]; congr 1; push_cast; ring
  have hp2 : z ^ ((p₁ + p₂ : ℝ) : ℂ) * z ^ ((p₂ - 1 : ℝ) : ℂ) =
      z ^ ((p₁ + p₂ + p₂ - 1 : ℝ) : ℂ) := by
    rw [← Complex.cpow_add _ _ hzne]; congr 1; push_cast; ring
  linear_combination
    -(((-(1 / 48 : ℝ) * (-4 * lam * ((α + 2) / lam - 5)) : ℝ) : ℂ) * (β : ℂ) * (S z)⁻¹ ^ 3) * hp1 -
    3 * (((-(1 / 48 : ℝ) * (5 * 2 * lam * ((α + 1) / lam - 2)) : ℝ) : ℂ) * (β : ℂ) *
      (S z)⁻¹ ^ 5) * hp2 -
    3 * (((-(1 / 48 : ℝ) * (5 * 2 * lam * (-(1 / lam - 2))) : ℝ) : ℂ) * (β : ℂ) *
      (S z)⁻¹ ^ 5) * hp1

private lemma deriv_wkbExactPrim_eq_expr {α lam yHat : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hy : 1 < yHat) : ((deriv (wkbExactPrim α lam) yHat : ℝ) : ℂ) =
      wkbExactPrimDerivExpr α lam (yHat : ℂ) (Real.sqrt (yHat ^ (α / lam) - 1) : ℂ) := by
  set p₁ : ℝ := -1 / (2 * lam); set p₂ : ℝ := α / lam; set β : ℝ := α / (2 * lam)
  set SR : ℝ → ℝ := fun u ↦ Real.sqrt (u ^ p₂ - 1)
  have hy0 : 0 < yHat := zero_lt_one.trans hy
  have hsub : 0 < yHat ^ p₂ - 1 := sub_pos.mpr (Real.one_lt_rpow hy (by positivity))
  have hev : wkbExactPrim α lam =ᶠ[𝓝 yHat] fun u : ℝ ↦
      -(1 / 48) * (-4 * lam * ((α + 2) / lam - 5)) * (u ^ p₁ * (SR u)⁻¹) +
      -(1 / 48) * (5 * 2 * lam * ((α + 1) / lam - 2)) * (u ^ (p₁ + p₂) * (SR u)⁻¹ ^ 3) +
      -(1 / 48) * (5 * 2 * lam * (-(1 / lam - 2))) * (u ^ p₁ * (SR u)⁻¹ ^ 3) := by
    filter_upwards [Ioi_mem_nhds hy] with u hu
    have hsu : 0 < u ^ p₂ - 1 := sub_pos.mpr (Real.one_lt_rpow hu (by positivity))
    have hinv : (u ^ p₂ - 1) ^ (-1 / 2 : ℝ) = (SR u)⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hsu.le, ← Real.sqrt_eq_rpow]
    have hinv3 : (u ^ p₂ - 1) ^ (-3 / 2 : ℝ) = (SR u)⁻¹ ^ 3 := by
      rw [show (-3 / 2 : ℝ) = (-1 / 2 : ℝ) * (3 : ℕ) by norm_num, Real.rpow_mul hsu.le,
        Real.rpow_natCast, hinv]
    rw [wkbExactPrim_def, deriv_wkbPotQ_div_rpow_eq hα hlam hu, hinv, hinv3]
    simp only [p₁, p₂]; ring
  have hS_ne : SR yHat ≠ 0 := (Real.sqrt_pos.mpr hsub).ne'
  have hS_deriv : HasDerivAt SR (β * yHat ^ (p₂ - 1) * (SR yHat)⁻¹) yHat := by
    refine ((((hasDerivAt_id yHat).rpow_const (Or.inl hy0.ne') (p := p₂)).sub_const 1).sqrt
      hsub.ne').congr_deriv ?_
    simp only [id_eq, one_mul, β, p₂, SR]; field_simp [hlam.ne', hS_ne]
  have hS_inv : HasDerivAt (fun u ↦ (SR u)⁻¹) (-β * yHat ^ (p₂ - 1) * (SR yHat)⁻¹ ^ 3) yHat := by
    convert hS_deriv.inv hS_ne using 1; field_simp [hS_ne]
  have hS_inv3 : HasDerivAt (fun u ↦ (SR u)⁻¹ ^ 3)
      (-3 * β * yHat ^ (p₂ - 1) * (SR yHat)⁻¹ ^ 5) yHat := by convert (hS_inv.pow 3) using 1; ring
  have hterm : ∀ (q : ℝ) (g : ℝ → ℝ) (g' : ℝ), HasDerivAt g g' yHat →
      HasDerivAt (fun u ↦ u ^ q * g u) (q * yHat ^ (q - 1) * g yHat + yHat ^ q * g') yHat :=
    fun q g g' hg ↦ by
      have hp := ((hasDerivAt_id yHat).rpow_const (Or.inl hy0.ne') (p := q)).mul hg
      change HasDerivAt (fun u ↦ u ^ q * g u) _ yHat
      convert hp using 1
      · ext u; simp
      · simp only [id_eq]; ring
  rw [(((((hterm p₁ _ _ hS_inv).const_mul _).add
    ((hterm (p₁ + p₂) _ _ hS_inv3).const_mul _)).add
    ((hterm p₁ _ _ hS_inv3).const_mul _)).congr_of_eventuallyEq hev).deriv]
  simp only [wkbExactPrimDerivExpr, β, p₁, p₂, SR]
  have hrc : ∀ r : ℝ, ((yHat ^ r : ℝ) : ℂ) = (yHat : ℂ) ^ (r : ℂ) :=
    fun r ↦ Complex.ofReal_cpow hy0.le r
  rw [← hrc (-1 / (2 * lam) - 1), ← hrc (-1 / (2 * lam) + α / lam - 1),
    ← hrc (-1 / (2 * lam) + α / lam + α / lam - 1),
    ← show yHat ^ (-1 / (2 * lam)) * yHat ^ (α / lam - 1) = yHat ^ (-1 / (2 * lam) + α / lam - 1)
      by rw [← Real.rpow_add hy0]; congr 1; ring,
    ← show yHat ^ (-1 / (2 * lam) + α / lam) * yHat ^ (α / lam - 1) =
        yHat ^ (-1 / (2 * lam) + α / lam + α / lam - 1) by rw [← Real.rpow_add hy0]; congr 1; ring]
  push_cast; ring

private lemma tendsto_wkbExactPrimDerivExpr {X : Type*} {l : Filter X} {α lam yHat : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hy : 1 < yHat) {z S : X → ℂ}
    (hz : Tendsto z l (𝓝 (yHat : ℂ)))
    (hS : Tendsto S l (𝓝 (Real.sqrt (yHat ^ (α / lam) - 1) : ℂ))) :
    Tendsto (fun x ↦ wkbExactPrimDerivExpr α lam (z x) (S x)) l
      (𝓝 (wkbExactPrimDerivExpr α lam (yHat : ℂ) (Real.sqrt (yHat ^ (α / lam) - 1) : ℂ))) := by
  have hy_slit : (yHat : ℂ) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr (zero_lt_one.trans hy)
  have hS_ne : (Real.sqrt (yHat ^ (α / lam) - 1) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr (Real.one_lt_rpow hy (by positivity)))).ne'
  have hcp : ∀ r : ℝ, Tendsto (fun x ↦ z x ^ (r : ℂ)) l (𝓝 ((yHat : ℂ) ^ (r : ℂ))) := fun r ↦
    (differentiableAt_id.cpow_const hy_slit).continuousAt.tendsto.comp hz
  have hSi := hS.inv₀ hS_ne
  set β : ℝ := α / (2 * lam); set p₁ : ℝ := -1 / (2 * lam); set p₂ : ℝ := α / lam
  exact (((((tendsto_const_nhds.mul (hcp (p₁ - 1))).mul hSi).sub
      ((tendsto_const_nhds.mul (hcp (p₁ + p₂ - 1))).mul (hSi.pow 3))).const_mul _).add
    ((((tendsto_const_nhds.mul (hcp (p₁ + p₂ - 1))).mul (hSi.pow 3)).sub
      ((tendsto_const_nhds.mul (hcp (p₁ + p₂ + p₂ - 1))).mul (hSi.pow 5))).const_mul _)).add
    ((((tendsto_const_nhds.mul (hcp (p₁ - 1))).mul (hSi.pow 3)).sub
      ((tendsto_const_nhds.mul (hcp (p₁ + p₂ - 1))).mul (hSi.pow 5))).const_mul _)

private lemma wkbS2RegIntegrandC_split_real {α l : ℝ} (L : ℕ) (hl : -1 / 2 < l)
    {z : ℂ} (hre : 0 < z.re) : wkbS2RegIntegrandC α l L z =
      (((-(1 / 48) * (6 - (α + 1) / (wkbLambda l) ^ 2) -
          (L : ℝ) * (α + 1) / (2 * (wkbLambda l) ^ 2)) * (2 * wkbLambda l) : ℝ) : ℂ) *
        (z ^ ((1 / (2 * wkbLambda l) + 1 : ℝ) : ℂ) *
          sqrtMShGPot (α / (2 * wkbLambda l)) 1 z)⁻¹ := by
  set lam := wkbLambda l; have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  have hzpow : z ^ 2 * z ^ ((1 / (2 * lam) - 1 : ℝ) : ℂ) = z ^ ((1 / (2 * lam) + 1 : ℝ) : ℂ) := by
    rw [← Complex.cpow_natCast z 2, ← Complex.cpow_add _ _ (fun h0 ↦ by simp [h0] at hre)]
    congr 1; push_cast; ring
  set S : ℂ := sqrtMShGPot (α / (2 * lam)) 1 z
  have hq : z ^ 2 * (((1 / (2 * lam) : ℝ) : ℂ) * z ^ ((1 / (2 * lam) - 1 : ℝ) : ℂ) * S) =
      ((1 / (2 * lam) : ℝ) : ℂ) * (z ^ ((1 / (2 * lam) + 1 : ℝ) : ℂ) * S) := by
    rw [← hzpow]; ring
  rw [wkbS2RegIntegrandC_def, wkbSqrtQC_def, div_div, div_eq_mul_inv]
  change -(1 / 48 : ℂ) * ((6 - (α + 1) / lam ^ 2 : ℝ) : ℂ) *
        (z ^ 2 * (((1 / (2 * lam) : ℝ) : ℂ) * z ^ ((1 / (2 * lam) - 1 : ℝ) : ℂ) * S))⁻¹ -
      (((L : ℝ) * (α + 1) / lam ^ 2 : ℝ) : ℂ) *
        (z ^ 2 * (2 * (((1 / (2 * lam) : ℝ) : ℂ) * z ^ ((1 / (2 * lam) - 1 : ℝ) : ℂ) * S)))⁻¹ = _
  rw [show z ^ 2 * (2 * (((1 / (2 * lam) : ℝ) : ℂ) * z ^ ((1 / (2 * lam) - 1 : ℝ) : ℂ) * S)) =
      2 * (z ^ 2 * (((1 / (2 * lam) : ℝ) : ℂ) * z ^ ((1 / (2 * lam) - 1 : ℝ) : ℂ) * S)) by ring,
    hq, mul_inv, mul_inv, show ((1 / (2 * lam) : ℝ) : ℂ)⁻¹ = ((2 * lam : ℝ) : ℂ) by
      push_cast; field_simp [hlam.ne'] ]
  push_cast; field_simp [hlam.ne']

private lemma wkbS2RegIntegrandC_conj_eq {α l : ℝ} (L : ℕ) (hα : 0 < α) (hl : -1 / 2 < l)
    {z : ℂ} (hz : z ∈ cutSector (α / (2 * wkbLambda l)) 1) (hre : 0 < z.re) :
    wkbS2RegIntegrandC α l L (conj z) = -conj (wkbS2RegIntegrandC α l L z) := by
  set lam := wkbLambda l; have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  have hS := sqrtMShGPot_conj_of_re_pos (by positivity : 0 < α / (2 * lam)) hz hre
  have hcp : (conj z) ^ ((1 / (2 * lam) - 1 : ℝ) : ℂ) =
      conj (z ^ ((1 / (2 * lam) - 1 : ℝ) : ℂ)) := by
    have h := Complex.cpow_conj z ((1 / (2 * lam) - 1 : ℝ) : ℂ)
      (arg_ne_pi_of_re_pos (Complex.mem_slitPlane_iff.mpr (Or.inl hre)))
    rw [Complex.conj_ofReal] at h; simpa using (congrArg conj h).symm
  have hQ : wkbSqrtQC α lam (conj z) = -conj (wkbSqrtQC α lam z) := by
    rw [wkbSqrtQC_def, wkbSqrtQC_def, hcp, hS, map_mul, map_mul, Complex.conj_ofReal]; ring
  rw [wkbS2RegIntegrandC_def, wkbS2RegIntegrandC_def, hQ]
  simp only [map_sub, map_mul, map_div₀, map_inv₀, map_pow, map_neg, Complex.conj_ofReal,
    map_ofNat, map_one]; push_cast; ring

private lemma tendsto_wkbS2RegIntegrandC_upperHalf {α l yHat : ℝ} (L : ℕ) (hα : 0 < α)
    (hl : -1 / 2 < l) (hy : 1 < yHat) :
    Tendsto (wkbS2RegIntegrandC α l L) (𝓝[{z : ℂ | 0 < z.im}] (yHat : ℂ))
      (𝓝 (wkbS2RegIntegrand α l L yHat : ℂ)) := by
  set lam := wkbLambda l; have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  have hy0 : 0 < yHat := zero_lt_one.trans hy
  have hy_slit : (yHat : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hy0
  have hS_lim := tendsto_sqrtMShGPot_upperHalf (β := α / (2 * lam)) (by positivity) hy
  rw [show 2 * (α / (2 * lam)) = α / lam by field_simp [hlam.ne'] ] at hS_lim
  have hpow_lim : Tendsto (fun z : ℂ ↦ z ^ ((1 / (2 * lam) - 1 : ℝ) : ℂ))
      (𝓝[{z : ℂ | 0 < z.im}] (yHat : ℂ)) (𝓝 ((yHat ^ (1 / (2 * lam) - 1) : ℝ) : ℂ)) := by
    rw [Complex.ofReal_cpow hy0.le]
    exact (differentiableAt_id.cpow_const hy_slit).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hQ_lim : Tendsto (wkbSqrtQC α lam) (𝓝[{z : ℂ | 0 < z.im}] (yHat : ℂ))
      (𝓝 (Real.sqrt (wkbPotQ α lam yHat) : ℂ)) := by
    have hp := ((tendsto_const_nhds (x := ((1 / (2 * lam) : ℝ) : ℂ))).mul hpow_lim).mul hS_lim
    rw [sqrt_wkbPotQ_of_gt hα hlam hy, Complex.ofReal_mul, Complex.ofReal_mul]
    exact hp.congr fun z ↦ (wkbSqrtQC_def α lam z).symm
  have hsq : Tendsto (fun z : ℂ ↦ z ^ 2) (𝓝[{z : ℂ | 0 < z.im}] (yHat : ℂ))
      (𝓝 ((yHat ^ 2 : ℝ) : ℂ)) := by
    simpa using ((continuous_pow 2).tendsto (yHat : ℂ)).mono_left nhdsWithin_le_nhds
  have hq_pos : 0 < wkbPotQ α lam yHat := by
    rw [wkbPotQ_def]
    exact mul_pos (by positivity) (sub_pos.mpr (Real.one_lt_rpow hy (by positivity)))
  have hq_ne : (Real.sqrt (wkbPotQ α lam yHat) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq_pos).ne'
  have hy2_ne : ((yHat ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (pow_ne_zero 2 hy0.ne')
  have h1 := ((tendsto_const_nhds (x := -(1 / 48 : ℂ) * ((6 - (α + 1) / lam ^ 2 : ℝ) : ℂ))).mul
    ((hsq.mul hQ_lim).inv₀ (mul_ne_zero hy2_ne hq_ne))).sub
    (((tendsto_const_nhds (x := (((L : ℝ) * (α + 1) / lam ^ 2 : ℝ) : ℂ))).div hsq hy2_ne).div
      (hQ_lim.const_mul 2) (mul_ne_zero (by norm_num) hq_ne))
  rw [show -(1 / 48 : ℂ) * ((6 - (α + 1) / lam ^ 2 : ℝ) : ℂ) *
        (((yHat ^ 2 : ℝ) : ℂ) * (Real.sqrt (wkbPotQ α lam yHat) : ℂ))⁻¹ -
      (((L : ℝ) * (α + 1) / lam ^ 2 : ℝ) : ℂ) / ((yHat ^ 2 : ℝ) : ℂ) /
        (2 * (Real.sqrt (wkbPotQ α lam yHat) : ℂ)) = (wkbS2RegIntegrand α l L yHat : ℂ) by
    rw [wkbS2RegIntegrand_def]; push_cast; ring] at h1
  exact h1.congr fun z ↦ (wkbS2RegIntegrandC_def α l L z).symm

private lemma eventually_mem_cutSector_nhdsWithin {α lam yHat : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hy : 0 < yHat) (S : Set ℂ) (hS : ∀ z ∈ S, z.im ≠ 0) :
    ∀ᶠ z : ℂ in 𝓝[S] (yHat : ℂ), z ∈ cutSector (α / (2 * lam)) 1 ∧ 0 < z.re := by
  have hy_slit : (yHat : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hy
  have hre_ev : ∀ᶠ z : ℂ in 𝓝[S] (yHat : ℂ), 0 < z.re := nhdsWithin_le_nhds
    ((Complex.continuous_re.tendsto (yHat : ℂ)).eventually (Ioi_mem_nhds (by simpa using hy)))
  have harg_ev : ∀ᶠ z : ℂ in 𝓝[S] (yHat : ℂ), |z.arg| < Real.pi / (2 * (α / (2 * lam))) :=
    nhdsWithin_le_nhds (((Complex.continuousAt_arg hy_slit).abs.tendsto).eventually
      (Iio_mem_nhds (by simpa [Complex.arg_ofReal_of_nonneg hy.le] using
        (by positivity : 0 < Real.pi / (2 * (α / (2 * lam)))))))
  filter_upwards [self_mem_nhdsWithin, hre_ev, harg_ev] with z hzS hzre hzarg
  exact ⟨mem_cutSector_iff.mpr ⟨fun h0 ↦ by simp [h0] at hzre, hzarg, Or.inr (hS z hzS)⟩, hzre⟩

/-- Upper-shore limit of `wkbS2DerivC` on `(1, ∞)` equals `+wkbS2Deriv`. -/
theorem tendsto_wkbS2DerivC_upperHalf {α l yHat : ℝ} {L : ℕ} {ys : Fin L → ℝ}
    (hα : 0 < α) (hl : -1 / 2 < l) (hy : 1 < yHat) :
    Tendsto (wkbS2DerivC α l L) (𝓝[{z : ℂ | 0 < z.im}] (yHat : ℂ))
      (𝓝 ((wkbS2Deriv (wkbPotQ α (wkbLambda l))
        (fun u ↦ wkbXiPot α (wkbLambda l) ys 0 u) yHat : ℝ) : ℂ)) := by
  set lam := wkbLambda l; have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  have hS_lim := tendsto_sqrtMShGPot_upperHalf (β := α / (2 * lam)) (by positivity) hy
  rw [show 2 * (α / (2 * lam)) = α / lam by field_simp [hlam.ne'] ] at hS_lim
  have hprim_lim : Tendsto (deriv (wkbExactPrimC α lam)) (𝓝[{z : ℂ | 0 < z.im}] (yHat : ℂ))
      (𝓝 ((deriv (wkbExactPrim α lam) yHat : ℝ) : ℂ)) := by
    have hev := (eventually_mem_cutSector_nhdsWithin hα hlam (zero_lt_one.trans hy)
      {z : ℂ | 0 < z.im} (fun _ hz ↦ hz.ne')).mono fun z hz ↦
        deriv_wkbExactPrimC_eq hα hlam hz.1 hz.2
    rw [deriv_wkbExactPrim_eq_expr hα hlam hy]
    exact Tendsto.congr' (hev.mono fun _ h ↦ h.symm)
      (tendsto_wkbExactPrimDerivExpr hα hlam hy
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hS_lim)
  have hsum := (tendsto_wkbS2RegIntegrandC_upperHalf L hα hl hy).add hprim_lim
  rw [← Complex.ofReal_add, ← wkbS2Deriv_eq_reg_add_deriv_prim hα hl hy] at hsum
  exact hsum.congr fun z ↦ (wkbS2DerivC_def α l L z).symm

/-- Lower-shore limit of `wkbS2DerivC` on `(1, ∞)` equals `-wkbS2Deriv`. -/
theorem tendsto_wkbS2DerivC_lowerHalf {α l yHat : ℝ} {L : ℕ} {ys : Fin L → ℝ}
    (hα : 0 < α) (hl : -1 / 2 < l) (hy : 1 < yHat) :
    Tendsto (wkbS2DerivC α l L) (𝓝[{z : ℂ | z.im < 0}] (yHat : ℂ))
      (𝓝 (-((wkbS2Deriv (wkbPotQ α (wkbLambda l))
        (fun u ↦ wkbXiPot α (wkbLambda l) ys 0 u) yHat : ℝ) : ℂ))) := by
  set lam := wkbLambda l; have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  have hconj_map : Tendsto (fun z : ℂ ↦ conj z) (𝓝[{z : ℂ | z.im < 0}] (yHat : ℂ))
      (𝓝[{z : ℂ | 0 < z.im}] (yHat : ℂ)) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (Complex.continuous_conj.tendsto (yHat : ℂ)).mono_left nhdsWithin_le_nhds,
      Eventually.mono self_mem_nhdsWithin fun _ (hz : _ < 0) ↦ by simpa using neg_pos.mpr hz⟩
  have hev : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | z.im < 0}] (yHat : ℂ),
      wkbS2DerivC α l L z = -conj (wkbS2DerivC α l L (conj z)) := by
    filter_upwards [eventually_mem_cutSector_nhdsWithin hα hlam (zero_lt_one.trans hy)
      {z : ℂ | z.im < 0} (fun _ hz ↦ hz.ne)] with z ⟨hzc, hzre⟩
    have hcz : conj z ∈ cutSector (α / (2 * lam)) 1 := by
      have hwarg : z.arg ≠ Real.pi := fun h ↦ by linarith [(Complex.arg_eq_pi_iff.mp h).1]
      rw [mem_cutSector_iff] at hzc ⊢
      exact ⟨by simp [hzc.1], by rw [Complex.arg_conj, ite_eq_right hwarg, abs_neg]; exact hzc.2.1,
        by simpa using hzc.2.2⟩
    have hS_conj := sqrtMShGPot_conj_of_re_pos (by positivity : 0 < α / (2 * lam)) hzc hzre
    have hcpow_conj : ∀ r : ℝ, (conj z) ^ (r : ℂ) = conj (z ^ (r : ℂ)) := fun r ↦ by
      have h := Complex.cpow_conj z (r : ℂ) (fun h ↦ by linarith [(Complex.arg_eq_pi_iff.mp h).1])
      rw [Complex.conj_ofReal] at h; simpa using (congrArg conj h).symm
    have hderiv_conj :
        deriv (wkbExactPrimC α lam) (conj z) = -conj (deriv (wkbExactPrimC α lam) z) := by
      rw [deriv_wkbExactPrimC_eq hα hlam hcz (by simpa using hzre),
        deriv_wkbExactPrimC_eq hα hlam hzc hzre, hS_conj]
      simp only [wkbExactPrimDerivExpr, inv_neg, neg_pow, show (-1 : ℂ) ^ 3 = -1 by norm_num,
        show (-1 : ℂ) ^ 5 = -1 by norm_num, hcpow_conj, map_add, map_sub, map_mul,
        map_pow, map_inv₀, Complex.conj_ofReal, map_ofNat]; ring
    have hfull : wkbS2DerivC α l L (conj z) = -conj (wkbS2DerivC α l L z) := by
      rw [wkbS2DerivC_def, wkbS2DerivC_def, wkbS2RegIntegrandC_conj_eq L hα hl hzc hzre,
        hderiv_conj, map_add]; ring
    simpa using (congrArg (fun w ↦ -conj w) hfull).symm
  simpa using Tendsto.congr' (hev.mono fun _ h ↦ h.symm)
    (((Complex.continuous_conj.tendsto _).comp
      ((tendsto_wkbS2DerivC_upperHalf (ys := ys) hα hl hy).comp hconj_map)).neg)

private lemma norm_inv_sqrtMShGPot_le_atTop {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) {z : ℂ}
    (hz_norm : (2 : ℝ) ^ (lam / α) ≤ ‖z‖) :
    ‖(sqrtMShGPot (α / (2 * lam)) 1 z)⁻¹‖ ≤ Real.sqrt 2 * ‖z‖ ^ (-α / (2 * lam)) := by
  have hnorm_pos : 0 < ‖z‖ := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hz_norm
  have hpow2 : (2 : ℝ) ≤ ‖z‖ ^ (α / lam) := by
    have h := Real.rpow_le_rpow (by positivity) hz_norm (show 0 ≤ α / lam by positivity)
    rwa [← Real.rpow_mul (by norm_num),
      show lam / α * (α / lam) = 1 by field_simp [hα.ne', hlam.ne'], Real.rpow_one] at h
  have hsq : ((1 / Real.sqrt 2) * ‖z‖ ^ (α / (2 * lam))) ^ 2 ≤
      ‖sqrtMShGPot (α / (2 * lam)) 1 z‖ ^ 2 := by
    rw [← norm_pow, sqrtMShGPot_sq, mShGPotential_def]; simp only [Complex.ofReal_one, one_cpow]
    rw [show 2 * ((α / (2 * lam) : ℝ) : ℂ) = ((α / lam : ℝ) : ℂ) by push_cast; ring]
    have hrev := abs_norm_sub_norm_le (z ^ ((α / lam : ℝ) : ℂ)) 1
    rw [Complex.norm_cpow_real, norm_one, abs_of_nonneg (by linarith)] at hrev
    have hmul_sq : ((1 / Real.sqrt 2) * ‖z‖ ^ (α / (2 * lam))) ^ 2 = (1 / 2) * ‖z‖ ^ (α / lam) := by
      rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_two,
        ← Real.rpow_mul hnorm_pos.le, show α / (2 * lam) * 2 = α / lam by field_simp [hlam.ne'],
        one_div]
    linarith
  rw [norm_inv]; refine (inv_anti₀ (by positivity) (le_of_sq_le_sq hsq (norm_nonneg _))).trans_eq ?_
  rw [mul_inv, one_div, inv_inv, ← Real.rpow_neg hnorm_pos.le]; congr 2; ring

/-- Vanishing of the exact primitive contribution along `wkbKeyholeContour R δ` as `R → +∞`. -/
theorem tendsto_wkbKeyhole_wkbExactPrimC_zero {α lam δ : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hδ0 : 0 < δ)
    (hδ : δ < (1 / 2) * Real.tan (min (Real.pi / 4) (Real.pi * lam / (2 * α)))) :
    Tendsto (fun R : ℝ ↦ ∫ t in (-1 : ℝ)..1,
        deriv (wkbKeyholeContour R δ) t * deriv (wkbExactPrimC α lam) (wkbKeyholeContour R δ t))
      atTop (𝓝 0) := by
  have hprim_diff : DifferentiableOn ℂ (wkbExactPrimC α lam)
      { w : ℂ | w ∈ cutSector (α / (2 * lam)) 1 ∧ 0 < w.re } := fun w hw ↦
    (differentiableAt_wkbExactPrimC hα hlam hw.1 hw.2).differentiableWithinAt
  have hd_cont : ContinuousOn (deriv (wkbExactPrimC α lam))
      { w : ℂ | w ∈ cutSector (α / (2 * lam)) 1 ∧ 0 < w.re } :=
    (hprim_diff.analyticOnNhd (isOpen_cutSectorRight α lam)).deriv.continuousOn
  have hprim_tendsto : ∀ s : ℝ, s = 1 ∨ s = -1 →
      Tendsto (fun R : ℝ ↦ wkbExactPrimC α lam ((R : ℂ) + (s : ℂ) * (I * (δ : ℂ))))
        atTop (𝓝 0) := fun s hs ↦ by
    set C : ℝ := (1 / 48) * (4 * lam * |(α + 2) / lam - 5| * Real.sqrt 2 +
      5 * (2 * lam * (|(α + 1) / lam - 2| + |1 / lam - 2|) * (Real.sqrt 2) ^ 3))
    have hdom : ∀ᶠ R : ℝ in atTop,
        ‖wkbExactPrimC α lam ((R : ℂ) + (s : ℂ) * (I * (δ : ℂ)))‖ ≤
          C * R ^ (-((α + 1) / (2 * lam))) := by
      filter_upwards [eventually_ge_atTop (max 1 ((2 : ℝ) ^ (lam / α)))] with R hR
      set z : ℂ := (R : ℂ) + (s : ℂ) * (I * (δ : ℂ))
      have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
      have hR_pos : 0 < R := zero_lt_one.trans_le hR1
      have hz_re : z.re = R := by rcases hs with rfl | rfl <;> simp [z]
      have hz_norm : R ≤ ‖z‖ := hz_re ▸ le_trans (le_abs_self _) (Complex.abs_re_le_norm z)
      have hnorm_pos : 0 < ‖z‖ := lt_of_lt_of_le hR_pos hz_norm
      have hS_inv :=
        norm_inv_sqrtMShGPot_le_atTop hα hlam ((le_max_right _ _).trans hR |>.trans hz_norm)
      have hnum : ‖(((α + 1) / lam - 2 : ℝ) : ℂ) * z ^ ((α / lam : ℝ) : ℂ) -
            ((1 / lam - 2 : ℝ) : ℂ)‖ ≤ (|(α + 1) / lam - 2| + |1 / lam - 2|) * ‖z‖ ^ (α / lam) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Complex.norm_cpow_real, Complex.norm_real]
        have h3 := le_mul_of_one_le_right (norm_nonneg (1 / lam - 2))
          (Real.one_le_rpow (hR1.trans hz_norm) (by positivity : 0 ≤ α / lam))
        simp only [Real.norm_eq_abs] at h3 ⊢; linarith
      have hnorm_t1 : ‖-4 * (lam : ℂ) * (((α + 2) / lam - 5 : ℝ) : ℂ) *
            (z ^ ((-1 / (2 * lam) : ℝ) : ℂ) * (sqrtMShGPot (α / (2 * lam)) 1 z)⁻¹)‖ ≤
          4 * lam * |(α + 2) / lam - 5| * (Real.sqrt 2 * ‖z‖ ^ (-((α + 1) / (2 * lam)))) := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hlam.le, Complex.norm_real, Real.norm_eq_abs, norm_mul,
          Complex.norm_cpow_real]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS_inv (by positivity))
          (by positivity)).trans_eq ?_
        rw [mul_left_comm (‖z‖ ^ (-1 / (2 * lam))), ← Real.rpow_add hnorm_pos]; congr 4; ring
      have hnorm_t2 : ‖5 * (2 * (lam : ℂ) * z ^ ((-1 / (2 * lam) : ℝ) : ℂ) *
            ((((α + 1) / lam - 2 : ℝ) : ℂ) * z ^ ((α / lam : ℝ) : ℂ) -
              ((1 / lam - 2 : ℝ) : ℂ)) * (sqrtMShGPot (α / (2 * lam)) 1 z)⁻¹ ^ 3)‖ ≤
          5 * (2 * lam * ((|(α + 1) / lam - 2| + |1 / lam - 2|) * (Real.sqrt 2) ^ 3 *
            ‖z‖ ^ (-((α + 1) / (2 * lam))))) := by
        rw [norm_mul, Complex.norm_ofNat, norm_mul, norm_mul, norm_mul, norm_mul,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hlam.le,
          Complex.norm_cpow_real, norm_pow]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hnum
          (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) hS_inv 3) (by positivity)
          (by positivity)) (by norm_num)).trans_eq ?_
        rw [mul_pow, ← Real.rpow_natCast (‖z‖ ^ _), ← Real.rpow_mul hnorm_pos.le]
        have hp : ‖z‖ ^ (-1 / (2 * lam)) * ‖z‖ ^ (α / lam) * ‖z‖ ^ (-α / (2 * lam) * 3) =
            ‖z‖ ^ (-((α + 1) / (2 * lam))) := by
          rw [← Real.rpow_add hnorm_pos, ← Real.rpow_add hnorm_pos]
          congr 1; field_simp [hlam.ne']; ring
        rw [← hp]; ring
      rw [wkbExactPrimC_def, norm_mul, show ‖-(1 / 48 : ℂ)‖ = 1 / 48 by norm_num]
      calc _ ≤ (1 / 48) * (4 * lam * |(α + 2) / lam - 5| *
              (Real.sqrt 2 * ‖z‖ ^ (-((α + 1) / (2 * lam)))) +
            5 * (2 * lam * ((|(α + 1) / lam - 2| + |1 / lam - 2|) * (Real.sqrt 2) ^ 3 *
              ‖z‖ ^ (-((α + 1) / (2 * lam)))))) :=
            mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hnorm_t1 hnorm_t2))
              (by norm_num)
        _ = C * ‖z‖ ^ (-((α + 1) / (2 * lam))) := by simp only [C]; ring
        _ ≤ C * R ^ (-((α + 1) / (2 * lam))) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hR_pos hz_norm (neg_nonpos.mpr (by positivity)))
            (by positivity)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (tendsto_const_mul_rpow_neg_atTop (by positivity) C)
      (.of_forall fun _ ↦ norm_nonneg _) hdom
  refine wkbKeyhole_exact_part_tendsto_zero (G := wkbExactPrimC α lam)
    (G' := deriv (wkbExactPrimC α lam))
    (fun R hR t ht ↦ let hm := wkbKeyholeContour_mem_right hα hlam hR hδ0 hδ ht
      (differentiableAt_wkbExactPrimC hα hlam hm.1 hm.2).hasDerivAt)
    (fun R hR ↦ hd_cont.mono fun z ⟨t, ht, hz⟩ ↦
      hz ▸ wkbKeyholeContour_mem_right hα hlam hR hδ0 hδ ht)
    (by simpa using hprim_tendsto 1 (Or.inl rfl))
    (by simpa [sub_eq_add_neg] using hprim_tendsto (-1) (Or.inr rfl))

private lemma norm_sqrtMShGPot_ge_near_one {α lam R δ : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hR : 1 < R) (hδ0 : 0 ≤ δ)
    (hδ : δ < (1 / 2) * Real.tan (min (Real.pi / 4) (Real.pi * lam / (2 * α)))) :
    ∃ c : ℝ, 0 < c ∧ ∀ {x y : ℝ}, x ∈ Set.Icc (1 / 2 : ℝ) R → |y| ≤ δ →
      c * |x - 1| ^ (1 / 2 : ℝ) ≤ ‖sqrtMShGPot (α / (2 * lam)) 1 ((x : ℂ) + I * (y : ℂ))‖ := by
  set β : ℝ := α / (2 * lam); set K : Set ℂ := Set.Icc (1 / 2 : ℝ) R ×ℂ Set.Icc (-δ) δ
  set θ₀ : ℝ := min (Real.pi / 4) (Real.pi * lam / (2 * α))
  have hβ : 0 < β := by positivity
  have hθ₀_pos : 0 < θ₀ := lt_min (by positivity) (by positivity)
  have hθ₀_lt : θ₀ < Real.pi / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
  have hq_arg : ∀ z ∈ K, 0 < z.re ∧ |z.arg| < Real.pi / (2 * β) := fun z hz ↦ by
    have hre : 0 < z.re := by linarith [hz.1.1]
    have htan : |z.im| < z.re * Real.tan θ₀ :=
      lt_of_le_of_lt (abs_le.mpr hz.2) (lt_of_lt_of_le hδ (mul_le_mul_of_nonneg_right hz.1.1
        (Real.tan_pos_of_pos_of_lt_pi_div_two hθ₀_pos hθ₀_lt).le))
    have h2 : Real.pi * lam / (2 * α) < Real.pi / (2 * β) := by
      rw [show Real.pi / (2 * β) = Real.pi * lam / α by simp only [β]; field_simp [hα.ne'] ]
      exact div_lt_div_of_pos_left (mul_pos Real.pi_pos hlam) (by positivity) (by linarith)
    exact ⟨hre, lt_of_lt_of_le (abs_arg_lt_of_abs_im_lt_re_mul_tan hθ₀_pos hθ₀_lt hre htan)
      ((min_le_right _ _).trans h2.le)⟩
  have hq_cont : ContinuousOn (fun z : ℂ ↦ ‖mShGPotQuot β 1 z‖) K := fun z hz ↦ by
    by_cases hz1 : z = 1
    · subst hz1
      have hd1 : HasDerivAt (fun w : ℂ ↦ w ^ ((2 * β : ℝ) : ℂ) - 1) ((2 * β : ℝ) : ℂ) 1 := by
        simpa using (((hasDerivAt_id (1 : ℂ)).cpow_const (c := ((2 * β : ℝ) : ℂ))
          Complex.one_mem_slitPlane).sub_const (1 : ℂ))
      have heq : mShGPotQuot β 1 = Function.update
          (fun w : ℂ ↦ (w ^ ((2 * β : ℝ) : ℂ) - 1 - ((1 : ℂ) ^ ((2 * β : ℝ) : ℂ) - 1)) /
            (w - 1)) 1 ((2 * β : ℝ) : ℂ) := by
        ext w; by_cases hw : w = 1
        · subst hw; rw [Function.update_self, show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, mShGPotQuot_at,
            Complex.ofReal_one, Complex.one_cpow, mul_one]; push_cast; rfl
        · simp [hw, mShGPotQuot_of_ne, mShGPotential_def]
      exact (heq ▸ hd1.continuousAt_div).norm.continuousWithinAt
    · exact (differentiableAt_mShGPotQuot (Complex.mem_slitPlane_iff.mpr (Or.inl (hq_arg z hz).1))
        hz1).continuousAt.norm.continuousWithinAt
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_isMinOn
    (Complex.reProdIm_nonempty.mpr ⟨⟨1, by norm_num, hR.le⟩, ⟨0, neg_nonpos.mpr hδ0, hδ0⟩⟩)
    hq_cont
  have hcq_pos : 0 < ‖mShGPotQuot β 1 z₀‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero
    (mShGPotQuot_mem_slitPlane_of_re_pos hβ (hq_arg z₀ hz₀_mem).1 (hq_arg z₀ hz₀_mem).2))
  refine ⟨Real.sqrt ‖mShGPotQuot β 1 z₀‖, Real.sqrt_pos.mpr hcq_pos, fun {x y} hx hy ↦ ?_⟩
  set z : ℂ := (x : ℂ) + I * (y : ℂ)
  have hsq : (Real.sqrt ‖mShGPotQuot β 1 z₀‖ * |x - 1| ^ (1 / 2 : ℝ)) ^ 2 ≤
      ‖sqrtMShGPot β 1 z‖ ^ 2 := by
    have h1x_le : |x - 1| ≤ ‖1 - z‖ := by
      simpa [z, abs_sub_comm] using Complex.abs_re_le_norm (1 - z)
    rw [mul_pow, Real.sq_sqrt hcq_pos.le, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _),
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one, ← norm_pow, sqrtMShGPot_sq,
      ← mShGPotQuot_mul_sub, norm_mul, Complex.ofReal_one, norm_sub_rev z (1 : ℂ)]
    exact mul_le_mul (hz₀_min ⟨by simpa [z] using hx, by simpa [z] using abs_le.mp hy⟩) h1x_le
      (abs_nonneg _) (norm_nonneg _)
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma norm_wkbS2RegIntegrandC_le_near_one {α l R δ : ℝ} (L : ℕ) (hα : 0 < α)
    (hl : -1 / 2 < l) (hR : 1 < R) (hδ0 : 0 ≤ δ)
    (hδ : δ < (1 / 2) * Real.tan (min (Real.pi / 4) (Real.pi * (wkbLambda l) / (2 * α)))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {x y : ℝ}, x ∈ Set.Icc (1 / 2 : ℝ) R → |y| ≤ δ → x ≠ 1 →
      ‖wkbS2RegIntegrandC α l L ((x : ℂ) + I * (y : ℂ))‖ ≤ K * |x - 1| ^ (-1 / 2 : ℝ) := by
  set lam := wkbLambda l; have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  obtain ⟨c, _, hc_le⟩ := norm_sqrtMShGPot_ge_near_one hα hlam hR hδ0 hδ
  set C0 : ℝ := |(-(1 / 48) * (6 - (α + 1) / lam ^ 2) - (L : ℝ) * (α + 1) / (2 * lam ^ 2)) *
    (2 * lam)|
  set p : ℝ := 1 / (2 * lam) + 1
  refine ⟨C0 * (1 / 2 : ℝ) ^ (-p) * c⁻¹, by positivity, fun {x y} hx hy hx1 ↦ ?_⟩
  set z : ℂ := (x : ℂ) + I * (y : ℂ)
  have hre : 0 < z.re := by simp [z]; linarith [hx.1]
  have hznorm_ge : 1 / 2 ≤ ‖z‖ :=
    le_trans hx.1 (by simpa [z] using le_trans (le_abs_self z.re) (Complex.abs_re_le_norm z))
  have hznorm_pos : 0 < ‖z‖ := by linarith
  have hzpow_norm : ‖(z ^ (p : ℂ))⁻¹‖ ≤ (1 / 2 : ℝ) ^ (-p) := by
    rw [norm_inv, Complex.norm_cpow_real z p, ← Real.rpow_neg hznorm_pos.le]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hznorm_ge
      (by linarith [show 0 < p by positivity])
  have hS_norm : ‖(sqrtMShGPot (α / (2 * lam)) 1 z)⁻¹‖ ≤ c⁻¹ * |x - 1| ^ (-1 / 2 : ℝ) := by
    rw [norm_inv]; refine (inv_anti₀ (by positivity) (hc_le hx hy)).trans_eq ?_
    rw [mul_inv, ← Real.rpow_neg (abs_pos.mpr (sub_ne_zero.mpr hx1)).le,
      show -(1 / 2 : ℝ) = -1 / 2 by ring, mul_comm]
  calc ‖wkbS2RegIntegrandC α l L z‖
      = C0 * (‖(z ^ (p : ℂ))⁻¹‖ * ‖(sqrtMShGPot (α / (2 * lam)) 1 z)⁻¹‖) := by
        rw [wkbS2RegIntegrandC_split_real L hl hre, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_inv, norm_mul, mul_inv, ← norm_inv (z ^ (p : ℂ)), ← norm_inv (sqrtMShGPot _ 1 z),
          mul_comm ‖(z ^ (p : ℂ))⁻¹‖]
    _ ≤ C0 * ((1 / 2 : ℝ) ^ (-p) * (c⁻¹ * |x - 1| ^ (-1 / 2 : ℝ))) := by gcongr
    _ = C0 * (1 / 2 : ℝ) ^ (-p) * c⁻¹ * |x - 1| ^ (-1 / 2 : ℝ) := by ring

private lemma wkbS2RegIntegrandC_cont_rect {α l δ : ℝ} (L : ℕ) (hα : 0 < α) (hl : -1 / 2 < l)
    (hδ : δ < (1 / 2) * Real.tan (min (Real.pi / 4) (Real.pi * (wkbLambda l) / (2 * α))))
    {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : |y| ≤ δ) (hxy : x < 1 ∨ y ≠ 0) :
    ContinuousAt (wkbS2RegIntegrandC α l L) ((x : ℂ) + I * (y : ℂ)) := by
  have hlam : 0 < wkbLambda l := by rw [wkbLambda_def]; linarith
  have hm := rect_mem_cutSector hα hlam hδ hx hy hxy
  exact (differentiableAt_wkbS2RegIntegrandC L hα hl hm.1 hm.2).continuousAt

private lemma lineMap_c1 (a b : ℂ) (k : ℝ) :
    IsPiecewiseC1On (fun t : ℝ ↦ AffineMap.lineMap a b (t - k)) k (k + 1) := by
  have h : (fun t : ℝ ↦ AffineMap.lineMap a b (t - k)) = fun t : ℝ ↦ (t - k) • (b - a) + a :=
    funext fun t ↦ AffineMap.lineMap_apply_module' a b (t - k)
  exact IsPiecewiseC1On.of_contDiffOn
    (h ▸ ((contDiff_id.sub contDiff_const).smul contDiff_const).add contDiff_const |>.contDiffOn)

private lemma int_lineMap_shift (f : ℂ → ℂ) (a b : ℂ) (k : ℝ) :
    (∫ t in k..(k + 1), deriv (fun s ↦ AffineMap.lineMap a b (s - k)) t *
        f (AffineMap.lineMap a b (t - k))) =
      (b - a) * ∫ t in (0 : ℝ)..1, f (AffineMap.lineMap a b t) := by
  have hd : ∀ t : ℝ, deriv (fun s ↦ AffineMap.lineMap a b (s - k)) t = b - a := fun t ↦ by
    rw [show (fun s : ℝ ↦ AffineMap.lineMap a b (s - k)) = fun s ↦ a + (s - k) • (b - a) from
      funext fun s ↦ by rw [AffineMap.lineMap_apply_module', add_comm] ]
    simpa only [one_smul] using
      (((hasDerivAt_id' t).sub_const k).smul_const (b - a)).const_add a |>.deriv
  simp_rw [hd, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun s ↦ f (AffineMap.lineMap a b s)) k,
    sub_self, add_sub_cancel_left]

private lemma uContour_eq_keyhole {α l R δ : ℝ} (L : ℕ) (hα : 0 < α) (hl : -1 / 2 < l)
    (hR : 1 < R) (hδ0 : 0 < δ)
    (hδ : δ < (1 / 2) * Real.tan (min (Real.pi / 4) (Real.pi * (wkbLambda l) / (2 * α)))) :
    (∫ t in (-1 : ℝ)..1,
        deriv (wkbKeyholeContour R δ) t * wkbS2RegIntegrandC α l L (wkbKeyholeContour R δ t)) =
      -(∫ x in (1 / 2 : ℝ)..R, wkbS2RegIntegrandC α l L ((x : ℂ) + I * (δ : ℂ))) -
        I * (∫ y in (-δ)..δ, wkbS2RegIntegrandC α l L ((1 / 2 : ℂ) + I * (y : ℂ))) +
        (∫ x in (1 / 2 : ℝ)..R, wkbS2RegIntegrandC α l L ((x : ℂ) - I * (δ : ℂ))) := by
  set lam := wkbLambda l; have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  set f := wkbS2RegIntegrandC α l L; set θ₀ : ℝ := min (Real.pi / 4) (Real.pi * lam / (2 * α))
  have ht_pos : 0 < Real.tan θ₀ := Real.tan_pos_of_pos_of_lt_pi_div_two
    (lt_min (by positivity) (by positivity))
    (lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos]))
  let U : Set ℂ := { w : ℂ | 1 / 4 < w.re ∧ |w.im| < w.re * Real.tan θ₀ ∧
    ((1 : ℂ) - w) ∈ Complex.slitPlane }
  have hS_star : StarConvex ℝ ((1 / 2 : ℝ) : ℂ) U :=
    fun w ⟨hw_re, hw_im, hw_slit⟩ a b ha hb hab ↦ ⟨by
      simp only [add_re, smul_re, smul_eq_mul, ofReal_re]
      rcases eq_or_lt_of_le ha with rfl | _
      · simp only [zero_add] at hab; subst hab; simpa using hw_re
      · have : b * (1 / 4) ≤ b * w.re := mul_le_mul_of_nonneg_left hw_re.le hb; nlinarith, by
      simp only [add_im, smul_im, smul_eq_mul, ofReal_im, mul_zero, zero_add, add_re, smul_re,
        ofReal_re, abs_mul, abs_of_nonneg hb]
      rcases eq_or_lt_of_le hb with rfl | hb0
      · simp only [zero_mul, add_zero]; exact mul_pos (by linarith) ht_pos
      · have : 0 ≤ a * (1 / 2) * Real.tan θ₀ := by positivity
        nlinarith [mul_lt_mul_of_pos_left hw_im hb0], Complex.mem_slitPlane_iff.mpr <| by
      rcases eq_or_lt_of_le hb with rfl | hb0
      · left; simp only [zero_smul, add_zero, sub_re, one_re, smul_re, smul_eq_mul, ofReal_re]
        rw [show a * (1 / 2) = 1 / 2 by nlinarith]; norm_num
      · rcases Complex.mem_slitPlane_iff.mp hw_slit with hr | hi
        · left; simp only [sub_re, one_re, add_re, smul_re, smul_eq_mul, ofReal_re] at hr ⊢
          nlinarith
        · right; simp only [sub_im, one_im, add_im, smul_im, smul_eq_mul, ofReal_im, mul_zero,
            zero_add, zero_sub, neg_ne_zero] at hi ⊢; exact mul_ne_zero hb0.ne' hi⟩
  have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_im.abs (Complex.continuous_re.mul continuous_const)).inter
      (Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)))
  have hU_mem : ∀ {x y : ℝ}, 1 / 2 ≤ x → |y| ≤ δ → x < 1 ∨ y ≠ 0 →
      (x : ℂ) + I * (y : ℂ) ∈ U := fun {x y} hx hy hxy ↦ ⟨by simp; linarith,
    by simpa using lt_of_le_of_lt hy (lt_of_lt_of_le hδ (mul_le_mul_of_nonneg_right hx ht_pos.le)),
    Complex.mem_slitPlane_iff.mpr <| hxy.imp (fun h ↦ by simp; linarith)
      (fun h ↦ by simp [neg_ne_zero.mpr h])⟩
  have hf_diff : DifferentiableOn ℂ f U := fun w hw ↦ by
    have hre : 0 < w.re := by linarith [hw.1]
    have h2 : Real.pi * lam / (2 * α) < Real.pi / (2 * (α / (2 * lam))) := by
      rw [show Real.pi / (2 * (α / (2 * lam))) = Real.pi * lam / α by field_simp [hα.ne'] ]
      exact div_lt_div_of_pos_left (mul_pos Real.pi_pos hlam) (by positivity) (by linarith)
    have harg := lt_of_lt_of_le (abs_arg_lt_of_abs_im_lt_re_mul_tan
      (lt_min (by positivity) (by positivity))
      (lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])) hre hw.2.1)
      ((min_le_right _ _).trans h2.le)
    exact (differentiableAt_wkbS2RegIntegrandC L hα hl (mem_cutSector_iff.mpr ⟨fun h0 ↦ by
      simp [h0] at hre, harg, Complex.mem_slitPlane_iff.mp hw.2.2 |>.imp
        (fun h ↦ by simpa using h) (fun h ↦ by simpa using h)⟩) hre).differentiableWithinAt
  let pA : ℂ := (R : ℂ) + I * (δ : ℂ); let pB : ℂ := (1 / 2 : ℂ) + I * (δ : ℂ)
  let pC : ℂ := (1 / 2 : ℂ) - I * (δ : ℂ); let pD : ℂ := (R : ℂ) - I * (δ : ℂ)
  let σ : ℝ → ℂ := fun t ↦ if t ≤ 1 then AffineMap.lineMap pA pB t else
    if t ≤ 2 then AffineMap.lineMap pB pC (t - 1) else AffineMap.lineMap pC pD (t - 2)
  have hσ_c1 : IsPiecewiseC1On σ 0 3 := by
    refine IsPiecewiseC1On.if_le (δ := fun t ↦ if t ≤ 2 then AffineMap.lineMap pB pC (t - 1) else
        AffineMap.lineMap pC pD (t - 2)) (by simpa using lineMap_c1 pA pB 0) ?_
      zero_le_one (by norm_num) (by simp)
    exact IsPiecewiseC1On.if_le (by simpa [one_add_one_eq_two] using lineMap_c1 pB pC 1)
      (by simpa [show (2 : ℝ) + 1 = 3 by norm_num] using lineMap_c1 pC pD 2)
      (by norm_num) (by norm_num) (by norm_num)
  let σr : ℝ → ℂ := fun t ↦ σ (4 - t)
  have hσr_c1 : IsPiecewiseC1On σr 1 4 := by
    have hrev := hσ_c1.comp_const_sub 4
    rwa [show (4 : ℝ) - 0 = 4 by norm_num, show (4 : ℝ) - 3 = 1 by norm_num,
      isPiecewiseC1On_comm] at hrev
  let η : ℝ → ℂ := fun t ↦ if t ≤ 1 then wkbKeyholeContour R δ t else σr t
  have hη_c1 : IsPiecewiseC1On η (-1) 4 :=
    (wkbKeyholeContour_isPiecewiseC1On R δ).if_le hσr_c1 (by norm_num) (by norm_num)
      (by rw [wkbKeyholeContour_one]; simp only [σr, σ]; norm_num; simp [pD])
  have hγ_maps : MapsTo (wkbKeyholeContour R δ) (uIcc (-1 : ℝ) 1) U := fun t ht ↦ by
    rw [uIcc_of_le (by norm_num)] at ht
    rw [show wkbKeyholeContour R δ t = ((1 / 2 + (R - 1 / 2) * t ^ 2 : ℝ) : ℂ) +
        I * ((-(δ * t) : ℝ) : ℂ) by rw [wkbKeyholeContour_def]; push_cast; ring]
    refine hU_mem (by nlinarith [sq_nonneg t])
      (by rw [abs_neg, abs_mul, abs_of_pos hδ0]; nlinarith [abs_le.mpr ht]) ?_
    by_cases ht0 : t = 0 <;> [left; right]
    · simp [ht0]; norm_num
    · exact neg_ne_zero.mpr (mul_ne_zero hδ0.ne' ht0)
  have hσ_maps : MapsTo σ (Set.Icc 0 3) U := fun t ht ↦ by
    by_cases ht1 : t ≤ 1
    · simpa [σ, ht1, pA, pB, AffineMap.lineMap_apply_module', smul_eq_mul] using by
        convert hU_mem (x := R + t * (1 / 2 - R)) (y := δ) (by nlinarith [ht.1])
          (by rw [abs_of_pos hδ0]) (Or.inr hδ0.ne') using 1; push_cast; ring
    · by_cases ht2 : t ≤ 2
      · have hbd : |δ - (t - 1) * (2 * δ)| ≤ δ := by
          rw [abs_le]; constructor <;> nlinarith [not_le.mp ht1]
        simpa [σ, ht1, ht2, pB, pC, AffineMap.lineMap_apply_module', smul_eq_mul] using by
          convert hU_mem (x := 1 / 2) (y := δ - (t - 1) * (2 * δ)) le_rfl hbd
            (Or.inl (by norm_num)) using 1; push_cast; ring
      · simpa [σ, ht1, ht2, pC, pD, AffineMap.lineMap_apply_module', smul_eq_mul] using by
          convert hU_mem (x := 1 / 2 + (t - 2) * (R - 1 / 2)) (y := -δ)
            (by nlinarith [not_le.mp ht2]) (by rw [abs_neg, abs_of_pos hδ0])
            (Or.inr (neg_ne_zero.mpr hδ0.ne')) using 1; push_cast; ring
  have hσr_maps : MapsTo σr (uIcc (1 : ℝ) 4) U := fun t ht ↦ by
    rw [uIcc_of_le (by norm_num)] at ht; exact hσ_maps ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hη_maps : ∀ t ∈ uIcc (-1 : ℝ) 4, η t ∈ U := fun t ht ↦ by
    rw [uIcc_of_le (by norm_num)] at ht; rcases le_or_gt t 1 with ht1 | h1t
    · simpa [η, ht1] using hγ_maps (by rw [uIcc_of_le (by norm_num)]; exact ⟨ht.1, ht1⟩)
    · simpa [η, not_le.mpr h1t] using
        hσr_maps (by rw [uIcc_of_le (by norm_num)]; exact ⟨h1t.le, ht.2⟩)
  have hcauchy := TauCeti.Contour.cauchyTheorem_starConvex hS_star hU_open hf_diff hη_c1 hη_maps
    (by simp [η, σr, σ, pA, wkbKeyholeContour_neg_one])
  rw [TauCeti.Contour.intervalIntegral_deriv_smul_eq_add_of_eqOn
    (fun t ht ↦ ite_eq_left (by rw [uIoo_of_le (by norm_num)] at ht; exact ht.2.le))
    (fun t ht ↦ ite_eq_right (not_le.mpr (by rw [uIoo_of_le (by norm_num)] at ht; exact ht.1)))
    ((wkbKeyholeContour_isPiecewiseC1On R δ).intervalIntegrable_deriv_smul_comp_of_mapsTo
      hf_diff.continuousOn hγ_maps)
    (hσr_c1.intervalIntegrable_deriv_smul_comp_of_mapsTo hf_diff.continuousOn hσr_maps)] at hcauchy
  have hrev := TauCeti.Contour.intervalIntegral_deriv_smul_comp_const_sub σ f 1 4 4
  norm_num at hrev; simp only [smul_eq_mul] at hcauchy hrev
  dsimp only [σr] at hcauchy; rw [hrev, intervalIntegral.integral_symm 0 3] at hcauchy
  have hσ_eq : (∫ t in (-1 : ℝ)..1, deriv (wkbKeyholeContour R δ) t * f (wkbKeyholeContour R δ t)) =
      ∫ t in (0 : ℝ)..3, deriv σ t * f (σ t) := by simpa only [add_neg_eq_zero] using hcauchy
  have hi : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ Icc 0 3 →
      IntervalIntegrable (fun t ↦ deriv σ t * f (σ t)) volume a b := fun a b hab hsub ↦ by
    simpa [smul_eq_mul] using (hσ_c1.mono (by rwa [uIcc_of_le hab, uIcc_of_le (by norm_num)]))
      |>.intervalIntegrable_deriv_smul_comp_of_mapsTo hf_diff.continuousOn
      (hσ_maps.mono_left (by rwa [uIcc_of_le hab]))
  have hsp : (∫ t in (0 : ℝ)..3, deriv σ t * f (σ t)) =
      (pB - pA) * (∫ t in (0 : ℝ)..1, f (AffineMap.lineMap pA pB t)) +
      (pC - pB) * (∫ t in (0 : ℝ)..1, f (AffineMap.lineMap pB pC t)) +
      (pD - pC) * (∫ t in (0 : ℝ)..1, f (AffineMap.lineMap pC pD t)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hi 0 2 (by norm_num) (Icc_subset_Icc_right (by norm_num)))
        (hi 2 3 (by norm_num) (Icc_subset_Icc_left (by norm_num))),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hi 0 1 zero_le_one (Icc_subset_Icc_right (by norm_num)))
        (hi 1 2 (by norm_num) (Icc_subset_Icc (by norm_num) (by norm_num)))]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · have h0 := int_lineMap_shift f pA pB 0; simp only [zero_add, sub_zero] at h0; rw [← h0]
      exact TauCeti.Contour.intervalIntegral_deriv_smul_congr fun t ht ↦ by
        rw [uIoo_of_le (by norm_num)] at ht; simp [σ, ht.2.le]
    · rw [← show (1 : ℝ) + 1 = 2 by norm_num, ← int_lineMap_shift f pB pC 1]
      exact TauCeti.Contour.intervalIntegral_deriv_smul_congr fun t ht ↦ by
        rw [uIoo_of_le (by norm_num)] at ht; norm_num at ht; simp [σ, not_le.mpr ht.1, ht.2.le]
    · rw [← show (2 : ℝ) + 1 = 3 by norm_num, ← int_lineMap_shift f pC pD 2]
      exact TauCeti.Contour.intervalIntegral_deriv_smul_congr fun t ht ↦ by
        rw [uIoo_of_le (by norm_num)] at ht
        simp [σ, not_le.mpr (by linarith [ht.1] : 1 < t), not_le.mpr ht.1]
  have hs1 := Complex.smul_integral_lineMap_of_im_eq f (u := pA) (v := pB) (by simp [pA, pB])
  have hs2 := Complex.smul_integral_lineMap_of_re_eq f (u := pB) (v := pC) (by simp [pB, pC])
  have hs3 := Complex.smul_integral_lineMap_of_im_eq f (u := pC) (v := pD) (by simp [pC, pD])
  simp only [show pA.re = R by simp [pA], show pA.im = δ by simp [pA],
    show pB.re = 1 / 2 by simp [pB], show pB.im = δ by simp [pB],
    show pC.re = 1 / 2 by simp [pC], show pC.im = -δ by simp [pC],
    show pD.re = R by simp [pD], smul_eq_mul, mul_comm _ I] at hs1 hs2 hs3
  simp only [ofReal_neg, mul_neg, ← sub_eq_add_neg,
    show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num] at hs1 hs2 hs3
  rw [intervalIntegral.integral_symm (-δ) δ] at hs2
  rw [intervalIntegral.integral_symm (1 / 2) R] at hs1
  rw [hσ_eq, hsp, hs1, hs2, hs3]; ring

private lemma uContour_rect_diff {α l R δ δ₁ : ℝ} (L : ℕ) (hα : 0 < α) (hl : -1 / 2 < l)
    (hR : 1 < R) (hδ0 : 0 < δ₁) (hδ1 : δ₁ ≤ δ)
    (hδ : δ < (1 / 2) * Real.tan (min (Real.pi / 4) (Real.pi * (wkbLambda l) / (2 * α)))) :
    -(∫ x in (1 / 2 : ℝ)..R, wkbS2RegIntegrandC α l L ((x : ℂ) + I * (δ : ℂ))) -
        I * (∫ y in (-δ)..δ, wkbS2RegIntegrandC α l L ((1 / 2 : ℂ) + I * (y : ℂ))) +
        (∫ x in (1 / 2 : ℝ)..R, wkbS2RegIntegrandC α l L ((x : ℂ) - I * (δ : ℂ))) =
      (∫ x in (1 / 2 : ℝ)..R, wkbS2RegIntegrandC α l L ((x : ℂ) - I * (δ₁ : ℂ)) -
          wkbS2RegIntegrandC α l L ((x : ℂ) + I * (δ₁ : ℂ))) -
        I * ((∫ y in δ₁..δ, wkbS2RegIntegrandC α l L ((R : ℂ) + I * (y : ℂ))) +
          (∫ y in (-δ)..(-δ₁), wkbS2RegIntegrandC α l L ((R : ℂ) + I * (y : ℂ)))) -
        I * (∫ y in (-δ₁)..δ₁, wkbS2RegIntegrandC α l L ((1 / 2 : ℂ) + I * (y : ℂ))) := by
  set lam := wkbLambda l; have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  set f := wkbS2RegIntegrandC α l L
  have hrect : ∀ a b : ℝ, -δ ≤ a → a ≤ b → b ≤ δ → (0 < a ∨ b < 0) →
      (∫ x in (1 / 2 : ℝ)..R, f ((x : ℂ) + I * (a : ℂ))) -
        (∫ x in (1 / 2 : ℝ)..R, f ((x : ℂ) + I * (b : ℂ))) +
        I * (∫ y in a..b, f ((R : ℂ) + I * (y : ℂ))) -
        I * (∫ y in a..b, f ((1 / 2 : ℂ) + I * (y : ℂ))) = 0 := fun a b ha hab hb hab0 ↦ by
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((1 / 2 : ℂ) + (a : ℂ) * I) ((R : ℂ) + (b : ℂ) * I) fun z hz ↦ by
        simp only [add_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_zero, add_zero, ofReal_re,
          add_im, mul_im, mul_one, zero_add, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num,
          show ((1 / 2 : ℂ)).im = 0 by norm_num] at hz
        rw [uIcc_of_le (by linarith : (1 / 2 : ℝ) ≤ R), uIcc_of_le hab] at hz
        have hm := rect_mem_cutSector hα hlam hδ (x := z.re) (y := z.im) hz.1.1
          (abs_le.mpr ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩)
          (Or.inr (by rcases hab0 with h | h <;> linarith [hz.2.1, hz.2.2]))
        rw [show (z.re : ℂ) + I * (z.im : ℂ) = z by apply Complex.ext <;> simp] at hm
        exact (differentiableAt_wkbS2RegIntegrandC L hα hl hm.1 hm.2).differentiableWithinAt
    simpa [smul_eq_mul, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num,
      show ((1 / 2 : ℂ)).im = 0 by norm_num, show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num,
      mul_comm _ I] using hc
  have htop := hrect δ₁ δ (by linarith) hδ1 le_rfl (Or.inl hδ0)
  have hbot := hrect (-δ) (-δ₁) le_rfl (by linarith) (by linarith) (Or.inr (by linarith))
  simp_rw [ofReal_neg, mul_neg, ← sub_eq_add_neg] at hbot
  have hint_l : ∀ a b : ℝ, -δ ≤ a → a ≤ b → b ≤ δ →
      IntervalIntegrable (fun y : ℝ ↦ f ((1 / 2 : ℂ) + I * (y : ℂ))) volume a b :=
    fun a b ha hab hb ↦ ContinuousOn.intervalIntegrable fun y hy ↦ by
      rw [uIcc_of_le hab] at hy
      have hc := wkbS2RegIntegrandC_cont_rect L hα hl hδ (x := 1 / 2) (y := y) le_rfl
        (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) (Or.inl (by norm_num))
      rw [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num] at hc
      exact (hc.comp (f := fun t : ℝ ↦ (1 / 2 : ℂ) + I * (t : ℂ)) (by fun_prop)).continuousWithinAt
  have hsplit_left : (∫ y in (-δ)..δ, f ((1 / 2 : ℂ) + I * (y : ℂ))) =
      (∫ y in (-δ)..(-δ₁), f ((1 / 2 : ℂ) + I * (y : ℂ))) +
      (∫ y in (-δ₁)..δ₁, f ((1 / 2 : ℂ) + I * (y : ℂ))) +
      (∫ y in δ₁..δ, f ((1 / 2 : ℂ) + I * (y : ℂ))) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_l (-δ) δ₁ le_rfl (by linarith) hδ1) (hint_l δ₁ δ (by linarith) hδ1 le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_l (-δ) (-δ₁) le_rfl (by linarith) (by linarith))
        (hint_l (-δ₁) δ₁ (by linarith) (by linarith) hδ1)]
  have hint_h : ∀ y : ℝ, y ≠ 0 → |y| ≤ δ →
      IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + I * (y : ℂ))) volume (1 / 2) R :=
    fun y hy0 hyδ ↦ ContinuousOn.intervalIntegrable fun x hx ↦ by
      rw [uIcc_of_le (by linarith)] at hx
      exact ((wkbS2RegIntegrandC_cont_rect L hα hl hδ hx.1 hyδ (Or.inr hy0)).comp
        (f := fun t : ℝ ↦ (t : ℂ) + I * (y : ℂ)) (by fun_prop)).continuousWithinAt
  have hsub_h := intervalIntegral.integral_sub
    (by simpa [sub_eq_add_neg] using
      hint_h (-δ₁) (neg_ne_zero.mpr hδ0.ne') (by rw [abs_neg, abs_of_pos hδ0]; exact hδ1))
    (hint_h δ₁ hδ0.ne' (by rw [abs_of_pos hδ0]; exact hδ1))
  linear_combination htop + hbot - hsub_h - I * hsplit_left

private lemma uContour_lim_delta_zero {α l R δ : ℝ} (L : ℕ) (hα : 0 < α) (hl : -1 / 2 < l)
    (hR : 1 < R) (hδ0 : 0 < δ)
    (hδ : δ < (1 / 2) * Real.tan (min (Real.pi / 4) (Real.pi * (wkbLambda l) / (2 * α)))) :
    Tendsto (fun δ₁ : ℝ ↦
        (∫ x in (1 / 2 : ℝ)..R, wkbS2RegIntegrandC α l L ((x : ℂ) - I * (δ₁ : ℂ)) -
            wkbS2RegIntegrandC α l L ((x : ℂ) + I * (δ₁ : ℂ))) -
          I * ((∫ y in δ₁..δ, wkbS2RegIntegrandC α l L ((R : ℂ) + I * (y : ℂ))) +
            (∫ y in (-δ)..(-δ₁), wkbS2RegIntegrandC α l L ((R : ℂ) + I * (y : ℂ)))) -
          I * (∫ y in (-δ₁)..δ₁, wkbS2RegIntegrandC α l L ((1 / 2 : ℂ) + I * (y : ℂ))))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((-2 : ℂ) * (∫ x in (1 : ℝ)..R, (wkbS2RegIntegrand α l L x : ℂ)) -
        I * ((∫ y in (0 : ℝ)..δ, wkbS2RegIntegrandC α l L ((R : ℂ) + I * (y : ℂ))) +
          (∫ y in (-δ)..0, wkbS2RegIntegrandC α l L ((R : ℂ) + I * (y : ℂ)))))) := by
  set lam := wkbLambda l; have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  set f := wkbS2RegIntegrandC α l L
  obtain ⟨K, _, hK⟩ := norm_wkbS2RegIntegrandC_le_near_one L hα hl hR hδ0.le hδ
  have hshores : Tendsto (fun δ₁ : ℝ ↦
      ∫ x in (1 / 2 : ℝ)..R, f ((x : ℂ) - I * (δ₁ : ℂ)) - f ((x : ℂ) + I * (δ₁ : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((-2 : ℂ) * (∫ x in (1 : ℝ)..R, (wkbS2RegIntegrand α l L x : ℂ)))) := by
    let F : ℝ → ℝ → ℂ := fun δ₁ x ↦ f ((x : ℂ) - I * (δ₁ : ℂ)) - f ((x : ℂ) + I * (δ₁ : ℂ))
    let G : ℝ → ℂ := fun x ↦ if x ≤ 1 then 0 else -2 * (wkbS2RegIntegrand α l L x : ℂ)
    have hbound_Ioc : IntegrableOn (fun x : ℝ ↦ 2 * K * |x - 1| ^ (-1 / 2 : ℝ))
        (Set.Ioc (1 / 2) R) := by
      have h1 : IntervalIntegrable (fun x : ℝ ↦ K * |x - 1| ^ (-1 / 2 : ℝ)) volume (1 / 2) 1 :=
        ((TauCeti.intervalIntegrable_sub_rpow (by norm_num : (-1 : ℝ) < -1 / 2)
          (1 / 2) 1).const_mul K).congr_uIoo fun x hx ↦ by
            rw [uIoo_of_le (by norm_num)] at hx; rw [abs_of_neg (sub_neg.mpr hx.2), neg_sub]
      have h2 : IntervalIntegrable (fun x : ℝ ↦ K * |x - 1| ^ (-1 / 2 : ℝ)) volume 1 R :=
        ((TauCeti.intervalIntegrable_sub_const_rpow (by norm_num : (-1 : ℝ) < -1 / 2)
          1 1 R).const_mul K).congr_uIoo fun x hx ↦ by
            rw [uIoo_of_le hR.le] at hx; rw [abs_of_pos (sub_pos.mpr hx.1)]
      simpa only [IntegrableOn, mul_assoc] using
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp (h1.trans h2)).const_mul 2
    have hF_meas : ∀ᶠ δ₁ : ℝ in 𝓝[>] (0 : ℝ),
        AEStronglyMeasurable (F δ₁) (volume.restrict (Set.Ioc (1 / 2) R)) := by
      filter_upwards [Ioo_mem_nhdsGT hδ0] with δ₁ hδ₁
      refine ContinuousOn.aestronglyMeasurable (fun x hx ↦ ?_) measurableSet_Ioc
      have hp := wkbS2RegIntegrandC_cont_rect L hα hl hδ hx.1.le
        (by rw [abs_of_pos hδ₁.1]; exact hδ₁.2.le) (Or.inr hδ₁.1.ne')
      have hm := wkbS2RegIntegrandC_cont_rect L hα hl hδ hx.1.le (y := -δ₁)
        (by rw [abs_neg, abs_of_pos hδ₁.1]; exact hδ₁.2.le) (Or.inr (neg_ne_zero.mpr hδ₁.1.ne'))
      rw [show (x : ℂ) + I * ((-δ₁ : ℝ) : ℂ) = (x : ℂ) - I * (δ₁ : ℂ) by push_cast; ring] at hm
      exact ((hm.comp (f := fun t : ℝ ↦ (t : ℂ) - I * (δ₁ : ℂ)) (by fun_prop)).sub
        (hp.comp (f := fun t : ℝ ↦ (t : ℂ) + I * (δ₁ : ℂ)) (by fun_prop))).continuousWithinAt
    have hF_bound : ∀ᶠ δ₁ : ℝ in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂(volume.restrict (Set.Ioc (1 / 2) R)),
        ‖F δ₁ x‖ ≤ 2 * K * |x - 1| ^ (-1 / 2 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT hδ0] with δ₁ hδ₁
      filter_upwards [ae_restrict_mem measurableSet_Ioc, Measure.ae_ne _ (1 : ℝ)] with x hx hx1
      have h1 := hK ⟨hx.1.le, hx.2⟩ (by rw [abs_of_pos hδ₁.1]; exact hδ₁.2.le) hx1
      have h2 := hK ⟨hx.1.le, hx.2⟩ (y := -δ₁) (by rw [abs_neg, abs_of_pos hδ₁.1]; exact hδ₁.2.le)
        hx1
      rw [show (x : ℂ) + I * ((-δ₁ : ℝ) : ℂ) = (x : ℂ) - I * (δ₁ : ℂ) by push_cast; ring] at h2
      linarith [norm_sub_le (f ((x : ℂ) - I * (δ₁ : ℂ))) (f ((x : ℂ) + I * (δ₁ : ℂ)))]
    have hF_lim : ∀ᵐ x ∂(volume.restrict (Set.Ioc (1 / 2) R)),
        Tendsto (fun δ₁ : ℝ ↦ F δ₁ x) (𝓝[>] (0 : ℝ)) (𝓝 (G x)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, Measure.ae_ne _ (1 : ℝ)] with x hx hx1
      rcases lt_or_gt_of_ne hx1 with hlt | hgt
      · rw [show G x = 0 from ite_eq_left hlt.le]
        have hc := wkbS2RegIntegrandC_cont_rect L hα hl hδ hx.1.le (y := 0) (by simpa using hδ0.le)
          (Or.inl hlt)
        rw [ofReal_zero, mul_zero, add_zero] at hc
        simpa [F, f] using (hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds (by
          simpa using (by fun_prop : Continuous fun d : ℝ ↦ (x : ℂ) - I * (d : ℂ)).tendsto 0))).sub
          (hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds (by
            simpa using (by fun_prop : Continuous fun d : ℝ ↦ (x : ℂ) + I * (d : ℂ)).tendsto 0)))
      · rw [show G x = -(wkbS2RegIntegrand α l L x : ℂ) - (wkbS2RegIntegrand α l L x : ℂ) by
          rw [show G x = -2 * (wkbS2RegIntegrand α l L x : ℂ) from ite_eq_right (not_le.mpr hgt)]
          ring]
        have hup : Tendsto (fun d : ℝ ↦ f ((x : ℂ) + I * (d : ℂ))) (𝓝[>] (0 : ℝ))
            (𝓝 (wkbS2RegIntegrand α l L x : ℂ)) :=
          (tendsto_wkbS2RegIntegrandC_upperHalf L hα hl hgt).comp <| tendsto_nhdsWithin_iff.mpr
            ⟨by simpa using (by fun_prop : Continuous fun d : ℝ ↦
                (x : ℂ) + I * (d : ℂ)).tendsto 0 |>.mono_left nhdsWithin_le_nhds,
              Eventually.mono self_mem_nhdsWithin fun _ hd ↦ by simpa using hd⟩
        have hdn : Tendsto (fun d : ℝ ↦ f ((x : ℂ) - I * (d : ℂ))) (𝓝[>] (0 : ℝ))
            (𝓝 (-(wkbS2RegIntegrand α l L x : ℂ))) := by
          have hev : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
              f ((x : ℂ) - I * (d : ℂ)) = -conj (f ((x : ℂ) + I * (d : ℂ))) := by
            filter_upwards [Ioo_mem_nhdsGT hδ0] with d hd
            have hm := rect_mem_cutSector hα hlam hδ (x := x) (by linarith [hgt.le])
              (by rw [abs_of_pos hd.1]; exact hd.2.le) (Or.inr hd.1.ne')
            simpa [sub_eq_add_neg] using wkbS2RegIntegrandC_conj_eq L hα hl hm.1 hm.2
          simpa using Tendsto.congr' (hev.mono fun _ h ↦ h.symm)
            (((Complex.continuous_conj.tendsto _).comp hup).neg)
        exact hdn.sub hup
    have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ 2 * K * |x - 1| ^ (-1 / 2 : ℝ)) hF_meas hF_bound hbound_Ioc hF_lim
    have hG_int : ∫ x in Set.Ioc (1 / 2) R, G x =
        (-2 : ℂ) * (∫ x in (1 : ℝ)..R, (wkbS2RegIntegrand α l L x : ℂ)) := by
      have hG1 : Set.EqOn G (fun _ ↦ 0) (Set.Ioc (1 / 2) 1) := fun x hx ↦ ite_eq_left hx.2
      have hG2 : Set.EqOn G (fun x ↦ -2 * (wkbS2RegIntegrand α l L x : ℂ)) (Set.Ioc 1 R) :=
        fun x hx ↦ ite_eq_right (not_le.mpr hx.1)
      rw [← Set.Ioc_union_Ioc_eq_Ioc (by norm_num : (1 / 2 : ℝ) ≤ 1) hR.le,
        MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          ((integrableOn_zero (μ := volume)).congr_fun (fun x hx ↦ (hG1 hx).symm) measurableSet_Ioc)
          (IntegrableOn.congr_fun ((Complex.ofRealCLM.integrable_comp
            ((wkbS2RegIntegrand_integrableOn L hα hl).mono_set Set.Ioc_subset_Ioi_self)).const_mul
            (-2 : ℂ)) (fun x hx ↦ (hG2 hx).symm) measurableSet_Ioc),
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hG1,
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hG2, MeasureTheory.integral_zero,
        zero_add, MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le hR.le]
    rw [hG_int] at hdct
    exact hdct.congr' (Eventually.mono self_mem_nhdsWithin fun δ₁ _ ↦
      (intervalIntegral.integral_of_le (by linarith : (1 / 2 : ℝ) ≤ R)).symm)
  have hR_int : ∀ {s : ℝ}, s = 1 ∨ s = -1 →
      IntegrableOn (fun y : ℝ ↦ f ((R : ℂ) + I * (y : ℂ)))
        (Set.uIcc (min 0 (s * δ)) (max 0 (s * δ))) := fun {s} hs ↦ by
    have hmR : ∀ {y : ℝ}, y ≠ 0 → |y| ≤ δ →
        ContinuousAt (fun t : ℝ ↦ f ((R : ℂ) + I * (t : ℂ))) y := fun {y} hy0 hyδ ↦
      (wkbS2RegIntegrandC_cont_rect L hα hl hδ (x := R) (by linarith) hyδ (Or.inr hy0)).comp
        (f := fun t : ℝ ↦ (R : ℂ) + I * (t : ℂ)) (by fun_prop)
    have hbd : ∀ {y : ℝ}, |y| ≤ δ → ‖f ((R : ℂ) + I * (y : ℂ))‖ ≤ K * |R - 1| ^ (-1 / 2 : ℝ) :=
      fun hyδ ↦ hK ⟨by linarith, le_rfl⟩ hyδ hR.ne'
    rcases hs with rfl | rfl
    · rw [one_mul, min_eq_left hδ0.le, max_eq_right hδ0.le, uIcc_of_le hδ0.le,
        integrableOn_Icc_iff_integrableOn_Ioc]
      exact IntegrableOn.of_bound measure_Ioc_lt_top (ContinuousOn.aestronglyMeasurable
        (fun y hy ↦ (hmR hy.1.ne' (by rw [abs_of_pos hy.1]; exact hy.2)).continuousWithinAt)
        measurableSet_Ioc) _ (Eventually.mono (ae_restrict_mem measurableSet_Ioc) fun y hy ↦
        hbd (by rw [abs_of_pos hy.1]; exact hy.2))
    · rw [neg_one_mul, min_eq_right (neg_nonpos.mpr hδ0.le), max_eq_left (neg_nonpos.mpr hδ0.le),
        uIcc_of_le (neg_nonpos.mpr hδ0.le), integrableOn_Icc_iff_integrableOn_Ico]
      exact IntegrableOn.of_bound measure_Ico_lt_top (ContinuousOn.aestronglyMeasurable
        (fun y hy ↦ (hmR hy.2.ne (by rw [abs_of_neg hy.2]; linarith [hy.1])).continuousWithinAt)
        measurableSet_Ico) _ (Eventually.mono (ae_restrict_mem measurableSet_Ico) fun y hy ↦
        hbd (by rw [abs_of_neg hy.2]; linarith [hy.1]))
  have hR_pos : Tendsto (fun δ₁ : ℝ ↦ ∫ y in δ₁..δ, f ((R : ℂ) + I * (y : ℂ))) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y in (0 : ℝ)..δ, f ((R : ℂ) + I * (y : ℂ)))) := by
    have hI := hR_int (Or.inl rfl)
    rw [one_mul, min_eq_left hδ0.le, max_eq_right hδ0.le] at hI
    refine ((intervalIntegral.continuousOn_primitive_interval_left hI).continuousWithinAt
      (by rw [uIcc_of_le hδ0.le]; exact ⟨le_rfl, hδ0.le⟩)).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (Eventually.mono (Ioo_mem_nhdsGT hδ0) fun δ₁ hδ₁ ↦
        ⟨min_le_of_left_le hδ₁.1.le, le_max_of_le_right hδ₁.2.le⟩))
  have hR_neg : Tendsto (fun δ₁ : ℝ ↦ ∫ y in (-δ)..(-δ₁), f ((R : ℂ) + I * (y : ℂ))) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y in (-δ)..0, f ((R : ℂ) + I * (y : ℂ)))) := by
    have hI := hR_int (Or.inr rfl)
    rw [neg_one_mul, min_eq_right (neg_nonpos.mpr hδ0.le),
      max_eq_left (neg_nonpos.mpr hδ0.le)] at hI
    refine ((intervalIntegral.continuousOn_primitive_interval hI).continuousWithinAt
      (by rw [uIcc_of_le (neg_nonpos.mpr hδ0.le)]; exact ⟨neg_nonpos.mpr hδ0.le, le_rfl⟩))
      |>.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨(by
        simpa only [neg_zero] using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds :
        Tendsto (fun x : ℝ ↦ -x) (𝓝[>] (0 : ℝ)) (𝓝 0)), by
        filter_upwards [Ioo_mem_nhdsGT hδ0] with δ₁ hδ₁
        rw [uIcc_of_le (neg_nonpos.mpr hδ0.le)]; exact ⟨by linarith [hδ₁.2], by linarith [hδ₁.1]⟩⟩)
  have hleft : Tendsto (fun δ₁ : ℝ ↦ I * ∫ y in (-δ₁)..δ₁, f ((1 / 2 : ℂ) + I * (y : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    set M23 : ℝ := K * |(1 / 2 : ℝ) - 1| ^ (-1 / 2 : ℝ)
    have hbd : ∀ᶠ δ₁ : ℝ in 𝓝[>] (0 : ℝ),
        ‖I * ∫ y in (-δ₁)..δ₁, f ((1 / 2 : ℂ) + I * (y : ℂ))‖ ≤ 2 * M23 * δ₁ := by
      filter_upwards [Ioo_mem_nhdsGT hδ0] with δ₁ hδ₁
      rw [norm_mul, Complex.norm_I, one_mul,
        show 2 * M23 * δ₁ = M23 * |δ₁ - (-δ₁)| by
          rw [sub_neg_eq_add, ← two_mul, abs_of_pos (mul_pos two_pos hδ₁.1)]; ring]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      rw [Set.uIoc_of_le (by linarith [hδ₁.1])] at hy
      simpa only [M23, ofReal_div, ofReal_one, ofReal_ofNat] using
        hK (x := 1 / 2) ⟨le_rfl, by linarith⟩
          (abs_le.mpr ⟨by linarith [hy.1, hδ₁.2], by linarith [hy.2, hδ₁.2]⟩) (by norm_num)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa only [mul_zero] using
        ((by fun_prop : Continuous fun d : ℝ ↦ 2 * M23 * d).tendsto 0).mono_left nhdsWithin_le_nhds)
      (.of_forall fun _ ↦ norm_nonneg _) hbd)
  simpa only [sub_zero] using (hshores.sub ((hR_pos.add hR_neg).const_mul I)).sub hleft

/-- Complex keyhole contour limit `(M / 4) ∫_{γ_WKB} {S_2^{(L)}}'(z) dz = \mathcal{E}` as `R → +∞`.
-/
theorem tendsto_wkbKeyhole_wkbS2DerivC {M α l δ : ℝ} (L : ℕ) (hα : 0 < α) (hl : -1 / 2 < l)
    (hδ0 : 0 < δ)
    (hδ : δ < (1 / 2) * Real.tan (min (Real.pi / 4) (Real.pi * (wkbLambda l) / (2 * α)))) :
    Tendsto (fun R : ℝ ↦ ((M / 4 : ℝ) : ℂ) * ∫ t in (-1 : ℝ)..1,
        deriv (wkbKeyholeContour R δ) t * wkbS2DerivC α l L (wkbKeyholeContour R δ t))
      atTop (𝓝 (wkbChiralEnergy M α l L : ℂ)) := by
  set lam := wkbLambda l; have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  have hsplit_int : ∀ᶠ R : ℝ in atTop,
      (∫ t in (-1 : ℝ)..1, deriv (wkbKeyholeContour R δ) t *
          wkbS2DerivC α l L (wkbKeyholeContour R δ t)) =
        (∫ t in (-1 : ℝ)..1, deriv (wkbKeyholeContour R δ) t *
          wkbS2RegIntegrandC α l L (wkbKeyholeContour R δ t)) +
        (∫ t in (-1 : ℝ)..1, deriv (wkbKeyholeContour R δ) t *
          deriv (wkbExactPrimC α lam) (wkbKeyholeContour R δ t)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    have hγ := wkbKeyholeContour_isPiecewiseC1On R δ
    have hmaps : MapsTo (wkbKeyholeContour R δ) (uIcc (-1 : ℝ) 1)
        { w : ℂ | w ∈ cutSector (α / (2 * lam)) 1 ∧ 0 < w.re } := fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht
      exact wkbKeyholeContour_mem_right hα hlam hR hδ0 hδ ht
    have hreg : ContinuousOn (wkbS2RegIntegrandC α l L)
        { w : ℂ | w ∈ cutSector (α / (2 * lam)) 1 ∧ 0 < w.re } := fun w hw ↦
      (differentiableAt_wkbS2RegIntegrandC L hα hl hw.1 hw.2).continuousAt.continuousWithinAt
    have hprim : DifferentiableOn ℂ (wkbExactPrimC α lam)
        { w : ℂ | w ∈ cutSector (α / (2 * lam)) 1 ∧ 0 < w.re } := fun w hw ↦
      (differentiableAt_wkbExactPrimC hα hlam hw.1 hw.2).differentiableWithinAt
    have hd_cont : ContinuousOn (deriv (wkbExactPrimC α lam))
        { w : ℂ | w ∈ cutSector (α / (2 * lam)) 1 ∧ 0 < w.re } :=
      (hprim.analyticOnNhd (isOpen_cutSectorRight α lam)).deriv.continuousOn
    simp_rw [wkbS2DerivC_def, mul_add]
    exact intervalIntegral.integral_add
      (by simpa [smul_eq_mul] using hγ.intervalIntegrable_deriv_smul_comp_of_mapsTo hreg hmaps)
      (by simpa [smul_eq_mul] using hγ.intervalIntegrable_deriv_smul_comp_of_mapsTo hd_cont hmaps)
  have hreg_eq : ∀ᶠ R : ℝ in atTop,
      (∫ t in (-1 : ℝ)..1, deriv (wkbKeyholeContour R δ) t *
          wkbS2RegIntegrandC α l L (wkbKeyholeContour R δ t)) =
        (-2 : ℂ) * (∫ x in (1 : ℝ)..R, (wkbS2RegIntegrand α l L x : ℂ)) -
        I * ((∫ y in (0 : ℝ)..δ, wkbS2RegIntegrandC α l L ((R : ℂ) + I * (y : ℂ))) +
          (∫ y in (-δ)..0, wkbS2RegIntegrandC α l L ((R : ℂ) + I * (y : ℂ)))) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
      (uContour_lim_delta_zero L hα hl hR hδ0 hδ)
    filter_upwards [Ioo_mem_nhdsGT hδ0] with δ₁ hδ₁
    rw [← uContour_rect_diff L hα hl hR hδ₁.1 hδ₁.2.le hδ, uContour_eq_keyhole L hα hl hR hδ0 hδ]
  have hvert_lim : ∀ a b : ℝ, a ≤ b →
      Tendsto (fun R : ℝ ↦ ∫ y in a..b, wkbS2RegIntegrandC α l L ((R : ℂ) + I * (y : ℂ)))
        atTop (𝓝 0) := fun a b hab ↦ by
    set cpre : ℝ :=
      |(-(1 / 48) * (6 - (α + 1) / lam ^ 2) - (L : ℝ) * (α + 1) / (2 * lam ^ 2)) * (2 * lam)|
    have hbd : ∀ᶠ R : ℝ in atTop,
        ‖∫ y in a..b, wkbS2RegIntegrandC α l L ((R : ℂ) + I * (y : ℂ))‖ ≤
          cpre * Real.sqrt 2 * |b - a| * R ^ (-((α + 1) / (2 * lam) + 1)) := by
      filter_upwards [eventually_ge_atTop (max 2 ((2 : ℝ) ^ (lam / α)))] with R hR
      have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hR)
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := cpre * Real.sqrt 2 * R ^ (-((α + 1) / (2 * lam) + 1))) fun y _ ↦ ?_).trans_eq
        (by ring)
      set z : ℂ := (R : ℂ) + I * (y : ℂ)
      have hz_re : z.re = R := by simp [z]
      have hre : 0 < z.re := hz_re ▸ hR0
      have hz_norm : R ≤ ‖z‖ := hz_re ▸ Complex.re_le_norm z
      have hnp : 0 < ‖z‖ := lt_of_lt_of_le hR0 hz_norm
      have hS :=
        norm_inv_sqrtMShGPot_le_atTop hα hlam ((le_max_right _ _).trans hR |>.trans hz_norm)
      rw [wkbS2RegIntegrandC_split_real L hl hre, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, norm_inv, norm_mul, Complex.norm_cpow_real z (1 / (2 * lam) + 1),
        mul_inv, ← Real.rpow_neg hnp.le, ← norm_inv (sqrtMShGPot (α / (2 * lam)) 1 z)]
      calc cpre * (‖z‖ ^ (-(1 / (2 * lam) + 1)) * ‖(sqrtMShGPot (α / (2 * lam)) 1 z)⁻¹‖)
          ≤ cpre * (‖z‖ ^ (-(1 / (2 * lam) + 1)) * (Real.sqrt 2 * ‖z‖ ^ (-α / (2 * lam)))) := by
            gcongr
        _ = cpre * Real.sqrt 2 * (‖z‖ ^ (-(1 / (2 * lam) + 1)) * ‖z‖ ^ (-α / (2 * lam))) := by
            ring
        _ = cpre * Real.sqrt 2 * ‖z‖ ^ (-((α + 1) / (2 * lam) + 1)) := by
            rw [← Real.rpow_add hnp]; congr 2; ring
        _ ≤ cpre * Real.sqrt 2 * R ^ (-((α + 1) / (2 * lam) + 1)) := by
            have hexp : -((α + 1) / (2 * lam) + 1) ≤ 0 := neg_nonpos.mpr (by positivity)
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hR0 hz_norm hexp)
              (by positivity)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (tendsto_const_mul_rpow_neg_atTop (by positivity) _)
      (.of_forall fun _ ↦ norm_nonneg _) hbd)
  have himp : Tendsto (fun R : ℝ ↦ (-2 : ℂ) * ∫ x in (1 : ℝ)..R, (wkbS2RegIntegrand α l L x : ℂ))
      atTop (𝓝 ((-2 : ℂ) * (∫ x in Set.Ioi (1 : ℝ), wkbS2RegIntegrand α l L x : ℝ))) :=
    (((Complex.continuous_ofReal.tendsto _).comp
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (1 : ℝ)
        (wkbS2RegIntegrand_integrableOn L hα hl) tendsto_id)).const_mul (-2 : ℂ)).congr
      fun R ↦ by rw [Function.comp_apply, id_eq, intervalIntegral.integral_ofReal]
  have hreg_lim : Tendsto (fun R : ℝ ↦ ∫ t in (-1 : ℝ)..1,
      deriv (wkbKeyholeContour R δ) t * wkbS2RegIntegrandC α l L (wkbKeyholeContour R δ t))
      atTop (𝓝 ((-2 : ℂ) * (∫ x in Set.Ioi (1 : ℝ), wkbS2RegIntegrand α l L x : ℝ))) :=
    Tendsto.congr' (hreg_eq.mono fun _ h ↦ h.symm) <| by
      simpa using himp.sub
        (((hvert_lim 0 δ hδ0.le).add (hvert_lim (-δ) 0 (by linarith))).const_mul I)
  have htot := (hreg_lim.add (tendsto_wkbKeyhole_wkbExactPrimC_zero hα hlam hδ0 hδ)).const_mul
    ((M / 4 : ℝ) : ℂ)
  rw [show ((M / 4 : ℝ) : ℂ) *
      ((-2 : ℂ) * ((∫ x in Set.Ioi (1 : ℝ), wkbS2RegIntegrand α l L x : ℝ) : ℂ) + 0) =
      (wkbChiralEnergy M α l L : ℂ) by rw [add_zero, wkbChiralEnergy_def]; push_cast; ring] at htot
  exact Tendsto.congr' (hsplit_int.mono fun R hR ↦ by dsimp only; rw [hR]) htot

/-- For fixed `r > 0`, subtracting the singular turning-circle boundary jump
`-2 * wkbExactPrim α (wkbLambda l) (1 + r)` reduces the regularized real-shore integral of
`{S_2^{(L)}}'` to the convergent `wkbS2RegIntegrand` integral over `(1 + r, ∞)` as `R → +∞`. -/
theorem tendsto_wkbKeyhole_shore_truncated {M α l r : ℝ} (L : ℕ) {ys : Fin L → ℝ}
    (hα : 0 < α) (hl : -1 / 2 < l) (hr : 0 < r) :
    Tendsto (fun R : ℝ ↦ (M / 4) *
        ((∫ yHat in R..(1 + r), wkbS2Deriv (wkbPotQ α (wkbLambda l))
            (fun u ↦ wkbXiPot α (wkbLambda l) ys 0 u) yHat) +
          (∫ yHat in (1 + r)..R, -wkbS2Deriv (wkbPotQ α (wkbLambda l))
            (fun u ↦ wkbXiPot α (wkbLambda l) ys 0 u) yHat) -
          2 * wkbExactPrim α (wkbLambda l) (1 + r)))
      atTop (𝓝 ((M / 4) * (-2 * ∫ yHat in Set.Ioi (1 + r), wkbS2RegIntegrand α l L yHat))) := by
  set lam := wkbLambda l; have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  set s2 : ℝ → ℝ := wkbS2Deriv (wkbPotQ α lam) (fun u ↦ wkbXiPot α lam ys 0 u)
  have hint_reg : IntegrableOn (wkbS2RegIntegrand α l L) (Set.Ioi (1 + r)) :=
    (wkbS2RegIntegrand_integrableOn L hα hl).mono_set (Set.Ioi_subset_Ioi (by linarith))
  have hev : ∀ᶠ R : ℝ in atTop,
      (M / 4) * ((∫ yHat in R..(1 + r), s2 yHat) + (∫ yHat in (1 + r)..R, -s2 yHat) -
          2 * wkbExactPrim α lam (1 + r)) =
        (M / 4) * ((-2 * ∫ yHat in (1 + r)..R, wkbS2RegIntegrand α l L yHat) -
          2 * wkbExactPrim α lam R) := by
    filter_upwards [eventually_gt_atTop (1 + r)] with R hR
    have hir : IntervalIntegrable (wkbS2RegIntegrand α l L) volume (1 + r) R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr (hint_reg.mono_set fun _ hu ↦ hu.1)
    have hid : IntervalIntegrable (deriv (wkbExactPrim α lam)) volume (1 + r) R :=
      ContinuousOn.intervalIntegrable fun u hu ↦ by
        have hu1 : 1 < u := by linarith [(uIcc_of_le hR.le ▸ hu).1]
        have hev_d : deriv (wkbExactPrim α lam) =ᶠ[𝓝 u] fun t : ℝ ↦
            (wkbExactPrimDerivExpr α lam (t : ℂ) (Real.sqrt (t ^ (α / lam) - 1) : ℂ)).re :=
          Eventually.mono (Ioi_mem_nhds hu1) fun _ ht ↦
            by simpa using congrArg Complex.re (deriv_wkbExactPrim_eq_expr hα hlam ht)
        have hS_c : ContinuousAt (fun t : ℝ ↦ (Real.sqrt (t ^ (α / lam) - 1) : ℂ)) u :=
          Complex.continuous_ofReal.continuousAt.comp (((Real.continuousAt_rpow_const _ _
            (Or.inl (zero_lt_one.trans hu1).ne')).sub continuousAt_const).sqrt)
        exact (ContinuousAt.congr (Complex.continuous_re.continuousAt.comp
          (tendsto_wkbExactPrimDerivExpr hα hlam hu1 (l := 𝓝 u)
            Complex.continuous_ofReal.continuousAt.tendsto hS_c.tendsto))
          hev_d.symm).continuousWithinAt
    have hs2_int : (∫ yHat in (1 + r)..R, s2 yHat) =
        (∫ yHat in (1 + r)..R, wkbS2RegIntegrand α l L yHat) +
          (wkbExactPrim α lam R - wkbExactPrim α lam (1 + r)) := by
      rw [intervalIntegral.integral_congr (fun u hu ↦
          wkbS2Deriv_eq_reg_add_deriv_prim hα hl (by linarith [(uIcc_of_le hR.le ▸ hu).1])),
        intervalIntegral.integral_add hir hid, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u hu ↦ (differentiableAt_wkbExactPrim hα hlam
            (by linarith [(uIcc_of_le hR.le ▸ hu).1])).1.hasDerivAt) hid]
    rw [intervalIntegral.integral_symm (1 + r) R, intervalIntegral.integral_neg, hs2_int]; ring
  have himp := (((MeasureTheory.intervalIntegral_tendsto_integral_Ioi (1 + r) hint_reg
    tendsto_id).const_mul (-2)).sub ((tendsto_wkbExactPrim_atTop hα hlam).const_mul 2)).const_mul
    (M / 4)
  rw [mul_zero, sub_zero] at himp
  exact Tendsto.congr' (hev.mono fun _ h ↦ h.symm) himp

/-- Taking the turning-point cutoff `r → 0⁺` in `tendsto_wkbKeyhole_shore_truncated` recovers
`wkbChiralEnergy M α l L`. -/
theorem tendsto_wkbKeyhole_shore_limit {M α l : ℝ} (L : ℕ) (hα : 0 < α) (hl : -1 / 2 < l) :
    Tendsto (fun r : ℝ ↦ (M / 4) * (-2 * ∫ yHat in Set.Ioi (1 + r), wkbS2RegIntegrand α l L yHat))
      (𝓝[>] (0 : ℝ)) (𝓝 (wkbChiralEnergy M α l L)) := by
  have hint := wkbS2RegIntegrand_integrableOn L hα hl
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
    (F := fun r u ↦ (Set.Ioi (1 + r)).indicator (wkbS2RegIntegrand α l L) u)
    (fun u ↦ ‖wkbS2RegIntegrand α l L u‖)
    (.of_forall fun _ ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioi)
    (.of_forall fun _ ↦ .of_forall fun _ ↦ norm_indicator_le_norm_self _ _) hint.norm
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
      refine tendsto_const_nhds.congr' (Eventually.mono (Ioo_mem_nhdsGT (sub_pos.mpr hu))
        fun _ hr ↦ (Set.indicator_of_mem (by change 1 + _ < u; linarith [hr.2]) _).symm))
  have heq : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      (∫ u in Set.Ioi 1, (Set.Ioi (1 + r)).indicator (wkbS2RegIntegrand α l L) u) =
        ∫ yHat in Set.Ioi (1 + r), wkbS2RegIntegrand α l L yHat := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by linarith))]
  rw [wkbChiralEnergy_def]
  exact ((Tendsto.congr' heq hdct).const_mul (-2)).const_mul (M / 4)

end KeyholeComplex

end Papers.arxiv_2212_13957
