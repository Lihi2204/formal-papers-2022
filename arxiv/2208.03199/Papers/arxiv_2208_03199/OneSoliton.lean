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

public import Papers.arxiv_2208_03199.CollectiveCoordinates
public import Papers.arxiv_2208_03199.OneSolitonProfile

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Type-I Bullough–Dodd One-Solitons, `\mathcal{PT}` Regularization, Static Limits, and Zero Modes

Complete proofs for the Type-I Bullough–Dodd one-soliton family (Section 3.1) and Sturm–Liouville
stability zero modes (Section 3.3) of `arXiv:2208.03199v1` under standard Lean axioms.

## Main declarations

- **Regularity & log-derivative**: `cosh_sub_one_ne_zero_of_im_mem_Ioo`,
  `cosh_add_two_ne_zero_of_im_mem_Ioo`, `phiOneRatioPlus_ne_zero_of_im_mem_Ioo`,
  `cosh_add_one_ne_zero_of_im_mem_Ioo`, `cosh_sub_two_ne_zero_of_im_mem_Ioo`,
  `phiOneRatioMinus_ne_zero_of_im_mem_Ioo`, `phiOneRatioPlus_mem_slitPlane`,
  `phiOneRatioMinus_mem_slitPlane`, `oneSolitonLogDeriv`, `hasDerivAt_log_phiOneRatioPlus`,
  `hasDerivAt_log_phiOneRatioMinus`.
- **PDE, ODE & boosts**: `phiOnePlus_bulloughDodd_pde`, `phiOneMinus_bulloughDodd_pde`,
  `phiOneStaticPlus_bulloughDodd_ode`, `phiOneStaticMinus_bulloughDodd_ode`,
  `isStaticFieldSolution_phiOneStaticPlus_lift`, `isStaticFieldSolution_phiOneStaticMinus_lift`,
  `phiOnePlus_at_sqrt_three`, `phiOneMinus_at_sqrt_three`, `tendsto_phiOnePlus_static`,
  `tendsto_phiOneMinus_static`, `lorentzBoost_phiOneStaticPlus`, `lorentzBoost_phiOneStaticMinus`,
  `lorentzBoost_phiOneStaticPlus_neg`, `lorentzBoost_phiOneStaticMinus_neg`.
- **Poles, real regimes, `\mathcal{PT}` & zero modes**: `cosh_phiOneArg_sub_one_eq_zero_iff`,
  `cosh_phiOneArg_sub_two_eq_zero_iff`, `darkDoublePeakonPole_midpoint`,
  `phiOnePlus_ofReal_im_eq_zero`, `phiOneMinus_ofReal_im_eq_zero`,
  `phiOneMinus_ofReal_im_eq_zero_of_neg`, `phiOneMinus_ofReal_im_eq_zero_of_ne_zero`,
  `isPTSymmetric_exp_phiOnePlus`, `isPTSymmetric_exp_phiOneMinus`, `ptTransform_phiOnePlus_eq`,
  `ptTransform_phiOneMinus_eq`, `sturmLiouvillePotential_phiOneStaticPlus`,
  `sturmLiouvillePotential_phiOneStaticMinus`, `deriv_phiOneStaticPlus_translate`,
  `deriv_phiOneStaticMinus_translate`, `deriv_phiOneStaticPlus_imag`,
  `deriv_phiOneStaticMinus_imag`, `isSturmLiouvilleEigenmode_zeroModePlus`,
  `isSturmLiouvilleEigenmode_zeroModeMinus`.

## Source correspondence

Corresponds to `NHModuli.tex` (`arXiv:2208.03199v1`):
- Section 3 & 3.1 (`NHModuli.tex:121-151`): , , ,
  , .
- Section 3.3 (`NHModuli.tex:222-242`): , , .

## Formalization Notes

- In Section 3.1 (`NHModuli.tex:144`), the realness condition `x < x_+` or `x > x_-` for
  `\varphi_I^-` (`|k| > \sqrt{3}`) assumes `k > 0`; when `k < -\sqrt{3}`, `x_- < x_+` and
  the outer real regime is `x < x_-` or `x_+ < x` (`phiOneMinus_ofReal_im_eq_zero_of_neg`,
  `phiOneMinus_ofReal_im_eq_zero_of_ne_zero`; see `ErrataOneSoliton.lean`).
- In  (`NHModuli.tex:234`), substituting `\phi_I^-(x)` into `V(x) = e^\phi +
  2 e^{-2\phi}` gives `8\cosh^4((\beta + \sqrt{3}x)/2)` (`zeroModePotentialMinus`) rather than
  `8\sinh^4((\beta + \sqrt{3}x)/2)` (`printedZeroModePotentialMinus`); see
  `README.md#formalization-notes` and `Papers/arxiv_2208_03199/Errata.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_03199

open Complex Filter Set
open scoped Real Interval Topology

/-! ### Complex hyperbolic strip geometry and branch-cut avoidance -/

private lemma cosh_re_im (z : ℂ) :
    (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im ∧
      (Complex.cosh z).im = Real.sinh z.re * Real.sin z.im := by
  have heq : Complex.cosh z = (Real.cosh z.re : ℂ) * (Real.cos z.im : ℂ) +
      (Real.sinh z.re : ℂ) * ((Real.sin z.im : ℂ) * I) := by
    conv_lhs => rw [← re_add_im z]
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_sin]
  rw [heq]; constructor <;> simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
    add_im, mul_im] <;> ring

private lemma abs_cos_lt_one_of_mem_Ioo {y : ℝ} (hy : y ∈ Ioo 0 Real.pi) : |Real.cos y| < 1 :=
  abs_lt.mpr
    ⟨by simpa using Real.strictAntiOn_cos ⟨hy.1.le, hy.2.le⟩ ⟨hy.1.le.trans hy.2.le, le_rfl⟩ hy.2,
      by simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1⟩

private lemma cosh_ne_ofReal_of_abs_ge_one {z : ℂ} (hz : z.im ∈ Ioo 0 Real.pi) {c : ℝ}
    (hc : 1 ≤ |c|) : Complex.cosh z ≠ (c : ℂ) := fun heq ↦ by
  obtain ⟨hre, him⟩ := cosh_re_im z
  have him0 : Real.sinh z.re * Real.sin z.im = 0 := by rw [← him, heq, ofReal_im]
  have hzre0 : z.re = 0 := Real.sinh_eq_zero.mp
    ((mul_eq_zero.mp him0).resolve_right (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2).ne')
  have h1 : Real.cosh z.re * Real.cos z.im = c := by rw [← hre, heq, ofReal_re]
  linarith [abs_cos_lt_one_of_mem_Ioo hz, (show Real.cos z.im = c by simpa [hzre0] using h1) ▸ hc]

/-- Nonvanishing `\cosh z - 1 \neq 0` in the open strip `0 < \mathrm{Im}\,z < \pi`. -/
theorem cosh_sub_one_ne_zero_of_im_mem_Ioo {z : ℂ} (hz : z.im ∈ Ioo 0 Real.pi) :
    Complex.cosh z - 1 ≠ 0 :=
  sub_ne_zero.mpr (by simpa using cosh_ne_ofReal_of_abs_ge_one hz (c := 1) (by norm_num))

/-- Nonvanishing `\cosh z + 2 \neq 0` in the open strip `0 < \mathrm{Im}\,z < \pi`. -/
theorem cosh_add_two_ne_zero_of_im_mem_Ioo {z : ℂ} (hz : z.im ∈ Ioo 0 Real.pi) :
    Complex.cosh z + 2 ≠ 0 := fun h ↦
  cosh_ne_ofReal_of_abs_ge_one hz (c := -2) (by norm_num) (by push_cast; linear_combination h)

/-- Nonvanishing of `phiOneRatioPlus z` throughout `0 < \mathrm{Im}\,z < \pi`. -/
theorem phiOneRatioPlus_ne_zero_of_im_mem_Ioo {z : ℂ} (hz : z.im ∈ Ioo 0 Real.pi) :
    phiOneRatioPlus z ≠ 0 :=
  phiOneRatioPlus_apply z ▸ div_ne_zero (cosh_add_two_ne_zero_of_im_mem_Ioo hz)
    (cosh_sub_one_ne_zero_of_im_mem_Ioo hz)

/-- Nonvanishing `\cosh z + 1 \neq 0` in the open strip `0 < \mathrm{Im}\,z < \pi`. -/
theorem cosh_add_one_ne_zero_of_im_mem_Ioo {z : ℂ} (hz : z.im ∈ Ioo 0 Real.pi) :
    Complex.cosh z + 1 ≠ 0 := fun h ↦
  cosh_ne_ofReal_of_abs_ge_one hz (c := -1) (by norm_num) (by push_cast; linear_combination h)

/-- Nonvanishing `\cosh z - 2 \neq 0` in the open strip `0 < \mathrm{Im}\,z < \pi`. -/
theorem cosh_sub_two_ne_zero_of_im_mem_Ioo {z : ℂ} (hz : z.im ∈ Ioo 0 Real.pi) :
    Complex.cosh z - 2 ≠ 0 :=
  sub_ne_zero.mpr (by simpa using cosh_ne_ofReal_of_abs_ge_one hz (c := 2) (by norm_num))

/-- Nonvanishing of `phiOneRatioMinus z` throughout `0 < \mathrm{Im}\,z < \pi`. -/
theorem phiOneRatioMinus_ne_zero_of_im_mem_Ioo {z : ℂ} (hz : z.im ∈ Ioo 0 Real.pi) :
    phiOneRatioMinus z ≠ 0 :=
  phiOneRatioMinus_apply z ▸ div_ne_zero (cosh_sub_two_ne_zero_of_im_mem_Ioo hz)
    (cosh_add_one_ne_zero_of_im_mem_Ioo hz)

private lemma ratio_im_ne_zero_of_im_mem_Ioo {z : ℂ} (hz : z.im ∈ Ioo 0 Real.pi) (hx : z.re ≠ 0)
    {a b : ℝ} (hab : a ≠ b) :
    (((Complex.cosh z + (a : ℂ)) / (Complex.cosh z + (b : ℂ)))).im ≠ 0 := by
  have hw : (Complex.cosh z).im ≠ 0 := (cosh_re_im z).2 ▸ mul_ne_zero
    (Real.sinh_eq_zero.not.mpr hx) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2).ne'
  have hd_im : (Complex.cosh z + (b : ℂ)).im = (Complex.cosh z).im := by simp
  have hd_ne : Complex.cosh z + (b : ℂ) ≠ 0 := fun h0 ↦ hw (by simpa [h0] using hd_im.symm)
  rw [show (Complex.cosh z + (a : ℂ)) / (Complex.cosh z + (b : ℂ)) =
      1 + ((a - b : ℝ) : ℂ) / (Complex.cosh z + (b : ℂ)) by push_cast; field_simp [hd_ne]; ring,
    add_im, one_im, zero_add, div_im, ofReal_re, ofReal_im, zero_mul, zero_div, zero_sub, hd_im]
  exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) hw)
    (Complex.normSq_pos.mpr hd_ne).ne')

/-- Nonzero imaginary part of `phiOneRatioPlus z` (`0 < z.im < π`, `z.re ≠ 0`). -/
theorem phiOneRatioPlus_im_ne_zero {z : ℂ} (hz : z.im ∈ Ioo 0 Real.pi) (hx : z.re ≠ 0) :
    (phiOneRatioPlus z).im ≠ 0 := by
  rw [phiOneRatioPlus_apply]
  simpa [sub_eq_add_neg] using
    ratio_im_ne_zero_of_im_mem_Ioo hz hx (a := 2) (b := -1) (by norm_num)

/-- Nonzero imaginary part of `phiOneRatioMinus z` (`0 < z.im < π`, `z.re ≠ 0`). -/
theorem phiOneRatioMinus_im_ne_zero {z : ℂ} (hz : z.im ∈ Ioo 0 Real.pi) (hx : z.re ≠ 0) :
    (phiOneRatioMinus z).im ≠ 0 := by
  rw [phiOneRatioMinus_apply]
  simpa [sub_eq_add_neg] using
    ratio_im_ne_zero_of_im_mem_Ioo hz hx (a := -2) (b := 1) (by norm_num)

/-- Off `\mathrm{Re}\,z = 0` in `0 < \mathrm{Im}\,z < \pi`, `phiOneRatioPlus z \in slitPlane`. -/
theorem phiOneRatioPlus_mem_slitPlane {z : ℂ} (hz : z.im ∈ Ioo 0 Real.pi) (hx : z.re ≠ 0) :
    phiOneRatioPlus z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inr (phiOneRatioPlus_im_ne_zero hz hx))

/-- Off `\mathrm{Re}\,z = 0` in `0 < \mathrm{Im}\,z < \pi`, `phiOneRatioMinus z \in slitPlane`. -/
theorem phiOneRatioMinus_mem_slitPlane {z : ℂ} (hz : z.im ∈ Ioo 0 Real.pi) (hx : z.re ≠ 0) :
    phiOneRatioMinus z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inr (phiOneRatioMinus_im_ne_zero hz hx))

/-! ### Unified hyperbolic log-ratio calculus, Bullough–Dodd PDE, and static ODE -/

/-- Logarithmic derivative `-3\sigma\sinh z / ((\cosh z + 2\sigma)(\cosh z - \sigma))` of the
Type-I hyperbolic soliton ratio `(\cosh z + 2\sigma)/(\cosh z - \sigma)` (`\sigma = \pm 1`). -/
def oneSolitonLogDeriv (σ z : ℂ) : ℂ :=
  -3 * σ * Complex.sinh z / ((Complex.cosh z + 2 * σ) * (Complex.cosh z - σ))

theorem oneSolitonLogDeriv_def (σ : ℂ) :
    oneSolitonLogDeriv σ = fun z : ℂ ↦
      -3 * σ * Complex.sinh z / ((Complex.cosh z + 2 * σ) * (Complex.cosh z - σ)) := by rfl

@[simp]
theorem oneSolitonLogDeriv_apply (σ z : ℂ) :
    oneSolitonLogDeriv σ z =
      -3 * σ * Complex.sinh z / ((Complex.cosh z + 2 * σ) * (Complex.cosh z - σ)) := by rfl

private def solRatio (σ z : ℂ) : ℂ := (Complex.cosh z + 2 * σ) / (Complex.cosh z - σ)
private def solDeriv2 (σ z : ℂ) : ℂ := (1 / 3 : ℂ) * (solRatio σ z - (solRatio σ z)⁻¹ ^ 2)
private lemma solRatio_one (z : ℂ) : solRatio 1 z = phiOneRatioPlus z := by
  simp [solRatio, phiOneRatioPlus_apply]
private lemma solRatio_neg_one (z : ℂ) : solRatio (-1) z = phiOneRatioMinus z := by
  simp [solRatio, phiOneRatioMinus_apply, sub_eq_add_neg]
private lemma exp_neg_two_mul (w : ℂ) : Complex.exp (-2 * w) = (Complex.exp w)⁻¹ ^ 2 := by
  rw [show -2 * w = -(w + w) by ring, Complex.exp_neg, Complex.exp_add]; ring
private lemma hasDerivAt_comp_complex {F : ℂ → ℂ} {F' : ℂ} {γ : ℝ → ℂ} {γ' : ℂ} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (hF : HasDerivAt F F' (γ t)) :
    HasDerivAt (fun s : ℝ ↦ F (γ s)) (γ' * F') t := by
  simpa [Function.comp_def, mul_comm] using
    (hF.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ
private lemma hasDerivAt_sinh_div_cosh_add {a z : ℂ} (h : Complex.cosh z + a ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ Complex.sinh w / (Complex.cosh w + a))
      ((1 + a * Complex.cosh z) / (Complex.cosh z + a) ^ 2) z := by
  refine ((Complex.hasDerivAt_sinh z).div
    ((Complex.hasDerivAt_cosh z).add_const a) h).congr_deriv ?_
  field_simp [h]; linear_combination Complex.cosh_sq_sub_sinh_sq z
private lemma hasDerivAt_solRatio {σ z : ℂ} (hd : Complex.cosh z - σ ≠ 0) :
    HasDerivAt (solRatio σ) (-3 * σ * Complex.sinh z / (Complex.cosh z - σ) ^ 2) z := by
  refine (((Complex.hasDerivAt_cosh z).add_const (2 * σ)).div
    ((Complex.hasDerivAt_cosh z).sub_const σ) hd).congr_deriv ?_
  field_simp [hd]; ring
private lemma solRatio_num_den_ne_zero {σ z : ℂ} (hne : solRatio σ z ≠ 0) :
    Complex.cosh z + 2 * σ ≠ 0 ∧ Complex.cosh z - σ ≠ 0 :=
  ⟨fun h0 ↦ hne (by rw [solRatio, h0, zero_div]), fun h0 ↦ hne (by rw [solRatio, h0, div_zero])⟩

private lemma isOpen_solRatio_slitPlane (σ : ℂ) :
    IsOpen {w : ℂ | solRatio σ w ∈ Complex.slitPlane} := by
  let U : Set ℂ := {w | Complex.cosh w - σ ≠ 0}
  have hcont : ContinuousOn (solRatio σ) U := fun w hw ↦
    (hasDerivAt_solRatio hw).continuousAt.continuousWithinAt
  rw [show {w : ℂ | solRatio σ w ∈ Complex.slitPlane} = U ∩ solRatio σ ⁻¹' Complex.slitPlane from
    Set.ext fun w ↦ ⟨fun hw ↦ ⟨(solRatio_num_den_ne_zero
      (Complex.mem_slitPlane_iff_arg.mp hw).2).2, hw⟩, fun hw ↦ hw.2⟩]
  exact hcont.isOpen_inter_preimage
    (isOpen_compl_singleton.preimage (Complex.continuous_cosh.sub continuous_const))
    Complex.isOpen_slitPlane

/-- Openness of `{w | phiOneRatioPlus w ∈ Complex.slitPlane}`. -/
theorem isOpen_phiOneRatioPlus_slitPlane :
    IsOpen {w : ℂ | phiOneRatioPlus w ∈ Complex.slitPlane} := by
  simpa [solRatio_one] using isOpen_solRatio_slitPlane 1

/-- Openness of `{w | phiOneRatioMinus w ∈ Complex.slitPlane}`. -/
theorem isOpen_phiOneRatioMinus_slitPlane :
    IsOpen {w : ℂ | phiOneRatioMinus w ∈ Complex.slitPlane} := by
  simpa [solRatio_neg_one] using isOpen_solRatio_slitPlane (-1)

private lemma hasDerivAt_log_solRatio {σ z : ℂ} (hslit : solRatio σ z ∈ Complex.slitPlane) :
    HasDerivAt (fun w : ℂ ↦ Complex.log (solRatio σ w)) (oneSolitonLogDeriv σ z) z := by
  obtain ⟨hnum, hden⟩ := solRatio_num_den_ne_zero (Complex.mem_slitPlane_iff_arg.mp hslit).2
  refine ((Complex.hasDerivAt_log hslit).comp z (hasDerivAt_solRatio hden)).congr_deriv ?_
  simp only [solRatio, oneSolitonLogDeriv_apply]; field_simp [hnum, hden]

/-- Complex derivative of `\ln(\phi_{\mathrm{ratio}}^+(w))` on the slit plane. -/
theorem hasDerivAt_log_phiOneRatioPlus {z : ℂ} (hslit : phiOneRatioPlus z ∈ Complex.slitPlane) :
    HasDerivAt (fun w : ℂ ↦ Complex.log (phiOneRatioPlus w)) (oneSolitonLogDeriv 1 z) z := by
  simpa [solRatio_one] using hasDerivAt_log_solRatio (σ := 1) (by rwa [solRatio_one])

/-- Complex derivative of `\ln(\phi_{\mathrm{ratio}}^-(w))` on the slit plane. -/
theorem hasDerivAt_log_phiOneRatioMinus {z : ℂ} (hslit : phiOneRatioMinus z ∈ Complex.slitPlane) :
    HasDerivAt (fun w : ℂ ↦ Complex.log (phiOneRatioMinus w)) (oneSolitonLogDeriv (-1) z) z := by
  simpa [solRatio_neg_one] using hasDerivAt_log_solRatio (σ := -1) (by rwa [solRatio_neg_one])

private lemma hasDerivAt_solDeriv1 {σ z : ℂ} (hσ : σ ^ 2 = 1)
    (hnum : Complex.cosh z + 2 * σ ≠ 0) (hden : Complex.cosh z - σ ≠ 0) :
    HasDerivAt (oneSolitonLogDeriv σ) (solDeriv2 σ z) z := by
  have hOpen : IsOpen {w : ℂ | Complex.cosh w + 2 * σ ≠ 0 ∧ Complex.cosh w - σ ≠ 0} :=
    (isOpen_compl_singleton.preimage (Complex.continuous_cosh.add continuous_const)).inter
      (isOpen_compl_singleton.preimage (Complex.continuous_cosh.sub continuous_const))
  have hev : oneSolitonLogDeriv σ =ᶠ[𝓝 z] fun w : ℂ ↦
      Complex.sinh w / (Complex.cosh w + 2 * σ) - Complex.sinh w / (Complex.cosh w - σ) := by
    filter_upwards [hOpen.mem_nhds ⟨hnum, hden⟩] with w hw
    rw [oneSolitonLogDeriv_apply, div_sub_div _ _ hw.1 hw.2]; congr 1; ring
  have hd2 := hasDerivAt_sinh_div_cosh_add (a := -σ) (by simpa [sub_eq_add_neg] using hden)
  refine (((hasDerivAt_sinh_div_cosh_add hnum).fun_sub
    (by simpa [sub_eq_add_neg] using hd2)).congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [solDeriv2, solRatio]
  rcases sq_eq_one_iff.mp hσ with rfl | rfl
  · have hc2 : Complex.cosh z + 2 ≠ 0 := fun h ↦ hnum (by linear_combination h)
    rw [show (2 : ℂ) * 1 = 2 by ring, show Complex.cosh z + -1 = Complex.cosh z - 1 by ring]
    field_simp [hc2, hden]; ring
  · have hc2 : Complex.cosh z - 2 ≠ 0 := fun h ↦ hnum (by linear_combination h)
    have hc1 : Complex.cosh z + 1 ≠ 0 := fun h ↦ hden (by linear_combination h)
    rw [show Complex.cosh z + 2 * (-1 : ℂ) = Complex.cosh z - 2 by ring,
      show Complex.cosh z + -(-1 : ℂ) = Complex.cosh z + 1 by ring,
      show Complex.cosh z - (-1 : ℂ) = Complex.cosh z + 1 by ring]
    field_simp [hc2, hc1]; ring

private lemma bulloughDoddForce_log_solRatio {σ z : ℂ} (hne : solRatio σ z ≠ 0) :
    bulloughDoddForce (Complex.log (solRatio σ z)) = 3 * solDeriv2 σ z := by
  rw [bulloughDoddForce_apply, exp_neg_two_mul, Complex.exp_log hne, solDeriv2]; ring

private lemma second_deriv_log_solRatio_affine {σ : ℂ} (hσ : σ ^ 2 = 1) (c z₀ : ℂ) {r₀ : ℝ}
    (hslit : solRatio σ (z₀ + c * (r₀ : ℂ)) ∈ Complex.slitPlane) :
    deriv (deriv fun r : ℝ ↦ Complex.log (solRatio σ (z₀ + c * (r : ℂ)))) r₀ =
      c ^ 2 * solDeriv2 σ (z₀ + c * (r₀ : ℂ)) := by
  obtain ⟨hnum₀, hden₀⟩ := solRatio_num_den_ne_zero (Complex.mem_slitPlane_iff_arg.mp hslit).2
  have harg : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ z₀ + c * (s : ℂ)) c r := fun r ↦
    ((((hasDerivAt_id r).ofReal_comp).const_mul c).congr_deriv (mul_one c)).const_add z₀
  have hd₁ : (deriv fun r : ℝ ↦ Complex.log (solRatio σ (z₀ + c * (r : ℂ)))) =ᶠ[𝓝 r₀]
      fun r : ℝ ↦ c * oneSolitonLogDeriv σ (z₀ + c * (r : ℂ)) := by
    filter_upwards [(harg r₀).continuousAt.preimage_mem_nhds
      ((isOpen_solRatio_slitPlane σ).mem_nhds hslit)] with r hr
    exact (hasDerivAt_comp_complex (harg r) (hasDerivAt_log_solRatio hr)).deriv
  rw [hd₁.deriv_eq, ((hasDerivAt_comp_complex (harg r₀)
    (hasDerivAt_solDeriv1 hσ hnum₀ hden₀)).const_mul c).deriv]; ring

private lemma bulloughDodd_pde_of_slit {σ : ℂ} (hσ : σ ^ 2 = 1) {β : ℂ} {k x t : ℝ}
    (hk : √3 < |k|) (hslit : solRatio σ (phiOneArg β k x t) ∈ Complex.slitPlane) :
    deriv (deriv fun s : ℝ ↦ Complex.log (solRatio σ (phiOneArg β k x s))) t -
      deriv (deriv fun y : ℝ ↦ Complex.log (solRatio σ (phiOneArg β k y t))) x +
      bulloughDoddForce (Complex.log (solRatio σ (phiOneArg β k x t))) = 0 := by
  have hk_sq : 3 < k ^ 2 := by
    have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have habs : (√3 : ℝ) ^ 2 < |k| ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
    rw [← sq_abs]; linarith
  have hzT : (β + (k : ℂ) * (x : ℂ)) + (√(k ^ 2 - 3) : ℂ) * (t : ℂ) = phiOneArg β k x t := by
    rw [phiOneArg_apply]; push_cast; ring
  have hzX : (β + (√(k ^ 2 - 3) : ℂ) * (t : ℂ)) + (k : ℂ) * (x : ℂ) = phiOneArg β k x t := by
    rw [phiOneArg_apply]; push_cast; ring
  rw [show (fun s : ℝ ↦ Complex.log (solRatio σ (phiOneArg β k x s))) = fun s : ℝ ↦
      Complex.log (solRatio σ ((β + (k : ℂ) * (x : ℂ)) + (√(k ^ 2 - 3) : ℂ) * (s : ℂ))) by
      ext s; congr 2; rw [phiOneArg_apply]; push_cast; ring,
    show (fun y : ℝ ↦ Complex.log (solRatio σ (phiOneArg β k y t))) = fun y : ℝ ↦
      Complex.log (solRatio σ ((β + (√(k ^ 2 - 3) : ℂ) * (t : ℂ)) + (k : ℂ) * (y : ℂ))) by
      ext y; congr 2; rw [phiOneArg_apply]; push_cast; ring,
    second_deriv_log_solRatio_affine hσ _ _ (hzT.symm ▸ hslit),
    second_deriv_log_solRatio_affine hσ _ _ (hzX.symm ▸ hslit), hzT, hzX,
    bulloughDoddForce_log_solRatio (Complex.mem_slitPlane_iff_arg.mp hslit).2,
    show (√(k ^ 2 - 3) : ℂ) ^ 2 = ((k ^ 2 - 3 : ℝ) : ℂ) by
      norm_cast; exact Real.sq_sqrt (by linarith)]
  push_cast; ring

/-- Bright Type-I one-soliton `phiOnePlus` solves the Bullough–Dodd wave equation (`√3 < |k|`). -/
theorem phiOnePlus_bulloughDodd_pde {β : ℂ} {k x t : ℝ} (hk : √3 < |k|)
    (hslit : phiOneRatioPlus (phiOneArg β k x t) ∈ Complex.slitPlane) :
    deriv (deriv (phiOnePlus β k x)) t - deriv (deriv (fun y ↦ phiOnePlus β k y t)) x +
      bulloughDoddForce (phiOnePlus β k x t) = 0 := by
  simpa [phiOnePlus_def, solRatio_one] using
    bulloughDodd_pde_of_slit (σ := 1) (by norm_num) hk (by rwa [solRatio_one])

/-- Dark Type-I one-soliton `phiOneMinus` solves the Bullough–Dodd wave equation (`√3 < |k|`). -/
theorem phiOneMinus_bulloughDodd_pde {β : ℂ} {k x t : ℝ} (hk : √3 < |k|)
    (hslit : phiOneRatioMinus (phiOneArg β k x t) ∈ Complex.slitPlane) :
    deriv (deriv (phiOneMinus β k x)) t - deriv (deriv (fun y ↦ phiOneMinus β k y t)) x +
      bulloughDoddForce (phiOneMinus β k x t) = 0 := by
  simpa [phiOneMinus_def, solRatio_neg_one] using
    bulloughDodd_pde_of_slit (σ := -1) (by norm_num) hk (by rwa [solRatio_neg_one])

private lemma static_ode_of_slit {σ : ℂ} (hσ : σ ^ 2 = 1) {u : ℂ} {x : ℝ}
    (hslit : solRatio σ (u + ((√3 * x : ℝ) : ℂ)) ∈ Complex.slitPlane) :
    deriv (deriv fun y : ℝ ↦ Complex.log (solRatio σ (u + ((√3 * y : ℝ) : ℂ)))) x -
      bulloughDoddForce (Complex.log (solRatio σ (u + ((√3 * x : ℝ) : ℂ)))) = 0 := by
  have hz : u + (√3 : ℂ) * (x : ℂ) = u + ((√3 * x : ℝ) : ℂ) := by push_cast; rfl
  rw [show (fun y : ℝ ↦ Complex.log (solRatio σ (u + ((√3 * y : ℝ) : ℂ)))) =
      fun y : ℝ ↦ Complex.log (solRatio σ (u + (√3 : ℂ) * (y : ℂ))) by ext y; push_cast; rfl,
    second_deriv_log_solRatio_affine hσ _ _ (hz.symm ▸ hslit), hz,
    bulloughDoddForce_log_solRatio (Complex.mem_slitPlane_iff_arg.mp hslit).2,
    show (√3 : ℂ) ^ 2 = 3 by norm_cast; exact Real.sq_sqrt (by norm_num)]; ring

/-- Static bright Type-I soliton `phiOneStaticPlus · u` solves `\phi'' - V_{\mathrm{BD}}'(\phi) =
0` away from the logarithmic branch cut. -/
theorem phiOneStaticPlus_bulloughDodd_ode {u : ℂ} {x : ℝ}
    (hslit : phiOneRatioPlus (u + ((√3 * x : ℝ) : ℂ)) ∈ Complex.slitPlane) :
    deriv (deriv fun y : ℝ ↦ phiOneStaticPlus y u) x -
      bulloughDoddForce (phiOneStaticPlus x u) = 0 := by
  simpa [phiOneStaticPlus_def, solRatio_one] using
    static_ode_of_slit (σ := 1) (by norm_num) (by rwa [solRatio_one])

/-- Static dark Type-I soliton `phiOneStaticMinus · u` solves `\phi'' - V_{\mathrm{BD}}'(\phi) =
0` away from the logarithmic branch cut. -/
theorem phiOneStaticMinus_bulloughDodd_ode {u : ℂ} {x : ℝ}
    (hslit : phiOneRatioMinus (u + ((√3 * x : ℝ) : ℂ)) ∈ Complex.slitPlane) :
    deriv (deriv fun y : ℝ ↦ phiOneStaticMinus y u) x -
      bulloughDoddForce (phiOneStaticMinus x u) = 0 := by
  simpa [phiOneStaticMinus_def, solRatio_neg_one] using
    static_ode_of_slit (σ := -1) (by norm_num) (by rwa [solRatio_neg_one])

private lemma neg_solRatio_mem_slitPlane_of_im_mem_Ioo {σ z : ℂ} (hσ : σ ^ 2 = 1)
    (hz : z.im ∈ Ioo 0 Real.pi) : -solRatio σ z ∈ Complex.slitPlane := by
  by_cases hx : z.re = 0
  · obtain ⟨hre, him⟩ := cosh_re_im z
    have hcosh : Complex.cosh z = (Real.cos z.im : ℂ) := Complex.ext
      (by rw [ofReal_re]; simpa [hx] using hre) (by rw [ofReal_im]; simpa [hx] using him)
    have hcos := abs_lt.mp (abs_cos_lt_one_of_mem_Ioo hz)
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    rcases sq_eq_one_iff.mp hσ with rfl | rfl
    · rw [show -solRatio 1 z = ((-(Real.cos z.im + 2) / (Real.cos z.im - 1) : ℝ) : ℂ) by
        rw [solRatio, hcosh]; push_cast; ring, ofReal_re]
      exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · rw [show -solRatio (-1) z = ((-(Real.cos z.im - 2) / (Real.cos z.im + 1) : ℝ) : ℂ) by
        rw [solRatio, hcosh]; push_cast; ring, ofReal_re]
      exact div_pos (by linarith) (by linarith)
  · refine Complex.mem_slitPlane_iff.mpr (Or.inr (neg_im _ ▸ neg_ne_zero.mpr ?_))
    rcases sq_eq_one_iff.mp hσ with rfl | rfl
    · rw [solRatio_one]; exact phiOneRatioPlus_im_ne_zero hz hx
    · rw [solRatio_neg_one]; exact phiOneRatioMinus_im_ne_zero hz hx

private lemma isStaticFieldSolution_lift_of_im_mem_Ioo {σ u : ℂ} (hσ : σ ^ 2 = 1)
    (hu : u.im ∈ Ioo 0 Real.pi) : IsStaticFieldSolution bulloughDoddForce
      (fun x : ℝ ↦ Complex.log (-solRatio σ (u + ((√3 * x : ℝ) : ℂ))) + I * Real.pi) := by
  rw [isStaticFieldSolution_iff]
  have him : ∀ y : ℝ, (u + ((√3 * y : ℝ) : ℂ)).im ∈ Ioo 0 Real.pi := fun y ↦ by simpa using hu
  have harg : ∀ y : ℝ, HasDerivAt (fun r : ℝ ↦ u + ((√3 * r : ℝ) : ℂ)) (√3 : ℂ) y := fun y ↦ by
    simp_rw [ofReal_mul]
    exact ((((hasDerivAt_id y).ofReal_comp).const_mul (√3 : ℂ)).congr_deriv
      (mul_one _)).const_add u
  have hd₁ : deriv (fun y : ℝ ↦
      Complex.log (-solRatio σ (u + ((√3 * y : ℝ) : ℂ))) + I * Real.pi) =
      fun y : ℝ ↦ (√3 : ℂ) * oneSolitonLogDeriv σ (u + ((√3 * y : ℝ) : ℂ)) := funext fun y ↦ by
    have hsl := neg_solRatio_mem_slitPlane_of_im_mem_Ioo hσ (him y)
    obtain ⟨hnum, hden⟩ :=
      solRatio_num_den_ne_zero (neg_ne_zero.mp (Complex.mem_slitPlane_iff_arg.mp hsl).2)
    have hd_c := ((Complex.hasDerivAt_log hsl).comp (u + ((√3 * y : ℝ) : ℂ))
      (hasDerivAt_solRatio hden).fun_neg).add_const (I * Real.pi)
    refine (hasDerivAt_comp_complex (harg y) (hd_c.congr_deriv ?_)).deriv
    simp only [solRatio, oneSolitonLogDeriv_apply]; field_simp [hnum, hden]
  intro x
  have hne : solRatio σ (u + ((√3 * x : ℝ) : ℂ)) ≠ 0 := neg_ne_zero.mp
    (Complex.mem_slitPlane_iff_arg.mp (neg_solRatio_mem_slitPlane_of_im_mem_Ioo hσ (him x))).2
  obtain ⟨hnum, hden⟩ := solRatio_num_den_ne_zero hne
  rw [hd₁, ((hasDerivAt_comp_complex (harg x)
    (hasDerivAt_solDeriv1 hσ hnum hden)).const_mul (√3 : ℂ)).deriv, bulloughDoddForce_apply,
    exp_neg_two_mul, show Complex.exp (Complex.log (-solRatio σ (u + ((√3 * x : ℝ) : ℂ))) +
      I * Real.pi) = solRatio σ (u + ((√3 * x : ℝ) : ℂ)) by
      rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.mpr hne), mul_comm I,
        Complex.exp_pi_mul_I]; ring]
  have h3 : (√3 : ℂ) * (√3 : ℂ) = 3 := by norm_cast; rw [← sq, Real.sq_sqrt (by norm_num)]
  simp only [solDeriv2]; linear_combination (1 / 3 : ℂ) *
    (solRatio σ (u + ((√3 * x : ℝ) : ℂ)) - (solRatio σ (u + ((√3 * x : ℝ) : ℂ)))⁻¹ ^ 2) * h3

/-- Smooth branch-lifted bright Type-I static soliton satisfies `IsStaticFieldSolution`. -/
theorem isStaticFieldSolution_phiOneStaticPlus_lift {u : ℂ} (hu : u.im ∈ Ioo 0 Real.pi) :
    IsStaticFieldSolution bulloughDoddForce
      (fun x : ℝ ↦ Complex.log (-phiOneRatioPlus (u + ((√3 * x : ℝ) : ℂ))) + I * Real.pi) := by
  simpa [solRatio_one] using isStaticFieldSolution_lift_of_im_mem_Ioo (σ := 1) (by norm_num) hu

/-- Smooth branch-lifted dark Type-I static soliton satisfies `IsStaticFieldSolution`. -/
theorem isStaticFieldSolution_phiOneStaticMinus_lift {u : ℂ} (hu : u.im ∈ Ioo 0 Real.pi) :
    IsStaticFieldSolution bulloughDoddForce
      (fun x : ℝ ↦
        Complex.log (-phiOneRatioMinus (u + ((√3 * x : ℝ) : ℂ))) + I * Real.pi) := by
  simpa [solRatio_neg_one] using
    isStaticFieldSolution_lift_of_im_mem_Ioo (σ := -1) (by norm_num) hu

/-! ### Peakon poles, real-valued regimes, `\mathcal{PT}` symmetry, static limits, and boosts -/

/-- `\cosh(\beta + \sqrt{k^2 - 3}\,t + k x) - 1 = 0 \iff x = brightOnePeakonPole β k t`. -/
theorem cosh_phiOneArg_sub_one_eq_zero_iff {β k t x : ℝ} (hk : k ≠ 0) :
    Real.cosh (β + √(k ^ 2 - 3) * t + k * x) - 1 = 0 ↔ x = brightOnePeakonPole β k t := by
  rw [sub_eq_zero, brightOnePeakonPole_apply]
  refine ⟨fun hc ↦ ?_, fun hx ↦ ?_⟩
  · have h0 := abs_eq_zero.mp (by rw [← Real.arcosh_cosh_eq_abs, hc, Real.arcosh_one])
    rw [eq_div_iff hk]; linarith
  · rw [show β + √(k ^ 2 - 3) * t + k * x = 0 by
      have := (eq_div_iff hk).mp hx; linarith, Real.cosh_zero]

/-- `\cosh(\beta + \sqrt{k^2 - 3}\,t + k x) - 2 = 0` iff `x` is a dark double-peakon pole. -/
theorem cosh_phiOneArg_sub_two_eq_zero_iff {β k t x : ℝ} (hk : k ≠ 0) :
    Real.cosh (β + √(k ^ 2 - 3) * t + k * x) - 2 = 0 ↔
      x = darkDoublePeakonPolePlus β k t ∨ x = darkDoublePeakonPoleMinus β k t := by
  rw [sub_eq_zero, darkDoublePeakonPolePlus_apply, darkDoublePeakonPoleMinus_apply]
  set w : ℝ := β + √(k ^ 2 - 3) * t + k * x
  rw [show (Real.cosh w = 2 ↔ w = -Real.arcosh 2 ∨ w = Real.arcosh 2) from
    ⟨fun hc ↦ Or.symm (abs_eq Real.arcosh_two_pos.le |>.mp
        (by rw [← Real.arcosh_cosh_eq_abs, hc])),
      by rintro (h | h) <;> rw [h] <;> [rw [Real.cosh_neg]; skip] <;>
          exact Real.cosh_arcosh (by norm_num)⟩]
  refine or_congr ?_ ?_ <;>
    (rw [eq_div_iff hk]; constructor <;> intro h <;> dsimp [w] at h ⊢ <;> linarith)

/-- Midpoint relation `(x_-(t) + x_+(t)) / 2 = x_0(t)` for the dark double-peakon poles. -/
theorem darkDoublePeakonPole_midpoint (β k t : ℝ) :
    (darkDoublePeakonPoleMinus β k t + darkDoublePeakonPolePlus β k t) / 2 =
      brightOnePeakonPole β k t := by
  rw [darkDoublePeakonPoleMinus_apply, darkDoublePeakonPolePlus_apply, brightOnePeakonPole_apply]
  ring

/-- For real `\beta`, `k \neq 0`, and `x \neq x_0(t)`, `phiOnePlus β k x t` is real-valued. -/
theorem phiOnePlus_ofReal_im_eq_zero {β k x t : ℝ} (hk : k ≠ 0)
    (hx : x ≠ brightOnePeakonPole β k t) : (phiOnePlus (β : ℂ) k x t).im = 0 := by
  set w : ℝ := β + √(k ^ 2 - 3) * t + k * x
  have hw : 0 < Real.cosh w - 1 := lt_of_le_of_ne (sub_nonneg.mpr (Real.one_le_cosh w))
    (Ne.symm ((cosh_phiOneArg_sub_one_eq_zero_iff hk).not.mpr hx))
  have hr : 0 < (Real.cosh w + 2) / (Real.cosh w - 1) :=
    div_pos (by linarith [Real.one_le_cosh w]) hw
  rw [phiOnePlus_apply, show phiOneArg (β : ℂ) k x t = (w : ℂ) by
      rw [phiOneArg_apply]; dsimp only [w]; push_cast; ring,
    show phiOneRatioPlus (w : ℂ) = (((Real.cosh w + 2) / (Real.cosh w - 1) : ℝ) : ℂ) by
      rw [phiOneRatioPlus_apply, ← Complex.ofReal_cosh]; push_cast; rfl,
    ← Complex.ofReal_log hr.le, ofReal_im]

private lemma phiOneMinus_ofReal_im_eq_zero_of_arcosh_lt_abs {β k x t : ℝ}
    (hw_abs : Real.arcosh 2 < |β + √(k ^ 2 - 3) * t + k * x|) :
    (phiOneMinus (β : ℂ) k x t).im = 0 := by
  set w : ℝ := β + √(k ^ 2 - 3) * t + k * x
  have hc : 2 < Real.cosh w := by
    have hm := Real.strictMonoOn_cosh_Ici Real.arcosh_two_pos.le (abs_nonneg w) hw_abs
    rwa [Real.cosh_arcosh (by norm_num), Real.cosh_abs] at hm
  have hr : 0 < (Real.cosh w - 2) / (Real.cosh w + 1) := div_pos (by linarith) (by linarith)
  rw [phiOneMinus_apply, show phiOneArg (β : ℂ) k x t = (w : ℂ) by
      rw [phiOneArg_apply]; dsimp only [w]; push_cast; ring,
    show phiOneRatioMinus (w : ℂ) = (((Real.cosh w - 2) / (Real.cosh w + 1) : ℝ) : ℂ) by
      rw [phiOneRatioMinus_apply, ← Complex.ofReal_cosh]; push_cast; rfl,
    ← Complex.ofReal_log hr.le, ofReal_im]

/-- For real `\beta`, `0 < k`, and `x < x_+(t)` or `x > x_-(t)`, `phiOneMinus \beta k x t` is
real-valued. -/
theorem phiOneMinus_ofReal_im_eq_zero {β k x t : ℝ} (hk : 0 < k)
    (hx : x < darkDoublePeakonPolePlus β k t ∨ darkDoublePeakonPoleMinus β k t < x) :
    (phiOneMinus (β : ℂ) k x t).im = 0 := by
  refine phiOneMinus_ofReal_im_eq_zero_of_arcosh_lt_abs (hx.elim
    (fun hlt ↦ lt_abs.mpr (Or.inr (by
      have h := (lt_div_iff₀ hk).mp (darkDoublePeakonPolePlus_apply β k t ▸ hlt)
      linarith)))
    (fun hgt ↦ lt_abs.mpr (Or.inl (by
      have h := (div_lt_iff₀ hk).mp (darkDoublePeakonPoleMinus_apply β k t ▸ hgt)
      linarith))))

/-- For real `\beta`, `k < 0`, and `x < x_-(t)` or `x > x_+(t)` (the outer interval for negative
`k`, where `x_-(t) < x_+(t)`), `phiOneMinus \beta k x t` is real-valued. -/
theorem phiOneMinus_ofReal_im_eq_zero_of_neg {β k x t : ℝ} (hk : k < 0)
    (hx : x < darkDoublePeakonPoleMinus β k t ∨ darkDoublePeakonPolePlus β k t < x) :
    (phiOneMinus (β : ℂ) k x t).im = 0 := by
  refine phiOneMinus_ofReal_im_eq_zero_of_arcosh_lt_abs (hx.elim
    (fun hlt ↦ lt_abs.mpr (Or.inl (by
      have h := mul_lt_mul_of_neg_left hlt hk
      rw [darkDoublePeakonPoleMinus_apply, mul_div_cancel₀ _ hk.ne] at h
      linarith)))
    (fun hgt ↦ lt_abs.mpr (Or.inr (by
      have h := mul_lt_mul_of_neg_left hgt hk
      rw [darkDoublePeakonPolePlus_apply, mul_div_cancel₀ _ hk.ne] at h
      linarith))))

/-- For real `\beta`, `k \neq 0` (covering both `k > \sqrt{3}` and `k < -\sqrt{3}`), and `x`
outside `[min x_+(t) x_-(t), max x_+(t) x_-(t)]`, `phiOneMinus \beta k x t` is real-valued. -/
theorem phiOneMinus_ofReal_im_eq_zero_of_ne_zero {β k x t : ℝ} (hk : k ≠ 0)
    (hx : x < min (darkDoublePeakonPolePlus β k t) (darkDoublePeakonPoleMinus β k t) ∨
      max (darkDoublePeakonPolePlus β k t) (darkDoublePeakonPoleMinus β k t) < x) :
    (phiOneMinus (β : ℂ) k x t).im = 0 := by
  rcases lt_or_gt_of_ne hk with hk_neg | hk_pos
  · refine phiOneMinus_ofReal_im_eq_zero_of_neg hk_neg ?_
    rcases hx with hlt | hgt
    · exact Or.inl (lt_of_lt_of_le hlt (min_le_right _ _))
    · exact Or.inr (lt_of_le_of_lt (le_max_left _ _) hgt)
  · refine phiOneMinus_ofReal_im_eq_zero hk_pos ?_
    rcases hx with hlt | hgt
    · exact Or.inl (lt_of_lt_of_le hlt (min_le_left _ _))
    · exact Or.inr (lt_of_le_of_lt (le_max_right _ _) hgt)

private lemma solRatio_pt_conj (σ b₀ k x t : ℝ) :
    solRatio (σ : ℂ) (phiOneArg (I * (b₀ : ℂ)) k (-x) (-t)) =
      starRingEnd ℂ (solRatio (σ : ℂ) (phiOneArg (I * (b₀ : ℂ)) k x t)) := by
  rw [show phiOneArg (I * (b₀ : ℂ)) k (-x) (-t) =
      -starRingEnd ℂ (phiOneArg (I * (b₀ : ℂ)) k x t) by
      rw [phiOneArg_apply, phiOneArg_apply]
      simp only [map_add, map_mul, conj_I, conj_ofReal]; push_cast; ring,
    solRatio, Complex.cosh_neg, Complex.cosh_conj]
  simp only [solRatio, map_div₀, map_add, map_sub, map_mul, map_ofNat, conj_ofReal]

private lemma isPTSymmetric_exp_solRatio {σ : ℂ} (hσ : σ ^ 2 = 1) {b₀ : ℝ}
    (hb₀ : b₀ ∈ Ioo 0 Real.pi) (k : ℝ) :
    IsPTSymmetric (fun x t ↦ Complex.exp (Complex.log
      (solRatio σ (phiOneArg (I * (b₀ : ℂ)) k x t)))) :=
  (isPTSymmetric_iff _).mpr fun x t ↦ by
    have hne : ∀ y s, solRatio σ (phiOneArg (I * (b₀ : ℂ)) k y s) ≠ 0 := fun y s ↦ by
      have him : (phiOneArg (I * (b₀ : ℂ)) k y s).im ∈ Ioo 0 Real.pi := by
        simpa [phiOneArg_apply] using hb₀
      rcases sq_eq_one_iff.mp hσ with rfl | rfl
      · rw [solRatio_one]; exact phiOneRatioPlus_ne_zero_of_im_mem_Ioo him
      · rw [solRatio_neg_one]; exact phiOneRatioMinus_ne_zero_of_im_mem_Ioo him
    rw [ptTransform_apply, Complex.exp_log (hne _ _), Complex.exp_log (hne _ _)]
    rcases sq_eq_one_iff.mp hσ with rfl | rfl
    · simpa using congr_arg (starRingEnd ℂ) (solRatio_pt_conj 1 b₀ k x t)
    · simpa using congr_arg (starRingEnd ℂ) (solRatio_pt_conj (-1) b₀ k x t)

/-- Global `\mathcal{PT}` symmetry of `e^{\varphi_I^+(x, t)}` (`0 < b_0 < \pi`). -/
theorem isPTSymmetric_exp_phiOnePlus {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo 0 Real.pi) (k : ℝ) :
    IsPTSymmetric (fun x t ↦ Complex.exp (phiOnePlus (I * (b₀ : ℂ)) k x t)) := by
  simpa [phiOnePlus_def, solRatio_one] using
    isPTSymmetric_exp_solRatio (σ := 1) (by norm_num) hb₀ k

/-- Global `\mathcal{PT}` symmetry of `e^{\varphi_I^-(x, t)}` (`0 < b_0 < \pi`). -/
theorem isPTSymmetric_exp_phiOneMinus {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo 0 Real.pi) (k : ℝ) :
    IsPTSymmetric (fun x t ↦ Complex.exp (phiOneMinus (I * (b₀ : ℂ)) k x t)) := by
  simpa [phiOneMinus_def, solRatio_neg_one] using
    isPTSymmetric_exp_solRatio (σ := -1) (by norm_num) hb₀ k

private lemma ptTransform_solRatio_eq {σ b₀ k x t : ℝ}
    (hslit : solRatio (σ : ℂ) (phiOneArg (I * (b₀ : ℂ)) k x t) ∈ Complex.slitPlane) :
    ptTransform (fun y s ↦ Complex.log (solRatio (σ : ℂ) (phiOneArg (I * (b₀ : ℂ)) k y s))) x t =
      Complex.log (solRatio (σ : ℂ) (phiOneArg (I * (b₀ : ℂ)) k x t)) := by
  rw [ptTransform_apply, solRatio_pt_conj σ b₀ k x t,
    Complex.log_conj _ (Complex.mem_slitPlane_iff_arg.mp hslit).1, conj_conj]

/-- Pointwise `\mathcal{PT}` invariance of `phiOnePlus (I * b₀) k` off the branch cut. -/
theorem ptTransform_phiOnePlus_eq {b₀ k x t : ℝ} (hb₀ : b₀ ∈ Ioo 0 Real.pi)
    (hre : √(k ^ 2 - 3) * t + k * x ≠ 0) :
    ptTransform (phiOnePlus (I * (b₀ : ℂ)) k) x t = phiOnePlus (I * (b₀ : ℂ)) k x t := by
  simpa [phiOnePlus_def, solRatio_one] using ptTransform_solRatio_eq (σ := 1) (by
    rw [ofReal_one, solRatio_one]; exact phiOneRatioPlus_mem_slitPlane
      (by simpa [phiOneArg_apply] using hb₀) (by simpa [phiOneArg_apply] using hre))

/-- Pointwise `\mathcal{PT}` invariance of `phiOneMinus (I * b₀) k` off the branch cut. -/
theorem ptTransform_phiOneMinus_eq {b₀ k x t : ℝ} (hb₀ : b₀ ∈ Ioo 0 Real.pi)
    (hre : √(k ^ 2 - 3) * t + k * x ≠ 0) :
    ptTransform (phiOneMinus (I * (b₀ : ℂ)) k) x t = phiOneMinus (I * (b₀ : ℂ)) k x t := by
  simpa [phiOneMinus_def, solRatio_neg_one] using ptTransform_solRatio_eq (σ := -1) (by
    rw [ofReal_neg, ofReal_one, solRatio_neg_one]; exact phiOneRatioMinus_mem_slitPlane
      (by simpa [phiOneArg_apply] using hb₀) (by simpa [phiOneArg_apply] using hre))

/-- At `k_s = \sqrt{3}`, `phiOnePlus u √3 x t` reduces identically to `phiOneStaticPlus x u`. -/
theorem phiOnePlus_at_sqrt_three (u : ℂ) (x t : ℝ) :
    phiOnePlus u √3 x t = phiOneStaticPlus x u := by
  simp [phiOnePlus_apply, phiOneStaticPlus_apply, phiOneArg_apply]

/-- At `k_s = \sqrt{3}`, `phiOneMinus u √3 x t` reduces identically to `phiOneStaticMinus x u`. -/
theorem phiOneMinus_at_sqrt_three (u : ℂ) (x t : ℝ) :
    phiOneMinus u √3 x t = phiOneStaticMinus x u := by
  simp [phiOneMinus_apply, phiOneStaticMinus_apply, phiOneArg_apply]

private lemma tendsto_solRatio_static {σ u : ℂ} {x t : ℝ}
    (hslit : solRatio σ (u + ((√3 * x : ℝ) : ℂ)) ∈ Complex.slitPlane) :
    Tendsto (fun p : ℝ × ℂ ↦ Complex.log (solRatio σ (phiOneArg p.2 p.1 x t)))
      (𝓝[Ici √3 ×ˢ univ] (√3, u))
      (𝓝 (Complex.log (solRatio σ (u + ((√3 * x : ℝ) : ℂ))))) := by
  have harg_cont : Continuous (fun p : ℝ × ℂ ↦ phiOneArg p.2 p.1 x t) := by
    simp_rw [phiOneArg_apply]; fun_prop
  have harg_pt : phiOneArg u √3 x t = u + ((√3 * x : ℝ) : ℂ) := by simp [phiOneArg_apply]
  have hden := (solRatio_num_den_ne_zero (Complex.mem_slitPlane_iff_arg.mp hslit).2).2
  exact tendsto_nhdsWithin_of_tendsto_nhds (((Complex.hasDerivAt_log hslit).continuousAt.comp
    (hasDerivAt_solRatio hden).continuousAt |>.tendsto).comp
    (harg_pt ▸ harg_cont.continuousAt.tendsto))

/-- Static limit `\varphi_I^+(x, t) \to \phi_I^+(x, u)` as `(k, \beta) \to (\sqrt{3}, u)`. -/
theorem tendsto_phiOnePlus_static {u : ℂ} {x t : ℝ}
    (hslit : phiOneRatioPlus (u + ((√3 * x : ℝ) : ℂ)) ∈ Complex.slitPlane) :
    Tendsto (fun p : ℝ × ℂ ↦ phiOnePlus p.2 p.1 x t)
      (𝓝[Ici √3 ×ˢ univ] (√3, u)) (𝓝 (phiOneStaticPlus x u)) := by
  have h := tendsto_solRatio_static (σ := 1) (t := t) (by rwa [solRatio_one])
  simp_rw [solRatio_one, ← phiOnePlus_apply, ← phiOneStaticPlus_apply] at h; exact h

/-- Static limit `\varphi_I^-(x, t) \to \phi_I^-(x, u)` as `(k, \beta) \to (\sqrt{3}, u)`. -/
theorem tendsto_phiOneMinus_static {u : ℂ} {x t : ℝ}
    (hslit : phiOneRatioMinus (u + ((√3 * x : ℝ) : ℂ)) ∈ Complex.slitPlane) :
    Tendsto (fun p : ℝ × ℂ ↦ phiOneMinus p.2 p.1 x t)
      (𝓝[Ici √3 ×ˢ univ] (√3, u)) (𝓝 (phiOneStaticMinus x u)) := by
  have h := tendsto_solRatio_static (σ := -1) (t := t) (by rwa [solRatio_neg_one])
  simp_rw [solRatio_neg_one, ← phiOneMinus_apply, ← phiOneStaticMinus_apply] at h; exact h

private lemma boost_arg_eq_phiOneArg {k : ℝ} (hk : √3 < k) (u : ℂ) (x t : ℝ) :
    u + ((√3 * ((x - (-√(k ^ 2 - 3) / k) * t) / √(1 - (-√(k ^ 2 - 3) / k) ^ 2)) : ℝ) : ℂ) =
      phiOneArg u k x t := by
  have hk_pos : 0 < k := (Real.sqrt_pos.mpr (by norm_num)).trans hk
  have hk_ne : k ≠ 0 := hk_pos.ne'
  have hk_sq : 3 < k ^ 2 := by
    have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have h1v : 1 - (-√(k ^ 2 - 3) / k) ^ 2 = 3 / k ^ 2 := by
    rw [div_pow, neg_sq, Real.sq_sqrt (by linarith)]; field_simp [hk_ne]; ring
  rw [show √(1 - (-√(k ^ 2 - 3) / k) ^ 2) = √3 / k by
    rw [h1v, Real.sqrt_div (by norm_num), Real.sqrt_sq hk_pos.le], phiOneArg_apply]
  congr 1; norm_cast; have h3 : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hk_ne, h3]; ring

/-- Lorentz boost of `phiOneStaticPlus · u` with `v = -\sqrt{k^2 - 3}/k` (`\sqrt{3} < k`). -/
theorem lorentzBoost_phiOneStaticPlus {k : ℝ} (hk : √3 < k) (u : ℂ) (x t : ℝ) :
    lorentzBoost (fun y ↦ phiOneStaticPlus y u) (-√(k ^ 2 - 3) / k) x t = phiOnePlus u k x t := by
  rw [lorentzBoost_apply, phiOneStaticPlus_apply, phiOnePlus_apply, boost_arg_eq_phiOneArg hk]

/-- Lorentz boost of `phiOneStaticMinus · u` with `v = -\sqrt{k^2 - 3}/k` (`\sqrt{3} < k`). -/
theorem lorentzBoost_phiOneStaticMinus {k : ℝ} (hk : √3 < k) (u : ℂ) (x t : ℝ) :
    lorentzBoost (fun y ↦ phiOneStaticMinus y u) (-√(k ^ 2 - 3) / k) x t =
      phiOneMinus u k x t := by
  rw [lorentzBoost_apply, phiOneStaticMinus_apply, phiOneMinus_apply, boost_arg_eq_phiOneArg hk]

private lemma boost_arg_neg_eq_neg_phiOneArg {k : ℝ} (hk : k < -√3) (u : ℂ) (x t : ℝ) :
    -u + ((√3 * ((x - (-√(k ^ 2 - 3) / k) * t) / √(1 - (-√(k ^ 2 - 3) / k) ^ 2)) : ℝ) : ℂ) =
      -phiOneArg u k x t := by
  have hpos := boost_arg_eq_phiOneArg (k := -k) (by linarith) (-u) x (-t)
  rw [← show (-√((-k) ^ 2 - 3) / (-k)) * (-t) = (-√(k ^ 2 - 3) / k) * t by rw [neg_sq]; ring,
    ← show (-√((-k) ^ 2 - 3) / (-k)) ^ 2 = (-√(k ^ 2 - 3) / k) ^ 2 by rw [neg_sq]; ring,
    hpos, phiOneArg_apply, phiOneArg_apply, neg_sq]; push_cast; ring

/-- Lorentz boost of `phiOneStaticPlus · (-u)` for `k < -\sqrt{3}` recovers `phiOnePlus u k`. -/
theorem lorentzBoost_phiOneStaticPlus_neg {k : ℝ} (hk : k < -√3) (u : ℂ) (x t : ℝ) :
    lorentzBoost (fun y ↦ phiOneStaticPlus y (-u)) (-√(k ^ 2 - 3) / k) x t =
      phiOnePlus u k x t := by
  rw [lorentzBoost_apply, phiOneStaticPlus_apply, phiOnePlus_apply,
    boost_arg_neg_eq_neg_phiOneArg hk, phiOneRatioPlus_apply, phiOneRatioPlus_apply,
    Complex.cosh_neg]

/-- Lorentz boost of `phiOneStaticMinus · (-u)` for `k < -\sqrt{3}` recovers `phiOneMinus u k`. -/
theorem lorentzBoost_phiOneStaticMinus_neg {k : ℝ} (hk : k < -√3) (u : ℂ) (x t : ℝ) :
    lorentzBoost (fun y ↦ phiOneStaticMinus y (-u)) (-√(k ^ 2 - 3) / k) x t =
      phiOneMinus u k x t := by
  rw [lorentzBoost_apply, phiOneStaticMinus_apply, phiOneMinus_apply,
    boost_arg_neg_eq_neg_phiOneArg hk, phiOneRatioMinus_apply, phiOneRatioMinus_apply,
    Complex.cosh_neg]

/-! ### Section 3.3: Sturm–Liouville stability potentials and zero modes -/

/-- Substituting `phiOneStaticPlus · β` into `sturmLiouvillePotential` yields `V^+(x)`. -/
theorem sturmLiouvillePotential_phiOneStaticPlus {β : ℂ} {x : ℝ}
    (hc1 : Complex.cosh (β + ((√3 * x : ℝ) : ℂ)) - 1 ≠ 0)
    (hc2 : Complex.cosh (β + ((√3 * x : ℝ) : ℂ)) + 2 ≠ 0) :
    sturmLiouvillePotential (fun y ↦ phiOneStaticPlus y β) x = zeroModePotentialPlus β x := by
  set z : ℂ := β + ((√3 * x : ℝ) : ℂ)
  have hz : β + ((√3 * x : ℝ) : ℂ) = z := rfl
  have hsq : 8 * Complex.sinh (z / 2) ^ 4 = 2 * (Complex.cosh z - 1) ^ 2 := by
    have h := Complex.cosh_two_mul (z / 2); rw [show 2 * (z / 2) = z by ring] at h
    have h2 : Complex.cosh z - 1 = 2 * Complex.sinh (z / 2) ^ 2 := by
      linear_combination h + Complex.cosh_sq_sub_sinh_sq (z / 2)
    rw [h2]; ring
  have h1c : 1 - Complex.cosh z ≠ 0 := fun h ↦ hc1 (by linear_combination -h)
  have h2c : 2 + Complex.cosh z ≠ 0 := by rwa [add_comm]
  rw [sturmLiouvillePotential_apply, phiOneStaticPlus_apply, exp_neg_two_mul,
    Complex.exp_log (by rw [phiOneRatioPlus_apply]; exact div_ne_zero hc2 hc1),
    zeroModePotentialPlus_apply, phiOneRatioPlus_apply, hz, inv_div, div_pow, hsq]
  field_simp [hc1, hc2, h1c, h2c]; ring

/-- Substituting `phiOneStaticMinus · β` into `sturmLiouvillePotential` yields `V^-(x)`. -/
theorem sturmLiouvillePotential_phiOneStaticMinus {β : ℂ} {x : ℝ}
    (hc1 : Complex.cosh (β + ((√3 * x : ℝ) : ℂ)) + 1 ≠ 0)
    (hc2 : Complex.cosh (β + ((√3 * x : ℝ) : ℂ)) - 2 ≠ 0) :
    sturmLiouvillePotential (fun y ↦ phiOneStaticMinus y β) x = zeroModePotentialMinus β x := by
  set z : ℂ := β + ((√3 * x : ℝ) : ℂ)
  have hz : β + ((√3 * x : ℝ) : ℂ) = z := rfl
  have hsq : 8 * Complex.cosh (z / 2) ^ 4 = 2 * (Complex.cosh z + 1) ^ 2 := by
    have h := Complex.cosh_two_mul (z / 2); rw [show 2 * (z / 2) = z by ring] at h
    have h2 : Complex.cosh z + 1 = 2 * Complex.cosh (z / 2) ^ 2 := by
      linear_combination h - Complex.cosh_sq_sub_sinh_sq (z / 2)
    rw [h2]; ring
  have h1c : 1 + Complex.cosh z ≠ 0 := by rwa [add_comm]
  have h2c : 2 - Complex.cosh z ≠ 0 := fun h ↦ hc2 (by linear_combination -h)
  rw [sturmLiouvillePotential_apply, phiOneStaticMinus_apply, exp_neg_two_mul,
    Complex.exp_log (by rw [phiOneRatioMinus_apply]; exact div_ne_zero hc2 hc1),
    zeroModePotentialMinus_apply, phiOneRatioMinus_apply, hz, inv_div, div_pow, hsq]
  field_simp [hc1, hc2, h1c, h2c]; ring

private lemma zeroModePlus_eq_solDeriv1 {β : ℂ} {x : ℝ}
    (hc1 : Complex.cosh (β + ((√3 * x : ℝ) : ℂ)) - 1 ≠ 0)
    (hc2 : Complex.cosh (β + ((√3 * x : ℝ) : ℂ)) + 2 ≠ 0) :
    zeroModePlus β x = oneSolitonLogDeriv 1 (β + ((√3 * x : ℝ) : ℂ)) := by
  set z : ℂ := β + ((√3 * x : ℝ) : ℂ)
  have hz : β + ((√3 * x : ℝ) : ℂ) = z := rfl
  have h2 : Complex.cosh z - 1 = 2 * Complex.sinh (z / 2) ^ 2 := by
    have h := Complex.cosh_two_mul (z / 2); rw [show 2 * (z / 2) = z by ring] at h
    linear_combination h + Complex.cosh_sq_sub_sinh_sq (z / 2)
  have hsh : Complex.sinh (z / 2) ≠ 0 := fun h0 ↦ hc1 (by rw [h2, h0, sq, zero_mul, mul_zero])
  have h2c : 2 + Complex.cosh z ≠ 0 := by rwa [add_comm]
  have hsin : Complex.sinh z = 2 * Complex.sinh (z / 2) * Complex.cosh (z / 2) := by
    conv_lhs => rw [show z = 2 * (z / 2) by ring, Complex.sinh_two_mul]
  rw [zeroModePlus_apply, oneSolitonLogDeriv_apply, hz, Complex.tanh_eq_sinh_div_cosh, inv_div,
    mul_one, hsin, h2]; field_simp [hsh, hc2, h2c]; ring

private lemma zeroModeMinus_eq_solDeriv1 {β : ℂ} {x : ℝ}
    (hc1 : Complex.cosh (β + ((√3 * x : ℝ) : ℂ)) + 1 ≠ 0)
    (hc2 : Complex.cosh (β + ((√3 * x : ℝ) : ℂ)) - 2 ≠ 0) :
    zeroModeMinus β x = oneSolitonLogDeriv (-1) (β + ((√3 * x : ℝ) : ℂ)) := by
  set z : ℂ := β + ((√3 * x : ℝ) : ℂ)
  have hz : β + ((√3 * x : ℝ) : ℂ) = z := rfl
  have h2 : Complex.cosh z + 1 = 2 * Complex.cosh (z / 2) ^ 2 := by
    have h := Complex.cosh_two_mul (z / 2); rw [show 2 * (z / 2) = z by ring] at h
    linear_combination h - Complex.cosh_sq_sub_sinh_sq (z / 2)
  have hch : Complex.cosh (z / 2) ≠ 0 := fun h0 ↦ hc1 (by rw [h2, h0, sq, zero_mul, mul_zero])
  have h2c : 2 - Complex.cosh z ≠ 0 := fun h ↦ hc2 (by linear_combination -h)
  have hsin : Complex.sinh z = 2 * Complex.sinh (z / 2) * Complex.cosh (z / 2) := by
    conv_lhs => rw [show z = 2 * (z / 2) by ring, Complex.sinh_two_mul]
  rw [zeroModeMinus_apply, oneSolitonLogDeriv_apply, hz, Complex.tanh_eq_sinh_div_cosh, hsin,
    show Complex.cosh z + 2 * (-1 : ℂ) = Complex.cosh z - 2 by ring,
    show Complex.cosh z - (-1 : ℂ) = 2 * Complex.cosh (z / 2) ^ 2 by
      linear_combination h2]; field_simp [hch, hc2, h2c]; ring

private lemma deriv_phiOneStaticPlus_add {β c : ℂ} {x : ℝ}
    (hslit : phiOneRatioPlus (β + ((√3 * x : ℝ) : ℂ)) ∈ Complex.slitPlane) :
    deriv (fun u : ℝ ↦ phiOneStaticPlus x (β + c * (u : ℂ))) 0 = c * zeroModePlus β x := by
  have hsl : solRatio 1 (β + ((√3 * x : ℝ) : ℂ)) ∈ Complex.slitPlane := by rwa [solRatio_one]
  obtain ⟨hnum, hc1⟩ := solRatio_num_den_ne_zero (Complex.mem_slitPlane_iff_arg.mp hsl).2
  have harg : HasDerivAt (fun u : ℝ ↦ (β + ((√3 * x : ℝ) : ℂ)) + c * (u : ℂ)) c 0 :=
    ((((hasDerivAt_id 0).ofReal_comp).const_mul c).congr_deriv (mul_one c)).const_add _
  rw [zeroModePlus_eq_solDeriv1 hc1 (fun h ↦ hnum (by linear_combination h)),
    show (fun u : ℝ ↦ phiOneStaticPlus x (β + c * (u : ℂ))) =
      fun u : ℝ ↦ Complex.log (solRatio 1 ((β + ((√3 * x : ℝ) : ℂ)) + c * (u : ℂ))) by
      ext u; simp only [phiOneStaticPlus_apply, solRatio_one]; congr 2; ring,
    (hasDerivAt_comp_complex harg (hasDerivAt_log_solRatio (by simpa using hsl))).deriv]; simp

private lemma deriv_phiOneStaticMinus_add {β c : ℂ} {x : ℝ}
    (hslit : phiOneRatioMinus (β + ((√3 * x : ℝ) : ℂ)) ∈ Complex.slitPlane) :
    deriv (fun u : ℝ ↦ phiOneStaticMinus x (β + c * (u : ℂ))) 0 = c * zeroModeMinus β x := by
  have hsl : solRatio (-1) (β + ((√3 * x : ℝ) : ℂ)) ∈ Complex.slitPlane := by
    rwa [solRatio_neg_one]
  obtain ⟨hnum, hden⟩ := solRatio_num_den_ne_zero (Complex.mem_slitPlane_iff_arg.mp hsl).2
  have harg : HasDerivAt (fun u : ℝ ↦ (β + ((√3 * x : ℝ) : ℂ)) + c * (u : ℂ)) c 0 :=
    ((((hasDerivAt_id 0).ofReal_comp).const_mul c).congr_deriv (mul_one c)).const_add _
  rw [zeroModeMinus_eq_solDeriv1 (fun h ↦ hden (by linear_combination h))
      (fun h ↦ hnum (by linear_combination h)),
    show (fun u : ℝ ↦ phiOneStaticMinus x (β + c * (u : ℂ))) =
      fun u : ℝ ↦ Complex.log (solRatio (-1) ((β + ((√3 * x : ℝ) : ℂ)) + c * (u : ℂ))) by
      ext u; simp only [phiOneStaticMinus_apply, solRatio_neg_one]; congr 2; ring,
    (hasDerivAt_comp_complex harg (hasDerivAt_log_solRatio (by simpa using hsl))).deriv]; simp

/-- Translational zero-mode derivative `\partial_u \phi_I^+(x + u/\sqrt{3}, \beta)|_{u=0}`. -/
theorem deriv_phiOneStaticPlus_translate {β : ℂ} {x : ℝ}
    (hslit : phiOneRatioPlus (β + ((√3 * x : ℝ) : ℂ)) ∈ Complex.slitPlane) :
    deriv (fun u : ℝ ↦ phiOneStaticPlus (x + u / √3) β) 0 = zeroModePlus β x := by
  have hsqrt3_ne : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [show (fun u : ℝ ↦ phiOneStaticPlus (x + u / √3) β) =
      fun u : ℝ ↦ phiOneStaticPlus x (β + 1 * (u : ℂ)) by
      ext u; simp only [phiOneStaticPlus_apply]; congr 2; push_cast
      field_simp [hsqrt3_ne]; ring, deriv_phiOneStaticPlus_add hslit, one_mul]

/-- Translational zero-mode derivative `\partial_u \phi_I^-(x + u/\sqrt{3}, \beta)|_{u=0}`. -/
theorem deriv_phiOneStaticMinus_translate {β : ℂ} {x : ℝ}
    (hslit : phiOneRatioMinus (β + ((√3 * x : ℝ) : ℂ)) ∈ Complex.slitPlane) :
    deriv (fun u : ℝ ↦ phiOneStaticMinus (x + u / √3) β) 0 = zeroModeMinus β x := by
  have hsqrt3_ne : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [show (fun u : ℝ ↦ phiOneStaticMinus (x + u / √3) β) =
      fun u : ℝ ↦ phiOneStaticMinus x (β + 1 * (u : ℂ)) by
      ext u; simp only [phiOneStaticMinus_apply]; congr 2; push_cast
      field_simp [hsqrt3_ne]; ring, deriv_phiOneStaticMinus_add hslit, one_mul]

/-- Imaginary modulus derivative `\partial_u \phi_I^+(x, \beta + i u)|_{u=0} = i\Phi_0^+(x)`. -/
theorem deriv_phiOneStaticPlus_imag {β : ℂ} {x : ℝ}
    (hslit : phiOneRatioPlus (β + ((√3 * x : ℝ) : ℂ)) ∈ Complex.slitPlane) :
    deriv (fun u : ℝ ↦ phiOneStaticPlus x (β + I * (u : ℂ))) 0 = I * zeroModePlus β x :=
  deriv_phiOneStaticPlus_add hslit

/-- Imaginary modulus derivative `\partial_u \phi_I^-(x, \beta + i u)|_{u=0} = i\Phi_0^-(x)`. -/
theorem deriv_phiOneStaticMinus_imag {β : ℂ} {x : ℝ}
    (hslit : phiOneRatioMinus (β + ((√3 * x : ℝ) : ℂ)) ∈ Complex.slitPlane) :
    deriv (fun u : ℝ ↦ phiOneStaticMinus x (β + I * (u : ℂ))) 0 = I * zeroModeMinus β x :=
  deriv_phiOneStaticMinus_add hslit

private lemma isSturmLiouvilleEigenmode_zeroMode_of_solDeriv1 {σ β : ℂ} (hσ : σ ^ 2 = 1)
    (hnum : ∀ y : ℝ, Complex.cosh (β + ((√3 * y : ℝ) : ℂ)) + 2 * σ ≠ 0)
    (hden : ∀ y : ℝ, Complex.cosh (β + ((√3 * y : ℝ) : ℂ)) - σ ≠ 0)
    (Φ : ℝ → ℂ) (V : ℝ → ℂ) (hΦ : Φ = fun y ↦ oneSolitonLogDeriv σ (β + ((√3 * y : ℝ) : ℂ)))
    (hV : ∀ x, V x = solRatio σ (β + ((√3 * x : ℝ) : ℂ)) +
      2 * (solRatio σ (β + ((√3 * x : ℝ) : ℂ)))⁻¹ ^ 2) :
    IsSturmLiouvilleEigenmode V 0 Φ := by
  have hd2 : ∀ z : ℂ, Complex.cosh z + 2 * σ ≠ 0 → Complex.cosh z - σ ≠ 0 →
      HasDerivAt (solDeriv2 σ)
        ((1 / 3 : ℂ) * (solRatio σ z + 2 * (solRatio σ z)⁻¹ ^ 2) * oneSolitonLogDeriv σ z) z := by
    intro z hn hd
    have hne : solRatio σ z ≠ 0 := div_ne_zero hn hd
    have hdR : HasDerivAt (solRatio σ) (solRatio σ z * oneSolitonLogDeriv σ z) z :=
      (hasDerivAt_solRatio hd).congr_deriv (by
        simp only [solRatio, oneSolitonLogDeriv_apply]
        rw [div_mul_div_comm, show (Complex.cosh z - σ) *
          ((Complex.cosh z + 2 * σ) * (Complex.cosh z - σ)) =
          (Complex.cosh z + 2 * σ) * (Complex.cosh z - σ) ^ 2 by ring, mul_div_mul_left _ _ hn])
    have hd_inv : HasDerivAt (fun w : ℂ ↦ (solRatio σ w)⁻¹ ^ 2)
        (-2 * (solRatio σ z)⁻¹ ^ 2 * oneSolitonLogDeriv σ z) z :=
      ((hdR.fun_inv hne).fun_pow 2).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [hne])
    exact ((hdR.fun_sub hd_inv).const_mul (1 / 3 : ℂ)).congr_deriv (by ring)
  rw [isSturmLiouvilleEigenmode_iff]; intro x
  have harg : ∀ y : ℝ, HasDerivAt (fun r : ℝ ↦ β + ((√3 * r : ℝ) : ℂ)) (√3 : ℂ) y := fun y ↦ by
    simp_rw [ofReal_mul]
    exact ((((hasDerivAt_id y).ofReal_comp).const_mul (√3 : ℂ)).congr_deriv
      (mul_one _)).const_add β
  have hd₁ : (deriv fun y : ℝ ↦ oneSolitonLogDeriv σ (β + ((√3 * y : ℝ) : ℂ))) =
      fun y : ℝ ↦ (√3 : ℂ) * solDeriv2 σ (β + ((√3 * y : ℝ) : ℂ)) := funext fun y ↦
    (hasDerivAt_comp_complex (harg y) (hasDerivAt_solDeriv1 hσ (hnum y) (hden y))).deriv
  rw [hΦ, hV x, zero_pow two_ne_zero, zero_mul, hd₁, ((hasDerivAt_comp_complex (harg x)
    (hd2 _ (hnum x) (hden x))).const_mul (√3 : ℂ)).deriv]
  have h3 : (√3 : ℂ) * (√3 : ℂ) = 3 := by norm_cast; rw [← sq, Real.sq_sqrt (by norm_num)]
  linear_combination -(1 / 3 : ℂ) *
    (solRatio σ (β + ((√3 * x : ℝ) : ℂ)) + 2 * (solRatio σ (β + ((√3 * x : ℝ) : ℂ)))⁻¹ ^ 2) *
    oneSolitonLogDeriv σ (β + ((√3 * x : ℝ) : ℂ)) * h3

private lemma isSturmLiouvilleEigenmode_zeroMode_aux {σ β : ℂ} (hσ : σ ^ 2 = 1)
    (hβ : β.im ∈ Ioo 0 Real.pi) (Φ V : ℝ → ℂ)
    (hΦ : Φ = fun y ↦ oneSolitonLogDeriv σ (β + ((√3 * y : ℝ) : ℂ)))
    (hV : ∀ x, V x = solRatio σ (β + ((√3 * x : ℝ) : ℂ)) +
      2 * (solRatio σ (β + ((√3 * x : ℝ) : ℂ)))⁻¹ ^ 2) :
    IsSturmLiouvilleEigenmode V 0 Φ := by
  have him : ∀ y : ℝ, (β + ((√3 * y : ℝ) : ℂ)).im ∈ Ioo 0 Real.pi := fun y ↦ by simpa using hβ
  refine isSturmLiouvilleEigenmode_zeroMode_of_solDeriv1 hσ ?_ ?_ Φ V hΦ hV
  · intro y; rcases sq_eq_one_iff.mp hσ with rfl | rfl
    · simpa using cosh_add_two_ne_zero_of_im_mem_Ioo (him y)
    · simpa [sub_eq_add_neg] using cosh_sub_two_ne_zero_of_im_mem_Ioo (him y)
  · intro y; rcases sq_eq_one_iff.mp hσ with rfl | rfl
    · simpa using cosh_sub_one_ne_zero_of_im_mem_Ioo (him y)
    · simpa [sub_eq_add_neg] using cosh_add_one_ne_zero_of_im_mem_Ioo (him y)

/-- For `\mathrm{Im}\,\beta \in (0, \pi)`, `zeroModePlus β` satisfies `-\Phi'' + V^+\Phi = 0`. -/
theorem isSturmLiouvilleEigenmode_zeroModePlus {β : ℂ} (hβ : β.im ∈ Ioo 0 Real.pi) :
    IsSturmLiouvilleEigenmode (zeroModePotentialPlus β) 0 (zeroModePlus β) := by
  have him : ∀ y : ℝ, (β + ((√3 * y : ℝ) : ℂ)).im ∈ Ioo 0 Real.pi := fun y ↦ by simpa using hβ
  refine isSturmLiouvilleEigenmode_zeroMode_aux (σ := 1) (by norm_num) hβ _ _
    (funext fun y ↦ zeroModePlus_eq_solDeriv1 (cosh_sub_one_ne_zero_of_im_mem_Ioo (him y))
      (cosh_add_two_ne_zero_of_im_mem_Ioo (him y))) fun x ↦ ?_
  rw [← sturmLiouvillePotential_phiOneStaticPlus (cosh_sub_one_ne_zero_of_im_mem_Ioo (him x))
    (cosh_add_two_ne_zero_of_im_mem_Ioo (him x)), sturmLiouvillePotential_apply,
    phiOneStaticPlus_apply, exp_neg_two_mul,
    Complex.exp_log (phiOneRatioPlus_ne_zero_of_im_mem_Ioo (him x)), ← solRatio_one]

/-- For `\mathrm{Im}\,\beta \in (0, \pi)`, `zeroModeMinus β` satisfies `-\Phi'' + V^-\Phi = 0`. -/
theorem isSturmLiouvilleEigenmode_zeroModeMinus {β : ℂ} (hβ : β.im ∈ Ioo 0 Real.pi) :
    IsSturmLiouvilleEigenmode (zeroModePotentialMinus β) 0 (zeroModeMinus β) := by
  have him : ∀ y : ℝ, (β + ((√3 * y : ℝ) : ℂ)).im ∈ Ioo 0 Real.pi := fun y ↦ by simpa using hβ
  refine isSturmLiouvilleEigenmode_zeroMode_aux (σ := -1) (by norm_num) hβ _ _
    (funext fun y ↦ zeroModeMinus_eq_solDeriv1 (cosh_add_one_ne_zero_of_im_mem_Ioo (him y))
      (cosh_sub_two_ne_zero_of_im_mem_Ioo (him y))) fun x ↦ ?_
  rw [← sturmLiouvillePotential_phiOneStaticMinus (cosh_add_one_ne_zero_of_im_mem_Ioo (him x))
    (cosh_sub_two_ne_zero_of_im_mem_Ioo (him x)), sturmLiouvillePotential_apply,
    phiOneStaticMinus_apply, exp_neg_two_mul,
    Complex.exp_log (phiOneRatioMinus_ne_zero_of_im_mem_Ioo (him x)), ← solRatio_neg_one]

end Papers.arxiv_2208_03199
