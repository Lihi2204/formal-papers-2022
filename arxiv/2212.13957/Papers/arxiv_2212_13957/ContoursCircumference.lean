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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2212_13957.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Probability.Distributions.Beta
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Integration Contours and Classical Cylinder Circumference

Formalization of Sections 3.3 and 3.4 of `arXiv:2212.13957v1`: the regularized integration
contours `Γ₂` and `\bar{Γ}₂`, the holomorphic square-root branch `sqrtMShGPot` on `cutSector`,
boundary limits across `(s, ∞)`, exact Beta/Gamma evaluation of the cut-leg integral, cancellation
of the large-`ρ` divergence on the anti-Stokes arches at `Ω = π / (2 * α + 2)`, and the
`w`-plane circumference identity.

## Main declarations

* `Papers.arxiv_2212_13957.cutSector`: the sector `|arg z| < π / (2 * α)` slit along `[s, ∞)`.
* `Papers.arxiv_2212_13957.sqrtMShGPot`, `sqrtMShGPotNeg`: holomorphic branches of `√p(z, s)`.
* `Papers.arxiv_2212_13957.cutLegIntegral`: the truncated real cut integral along `(s, ρ)`.
* `Papers.arxiv_2212_13957.barArchSum`, `barGamma2Integral`, `classicalMR`: regularized contour
  integrals on `\bar{Γ}₂(ρ)` converging to `odeImVolume α s`.
* `Papers.arxiv_2212_13957.wMapDiff`: the `w`-plane endpoint difference `w(A') - w(A)` along
  `Γ₂(ρ)`.

## Source correspondence

`main.tex` (`arXiv:2212.13957v1`), Section 3.3–3.4, equations
`\eqref{w:map}`, `\eqref{mR:definiton}`, `\eqref{eq:int}`, `\eqref{mR:z}`, and `\eqref{mR:reg}`,
and Figures `Gamma2.png` and `Gamma1.png`.

## Formalization Notes

Every holomorphic branch `f` of `√(z^(2α) - s^(2α))` on `cutSector α s` is purely imaginary on
`(0, s)`, so `f (conj z) = -conj (f z)` rather than `+conj (f z)`. Consequently, using
`sqrtMShGPot` on `\bar{Γ}₂` pairs with `sqrtMShGPotNeg = -sqrtMShGPot` on `Γ₂` (giving
`w(A') - w(A) > 0` in the upper half `w`-plane, with `\bar{w}` denoting the conjugate coordinate
evaluated at the conjugate endpoints).
-/

public section

open Complex Filter MeasureTheory Set intervalIntegral
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2212_13957

/-! ### Cut sector and holomorphic square-root branch -/

section CutBranch

/-- The cut sector `{ z ≠ 0 | |arg z| < π / (2 * α) ∧ z ∉ [s, ∞) }` in the `z`-plane. -/
def cutSector (α s : ℝ) : Set ℂ :=
  { z : ℂ | z ≠ 0 ∧ |z.arg| < Real.pi / (2 * α) ∧ ((s : ℂ) - z) ∈ Complex.slitPlane }

lemma cutSector_def (α s : ℝ) :
    cutSector α s =
      { z : ℂ | z ≠ 0 ∧ |z.arg| < Real.pi / (2 * α) ∧ ((s : ℂ) - z) ∈ Complex.slitPlane } := by
  rfl

lemma mem_cutSector_iff {α s : ℝ} {z : ℂ} :
    z ∈ cutSector α s ↔ z ≠ 0 ∧ |z.arg| < Real.pi / (2 * α) ∧ (z.re < s ∨ z.im ≠ 0) := by
  rw [cutSector_def, Set.mem_ofPred_eq, Complex.mem_slitPlane_iff]
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, zero_sub, sub_pos, neg_ne_zero]

private lemma arg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < z.arg := by
  refine lt_of_le_of_ne ?_ fun h ↦ by linarith [(Complex.arg_eq_zero_iff.mp h.symm).2]
  exact not_lt.mp fun h ↦ absurd (Complex.arg_neg_iff.mp h) (by linarith)

private lemma arg_ne_pi_of_slitPlane {w : ℂ} (hw : w ∈ Complex.slitPlane) : w.arg ≠ Real.pi := by
  intro hpi
  rcases Complex.mem_slitPlane_iff.mp hw with hr | hi
  · have : w.re ≤ 0 := by
      rw [← Complex.norm_mul_cos_arg w, hpi, Real.cos_pi]; nlinarith [norm_nonneg w]
    linarith
  · exact hi (Complex.arg_eq_pi_iff.mp hpi).2

private lemma ofReal_cpow_two_mul {s : ℝ} (hs : 0 ≤ s) (α : ℝ) :
    (s : ℂ) ^ (2 * (α : ℂ)) = ((s ^ (2 * α) : ℝ) : ℂ) := by
  rw [show 2 * (α : ℂ) = ((2 * α : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hs (2 * α)]

private lemma im_polar {ρ θ : ℝ} : ((ρ : ℂ) * Complex.exp (I * (θ : ℂ))).im = ρ * Real.sin θ := by
  rw [mul_comm I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [mul_im, ofReal_re, ofReal_im, add_im, I_re, I_im, mul_zero, mul_one,
    zero_mul, add_zero, zero_add]

private lemma arg_polar {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    ((ρ : ℂ) * Complex.exp (I * (θ : ℂ))).arg = θ := by
  rw [mul_comm I (θ : ℂ), Complex.exp_mul_I]; exact Complex.arg_mul_cos_add_sin_mul_I hρ hθ

private lemma norm_polar {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) :
    ‖(ρ : ℂ) * Complex.exp (I * (θ : ℂ))‖ = ρ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ, mul_comm I _,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma norm_I_mul_polar {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) :
    ‖I * (ρ : ℂ) * Complex.exp (I * (θ : ℂ))‖ = ρ := by
  rw [mul_assoc, norm_mul, Complex.norm_I, one_mul, norm_polar hρ θ]

private lemma re_pos_of_abs_arg_lt {α : ℝ} (hα : 1 ≤ α) {z : ℂ} (hz0 : z ≠ 0)
    (hzarg : |z.arg| < Real.pi / (2 * α)) : 0 < z.re := by
  have hlt : |z.arg| < Real.pi / 2 :=
    lt_of_lt_of_le hzarg (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith))
  rw [← Complex.norm_mul_cos_arg z]
  exact mul_pos (norm_pos_iff.mpr hz0) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hlt))

lemma cutSector_mem_slitPlane {α s : ℝ} (hα : 1 ≤ α) {z : ℂ} (hz : z ∈ cutSector α s) :
    z ∈ Complex.slitPlane := by
  rw [mem_cutSector_iff] at hz
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (re_pos_of_abs_arg_lt hα hz.1 hz.2.1))

lemma cutSector_conj {α s : ℝ} (hα : 1 ≤ α) {z : ℂ} (hz : z ∈ cutSector α s) :
    conj z ∈ cutSector α s := by
  have hslit := cutSector_mem_slitPlane hα hz
  rw [mem_cutSector_iff] at hz ⊢
  refine ⟨by simp [hz.1], ?_, by simpa using hz.2.2⟩
  rw [Complex.arg_conj, ite_eq_right_iff.mpr fun h ↦ absurd h (arg_ne_pi_of_slitPlane hslit),
    abs_neg]
  exact hz.2.1

lemma isOpen_cutSector {α s : ℝ} (hα : 1 ≤ α) : IsOpen (cutSector α s) := by
  have h1 : IsOpen ({ z : ℂ | z ≠ 0 ∧ |z.arg| < Real.pi / (2 * α) }) := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hslit := Complex.mem_slitPlane_iff.mpr (Or.inl (re_pos_of_abs_arg_lt hα hz.1 hz.2))
    filter_upwards [isOpen_ne.mem_nhds hz.1,
      (Complex.continuousAt_arg hslit).abs.eventually (isOpen_Iio.mem_nhds hz.2)] with w hw1 hw2
    exact ⟨hw1, hw2⟩
  have h2 : IsOpen { z : ℂ | ((s : ℂ) - z) ∈ Complex.slitPlane } :=
    Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
  have heq : cutSector α s =
      { z : ℂ | z ≠ 0 ∧ |z.arg| < Real.pi / (2 * α) } ∩
        { z : ℂ | ((s : ℂ) - z) ∈ Complex.slitPlane } := by
    ext z; simp [cutSector_def, and_assoc]
  rw [heq]; exact h1.inter h2

lemma polar_mem_cutSector {α s ρ θ : ℝ} (hα : 1 < α) (hρ : 0 < ρ)
    (hθ0 : θ ≠ 0) (hθ : |θ| < Real.pi / (2 * α)) :
    (ρ : ℂ) * Complex.exp (I * (θ : ℂ)) ∈ cutSector α s := by
  have hlt : |θ| < Real.pi / 2 :=
    lt_trans hθ (div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith))
  rcases abs_lt.mp hlt with ⟨h1, h2⟩
  have hIoo : θ ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin : Real.sin θ ≠ 0 := by
    rcases lt_or_gt_of_ne hθ0 with hneg | hpos
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg hIoo.1).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos hIoo.2).ne'
  rw [mem_cutSector_iff, arg_polar hρ (Set.Ioo_subset_Ioc_self hIoo), im_polar]
  exact ⟨mul_ne_zero (ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _), hθ,
    Or.inr (mul_ne_zero hρ.ne' hsin)⟩

lemma ofReal_add_I_mul_mem_cutSector {α s t δ : ℝ} (hα : 1 < α) (hs : 0 < s)
    (ht : s ≤ t) (hδ0 : 0 < δ) (hδ : δ < s * Real.tan (Real.pi / (2 * α))) :
    (t : ℂ) + I * (δ : ℂ) ∈ cutSector α s := by
  set z : ℂ := (t : ℂ) + I * (δ : ℂ)
  have htpos : 0 < t := lt_of_lt_of_le hs ht
  have hzre : z.re = t := by simp [z]
  have hzim : z.im = δ := by simp [z]
  have hzne : z ≠ 0 := fun hz0 ↦ by have := congrArg Complex.re hz0; simp [hzre] at this; linarith
  have hθ0_pos : 0 < Real.pi / (2 * α) := by positivity
  have hθ0_lt : Real.pi / (2 * α) < Real.pi / 2 := by gcongr; linarith
  have hcos_θ0 : 0 < Real.cos (Real.pi / (2 * α)) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ0_lt⟩
  have harg_pos : 0 < z.arg := arg_pos_of_im_pos (by linarith)
  have harg_half : z.arg < Real.pi / 2 :=
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith)))).2
  have htan : δ < t * Real.tan (Real.pi / (2 * α)) :=
    lt_of_lt_of_le hδ
      (mul_le_mul_of_nonneg_right ht (Real.tan_pos_of_pos_of_lt_pi_div_two hθ0_pos hθ0_lt).le)
  have hcos_lt : Real.cos (Real.pi / (2 * α)) < Real.cos z.arg := by
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
    have hnorm_sq : ‖z‖ ^ 2 = t ^ 2 + δ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hzre, hzim]; ring
    rw [show Real.cos z.arg = t / ‖z‖ by
      rw [← hzre, ← Complex.norm_mul_cos_arg z]; field_simp [hnorm_pos.ne'], lt_div_iff₀ hnorm_pos]
    rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, lt_div_iff₀ hcos_θ0] at htan
    have hsq : (δ * Real.cos (Real.pi / (2 * α))) ^ 2 <
        (t * Real.sin (Real.pi / (2 * α))) ^ 2 :=
      sq_lt_sq' (by nlinarith [Real.sin_pos_of_pos_of_lt_pi hθ0_pos (by linarith)]) htan
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / (2 * α))
    have hsq_lt : (‖z‖ * Real.cos (Real.pi / (2 * α))) ^ 2 < t ^ 2 := by
      rw [mul_pow, hnorm_sq]; nlinarith [sq_pos_of_pos hcos_θ0]
    nlinarith [mul_pos hnorm_pos hcos_θ0]
  have harg_lt : z.arg < Real.pi / (2 * α) := by
    by_contra hge; push Not at hge
    have hle := Real.strictAntiOn_cos.antitoneOn ⟨hθ0_pos.le, by linarith [Real.pi_pos]⟩
      ⟨harg_pos.le, by linarith [Real.pi_pos]⟩ hge
    linarith
  rw [mem_cutSector_iff, abs_of_pos harg_pos]
  exact ⟨hzne, harg_lt, Or.inr (by linarith)⟩

/-- The regularized difference quotient `(z^(2α) - s^(2α)) / (z - s)` extended holomorphically
at `z = s` by `2 * α * s^(2α - 1)`. -/
noncomputable def mShGPotQuot (α s : ℝ) (z : ℂ) : ℂ :=
  if z = (s : ℂ) then (2 * α : ℂ) * (s : ℂ) ^ ((2 * α - 1 : ℝ) : ℂ)
  else mShGPotential α s z / (z - (s : ℂ))

lemma mShGPotQuot_def (α s : ℝ) (z : ℂ) :
    mShGPotQuot α s z =
      if z = (s : ℂ) then (2 * α : ℂ) * (s : ℂ) ^ ((2 * α - 1 : ℝ) : ℂ)
      else mShGPotential α s z / (z - (s : ℂ)) := by
  rfl

@[simp]
lemma mShGPotQuot_at (α s : ℝ) :
    mShGPotQuot α s (s : ℂ) = (2 * α : ℂ) * (s : ℂ) ^ ((2 * α - 1 : ℝ) : ℂ) := by
  simp [mShGPotQuot_def]

lemma mShGPotQuot_of_ne {α s : ℝ} {z : ℂ} (hz : z ≠ (s : ℂ)) :
    mShGPotQuot α s z = mShGPotential α s z / (z - (s : ℂ)) := by
  simp [mShGPotQuot_def, hz]

lemma mShGPotQuot_mul_sub (α s : ℝ) (z : ℂ) :
    mShGPotQuot α s z * (z - (s : ℂ)) = mShGPotential α s z := by
  by_cases hz : z = (s : ℂ)
  · subst hz; simp [mShGPotential_def]
  · rw [mShGPotQuot_of_ne hz, div_mul_cancel₀ _ (sub_ne_zero.mpr hz)]

lemma mShGPotQuot_conj (α : ℝ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    mShGPotQuot α s (conj z) = conj (mShGPotQuot α s z) := by
  by_cases hzs : z = (s : ℂ)
  · subst hzs
    simp only [Complex.conj_ofReal, mShGPotQuot_at, map_mul, map_ofNat]
    rw [← Complex.ofReal_cpow hs (2 * α - 1), Complex.conj_ofReal]
  · have hzc : conj z ≠ (s : ℂ) := fun hc ↦ hzs (by simpa using congrArg conj hc)
    rw [mShGPotQuot_of_ne hzc, mShGPotQuot_of_ne hzs, map_div₀, map_sub,
      Complex.conj_ofReal, mShGPotential_conj α hs hz]

lemma mShGPotQuot_mem_slitPlane {α s : ℝ} (hα : 1 < α) (hs : 0 < s) {z : ℂ}
    (hz0 : z ≠ 0) (hzarg : |z.arg| < Real.pi / (2 * α)) :
    mShGPotQuot α s z ∈ Complex.slitPlane := by
  have hre : 0 < z.re := re_pos_of_abs_arg_lt hα.le hz0 hzarg
  have hzslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  by_cases hzs : z = (s : ℂ)
  · subst hzs
    rw [mShGPotQuot_at, ← Complex.ofReal_cpow hs.le (2 * α - 1),
      show (2 * (α : ℂ)) * (((s ^ (2 * α - 1) : ℝ) : ℂ)) =
        ((2 * α * s ^ (2 * α - 1) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_mem_slitPlane]
    positivity
  · have him_pos_case : ∀ {w : ℂ}, 0 < w.im → |w.arg| < Real.pi / (2 * α) → w ≠ (s : ℂ) →
        mShGPotQuot α s w ∈ Complex.slitPlane := by
      intro w hwim hwarg hwne
      have hpow_im : 0 < (w ^ (2 * (α : ℂ))).im := by
        rw [show 2 * (α : ℂ) = ((2 * α : ℝ) : ℂ) by push_cast; rfl]
        refine Complex.im_cpow_ofReal_pos (mul_pos (arg_pos_of_im_pos hwim) (by linarith)) ?_
        have h1 := mul_lt_mul_of_pos_right (abs_lt.mp hwarg).2 (show 0 < 2 * α by linarith)
        rwa [div_mul_cancel₀ _ (by linarith)] at h1
      have hp_im : 0 < (mShGPotential α s w).im := by
        rw [mShGPotential_def, sub_im, ofReal_cpow_two_mul hs.le, Complex.ofReal_im]
        simpa using hpow_im
      rw [mShGPotQuot_of_ne hwne]
      exact TauCeti.div_mem_slitPlane_of_im_pos (by simpa using hwim) hp_im
    rcases lt_trichotomy z.im 0 with him_neg | him_zero | him_pos
    · have hc_arg : |(conj z).arg| < Real.pi / (2 * α) := by
        rw [Complex.arg_conj,
          ite_eq_right_iff.mpr fun h ↦ absurd h (arg_ne_pi_of_slitPlane hzslit), abs_neg]
        exact hzarg
      have hc_slit := him_pos_case (by simpa using neg_pos.mpr him_neg) hc_arg
        (fun hc ↦ hzs (by simpa using congrArg conj hc))
      rw [mShGPotQuot_conj α hs.le hzslit] at hc_slit
      rcases Complex.mem_slitPlane_iff.mp hc_slit with hr | hi
      · exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hr))
      · exact Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hi))
    · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him_zero
      have hne_real : z.re ≠ s := fun h ↦ hzs (hz_eq.trans (congrArg ((↑) : ℝ → ℂ) h))
      have hquot_real : mShGPotQuot α s z =
          (((z.re ^ (2 * α) - s ^ (2 * α)) / (z.re - s) : ℝ) : ℂ) := by
        rw [mShGPotQuot_of_ne hzs, mShGPotential_def, hz_eq,
          ofReal_cpow_two_mul hre.le, ofReal_cpow_two_mul hs.le]; push_cast; rfl
      rw [hquot_real, Complex.ofReal_mem_slitPlane]
      rcases lt_or_gt_of_ne hne_real with hlt_s | hgt_s
      · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.rpow_lt_rpow hre.le hlt_s (by linarith)))
          (sub_neg.mpr hlt_s)
      · exact div_pos (sub_pos.mpr (Real.rpow_lt_rpow hs.le hgt_s (by linarith)))
          (sub_pos.mpr hgt_s)
    · exact him_pos_case him_pos hzarg hzs

lemma differentiableAt_mShGPotQuot {α s : ℝ} {z : ℂ}
    (hz : z ∈ Complex.slitPlane) (hzs : z ≠ (s : ℂ)) :
    DifferentiableAt ℂ (mShGPotQuot α s) z := by
  have hd := (differentiableAt_mShGPotential α s hz).div
    (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hzs)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hzs] with w hw
  exact mShGPotQuot_of_ne hw

/-- The holomorphic branch of `√p(z, s) = √(z^(2α) - s^(2α))` on `cutSector α s`, taking
positive values `+√(t^(2α) - s^(2α))` on the upper shore `(s, ∞) + i0⁺` and negative values
`-√(t^(2α) - s^(2α))` on the lower shore `(s, ∞) - i0⁺`. -/
noncomputable def sqrtMShGPot (α s : ℝ) (z : ℂ) : ℂ :=
  I * ((s : ℂ) - z) ^ ((1 / 2 : ℝ) : ℂ) * (mShGPotQuot α s z) ^ ((1 / 2 : ℝ) : ℂ)

/-- The opposite holomorphic branch `-sqrtMShGPot` of `√p(z, s)` on `cutSector α s`. -/
noncomputable def sqrtMShGPotNeg (α s : ℝ) (z : ℂ) : ℂ :=
  -sqrtMShGPot α s z

lemma sqrtMShGPot_def (α s : ℝ) (z : ℂ) :
    sqrtMShGPot α s z =
      I * ((s : ℂ) - z) ^ ((1 / 2 : ℝ) : ℂ) * (mShGPotQuot α s z) ^ ((1 / 2 : ℝ) : ℂ) := by
  rfl

lemma sqrtMShGPotNeg_def (α s : ℝ) (z : ℂ) :
    sqrtMShGPotNeg α s z = -sqrtMShGPot α s z := by
  rfl

lemma sqrtMShGPot_sq (α s : ℝ) (z : ℂ) :
    (sqrtMShGPot α s z) ^ 2 = mShGPotential α s z := by
  rw [sqrtMShGPot_def, mul_pow, mul_pow, I_sq, show ((1 / 2 : ℝ) : ℂ) = ((2 : ℕ)⁻¹ : ℂ) by norm_num,
    Complex.cpow_nat_inv_pow _ (by norm_num), Complex.cpow_nat_inv_pow _ (by norm_num),
    show -1 * ((s : ℂ) - z) * mShGPotQuot α s z = mShGPotQuot α s z * (z - (s : ℂ)) by ring,
    mShGPotQuot_mul_sub]

lemma sqrtMShGPotNeg_sq (α s : ℝ) (z : ℂ) :
    (sqrtMShGPotNeg α s z) ^ 2 = mShGPotential α s z := by
  rw [sqrtMShGPotNeg_def, neg_sq, sqrtMShGPot_sq]

lemma norm_sqrtMShGPot_le {α s : ℝ} (hs : 0 ≤ s) (z : ℂ) :
    ‖sqrtMShGPot α s z‖ ≤ Real.sqrt (‖z‖ ^ (2 * α) + s ^ (2 * α)) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← norm_pow, sqrtMShGPot_sq, mShGPotential_def]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖z ^ (2 * (α : ℂ))‖ = ‖z‖ ^ (2 * α) := by
    rw [show 2 * (α : ℂ) = ((2 * α : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real]
  have h2 : ‖(s : ℂ) ^ (2 * (α : ℂ))‖ = s ^ (2 * α) := by
    rw [ofReal_cpow_two_mul hs, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith

lemma differentiableAt_sqrtMShGPot {α s : ℝ} (hα : 1 < α) (hs : 0 < s) {z : ℂ}
    (hz : z ∈ cutSector α s) :
    DifferentiableAt ℂ (sqrtMShGPot α s) z := by
  have hz_slit := cutSector_mem_slitPlane hα.le hz
  rw [cutSector_def, Set.mem_ofPred_eq] at hz
  have hzs : z ≠ (s : ℂ) := fun h ↦ Complex.zero_notMem_slitPlane (by simp [h] at hz)
  exact ((differentiableAt_const I).mul
    (((differentiableAt_const _).sub differentiableAt_id).cpow_const hz.2.2)).mul
    ((differentiableAt_mShGPotQuot hz_slit hzs).cpow_const
      (mShGPotQuot_mem_slitPlane hα hs hz.1 hz.2.1))

lemma differentiableAt_sqrtMShGPotNeg {α s : ℝ} (hα : 1 < α) (hs : 0 < s) {z : ℂ}
    (hz : z ∈ cutSector α s) :
    DifferentiableAt ℂ (sqrtMShGPotNeg α s) z :=
  (differentiableAt_sqrtMShGPot hα hs hz).neg

lemma sqrtMShGPot_conj {α s : ℝ} (hα : 1 < α) (hs : 0 < s) {z : ℂ}
    (hz : z ∈ cutSector α s) :
    sqrtMShGPot α s (conj z) = -conj (sqrtMShGPot α s z) := by
  have hz_slit := cutSector_mem_slitPlane hα.le hz
  rw [cutSector_def, Set.mem_ofPred_eq] at hz
  have hhalf : conj ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    simp only [ofReal_div, ofReal_one, ofReal_ofNat, map_div₀, map_one, map_ofNat]
  have hc1 : ((s : ℂ) - conj z) ^ ((1 / 2 : ℝ) : ℂ) =
      conj (((s : ℂ) - z) ^ ((1 / 2 : ℝ) : ℂ)) := by
    rw [show (s : ℂ) - conj z = conj ((s : ℂ) - z) by simp]
    have h := Complex.cpow_conj ((s : ℂ) - z) ((1 / 2 : ℝ) : ℂ) (arg_ne_pi_of_slitPlane hz.2.2)
    rw [hhalf] at h; simpa using (congrArg conj h).symm
  have hc2 : (mShGPotQuot α s (conj z)) ^ ((1 / 2 : ℝ) : ℂ) =
      conj ((mShGPotQuot α s z) ^ ((1 / 2 : ℝ) : ℂ)) := by
    rw [mShGPotQuot_conj α hs.le hz_slit]
    have h := Complex.cpow_conj (mShGPotQuot α s z) ((1 / 2 : ℝ) : ℂ)
      (arg_ne_pi_of_slitPlane (mShGPotQuot_mem_slitPlane hα hs hz.1 hz.2.1))
    rw [hhalf] at h; simpa using (congrArg conj h).symm
  rw [sqrtMShGPot_def, sqrtMShGPot_def, hc1, hc2, map_mul, map_mul, Complex.conj_I]; ring

private lemma I_mul_neg_cpow_half_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    I * (-w) ^ ((1 / 2 : ℝ) : ℂ) = w ^ ((1 / 2 : ℝ) : ℂ) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hw0), Complex.cpow_def_of_ne_zero hw0]
  have hlog : Complex.log (-w) = Complex.log w - (Real.pi : ℂ) * I := by
    refine Complex.ext (by simp [Complex.log_re]) ?_
    simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw]
  have hexp : Complex.exp ((Real.pi : ℂ) * I * ((1 / 2 : ℝ) : ℂ)) = I := by
    rw [show (Real.pi : ℂ) * I * ((1 / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  rw [hlog, sub_mul, Complex.exp_sub, hexp]; field_simp [Complex.I_ne_zero]

lemma tendsto_sqrtMShGPot_upperShore {α s t : ℝ} (hα : 1 < α) (hs : 0 < s) (ht : s < t) :
    Tendsto (fun δ : ℝ ↦ sqrtMShGPot α s ((t : ℂ) + I * (δ : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (t ^ (2 * α) - s ^ (2 * α)) : ℂ)) := by
  have hts : 0 < t - s := sub_pos.mpr ht
  have hfactor1 :
      Tendsto (fun δ : ℝ ↦ I * ((s : ℂ) - ((t : ℂ) + I * (δ : ℂ))) ^ ((1 / 2 : ℝ) : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (t - s) : ℂ)) := by
    have hev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
        I * ((s : ℂ) - ((t : ℂ) + I * (δ : ℂ))) ^ ((1 / 2 : ℝ) : ℂ) =
          (((t - s : ℝ) : ℂ) + I * (δ : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      rw [show (s : ℂ) - ((t : ℂ) + I * (δ : ℂ)) = -(((t - s : ℝ) : ℂ) + I * (δ : ℂ)) by
        push_cast; ring, I_mul_neg_cpow_half_of_im_pos (by simpa using hδ)]
    have hcont1 := Complex.continuousAt_cpow_const_of_re_pos
      (z := ((t - s : ℝ) : ℂ)) (w := ((1 / 2 : ℝ) : ℂ))
      (Or.inl (by rw [Complex.ofReal_re]; exact hts.le)) (by norm_num)
    have hlin1 : Tendsto (fun δ : ℝ ↦ ((t - s : ℝ) : ℂ) + I * (δ : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 ((t - s : ℝ) : ℂ)) := by
      have hc : Continuous (fun δ : ℝ ↦ ((t - s : ℝ) : ℂ) + I * (δ : ℂ)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [show (Real.sqrt (t - s) : ℂ) = (((t - s : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) by
      rw [← Complex.ofReal_cpow hts.le (1 / 2), Real.sqrt_eq_rpow]]
    exact Tendsto.congr' (hev.mono fun _ h ↦ h.symm) (hcont1.tendsto.comp hlin1)
  have ht_slit : (t : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr (lt_trans hs ht)
  have hts_ne : (t : ℂ) ≠ (s : ℂ) := Complex.ofReal_inj.ne.mpr ht.ne'
  have hq_val : mShGPotQuot α s (t : ℂ) =
      (((t ^ (2 * α) - s ^ (2 * α)) / (t - s) : ℝ) : ℂ) := by
    rw [mShGPotQuot_of_ne hts_ne, mShGPotential_def,
      ofReal_cpow_two_mul (lt_trans hs ht).le, ofReal_cpow_two_mul hs.le]; push_cast; rfl
  have hq_pos : 0 < (t ^ (2 * α) - s ^ (2 * α)) / (t - s) :=
    div_pos (sub_pos.mpr (Real.rpow_lt_rpow hs.le ht (by linarith))) hts
  have hfactor2 :
      Tendsto (fun δ : ℝ ↦ (mShGPotQuot α s ((t : ℂ) + I * (δ : ℂ))) ^ ((1 / 2 : ℝ) : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt ((t ^ (2 * α) - s ^ (2 * α)) / (t - s)) : ℂ)) := by
    have hcont_q := (differentiableAt_mShGPotQuot (α := α) ht_slit hts_ne).continuousAt
    have hq_slit : mShGPotQuot α s (t : ℂ) ∈ Complex.slitPlane := by
      rw [hq_val, Complex.ofReal_mem_slitPlane]; exact hq_pos
    have hcont_pow : ContinuousAt (fun w : ℂ ↦ w ^ ((1 / 2 : ℝ) : ℂ)) (mShGPotQuot α s (t : ℂ)) :=
      (differentiableAt_id.cpow_const hq_slit).continuousAt
    have hlin2 : Tendsto (fun δ : ℝ ↦ (t : ℂ) + I * (δ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (t : ℂ)) := by
      have hc : Continuous (fun δ : ℝ ↦ (t : ℂ) + I * (δ : ℂ)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [show (Real.sqrt ((t ^ (2 * α) - s ^ (2 * α)) / (t - s)) : ℂ) =
        (mShGPotQuot α s (t : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) by
      rw [hq_val, ← Complex.ofReal_cpow hq_pos.le (1 / 2), Real.sqrt_eq_rpow]]
    exact (hcont_pow.comp hcont_q).tendsto.comp hlin2
  have hprod := hfactor1.mul hfactor2
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul hts.le, mul_div_cancel₀ _ hts.ne'] at hprod
  simpa [sqrtMShGPot_def] using hprod

lemma tendsto_sqrtMShGPot_lowerShore {α s t : ℝ} (hα : 1 < α) (hs : 0 < s) (ht : s < t) :
    Tendsto (fun δ : ℝ ↦ sqrtMShGPot α s ((t : ℂ) - I * (δ : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(Real.sqrt (t ^ (2 * α) - s ^ (2 * α)) : ℂ))) := by
  have hθ0_pos : 0 < Real.pi / (2 * α) := by positivity
  have hθ0_lt : Real.pi / (2 * α) < Real.pi / 2 := by gcongr; linarith
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      sqrtMShGPot α s ((t : ℂ) - I * (δ : ℂ)) =
        -conj (sqrtMShGPot α s ((t : ℂ) + I * (δ : ℂ))) := by
    filter_upwards [Ioo_mem_nhdsGT
      (mul_pos hs (Real.tan_pos_of_pos_of_lt_pi_div_two hθ0_pos hθ0_lt))] with δ hδ
    rw [show (t : ℂ) - I * (δ : ℂ) = conj ((t : ℂ) + I * (δ : ℂ)) by simp [sub_eq_add_neg],
      sqrtMShGPot_conj hα hs (ofReal_add_I_mul_mem_cutSector hα hs ht.le hδ.1 hδ.2)]
  have hlim :=
    ((Complex.continuous_conj.tendsto _).comp (tendsto_sqrtMShGPot_upperShore hα hs ht)).neg
  simpa using Tendsto.congr' (hev.mono fun _ h ↦ h.symm) hlim

private lemma cpow_half_eq_norm_mul_exp {u : ℂ} (hu : u ≠ 0) :
    u ^ ((1 / 2 : ℝ) : ℂ) =
      ((‖u‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (((u.arg / 2 : ℝ) : ℂ) * I) := by
  rw [Complex.cpow_def_of_ne_zero hu]
  have hlog : Complex.log u * ((1 / 2 : ℝ) : ℂ) =
      ((Real.log ‖u‖ * (1 / 2) : ℝ) : ℂ) + ((u.arg / 2 : ℝ) : ℂ) * I := by
    refine Complex.ext (by simp [Complex.log_re]) ?_
    simp [Complex.log_im]; ring
  rw [hlog, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hu)]

lemma norm_sqrtMShGPot_polar_upper_sub_le {α s ρ θ : ℝ} (hα : 1 < α) (hs : 0 < s)
    (hρ : 2 * s < ρ) (hθ0 : 0 < θ) (hθ : θ ≤ Real.pi / (2 * α + 2)) :
    ‖sqrtMShGPot α s ((ρ : ℂ) * Complex.exp (I * (θ : ℂ))) -
        (ρ : ℂ) ^ (α : ℂ) * Complex.exp (I * (α : ℂ) * (θ : ℂ))‖ ≤
      s ^ (2 * α) * ρ ^ (-α) := by
  set z : ℂ := (ρ : ℂ) * Complex.exp (I * (θ : ℂ))
  set w₀ : ℂ := (ρ : ℂ) ^ (α : ℂ) * Complex.exp (I * (α : ℂ) * (θ : ℂ))
  have hρpos : 0 < ρ := by linarith
  have hθ_lt_sector : θ < Real.pi / (2 * α) :=
    lt_of_le_of_lt hθ (div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith))
  have hθ_Ioo : θ ∈ Set.Ioo (-Real.pi) Real.pi := by
    have hlt2 : Real.pi / (2 * α) < Real.pi / 2 :=
      div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h2αθ_pos : 0 < 2 * α * θ := by positivity
  have h2αθ_lt : 2 * α * θ < Real.pi := by
    have h1 := mul_le_mul_of_nonneg_left hθ (show 0 ≤ 2 * α by positivity)
    have h2 : 2 * α * (Real.pi / (2 * α + 2)) < Real.pi := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
    exact lt_of_le_of_lt h1 h2
  have hz_mem := polar_mem_cutSector (s := s) hα hρpos hθ0.ne' (by rwa [abs_of_pos hθ0])
  have hz_ne : z ≠ 0 := (mem_cutSector_iff.mp hz_mem).1
  have harg_z : z.arg = θ := arg_polar hρpos (Set.Ioo_subset_Ioc_self hθ_Ioo)
  have hzim_pos : 0 < z.im := by
    rw [show z = (ρ : ℂ) * Complex.exp (I * (θ : ℂ)) from rfl, im_polar]
    exact mul_pos hρpos (Real.sin_pos_of_pos_of_lt_pi hθ0 hθ_Ioo.2)
  have hz_pow : z ^ (2 * (α : ℂ)) =
      ((ρ ^ (2 * α) : ℝ) : ℂ) * Complex.exp (I * ((2 * α * θ : ℝ) : ℂ)) := by
    rw [show 2 * (α : ℂ) = ((2 * α : ℝ) : ℂ) by push_cast; rfl,
      show z = (ρ : ℂ) * Complex.exp (I * (θ : ℂ)) from rfl, TauCeti.ofReal_mul_cpow hρpos.le,
      ← Complex.ofReal_cpow hρpos.le (2 * α), Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      show Complex.log (Complex.exp (I * (θ : ℂ))) = I * (θ : ℂ) by
        rw [mul_comm I (θ : ℂ)]
        exact Complex.log_exp (by simpa using hθ_Ioo.1) (by simpa using hθ_Ioo.2.le)]
    congr 2; push_cast; ring
  have hw0_eq : w₀ = ((ρ ^ α : ℝ) : ℂ) * Complex.exp (((α * θ : ℝ) : ℂ) * I) := by
    simp only [w₀, ← Complex.ofReal_cpow hρpos.le α]; congr 2; push_cast; ring
  have hw0_sq : w₀ ^ 2 = z ^ (2 * (α : ℂ)) := by
    rw [hz_pow, hw0_eq, mul_pow, ← Complex.ofReal_pow, ← Real.rpow_two,
      ← Real.rpow_mul hρpos.le, ← Complex.exp_nat_mul, show α * 2 = 2 * α by ring]
    congr 2; push_cast; ring
  have hw0_ne : w₀ ≠ 0 := by
    rw [hw0_eq]; exact mul_ne_zero (ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hρpos α).ne')
      (Complex.exp_ne_zero _)
  have hnorm_w0 : ‖w₀‖ = ρ ^ α := by
    rw [hw0_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hρpos α).le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hzpow_im : 0 < (z ^ (2 * (α : ℂ))).im := by
    rw [hz_pow, im_polar]
    exact mul_pos (Real.rpow_pos_of_pos hρpos _) (Real.sin_pos_of_pos_of_lt_pi h2αθ_pos h2αθ_lt)
  have hzpow_arg : (z ^ (2 * (α : ℂ))).arg = 2 * α * θ := by
    rw [hz_pow]
    exact arg_polar (Real.rpow_pos_of_pos hρpos _) ⟨by linarith [Real.pi_pos], h2αθ_lt.le⟩
  have hsz_ne : (s : ℂ) - z ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h
    simp only [sub_im, ofReal_im, zero_im, zero_sub] at this
    linarith
  have hq_ne : mShGPotQuot α s z ≠ 0 := Complex.slitPlane_ne_zero
    (mShGPotQuot_mem_slitPlane hα hs hz_ne (by rwa [harg_z, abs_of_pos hθ0]))
  have hzs_ne : z ≠ (s : ℂ) := fun h ↦ hsz_ne (by simp [h])
  have hp_im : 0 < (mShGPotential α s z).im := by
    rw [mShGPotential_def, sub_im, ofReal_cpow_two_mul hs.le, Complex.ofReal_im]
    simpa using hzpow_im
  set err2 : ℂ := 1 - (s : ℂ) ^ (2 * (α : ℂ)) / z ^ (2 * (α : ℂ))
  have herr2_arg : |err2.arg| < Real.pi / 2 := by
    have hratio : ‖(s : ℂ) ^ (2 * (α : ℂ)) / z ^ (2 * (α : ℂ))‖ < 1 := by
      rw [norm_div, ← hw0_sq, norm_pow, hnorm_w0, ofReal_cpow_two_mul hs.le, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), ← Real.rpow_two, ← Real.rpow_mul hρpos.le,
        show α * 2 = 2 * α by ring, ← Real.div_rpow hs.le hρpos.le]
      exact Real.rpow_lt_one (by positivity) ((div_lt_one hρpos).mpr (by linarith)) (by linarith)
    exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (TauCeti.re_pos_of_norm_sub_one_lt_one
      (by simpa [err2, sub_sub_cancel_left, norm_neg] using hratio)))
  have harg_sz : ((s : ℂ) - z).arg = θ - Real.pi + (1 - (s : ℂ) / z).arg := by
    have hdiv := Complex.arg_div_of_im_neg (x := (s : ℂ) - z) (y := -z)
      (by simpa using neg_lt_zero.mpr hzim_pos) (by simpa using neg_lt_zero.mpr hzim_pos)
    rw [show ((s : ℂ) - z) / (-z) = 1 - (s : ℂ) / z by field_simp [hz_ne]; ring,
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos hzim_pos, harg_z] at hdiv
    linarith
  have harg_zs : (z - (s : ℂ)).arg = θ + (1 - (s : ℂ) / z).arg := by
    have hdiv := Complex.arg_div_of_im_pos (x := z - (s : ℂ)) (y := z)
      (by simpa using hzim_pos) hzim_pos
    rw [show (z - (s : ℂ)) / z = 1 - (s : ℂ) / z by field_simp [hz_ne], harg_z] at hdiv
    linarith
  have harg_quot : (mShGPotQuot α s z).arg =
      (2 * α - 1) * θ + err2.arg - (1 - (s : ℂ) / z).arg := by
    have hdiv_p := Complex.arg_div_of_im_pos (x := mShGPotential α s z) (y := z ^ (2 * (α : ℂ)))
      hp_im hzpow_im
    rw [show mShGPotential α s z / z ^ (2 * (α : ℂ)) = err2 by
      rw [mShGPotential_def, sub_div, div_self (by rw [← hw0_sq]; exact pow_ne_zero 2 hw0_ne)],
      hzpow_arg] at hdiv_p
    rw [mShGPotQuot_of_ne hzs_ne, Complex.arg_div_of_im_pos hp_im (by simpa using hzim_pos)]
    linarith
  have hquot_factor : sqrtMShGPot α s z / w₀ =
      ((‖(s : ℂ) - z‖ ^ (1 / 2 : ℝ) * ‖mShGPotQuot α s z‖ ^ (1 / 2 : ℝ) / ρ ^ α : ℝ) : ℂ) *
        Complex.exp (((err2.arg / 2 : ℝ) : ℂ) * I) := by
    have hI_exp : I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    have hangle : Real.pi / 2 + ((s : ℂ) - z).arg / 2 + (mShGPotQuot α s z).arg / 2 - α * θ =
        err2.arg / 2 := by rw [harg_sz, harg_quot]; ring
    rw [sqrtMShGPot_def, cpow_half_eq_norm_mul_exp hsz_ne, cpow_half_eq_norm_mul_exp hq_ne, hw0_eq]
    nth_rw 1 [hI_exp]
    rw [show Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) *
        (((‖(s : ℂ) - z‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (((((s : ℂ) - z).arg / 2 : ℝ) : ℂ) * I)) *
        (((‖mShGPotQuot α s z‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp ((((mShGPotQuot α s z).arg / 2 : ℝ) : ℂ) * I)) /
        (((ρ ^ α : ℝ) : ℂ) * Complex.exp (((α * θ : ℝ) : ℂ) * I)) =
      ((‖(s : ℂ) - z‖ ^ (1 / 2 : ℝ) * ‖mShGPotQuot α s z‖ ^ (1 / 2 : ℝ) / ρ ^ α : ℝ) : ℂ) *
        (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) *
          Complex.exp (((((s : ℂ) - z).arg / 2 : ℝ) : ℂ) * I) *
          Complex.exp ((((mShGPotQuot α s z).arg / 2 : ℝ) : ℂ) * I) /
          Complex.exp (((α * θ : ℝ) : ℂ) * I)) by push_cast; ring]
    congr 1; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub, ← hangle]
    congr 1; push_cast; ring
  have hre_q : 0 < (sqrtMShGPot α s z / w₀).re := by
    rcases abs_lt.mp herr2_arg with ⟨h1, h2⟩
    have hcos_pos : 0 < Real.cos (err2.arg / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [hquot_factor, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [mul_re, ofReal_re, add_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_self, add_zero, sub_zero, zero_mul]
    have h1' := norm_pos_iff.mpr hsz_ne
    have h2' := norm_pos_iff.mpr hq_ne
    exact mul_pos (by positivity) hcos_pos
  have hnorm_add : 1 ≤ ‖sqrtMShGPot α s z / w₀ + 1‖ :=
    (show 1 ≤ (sqrtMShGPot α s z / w₀ + 1).re by simpa using hre_q.le).trans (Complex.re_le_norm _)
  have hdiff_mul : (sqrtMShGPot α s z / w₀ - 1) * (sqrtMShGPot α s z / w₀ + 1) =
      -((s : ℂ) ^ (2 * (α : ℂ)) / z ^ (2 * (α : ℂ))) := by
    have hsq : (sqrtMShGPot α s z / w₀) ^ 2 =
        1 - (s : ℂ) ^ (2 * (α : ℂ)) / z ^ (2 * (α : ℂ)) := by
      rw [div_pow, sqrtMShGPot_sq, hw0_sq, mShGPotential_def, sub_div,
        div_self (by rw [← hw0_sq]; exact pow_ne_zero 2 hw0_ne)]
    rw [show (sqrtMShGPot α s z / w₀ - 1) * (sqrtMShGPot α s z / w₀ + 1) =
      (sqrtMShGPot α s z / w₀) ^ 2 - 1 by ring, hsq]; ring
  have hnorm_sub_q : ‖sqrtMShGPot α s z / w₀ - 1‖ ≤ s ^ (2 * α) * ρ ^ (-2 * α) := by
    have hle := mul_le_mul_of_nonneg_left hnorm_add (norm_nonneg (sqrtMShGPot α s z / w₀ - 1))
    rw [mul_one, ← norm_mul, hdiff_mul, norm_neg, norm_div, ← hw0_sq, norm_pow, hnorm_w0,
      ofReal_cpow_two_mul hs.le, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← Real.rpow_two, ← Real.rpow_mul hρpos.le, show α * 2 = 2 * α by ring] at hle
    conv_rhs at hle => rw [div_eq_mul_inv, ← Real.rpow_neg hρpos.le, show -(2 * α) = -2 * α by ring]
    exact hle
  rw [show ‖sqrtMShGPot α s z - w₀‖ = ‖w₀‖ * ‖sqrtMShGPot α s z / w₀ - 1‖ by
    rw [← norm_mul]; congr 1; field_simp [hw0_ne], hnorm_w0]
  calc
    ρ ^ α * ‖sqrtMShGPot α s z / w₀ - 1‖ ≤ ρ ^ α * (s ^ (2 * α) * ρ ^ (-2 * α)) :=
      mul_le_mul_of_nonneg_left hnorm_sub_q (Real.rpow_pos_of_pos hρpos α).le
    _ = s ^ (2 * α) * ρ ^ (-α) := by
      rw [mul_left_comm, ← Real.rpow_add hρpos]; congr 2; ring

lemma norm_sqrtMShGPot_polar_lower_sub_le {α s ρ θ : ℝ} (hα : 1 < α) (hs : 0 < s)
    (hρ : 2 * s < ρ) (hθ : -Real.pi / (2 * α + 2) ≤ θ) (hθ0 : θ < 0) :
    ‖sqrtMShGPot α s ((ρ : ℂ) * Complex.exp (I * (θ : ℂ))) -
        (-((ρ : ℂ) ^ (α : ℂ) * Complex.exp (I * (α : ℂ) * (θ : ℂ))))‖ ≤
      s ^ (2 * α) * ρ ^ (-α) := by
  have hρpos : 0 < ρ := by linarith
  have hneg0 : 0 < -θ := neg_pos.mpr hθ0
  have hneg_le : -θ ≤ Real.pi / (2 * α + 2) := by rw [neg_div] at hθ; linarith
  have hlt_sector : |-θ| < Real.pi / (2 * α) := by
    rw [abs_of_pos hneg0]
    exact lt_of_le_of_lt hneg_le (div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith))
  have hconj_z : conj ((ρ : ℂ) * Complex.exp (I * ((-θ : ℝ) : ℂ))) =
      (ρ : ℂ) * Complex.exp (I * (θ : ℂ)) := by
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_I, ofReal_neg, map_neg,
      Complex.conj_ofReal]; congr 2; ring
  have hconj_w : conj ((ρ : ℂ) ^ (α : ℂ) * Complex.exp (I * (α : ℂ) * ((-θ : ℝ) : ℂ))) =
      (ρ : ℂ) ^ (α : ℂ) * Complex.exp (I * (α : ℂ) * (θ : ℂ)) := by
    rw [← Complex.ofReal_cpow hρpos.le α]
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_I, ofReal_neg, map_neg,
      Complex.conj_ofReal]; congr 2; ring
  have hbound := norm_sqrtMShGPot_polar_upper_sub_le hα hs hρ hneg0 hneg_le
  rw [← hconj_z, sqrtMShGPot_conj hα hs (polar_mem_cutSector hα hρpos hneg0.ne' hlt_sector),
    ← hconj_w, norm_sub_rev]
  simpa only [neg_sub_neg, ← map_sub, Complex.norm_conj] using hbound

end CutBranch

/-! ### Cut-leg integral `\int_{\bar{\gamma}_2}` and Beta/Gamma evaluation -/

section CutLegBeta

/-- The truncated cut-leg integral along `\bar{\gamma}_2` from `ρ` to `s` (twice the upper-shore
contribution `-2 * ∫ t in s..ρ, √(t^(2α) - s^(2α))`). -/
noncomputable def cutLegIntegral (α s ρ : ℝ) : ℝ :=
  2 * ∫ t in ρ..s, Real.sqrt (t ^ (2 * α) - s ^ (2 * α))

lemma cutLegIntegral_def (α s ρ : ℝ) :
    cutLegIntegral α s ρ = 2 * ∫ t in ρ..s, Real.sqrt (t ^ (2 * α) - s ^ (2 * α)) := by
  rfl

lemma cutLegIntegral_eq_neg (α s ρ : ℝ) :
    cutLegIntegral α s ρ = -2 * ∫ t in s..ρ, Real.sqrt (t ^ (2 * α) - s ^ (2 * α)) := by
  rw [cutLegIntegral_def, intervalIntegral.integral_symm]; ring

private lemma continuousOn_sqrt_rpow_sub {α s ρ : ℝ} (hα : 0 < α) (hρ : s ≤ ρ) :
    ContinuousOn (fun t : ℝ ↦ Real.sqrt (t ^ (2 * α) - s ^ (2 * α))) (Set.uIcc s ρ) := by
  rw [Set.uIcc_of_le hρ]
  refine Real.continuous_sqrt.comp_continuousOn
    ((ContinuousOn.rpow_const continuousOn_id fun t _ ↦ ?_).sub continuousOn_const)
  by_cases hts : t = 0
  · right; positivity
  · left; exact hts

lemma tendsto_upperShore_integral {α s ρ : ℝ} (hα : 1 < α) (hs : 0 < s) (hρ : s < ρ) :
    Tendsto (fun δ : ℝ ↦ ∫ t in ρ..s, sqrtMShGPot α s ((t : ℂ) + I * (δ : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in ρ..s, (Real.sqrt (t ^ (2 * α) - s ^ (2 * α)) : ℂ))) := by
  let B : ℝ := Real.sqrt ((ρ + 1) ^ (2 * α) + s ^ (2 * α))
  let F : ℝ → ℝ → ℂ := fun δ t ↦ sqrtMShGPot α s ((t : ℂ) + I * (δ : ℂ))
  let δ₀ : ℝ := min 1 (s * Real.tan (Real.pi / (2 * α)))
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (mul_pos hs
    (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity)
      (div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith))))
  have hF_meas : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F δ) (volume.restrict (Set.Ioc s ρ)) := by
    filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with δ hδ
    have hcont : ContinuousOn (F δ) (Set.Icc s ρ) := fun t ht ↦
      (ContinuousAt.comp (g := sqrtMShGPot α s) (f := fun x : ℝ ↦ (x : ℂ) + I * (δ : ℂ))
        (differentiableAt_sqrtMShGPot hα hs (ofReal_add_I_mul_mem_cutSector hα hs ht.1 hδ.1
          (lt_of_lt_of_le hδ.2 (min_le_right _ _)))).continuousAt
        (by fun_prop)).continuousWithinAt
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ t ∂(volume.restrict (Set.Ioc s ρ)), ‖F δ t‖ ≤ B := by
    filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with δ hδ
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hnorm_z : ‖(t : ℂ) + I * (δ : ℂ)‖ ≤ ρ + 1 := by
      calc ‖(t : ℂ) + I * (δ : ℂ)‖ ≤ ‖(t : ℂ)‖ + ‖I * (δ : ℂ)‖ := norm_add_le _ _
        _ = |t| + |δ| := by simp [Complex.norm_real]
        _ ≤ ρ + 1 := by
          rw [abs_of_pos (lt_trans hs ht.1), abs_of_pos hδ.1]
          linarith [ht.2, le_trans hδ.2.le (min_le_left _ _)]
    refine (norm_sqrtMShGPot_le hs.le _).trans (Real.sqrt_le_sqrt ?_)
    gcongr
  have h_lim : ∀ᵐ t ∂(volume.restrict (Set.Ioc s ρ)),
      Tendsto (fun δ ↦ F δ t) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.sqrt (t ^ (2 * α) - s ^ (2 * α)) : ℂ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact tendsto_sqrtMShGPot_upperShore hα hs ht.1
  have hdom := MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
    hF_meas h_bound (integrableOn_const (hs := measure_Ioc_lt_top.ne)) h_lim
  have heq : (fun δ : ℝ ↦ ∫ t in ρ..s, F δ t) = fun δ ↦ -(∫ t in Set.Ioc s ρ, F δ t) := by
    ext δ; rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hρ.le]
  rw [heq, intervalIntegral.integral_symm, intervalIntegral.integral_of_le hρ.le]
  exact hdom.neg

lemma tendsto_lowerShore_integral {α s ρ : ℝ} (hα : 1 < α) (hs : 0 < s) (hρ : s < ρ) :
    Tendsto (fun δ : ℝ ↦ ∫ t in s..ρ, sqrtMShGPot α s ((t : ℂ) - I * (δ : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in ρ..s, (Real.sqrt (t ^ (2 * α) - s ^ (2 * α)) : ℂ))) := by
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      (∫ t in s..ρ, sqrtMShGPot α s ((t : ℂ) - I * (δ : ℂ))) =
        -conj (∫ t in s..ρ, sqrtMShGPot α s ((t : ℂ) + I * (δ : ℂ))) := by
    have htan : 0 < s * Real.tan (Real.pi / (2 * α)) :=
      mul_pos hs (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity)
        (div_lt_div_of_pos_left Real.pi_pos (show (0 : ℝ) < 2 by norm_num) (by linarith)))
    filter_upwards [Ioo_mem_nhdsGT htan] with δ hδ
    have hcongr : (∫ t in s..ρ, sqrtMShGPot α s ((t : ℂ) - I * (δ : ℂ))) =
        ∫ t in s..ρ, -conj (sqrtMShGPot α s ((t : ℂ) + I * (δ : ℂ))) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hρ.le] at ht
      rw [show (t : ℂ) - I * (δ : ℂ) = conj ((t : ℂ) + I * (δ : ℂ)) by simp [sub_eq_add_neg],
        sqrtMShGPot_conj hα hs (ofReal_add_I_mul_mem_cutSector hα hs ht.1 hδ.1 hδ.2)]
    rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.intervalIntegral_conj]
  have hup : Tendsto (fun δ : ℝ ↦ ∫ t in s..ρ, sqrtMShGPot α s ((t : ℂ) + I * (δ : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in s..ρ, (Real.sqrt (t ^ (2 * α) - s ^ (2 * α)) : ℂ))) := by
    have h1 := (tendsto_upperShore_integral hα hs hρ).neg
    have hfun : (fun δ : ℝ ↦ -(∫ t in ρ..s, sqrtMShGPot α s ((t : ℂ) + I * (δ : ℂ)))) =
        fun δ : ℝ ↦ ∫ t in s..ρ, sqrtMShGPot α s ((t : ℂ) + I * (δ : ℂ)) := by
      ext δ; rw [intervalIntegral.integral_symm, neg_neg]
    rwa [hfun, intervalIntegral.integral_symm, neg_neg] at h1
  have hreal_lim :
      -conj (∫ t in s..ρ, (Real.sqrt (t ^ (2 * α) - s ^ (2 * α)) : ℂ)) =
        ∫ t in ρ..s, (Real.sqrt (t ^ (2 * α) - s ^ (2 * α)) : ℂ) := by
    rw [intervalIntegral.integral_ofReal, Complex.conj_ofReal, ← Complex.ofReal_neg,
      ← intervalIntegral.integral_symm, ← intervalIntegral.integral_ofReal]
  rw [← hreal_lim]
  exact Tendsto.congr' (hev.mono fun _ h ↦ h.symm)
    ((Complex.continuous_conj.tendsto _).comp hup).neg

lemma tendsto_cutShore_sum {α s ρ : ℝ} (hα : 1 < α) (hs : 0 < s) (hρ : s < ρ) :
    Tendsto (fun δ : ℝ ↦
        (∫ t in ρ..s, sqrtMShGPot α s ((t : ℂ) + I * (δ : ℂ))) +
          (∫ t in s..ρ, sqrtMShGPot α s ((t : ℂ) - I * (δ : ℂ))))
      (𝓝[>] (0 : ℝ)) (𝓝 (cutLegIntegral α s ρ : ℂ)) := by
  have hsum := (tendsto_upperShore_integral hα hs hρ).add (tendsto_lowerShore_integral hα hs hρ)
  have hval : (∫ t in ρ..s, (Real.sqrt (t ^ (2 * α) - s ^ (2 * α)) : ℂ)) +
      (∫ t in ρ..s, (Real.sqrt (t ^ (2 * α) - s ^ (2 * α)) : ℂ)) =
      (cutLegIntegral α s ρ : ℂ) := by
    rw [← two_mul, intervalIntegral.integral_ofReal, cutLegIntegral_def]; push_cast; rfl
  rwa [hval] at hsum

lemma tendsto_turningCircle_zero {α s a b : ℝ} (hα : 0 ≤ α) (hs : 0 < s) :
    Tendsto (fun r : ℝ ↦
        ∫ θ in a..b, sqrtMShGPot α s ((s : ℂ) + (r : ℂ) * Complex.exp (I * (θ : ℂ))) *
          (I * (r : ℂ) * Complex.exp (I * (θ : ℂ))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let M : ℝ := Real.sqrt ((2 * s) ^ (2 * α) + s ^ (2 * α))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hbound : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      ‖∫ θ in a..b, sqrtMShGPot α s ((s : ℂ) + (r : ℂ) * Complex.exp (I * (θ : ℂ))) *
        (I * (r : ℂ) * Complex.exp (I * (θ : ℂ)))‖ ≤ M * |b - a| * r := by
    filter_upwards [Ioo_mem_nhdsGT hs] with r hr
    have hnorm_le : ∀ θ ∈ Set.uIoc a b,
        ‖sqrtMShGPot α s ((s : ℂ) + (r : ℂ) * Complex.exp (I * (θ : ℂ))) *
          (I * (r : ℂ) * Complex.exp (I * (θ : ℂ)))‖ ≤ M * r := by
      intro θ _
      rw [norm_mul, norm_I_mul_polar hr.1.le θ]
      refine mul_le_mul_of_nonneg_right ((norm_sqrtMShGPot_le hs.le _).trans
        (Real.sqrt_le_sqrt ?_)) hr.1.le
      have hnz : ‖(s : ℂ) + (r : ℂ) * Complex.exp (I * (θ : ℂ))‖ ≤ 2 * s := by
        calc ‖(s : ℂ) + (r : ℂ) * Complex.exp (I * (θ : ℂ))‖ ≤
              ‖(s : ℂ)‖ + ‖(r : ℂ) * Complex.exp (I * (θ : ℂ))‖ := norm_add_le _ _
          _ = s + r := by rw [Complex.norm_real, Real.norm_of_nonneg hs.le, norm_polar hr.1.le θ]
          _ ≤ 2 * s := by linarith [hr.2]
      have hpow_le := Real.rpow_le_rpow (norm_nonneg _) hnz (show 0 ≤ 2 * α by positivity)
      linarith
    calc ‖∫ θ in a..b, sqrtMShGPot α s ((s : ℂ) + (r : ℂ) * Complex.exp (I * (θ : ℂ))) *
            (I * (r : ℂ) * Complex.exp (I * (θ : ℂ)))‖
        ≤ M * r * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_le
      _ = M * |b - a| * r := by ring
  have hlim : Tendsto (fun r : ℝ ↦ M * |b - a| * r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ M * |b - a| * r) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ norm_nonneg _) hbound

lemma cutLegIntegral_eq_reg {α s ρ : ℝ} (hα : 0 < α) (hρ : s ≤ ρ) :
    cutLegIntegral α s ρ =
      2 * (∫ t in s..ρ, (t ^ α - Real.sqrt (t ^ (2 * α) - s ^ (2 * α)))) +
        2 * s ^ (α + 1) / (α + 1) - 2 * ρ ^ (α + 1) / (α + 1) := by
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ α) volume s ρ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hρ]
    exact continuousOn_id.rpow_const fun t _ ↦ if ht0 : t = 0 then Or.inr hα.le else Or.inl ht0
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ Real.sqrt (t ^ (2 * α) - s ^ (2 * α))) volume s ρ :=
    (continuousOn_sqrt_rpow_sub hα hρ).intervalIntegrable
  rw [cutLegIntegral_eq_neg, intervalIntegral.integral_sub hint1 hint2,
    integral_rpow (Or.inl (by linarith))]; ring

private lemma real_betaIntegral_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  rw [TauCeti.integral_rpow_mul_one_sub_rpow ha hb,
    ProbabilityTheory.beta_eq_betaIntegralReal _ _ ha hb,
    Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using ha) (by simpa using hb),
    ← ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  norm_cast

private lemma cutLeg_reg_formula {α s ρ : ℝ} (hα : 1 < α) (hs : 0 < s) (hρ : s < ρ) :
    2 * (∫ t in s..ρ, (t ^ α - Real.sqrt (t ^ (2 * α) - s ^ (2 * α)))) +
        2 * s ^ (α + 1) / (α + 1) =
      (s ^ (α + 1) / (α + 1)) *
        (2 * ((s / ρ) ^ (2 * α)) ^ (-(1 / 2 : ℝ) - 1 / (2 * α)) *
          (1 - Real.sqrt (1 - (s / ρ) ^ (2 * α))) +
          ∫ u in ((s / ρ) ^ (2 * α))..1,
            u ^ ((1 / 2 - 1 / (2 * α)) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1)) := by
  set ε : ℝ := (s / ρ) ^ (2 * α)
  have hρpos : 0 < ρ := lt_trans hs hρ
  have hε0 : 0 < ε := Real.rpow_pos_of_pos (div_pos hs hρpos) _
  have hε1 : ε < 1 :=
    Real.rpow_lt_one (div_pos hs hρpos).le ((div_lt_one hρpos).mpr hρ) (by linarith)
  let f : ℝ → ℝ := fun u ↦ s * u ^ (-(1 / (2 * α)))
  let f' : ℝ → ℝ := fun u ↦ -(s / (2 * α)) * u ^ (-1 - 1 / (2 * α))
  let g : ℝ → ℝ := fun t ↦ t ^ α - Real.sqrt (t ^ (2 * α) - s ^ (2 * α))
  have hf_deriv : ∀ u ∈ Set.uIcc ε 1, HasDerivAt f (f' u) u := fun u hu ↦ by
    rw [Set.uIcc_of_le hε1.le] at hu
    refine (((hasDerivAt_id u).rpow_const (p := -(1 / (2 * α)))
      (Or.inl (lt_of_lt_of_le hε0 hu.1).ne')).const_mul s).congr_deriv ?_
    simp only [f', id_eq, show -(1 / (2 * α)) - 1 = -1 - 1 / (2 * α) by ring]; ring
  have hf'_cont : ContinuousOn f' (Set.uIcc ε 1) := by
    rw [Set.uIcc_of_le hε1.le]
    exact continuousOn_const.mul (continuousOn_id.rpow_const fun u hu ↦
      Or.inl (lt_of_lt_of_le hε0 hu.1).ne')
  have hg_cont : ContinuousOn g (f '' Set.uIcc ε 1) := by
    have hpos_img : ∀ t ∈ f '' Set.uIcc ε 1, t ≠ 0 := by
      rintro _ ⟨u, hu, rfl⟩; rw [Set.uIcc_of_le hε1.le] at hu
      exact (mul_pos hs (Real.rpow_pos_of_pos (lt_of_lt_of_le hε0 hu.1) _)).ne'
    exact (continuousOn_id.rpow_const fun t ht ↦ Or.inl (hpos_img t ht)).sub
      (Real.continuous_sqrt.comp_continuousOn
        ((continuousOn_id.rpow_const fun t ht ↦ Or.inl (hpos_img t ht)).sub continuousOn_const))
  have hsub := intervalIntegral.integral_comp_mul_deriv' hf_deriv hf'_cont hg_cont
  have hf1 : f 1 = s := by simp [f]
  have hfε : f ε = ρ := by
    simp only [f, ε, ← Real.rpow_mul (div_pos hs hρpos).le,
      show 2 * α * -(1 / (2 * α)) = -1 by field_simp [show α ≠ 0 by linarith],
      Real.rpow_neg_one, inv_div]
    field_simp [hs.ne']
  rw [hf1, hfε, intervalIntegral.integral_symm s ρ] at hsub
  have hcongr : ∫ u in ε..1, (g ∘ f) u * f' u =
      -(s ^ (α + 1) / (2 * α)) *
        ∫ u in ε..1, u ^ (-3 / 2 - 1 / (2 * α)) * (1 - Real.sqrt (1 - u)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hε1.le] at hu
    have hu0 : 0 < u := lt_of_lt_of_le hε0 hu.1
    have hf_sq : (s * u ^ (-(1 / (2 * α)))) ^ (2 * α) = s ^ (2 * α) * u ^ (-1 : ℝ) := by
      rw [Real.mul_rpow hs.le (Real.rpow_pos_of_pos hu0 _).le, ← Real.rpow_mul hu0.le,
        show -(1 / (2 * α)) * (2 * α) = -1 by field_simp [show α ≠ 0 by linarith]]
    have hpow_α : (s * u ^ (-(1 / (2 * α)))) ^ α = s ^ α * u ^ (-(1 / 2 : ℝ)) := by
      rw [Real.mul_rpow hs.le (Real.rpow_pos_of_pos hu0 _).le, ← Real.rpow_mul hu0.le,
        show -(1 / (2 * α)) * α = -(1 / 2 : ℝ) by field_simp [show α ≠ 0 by linarith]]
    have hsqrt_u : Real.sqrt (s ^ (2 * α) * u ^ (-1 : ℝ) - s ^ (2 * α)) =
        s ^ α * u ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 - u) := by
      have hfac : s ^ (2 * α) * u ^ (-1 : ℝ) - s ^ (2 * α) =
          (s ^ α * u ^ (-(1 / 2 : ℝ))) ^ 2 * (1 - u) := by
        rw [mul_pow, ← Real.rpow_two, ← Real.rpow_two, ← Real.rpow_mul hs.le,
          ← Real.rpow_mul hu0.le, show α * 2 = 2 * α by ring,
          show -(1 / 2 : ℝ) * 2 = -1 by ring, Real.rpow_neg_one]
        field_simp [hu0.ne']
      rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    change (g (f u)) * f' u = _
    simp only [g, f, f', hf_sq, hpow_α, hsqrt_u]
    calc (s ^ α * u ^ (-(1 / 2 : ℝ)) - s ^ α * u ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 - u)) *
          (-(s / (2 * α)) * u ^ (-1 - 1 / (2 * α)))
        = -((s ^ α * s) / (2 * α)) *
            ((u ^ (-(1 / 2 : ℝ)) * u ^ (-1 - 1 / (2 * α))) * (1 - Real.sqrt (1 - u))) := by ring
      _ = -(s ^ (α + 1) / (2 * α)) *
            (u ^ (-3 / 2 - 1 / (2 * α)) * (1 - Real.sqrt (1 - u))) := by
          rw [← Real.rpow_add_one hs.ne', ← Real.rpow_add hu0,
            show -(1 / 2 : ℝ) + (-1 - 1 / (2 * α)) = -3 / 2 - 1 / (2 * α) by ring]
  have hsub' : ∫ t in s..ρ, g t = -(∫ u in ε..1, (g ∘ f) u * f' u) := by linear_combination hsub
  have hreg_eq : 2 * ∫ t in s..ρ, g t =
      (s ^ (α + 1) / α) *
        ∫ u in ε..1, u ^ (-3 / 2 - 1 / (2 * α)) * (1 - Real.sqrt (1 - u)) := by
    rw [hsub', hcongr]; ring
  let p : ℝ := -1 / 2 - 1 / (2 * α)
  let U : ℝ → ℝ := fun u ↦ 1 - Real.sqrt (1 - u)
  let U' : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * (1 - u) ^ (-(1 / 2 : ℝ))
  let V : ℝ → ℝ := fun u ↦ (1 / p) * u ^ p
  let V' : ℝ → ℝ := fun u ↦ u ^ (p - 1)
  have hp_ne : p ≠ 0 := by
    dsimp only [p]; intro h; have : 0 < 1 / 2 + 1 / (2 * α) := (by positivity); linarith
  have hU_cont : ContinuousOn U (Set.uIcc ε 1) :=
    continuousOn_const.sub (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub continuousOn_id))
  have hV_cont : ContinuousOn V (Set.uIcc ε 1) := by
    rw [Set.uIcc_of_le hε1.le]
    exact continuousOn_const.mul (continuousOn_id.rpow_const fun u hu ↦
      Or.inl (lt_of_lt_of_le hε0 hu.1).ne')
  have hU_deriv : ∀ u ∈ Set.Ioo (min ε 1) (max ε 1), HasDerivAt U (U' u) u := fun u hu ↦ by
    rw [max_eq_right hε1.le] at hu
    have hr : (fun x : ℝ ↦ Real.sqrt (1 - x)) = fun x ↦ (1 - x) ^ (1 / 2 : ℝ) := by
      ext x; exact Real.sqrt_eq_rpow _
    have hsq : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x))
        ((-1) * (1 / 2 : ℝ) * (1 - u) ^ ((1 / 2 : ℝ) - 1)) u := by
      rw [hr]
      exact ((hasDerivAt_const u 1).sub (hasDerivAt_id u) |>.congr_deriv (by simp)).rpow_const
        (Or.inl (sub_pos.mpr hu.2).ne')
    refine ((hasDerivAt_const u 1).sub hsq).congr_deriv ?_
    simp only [U']; norm_num
  have hV_deriv : ∀ u ∈ Set.Ioo (min ε 1) (max ε 1), HasDerivAt V (V' u) u := fun u hu ↦ by
    rw [min_eq_left hε1.le] at hu
    refine (((hasDerivAt_id u).rpow_const (p := p)
      (Or.inl (lt_trans hε0 hu.1).ne')).const_mul (1 / p)).congr_deriv ?_
    simp only [V', id_eq]; field_simp [hp_ne]
  have hU'_int : IntervalIntegrable U' volume ε 1 := by
    have h0 := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := 1) (b := 1 / 2)
      zero_lt_one (by norm_num) (u := ε) (v := 1) ⟨hε0.le, hε1.le⟩ ⟨by norm_num, by norm_num⟩
    have hcongr' : (fun x : ℝ ↦ (1 / 2 : ℝ) * (x ^ ((1 : ℝ) - 1) * (1 - x) ^ ((1 / 2 : ℝ) - 1)))
        = U' := by ext x; simp only [U', sub_self, Real.rpow_zero, one_mul]; norm_num
    rw [← hcongr']; exact h0.const_mul (1 / 2)
  have hV'_int : IntervalIntegrable V' volume ε 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hε1.le]
    exact continuousOn_id.rpow_const fun u hu ↦ Or.inl (lt_of_lt_of_le hε0 hu.1).ne'
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hU_cont hV_cont
    hU_deriv hV_deriv hU'_int hV'_int
  have hp_eq_val : p = -(α + 1) / (2 * α) := by
    simp only [p]; field_simp [show α ≠ 0 by linarith]; ring
  have hU1V1 : U 1 * V 1 = -(2 * α) / (α + 1) := by
    simp only [U, V, sub_self, Real.sqrt_zero, sub_zero, Real.one_rpow, mul_one, hp_eq_val]
    field_simp [show α ≠ 0 by linarith, show α + 1 ≠ 0 by linarith]
  have hU'_mul_V : ∫ u in ε..1, U' u * V u =
      -(α / (α + 1)) *
        ∫ u in ε..1, u ^ ((1 / 2 - 1 / (2 * α)) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hp_coeff : (1 / 2 : ℝ) * (1 / p) = -(α / (α + 1)) := by
      rw [hp_eq_val]; field_simp [show α ≠ 0 by linarith, show α + 1 ≠ 0 by linarith]
    have hp_exp : p = (1 / 2 - 1 / (2 * α)) - 1 := by simp only [p]; ring
    simp only [U', V, hp_exp, show -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num]
    calc (1 / 2 : ℝ) * (1 - u) ^ ((1 / 2 : ℝ) - 1) *
          (1 / ((1 / 2 : ℝ) - 1 / (2 * α) - 1) * u ^ ((1 / 2 : ℝ) - 1 / (2 * α) - 1))
        = ((1 / 2 : ℝ) * (1 / p)) *
            (u ^ ((1 / 2 - 1 / (2 * α)) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1)) := by
          rw [hp_exp]; ring
      _ = _ := by rw [hp_coeff]
  have hint_swap : ∫ u in ε..1, u ^ (-3 / 2 - 1 / (2 * α)) * (1 - Real.sqrt (1 - u)) =
      ∫ u in ε..1, U u * V' u :=
    intervalIntegral.integral_congr fun u _ ↦ by
      simp only [U, V', show p - 1 = -3 / 2 - 1 / (2 * α) by simp only [p]; ring]; ring
  rw [hint_swap, hibp, hU1V1, hU'_mul_V] at hreg_eq
  dsimp only [g] at hreg_eq
  have hcoeff : -(α + 1) / α * (1 / p) = 2 := by
    rw [hp_eq_val]; field_simp [show α ≠ 0 by linarith, show α + 1 ≠ 0 by linarith]
  rw [hreg_eq]; simp only [U, V, ε]
  calc (s ^ (α + 1) / α) * (-(2 * α) / (α + 1) - (1 - Real.sqrt (1 - (s / ρ) ^ (2 * α))) *
        (1 / p * ((s / ρ) ^ (2 * α)) ^ p) - -(α / (α + 1)) *
        (∫ u in ((s / ρ) ^ (2 * α))..1,
          u ^ ((1 / 2 - 1 / (2 * α)) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1))) +
        2 * s ^ (α + 1) / (α + 1)
      = (s ^ (α + 1) / (α + 1)) *
          ((-(α + 1) / α * (1 / p)) * ((s / ρ) ^ (2 * α)) ^ p *
            (1 - Real.sqrt (1 - (s / ρ) ^ (2 * α))) +
            ∫ u in ((s / ρ) ^ (2 * α))..1,
              u ^ ((1 / 2 - 1 / (2 * α)) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1)) := by
        field_simp [show α ≠ 0 by linarith, show α + 1 ≠ 0 by linarith]; ring
    _ = _ := by rw [hcoeff]; simp only [p]; norm_num

theorem tendsto_cutLeg_reg {α s : ℝ} (hα : 1 < α) (hs : 0 < s) :
    Tendsto (fun ρ : ℝ ↦
        2 * (∫ t in s..ρ, (t ^ α - Real.sqrt (t ^ (2 * α) - s ^ (2 * α)))) +
          2 * s ^ (α + 1) / (α + 1))
      atTop
      (𝓝 (Real.tan (Real.pi / (2 * α)) * Real.sqrt Real.pi * s ^ (α + 1) *
        Real.Gamma (1 + 1 / (2 * α)) / Real.Gamma (3 / 2 + 1 / (2 * α)))) := by
  have hx0 : 0 < 1 / (2 * α) := by positivity
  have hx_half : 0 < 1 / 2 - 1 / (2 * α) := by
    have : 1 / (2 * α) < 1 / 2 := by gcongr; linarith
    linarith
  have hε_lim : Tendsto (fun ρ : ℝ ↦ (s / ρ) ^ (2 * α)) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hpow : Tendsto (fun x : ℝ ↦ x ^ (2 * α)) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow (by linarith : 2 * α ≠ 0)] using
          (Real.continuousAt_rpow_const 0 (2 * α) (Or.inr (by linarith))).tendsto
      exact hpow.comp (tendsto_const_nhds.div_atTop tendsto_id)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      exact Real.rpow_pos_of_pos (div_pos hs hρ) _
  have hboundary : Tendsto (fun ε : ℝ ↦
      2 * ε ^ (-(1 / 2 : ℝ) - 1 / (2 * α)) * (1 - Real.sqrt (1 - ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        2 * ε ^ (-(1 / 2 : ℝ) - 1 / (2 * α)) * (1 - Real.sqrt (1 - ε)) =
          2 * ε ^ (1 / 2 - 1 / (2 * α)) / (1 + Real.sqrt (1 - ε)) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hpos_sum : 0 < 1 + Real.sqrt (1 - ε) := by positivity
      have hdiff_sq : (1 - Real.sqrt (1 - ε)) * (1 + Real.sqrt (1 - ε)) = ε := by
        calc (1 - Real.sqrt (1 - ε)) * (1 + Real.sqrt (1 - ε))
            = 1 - (Real.sqrt (1 - ε)) ^ 2 := by ring
          _ = 1 - (1 - ε) := by rw [Real.sq_sqrt (by linarith [hε.2])]
          _ = ε := by ring
      rw [eq_div_of_mul_eq hpos_sum.ne' hdiff_sq, ← mul_div_assoc, mul_assoc (2 : ℝ),
        ← Real.rpow_add_one hε.1.ne',
        show -(1 / 2 : ℝ) - 1 / (2 * α) + 1 = 1 / 2 - 1 / (2 * α) by ring]
    have hnum : Tendsto (fun ε : ℝ ↦ 2 * ε ^ (1 / 2 - 1 / (2 * α))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hp := (Real.continuousAt_rpow_const 0 (1 / 2 - 1 / (2 * α)) (Or.inr hx_half.le)).tendsto
      rw [Real.zero_rpow hx_half.ne'] at hp
      simpa using (tendsto_const_nhds (x := (2 : ℝ)).mul hp).mono_left nhdsWithin_le_nhds
    have hden : Tendsto (fun ε : ℝ ↦ 1 + Real.sqrt (1 - ε)) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
      have hc : Continuous (fun ε : ℝ ↦ 1 + Real.sqrt (1 - ε)) := by fun_prop
      have h2 : (1 : ℝ) + Real.sqrt (1 - 0) = 2 := by norm_num
      exact h2 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim0 : Tendsto (fun ε : ℝ ↦ (2 * ε ^ (1 / 2 - 1 / (2 * α))) / (1 + Real.sqrt (1 - ε)))
        (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) / 2)) := hnum.div hden (by norm_num)
    rw [zero_div] at hlim0
    exact Tendsto.congr' (hev.mono fun _ h ↦ h.symm) hlim0
  have hint_lim : Tendsto (fun ε : ℝ ↦
      ∫ u in ε..1, u ^ ((1 / 2 - 1 / (2 * α)) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.Gamma (1 / 2 - 1 / (2 * α)) * Real.Gamma (1 / 2) /
        Real.Gamma (1 - 1 / (2 * α)))) := by
    have hint0 := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := 1 / 2 - 1 / (2 * α))
      (b := 1 / 2) hx_half (by norm_num) (u := 0) (v := 1)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hc := intervalIntegral.continuousOn_primitive_interval' hint0.symm
      (a := (1 : ℝ)) (by simp)
    have hcont : ContinuousOn (fun ε : ℝ ↦
        ∫ u in ε..1, u ^ ((1 / 2 - 1 / (2 * α)) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1))
        (Set.Icc 0 1) := by
      have hsymm : (fun ε : ℝ ↦ ∫ u in ε..1, u ^ ((1 / 2 - 1 / (2 * α)) - 1) *
          (1 - u) ^ ((1 / 2 : ℝ) - 1)) =
          fun ε ↦ -(∫ u in (1 : ℝ)..ε, u ^ ((1 / 2 - 1 / (2 * α)) - 1) *
            (1 - u) ^ ((1 / 2 : ℝ) - 1)) := by ext ε; exact intervalIntegral.integral_symm _ _
      rw [hsymm]; simpa [Set.uIcc_of_le zero_le_one] using hc.neg
    have hIoo := (hcont.continuousWithinAt ⟨le_rfl, zero_le_one⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx; exact ⟨hx.1.le, hx.2.le⟩))
    rw [real_betaIntegral_eq hx_half (by norm_num),
      show (1 / 2 - 1 / (2 * α)) + 1 / 2 = 1 - 1 / (2 * α) by ring] at hIoo
    exact hIoo
  have hgamma_eq : (s ^ (α + 1) / (α + 1)) *
      (Real.Gamma (1 / 2 - 1 / (2 * α)) * Real.Gamma (1 / 2) / Real.Gamma (1 - 1 / (2 * α))) =
      Real.tan (Real.pi / (2 * α)) * Real.sqrt Real.pi * s ^ (α + 1) *
        Real.Gamma (1 + 1 / (2 * α)) / Real.Gamma (3 / 2 + 1 / (2 * α)) := by
    set x : ℝ := 1 / (2 * α)
    have hx_lt : x < 1 / 2 := by simp only [x]; gcongr; linarith
    have hrefl1 := Real.Gamma_mul_Gamma_one_sub (1 / 2 - x)
    have hrefl2 := Real.Gamma_mul_Gamma_one_sub x
    rw [show Real.pi * (1 / 2 - x) = Real.pi / 2 - Real.pi * x by ring, Real.sin_pi_div_two_sub,
      show 1 - (1 / 2 - x) = 1 / 2 + x by ring] at hrefl1
    have hg1 : Real.Gamma (1 / 2 + x) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hg3 : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx0).ne'
    have hg4 : Real.Gamma (3 / 2 + x) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hcos_pos : Real.cos (Real.pi * x) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩).ne'
    have hsin_pos : Real.sin (Real.pi * x) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0) (by nlinarith [Real.pi_pos])).ne'
    have hG1 : Real.Gamma (1 / 2 - x) =
        Real.pi / (Real.cos (Real.pi * x) * Real.Gamma (1 / 2 + x)) :=
      eq_div_of_mul_eq (mul_ne_zero hcos_pos hg1) (by
        calc Real.Gamma (1 / 2 - x) * (Real.cos (Real.pi * x) * Real.Gamma (1 / 2 + x))
            = (Real.Gamma (1 / 2 - x) * Real.Gamma (1 / 2 + x)) * Real.cos (Real.pi * x) := by ring
          _ = (Real.pi / Real.cos (Real.pi * x)) * Real.cos (Real.pi * x) := by rw [hrefl1]
          _ = Real.pi := div_mul_cancel₀ _ hcos_pos)
    have hG2 : Real.Gamma (1 - x) = Real.pi / (Real.sin (Real.pi * x) * Real.Gamma x) :=
      eq_div_of_mul_eq (mul_ne_zero hsin_pos hg3) (by
        calc Real.Gamma (1 - x) * (Real.sin (Real.pi * x) * Real.Gamma x)
            = (Real.Gamma x * Real.Gamma (1 - x)) * Real.sin (Real.pi * x) := by ring
          _ = (Real.pi / Real.sin (Real.pi * x)) * Real.sin (Real.pi * x) := by rw [hrefl2]
          _ = Real.pi := div_mul_cancel₀ _ hsin_pos)
    have hadd1 : Real.Gamma (1 + x) = x * Real.Gamma x := by
      rw [add_comm, Real.Gamma_add_one hx0.ne']
    have hadd2 : Real.Gamma (3 / 2 + x) = (1 / 2 + x) * Real.Gamma (1 / 2 + x) := by
      rw [show (3 / 2 : ℝ) + x = (1 / 2 + x) + 1 by ring, Real.Gamma_add_one (by positivity)]
    have hαx : 1 / 2 + x = (α + 1) * x := by simp only [x]; field_simp [show α ≠ 0 by linarith]
    rw [Real.Gamma_one_half_eq, hG1, hG2, hadd1, hadd2, hαx, Real.tan_eq_sin_div_cos,
      show Real.pi / (2 * α) = Real.pi * x by simp only [x]; ring]
    field_simp [show α + 1 ≠ 0 by linarith, hx0.ne', hcos_pos, hsin_pos, hg1, hg3, hg4,
      Real.pi_pos.ne']
  have hprod := (tendsto_const_nhds (x := s ^ (α + 1) / (α + 1))).mul
    (((hboundary.add hint_lim).comp hε_lim))
  rw [zero_add, hgamma_eq] at hprod
  refine Tendsto.congr' ?_ hprod
  filter_upwards [eventually_gt_atTop s] with ρ hρ
  exact (cutLeg_reg_formula hα hs hρ).symm

end CutLegBeta

/-! ### Arches `\bar{c}_2^±(ρ)` and cancellation at `Ω = π / (2α + 2)` -/

section ArchesCircumference

/-- Integrand `√p(ρ e^{iθ}) * (i ρ e^{iθ})` along the circular arch of radius `ρ`. -/
noncomputable def archIntegrand (α s ρ θ : ℝ) : ℂ :=
  sqrtMShGPot α s ((ρ : ℂ) * Complex.exp (I * (θ : ℂ))) *
    (I * (ρ : ℂ) * Complex.exp (I * (θ : ℂ)))

lemma archIntegrand_def (α s ρ θ : ℝ) :
    archIntegrand α s ρ θ =
      sqrtMShGPot α s ((ρ : ℂ) * Complex.exp (I * (θ : ℂ))) *
        (I * (ρ : ℂ) * Complex.exp (I * (θ : ℂ))) := by
  rfl

lemma archIntegrand_conj {α s ρ θ : ℝ} (hα : 1 < α) (hs : 0 < s) (hρ : 0 < ρ)
    (hθ0 : θ ≠ 0) (hθ : |θ| < Real.pi / (2 * α)) :
    archIntegrand α s ρ (-θ) = conj (archIntegrand α s ρ θ) := by
  have hmem := polar_mem_cutSector (s := s) hα hρ hθ0 hθ
  have hconj_z : (ρ : ℂ) * Complex.exp (I * ((-θ : ℝ) : ℂ)) =
      conj ((ρ : ℂ) * Complex.exp (I * (θ : ℂ))) := by
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, ofReal_neg]
    congr 2; ring
  have hconj_dz : I * (ρ : ℂ) * Complex.exp (I * ((-θ : ℝ) : ℂ)) =
      -conj (I * (ρ : ℂ) * Complex.exp (I * (θ : ℂ))) := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_conj, ofReal_neg]
    ring
  rw [archIntegrand_def, archIntegrand_def, hconj_z, sqrtMShGPot_conj hα hs hmem, hconj_dz,
    neg_mul_neg, ← map_mul]

/-- Regularized upper arch `\int_{\Omega}^{\delta}` along `\bar{c}_2^-(ρ)`. -/
noncomputable def upperArchTrunc (α s ρ Ω δ : ℝ) : ℂ :=
  ∫ θ in Ω..δ, archIntegrand α s ρ θ

/-- Regularized lower arch `\int_{-\delta}^{-\Omega}` along `\bar{c}_2^+(ρ)`. -/
noncomputable def lowerArchTrunc (α s ρ Ω δ : ℝ) : ℂ :=
  ∫ θ in (-δ)..(-Ω), archIntegrand α s ρ θ

/-- Sum of the upper and lower arch integrals along `\bar{c}_2^-(ρ) ∪ \bar{c}_2^+(ρ)`. -/
noncomputable def barArchSum (α s ρ Ω : ℝ) : ℂ :=
  (∫ θ in Ω..0, archIntegrand α s ρ θ) + (∫ θ in 0..(-Ω), archIntegrand α s ρ θ)

lemma barArchSum_def (α s ρ Ω : ℝ) :
    barArchSum α s ρ Ω =
      (∫ θ in Ω..0, archIntegrand α s ρ θ) + (∫ θ in 0..(-Ω), archIntegrand α s ρ θ) := by
  rfl

private lemma integrableOn_archIntegrand_Ioc {α s ρ Ω : ℝ} (hα : 1 < α) (hs : 0 < s)
    (hρ : 0 < ρ) (hΩ : Ω < Real.pi / (2 * α)) :
    IntegrableOn (archIntegrand α s ρ) (Set.Ioc 0 Ω) volume := by
  have hcont : ContinuousOn (archIntegrand α s ρ) (Set.Ioc 0 Ω) := by
    intro θ hθ
    have hθ_abs : |θ| < Real.pi / (2 * α) := by
      rw [abs_of_pos hθ.1]; exact lt_of_le_of_lt hθ.2 hΩ
    have hmem := polar_mem_cutSector (s := s) hα hρ hθ.1.ne' hθ_abs
    have hd : DifferentiableAt ℂ (fun z : ℂ ↦
        sqrtMShGPot α s z * (I * z)) ((ρ : ℂ) * Complex.exp (I * (θ : ℂ))) :=
      (differentiableAt_sqrtMShGPot hα hs hmem).mul
        ((differentiableAt_const I).mul differentiableAt_id)
    have hcongr : (fun t : ℝ ↦ sqrtMShGPot α s ((ρ : ℂ) * Complex.exp (I * (t : ℂ))) *
        (I * ((ρ : ℂ) * Complex.exp (I * (t : ℂ))))) = archIntegrand α s ρ := by
      ext t; simp only [archIntegrand_def]; ring
    rw [← hcongr]
    exact (ContinuousAt.comp (g := fun z : ℂ ↦ sqrtMShGPot α s z * (I * z))
      (f := fun t : ℝ ↦ (ρ : ℂ) * Complex.exp (I * (t : ℂ)))
      hd.continuousAt (by fun_prop)).continuousWithinAt
  refine MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top
    (hcont.aestronglyMeasurable measurableSet_Ioc) (Real.sqrt (ρ ^ (2 * α) + s ^ (2 * α)) * ρ) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
  rw [archIntegrand_def, norm_mul, norm_I_mul_polar hρ.le θ]
  refine mul_le_mul_of_nonneg_right ?_ hρ.le
  have hle := norm_sqrtMShGPot_le (α := α) hs.le ((ρ : ℂ) * Complex.exp (I * (θ : ℂ)))
  rwa [norm_polar hρ.le θ] at hle

lemma tendsto_upperArchTrunc {α s ρ Ω : ℝ} (hα : 1 < α) (hs : 0 < s) (hρ : 0 < ρ)
    (hΩ0 : 0 < Ω) (hΩ : Ω < Real.pi / (2 * α)) :
    Tendsto (upperArchTrunc α s ρ Ω) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ θ in Ω..0, archIntegrand α s ρ θ)) := by
  have hint : IntegrableOn (archIntegrand α s ρ) (Set.uIcc 0 Ω) volume := by
    rw [Set.uIcc_of_le hΩ0.le, integrableOn_Icc_iff_integrableOn_Ioc]
    exact integrableOn_archIntegrand_Ioc hα hs hρ hΩ
  have hprim := intervalIntegral.continuousOn_primitive_interval_left hint
  rw [Set.uIcc_of_le hΩ0.le] at hprim
  have h0 := (hprim.continuousWithinAt ⟨le_rfl, hΩ0.le⟩).tendsto.mono_left
    (nhdsWithin_le_iff.mpr (by
      filter_upwards [Ioo_mem_nhdsGT hΩ0] with δ hδ; exact ⟨hδ.1.le, hδ.2.le⟩))
  have hfun : (fun δ : ℝ ↦ -(∫ θ in δ..Ω, archIntegrand α s ρ θ)) =
      upperArchTrunc α s ρ Ω := by
    ext δ; dsimp only [upperArchTrunc]
    rw [intervalIntegral.integral_symm (f := archIntegrand α s ρ) (μ := volume) δ Ω]
  have h0' : Tendsto (upperArchTrunc α s ρ Ω) (𝓝[>] (0 : ℝ))
      (𝓝 (-(∫ θ in (0 : ℝ)..Ω, archIntegrand α s ρ θ))) := hfun ▸ h0.neg
  rw [intervalIntegral.integral_symm (f := archIntegrand α s ρ) (μ := volume) 0 Ω]
  exact h0'

private lemma lowerArch_eq_conj_upperArch {α s ρ Ω : ℝ} (hα : 1 < α) (hs : 0 < s) (hρ : 0 < ρ)
    (hΩ0 : 0 < Ω) (hΩ : Ω < Real.pi / (2 * α)) :
    (∫ θ in (0 : ℝ)..(-Ω), archIntegrand α s ρ θ) =
      conj (∫ θ in Ω..0, archIntegrand α s ρ θ) := by
  have hcongr : ∫ θ in (0 : ℝ)..Ω, archIntegrand α s ρ (-θ) =
      ∫ θ in (0 : ℝ)..Ω, conj (archIntegrand α s ρ θ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le hΩ0.le fun θ hθ ↦ ?_
    have hθ_abs : |θ| < Real.pi / (2 * α) := by rw [abs_of_pos hθ.1]; exact lt_trans hθ.2 hΩ
    exact archIntegrand_conj hα hs hρ hθ.1.ne' hθ_abs
  have hcomp :=
    intervalIntegral.integral_comp_neg (f := archIntegrand α s ρ) (a := 0) (b := Ω)
  rw [neg_zero] at hcomp
  rw [← neg_inj,
    ← intervalIntegral.integral_symm (f := archIntegrand α s ρ) (μ := volume) 0 (-Ω),
    ← hcomp, hcongr, intervalIntegral.intervalIntegral_conj,
    intervalIntegral.integral_symm (f := archIntegrand α s ρ) (μ := volume) 0 Ω,
    map_neg, neg_neg]

lemma tendsto_lowerArchTrunc {α s ρ Ω : ℝ} (hα : 1 < α) (hs : 0 < s) (hρ : 0 < ρ)
    (hΩ0 : 0 < Ω) (hΩ : Ω < Real.pi / (2 * α)) :
    Tendsto (lowerArchTrunc α s ρ Ω) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ θ in (0 : ℝ)..(-Ω), archIntegrand α s ρ θ)) := by
  have hup := tendsto_upperArchTrunc hα hs hρ hΩ0 hΩ
  have heq : ∀ δ ∈ Set.Ioo (0 : ℝ) Ω,
      lowerArchTrunc α s ρ Ω δ = conj (upperArchTrunc α s ρ Ω δ) := by
    intro δ hδ
    have hcongr : ∫ θ in δ..Ω, archIntegrand α s ρ (-θ) =
        ∫ θ in δ..Ω, conj (archIntegrand α s ρ θ) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le hδ.2.le] at hθ
      have hθ_pos : 0 < θ := lt_of_lt_of_le hδ.1 hθ.1
      have hθ_abs : |θ| < Real.pi / (2 * α) := by
        rw [abs_of_pos hθ_pos]; exact lt_of_le_of_lt hθ.2 hΩ
      exact archIntegrand_conj hα hs hρ hθ_pos.ne' hθ_abs
    have hcomp :=
      intervalIntegral.integral_comp_neg (f := archIntegrand α s ρ) (a := δ) (b := Ω)
    rw [lowerArchTrunc, ← neg_inj,
      ← intervalIntegral.integral_symm (f := archIntegrand α s ρ) (μ := volume) (-δ) (-Ω),
      ← hcomp, hcongr, intervalIntegral.intervalIntegral_conj, upperArchTrunc,
      intervalIntegral.integral_symm (f := archIntegrand α s ρ) (μ := volume) Ω δ,
      map_neg]
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      lowerArchTrunc α s ρ Ω δ = conj (upperArchTrunc α s ρ Ω δ) :=
    Eventually.mono (Ioo_mem_nhdsGT hΩ0) heq
  rw [lowerArch_eq_conj_upperArch hα hs hρ hΩ0 hΩ]
  exact Tendsto.congr' (hev.mono fun _ h ↦ h.symm)
    ((Complex.continuous_conj.tendsto _).comp hup)

lemma barArchSum_eq_two_re {α s ρ Ω : ℝ} (hα : 1 < α) (hs : 0 < s) (hρ : 0 < ρ)
    (hΩ0 : 0 < Ω) (hΩ : Ω < Real.pi / (2 * α)) :
    barArchSum α s ρ Ω = ((2 * (∫ θ in Ω..0, archIntegrand α s ρ θ).re : ℝ) : ℂ) := by
  rw [barArchSum_def, lowerArch_eq_conj_upperArch hα hs hρ hΩ0 hΩ, Complex.add_conj]

theorem tendsto_barArchSum_sub {α s Ω : ℝ} (hα : 1 < α) (hs : 0 < s)
    (hΩ0 : 0 < Ω) (hΩ : Ω ≤ Real.pi / (2 * α + 2)) :
    Tendsto (fun ρ : ℝ ↦
        barArchSum α s ρ Ω -
          (((2 - 2 * Real.cos (Ω * (α + 1))) * ρ ^ (α + 1) / (α + 1) : ℝ) : ℂ))
      atTop (𝓝 0) := by
  have hΩ_sec : Ω < Real.pi / (2 * α) :=
    lt_of_le_of_lt hΩ (div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith))
  let lead : ℝ → ℝ → ℂ := fun ρ θ ↦
    ((ρ ^ (α + 1) : ℝ) : ℂ) * (I * Complex.exp (I * ((α + 1 : ℝ) : ℂ) * (θ : ℂ)))
  have hlead_int : ∀ {ρ : ℝ}, 0 < ρ →
      ∫ θ in Ω..0, lead ρ θ =
        ((ρ ^ (α + 1) / (α + 1) : ℝ) : ℂ) *
          (1 - Complex.exp (I * ((α + 1 : ℝ) : ℂ) * (Ω : ℂ))) := by
    intro ρ _
    let F : ℝ → ℂ := fun θ ↦
      Complex.exp (I * ((α + 1 : ℝ) : ℂ) * (θ : ℂ)) / ((α + 1 : ℝ) : ℂ)
    have hF_deriv : ∀ θ ∈ Set.uIcc Ω 0,
        HasDerivAt F (I * Complex.exp (I * ((α + 1 : ℝ) : ℂ) * (θ : ℂ))) θ := fun θ _ ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ I * ((α + 1 : ℝ) : ℂ) * (t : ℂ))
          (I * ((α + 1 : ℝ) : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (I * ((α + 1 : ℝ) : ℂ))
      refine (hd.cexp.div_const ((α + 1 : ℝ) : ℂ)).congr_deriv ?_
      have hα1 : ((α + 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
      field_simp [hα1]
    have hint_exp : IntervalIntegrable
        (fun θ : ℝ ↦ I * Complex.exp (I * ((α + 1 : ℝ) : ℂ) * (θ : ℂ))) volume Ω 0 :=
      (by fun_prop : Continuous fun θ : ℝ ↦
        I * Complex.exp (I * ((α + 1 : ℝ) : ℂ) * (θ : ℂ))).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_exp]
    simp only [F, ofReal_zero, mul_zero, Complex.exp_zero]; push_cast; ring
  have hbound : ∀ᶠ ρ : ℝ in atTop,
      ‖barArchSum α s ρ Ω -
        (((2 - 2 * Real.cos (Ω * (α + 1))) * ρ ^ (α + 1) / (α + 1) : ℝ) : ℂ)‖ ≤
        2 * Ω * s ^ (2 * α) * ρ ^ (1 - α) := by
    filter_upwards [eventually_gt_atTop (2 * s)] with ρ hρ
    have hρpos : 0 < ρ := by linarith
    have hlead_re :
        2 * (∫ θ in Ω..0, lead ρ θ).re =
          (2 - 2 * Real.cos (Ω * (α + 1))) * ρ ^ (α + 1) / (α + 1) := by
      rw [hlead_int hρpos, show I * ((α + 1 : ℝ) : ℂ) * (Ω : ℂ) =
        (((α + 1) * Ω : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [mul_re, ofReal_re, sub_re, one_re, add_re, ofReal_im, I_re, mul_zero, I_im,
        mul_one, sub_self, add_zero, sub_zero, zero_mul]
      rw [mul_comm (α + 1) Ω]; ring
    rw [barArchSum_eq_two_re hα hs hρpos hΩ0 hΩ_sec, ← hlead_re, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos zero_lt_two,
      ← Complex.sub_re]
    refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) zero_le_two).trans ?_
    have hint_a : IntervalIntegrable (archIntegrand α s ρ) volume Ω 0 :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hΩ0.le).mpr
        (integrableOn_archIntegrand_Ioc hα hs hρpos hΩ_sec)).symm
    have hint_l : IntervalIntegrable (lead ρ) volume Ω 0 :=
      (by fun_prop : Continuous (lead ρ)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hint_a hint_l]
    have hnorm_pt : ∀ θ ∈ Set.uIoc Ω 0,
        ‖archIntegrand α s ρ θ - lead ρ θ‖ ≤ s ^ (2 * α) * ρ ^ (1 - α) := by
      intro θ hθ
      rw [Set.uIoc_of_ge hΩ0.le] at hθ
      have hlead_eq : lead ρ θ =
          ((ρ : ℂ) ^ (α : ℂ) * Complex.exp (I * (α : ℂ) * (θ : ℂ))) *
            (I * (ρ : ℂ) * Complex.exp (I * (θ : ℂ))) := by
        simp only [lead, ← Complex.ofReal_cpow hρpos.le α, Real.rpow_add_one hρpos.ne']
        rw [show ((ρ ^ α * ρ : ℝ) : ℂ) * (I * Complex.exp (I * ((α + 1 : ℝ) : ℂ) * (θ : ℂ))) =
            ((ρ ^ α : ℝ) : ℂ) * (I * (ρ : ℂ) *
              Complex.exp (I * (α : ℂ) * (θ : ℂ) + I * (θ : ℂ))) by push_cast; ring,
          Complex.exp_add]; ring
      rw [archIntegrand_def, hlead_eq, ← sub_mul, norm_mul, norm_I_mul_polar hρpos.le θ]
      have h1 := norm_sqrtMShGPot_polar_upper_sub_le hα hs hρ hθ.1 (le_trans hθ.2 hΩ)
      calc ‖sqrtMShGPot α s ((ρ : ℂ) * Complex.exp (I * (θ : ℂ))) -
            (ρ : ℂ) ^ (α : ℂ) * Complex.exp (I * (α : ℂ) * (θ : ℂ))‖ * ρ
          ≤ (s ^ (2 * α) * ρ ^ (-α)) * ρ := mul_le_mul_of_nonneg_right h1 hρpos.le
        _ = s ^ (2 * α) * ρ ^ (1 - α) := by
            rw [mul_assoc (s ^ (2 * α)), ← Real.rpow_add_one hρpos.ne']; congr 2; ring
    have hint_n := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_pt
    rw [zero_sub, abs_neg, abs_of_pos hΩ0] at hint_n
    calc 2 * ‖∫ θ in Ω..0, (archIntegrand α s ρ θ - lead ρ θ)‖
        ≤ 2 * (s ^ (2 * α) * ρ ^ (1 - α) * Ω) := mul_le_mul_of_nonneg_left hint_n zero_le_two
      _ = 2 * Ω * s ^ (2 * α) * ρ ^ (1 - α) := by ring
  have hlim0 : Tendsto (fun ρ : ℝ ↦ 2 * Ω * s ^ (2 * α) * ρ ^ (1 - α)) atTop (𝓝 0) := by
    have hr := tendsto_rpow_neg_atTop (show 0 < α - 1 by linarith)
    rw [show (fun ρ : ℝ ↦ 2 * Ω * s ^ (2 * α) * ρ ^ (1 - α)) =
        fun ρ ↦ 2 * Ω * s ^ (2 * α) * ρ ^ (-(α - 1)) by ext ρ; congr 2; ring]
    simpa using (tendsto_const_nhds (x := 2 * Ω * s ^ (2 * α))).mul hr
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
      (.of_forall fun _ ↦ norm_nonneg _) hbound)

/-- The full regularized contour integral `∫_{\bar{Γ}_2(ρ)} √p(z, s) dz` combining the cut
legs `\bar{\gamma}_2` and the anti-Stokes arches `\bar{c}_2^±(ρ)` at `Ω = π / (2 * α + 2)`. -/
noncomputable def barGamma2Integral (α s ρ : ℝ) : ℂ :=
  (cutLegIntegral α s ρ : ℂ) + barArchSum α s ρ (Real.pi / (2 * α + 2))

lemma barGamma2Integral_def (α s ρ : ℝ) :
    barGamma2Integral α s ρ =
      (cutLegIntegral α s ρ : ℂ) + barArchSum α s ρ (Real.pi / (2 * α + 2)) := by
  rfl

theorem tendsto_barGamma2Integral {α s : ℝ} (hα : 1 < α) (hs : 0 < s) :
    Tendsto (fun ρ : ℝ ↦ barGamma2Integral α s ρ) atTop
      (𝓝 ((1 / 2 * Real.tan (Real.pi / (2 * α)) * odeImVolume α s : ℝ) : ℂ)) := by
  let Ω : ℝ := Real.pi / (2 * α + 2)
  have hΩ0 : 0 < Ω := by positivity
  have hcos_eq : Real.cos (Ω * (α + 1)) = 0 := by
    rw [show Ω * (α + 1) = Real.pi / 2 by
      simp only [Ω]; field_simp [show α + 1 ≠ 0 by linarith], Real.cos_pi_div_two]
  have hsplit : ∀ᶠ ρ : ℝ in atTop,
      barGamma2Integral α s ρ =
        ((2 * (∫ t in s..ρ, (t ^ α - Real.sqrt (t ^ (2 * α) - s ^ (2 * α)))) +
            2 * s ^ (α + 1) / (α + 1) : ℝ) : ℂ) +
          (barArchSum α s ρ Ω -
            (((2 - 2 * Real.cos (Ω * (α + 1))) * ρ ^ (α + 1) / (α + 1) : ℝ) : ℂ)) := by
    filter_upwards [eventually_ge_atTop s] with ρ hρ
    rw [barGamma2Integral_def, cutLegIntegral_eq_reg (by linarith) hρ, hcos_eq]
    push_cast; ring
  have hlim1 : Tendsto (fun ρ : ℝ ↦
      ((2 * (∫ t in s..ρ, (t ^ α - Real.sqrt (t ^ (2 * α) - s ^ (2 * α)))) +
          2 * s ^ (α + 1) / (α + 1) : ℝ) : ℂ))
      atTop (𝓝 ((1 / 2 * Real.tan (Real.pi / (2 * α)) * odeImVolume α s : ℝ) : ℂ)) := by
    have h1 := (Complex.continuous_ofReal.tendsto _).comp (tendsto_cutLeg_reg hα hs)
    have heq : 1 / 2 * Real.tan (Real.pi / (2 * α)) * odeImVolume α s =
        Real.tan (Real.pi / (2 * α)) * Real.sqrt Real.pi * s ^ (α + 1) *
          Real.Gamma (1 + 1 / (2 * α)) / Real.Gamma (3 / 2 + 1 / (2 * α)) := by
      rw [odeImVolume_def]; ring
    rwa [← heq] at h1
  have hsum := hlim1.add (tendsto_barArchSum_sub hα hs hΩ0 le_rfl)
  rw [add_zero] at hsum
  exact Tendsto.congr' (hsplit.mono fun _ h ↦ h.symm) hsum

/-- The classical ODE/IM circumference quantity `(2 / tan(π / (2α))) * ∫_{\bar{Γ}_2(ρ)} √p dz`. -/
noncomputable def classicalMR (α s ρ : ℝ) : ℂ :=
  ((2 / Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ) * barGamma2Integral α s ρ

lemma classicalMR_def (α s ρ : ℝ) :
    classicalMR α s ρ =
      ((2 / Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ) * barGamma2Integral α s ρ := by
  rfl

theorem tendsto_classicalMR {α s : ℝ} (hα : 1 < α) (hs : 0 < s) :
    Tendsto (fun ρ : ℝ ↦ classicalMR α s ρ) atTop (𝓝 (odeImVolume α s : ℂ)) := by
  have htan : Real.tan (Real.pi / (2 * α)) ≠ 0 :=
    (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by gcongr; linarith)).ne'
  have hmul := tendsto_const_nhds (x := ((2 / Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ)).mul
    (tendsto_barGamma2Integral hα hs)
  have heq : ((2 / Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ) *
      ((1 / 2 * Real.tan (Real.pi / (2 * α)) * odeImVolume α s : ℝ) : ℂ) =
      (odeImVolume α s : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; field_simp [htan]
  rwa [heq] at hmul

end ArchesCircumference

/-! ### The `w`-plane circumference identity -/

section WPlane

/-- The `w`-plane endpoint difference `w(A') - w(A) = ∫_{Γ₂(ρ)} (-sqrtMShGPot α s z) dz` along
`Γ₂(ρ)` using the branch `sqrtMShGPotNeg` (giving `w(A') - w(A) > 0` in the upper half
`w`-plane). -/
noncomputable def wMapDiff (α s ρ : ℝ) : ℂ :=
  (cutLegIntegral α s ρ : ℂ) +
    ((∫ θ in (-Real.pi / (2 * α + 2))..0, -archIntegrand α s ρ θ) +
      (∫ θ in 0..(Real.pi / (2 * α + 2)), -archIntegrand α s ρ θ))

lemma wMapDiff_def (α s ρ : ℝ) :
    wMapDiff α s ρ =
      (cutLegIntegral α s ρ : ℂ) +
        ((∫ θ in (-Real.pi / (2 * α + 2))..0, -archIntegrand α s ρ θ) +
          (∫ θ in 0..(Real.pi / (2 * α + 2)), -archIntegrand α s ρ θ)) := by
  rfl

lemma wMapDiff_eq_barGamma2Integral (α s ρ : ℝ) :
    wMapDiff α s ρ = barGamma2Integral α s ρ := by
  rw [wMapDiff_def, barGamma2Integral_def, barArchSum_def]
  congr 1
  simp only [intervalIntegral.integral_neg, intervalIntegral.integral_symm 0]
  rw [neg_div]; ring

lemma wMapDiff_conj_eq {α s ρ : ℝ} (hα : 1 < α) (hs : 0 < s) (hρ : 0 < ρ) :
    conj (wMapDiff α s ρ) = wMapDiff α s ρ := by
  have hΩ0 : 0 < Real.pi / (2 * α + 2) := by positivity
  have hΩ : Real.pi / (2 * α + 2) < Real.pi / (2 * α) :=
    div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  rw [wMapDiff_eq_barGamma2Integral, barGamma2Integral_def,
    barArchSum_eq_two_re hα hs hρ hΩ0 hΩ, ← Complex.ofReal_add, Complex.conj_ofReal]

lemma tendsto_wMapDiff {α s : ℝ} (hα : 1 < α) (hs : 0 < s) :
    Tendsto (fun ρ : ℝ ↦ wMapDiff α s ρ) atTop
      (𝓝 ((1 / 2 * Real.tan (Real.pi / (2 * α)) * odeImVolume α s : ℝ) : ℂ)) := by
  simpa only [wMapDiff_eq_barGamma2Integral] using tendsto_barGamma2Integral hα hs

theorem tendsto_two_mul_wMapDiff {α s : ℝ} (hα : 1 < α) (hs : 0 < s) :
    Tendsto (fun ρ : ℝ ↦ 2 * wMapDiff α s ρ) atTop
      (𝓝 ((odeImVolume α s * Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ)) ∧
    Tendsto (fun ρ : ℝ ↦ 2 * conj (wMapDiff α s ρ)) atTop
      (𝓝 ((odeImVolume α s * Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ)) := by
  have h1 : Tendsto (fun ρ : ℝ ↦ 2 * wMapDiff α s ρ) atTop
      (𝓝 ((odeImVolume α s * Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ)) := by
    have hm := tendsto_const_nhds (x := (2 : ℂ)).mul (tendsto_wMapDiff hα hs)
    have heq : (2 : ℂ) * ((1 / 2 * Real.tan (Real.pi / (2 * α)) * odeImVolume α s : ℝ) : ℂ) =
        ((odeImVolume α s * Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ) := by
      push_cast; ring
    rwa [heq] at hm
  have h2 : Tendsto (fun ρ : ℝ ↦ 2 * conj (wMapDiff α s ρ)) atTop
      (𝓝 ((odeImVolume α s * Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ)) := by
    refine Tendsto.congr' ?_ h1
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    rw [wMapDiff_conj_eq hα hs hρ]
  exact ⟨h1, h2⟩

lemma wMapDiff_limit_pos {α s : ℝ} (hα : 1 < α) (hs : 0 < s) :
    0 < 1 / 2 * Real.tan (Real.pi / (2 * α)) * odeImVolume α s := by
  have htan := Real.tan_pos_of_pos_of_lt_pi_div_two (show 0 < Real.pi / (2 * α) by positivity)
    (by gcongr; linarith)
  have hvol := odeImVolume_pos (α := α) (by linarith) hs
  exact mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) htan) hvol

end WPlane

end Papers.arxiv_2212_13957
