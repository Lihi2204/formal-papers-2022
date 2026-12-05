module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zewen Shen, Kirill Serkh, "Rapid evaluation
   of Newtonian potentials on planar domains", arXiv:2208.10443,
   https://arxiv.org/abs/2208.10443, DOI: https://doi.org/10.1137/22M1526666. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10443.HelsingOjala
public import TauCeti.Analysis.Contour.Winding.Number.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Contour.Winding.Integer

/-!
# Helsing–Ojala `[-1, 1]` Endpoint Recurrences and Winding-Number Correction

Formalization of the `[-1, 1]` endpoint specialization of Section 2.2 (`\label{sec:helsing}`,
eqs. (9a)–(9c) at `test225.tex:448–465`) of `arXiv:2208.10443v4`:
closed return loop `unitReturnLoop γ b`, integer winding-number correction `2πi N_x`, eqs. (9a)–(9c)
for `slitPlane` and continuous branches, and upper-semicircle counterexamples at `x = i / 2`
(`N_x = -1`). All declarations live in `namespace Papers.arxiv_2208_10443`.

## Main declarations

* `unitReturnLoop`, `unitReturnLoop_def`, `unitReturnLoop_apply_le`, `unitReturnLoop_apply_gt`.
* `helsingOjala_cauchy_unitEndpoints_zero`, `helsingOjala_cauchy_unitEndpoints_succ`,
  `helsingOjala_log_unitEndpoints_of_slitPlane`, `helsingOjala_log_unitEndpoints_of_branch`.
* `upperSemicircle_unitEndpoints_witness`, `upperSemicircle_log_recurrence_ne_of_slitPlane_false`,
  `upperSemicircle_principalLog_recurrence_false`.

## Formalization notes

1. **Branch-cut / winding-number correction in eq. (9c) when `N_x ≠ 0`
   (`test225.tex:457–465`, `arXiv:2208.10443v4`)**:
   - The slit-plane formula `helsingOjala_log_unitEndpoints_of_slitPlane` assumes
     `γ t - x ∈ Complex.slitPlane` (`N_x = 0`). When `unitReturnLoop γ b` has nonzero integer
     winding number `N_x` around `x`, a continuous branch `L` with `L a = Complex.log (-1 - x)`
     satisfies `L b = Complex.log (1 - x) + 2πi N_x`, adding `+ 2πi N_x` to the numerator of
     eq. (9c) (`helsingOjala_log_unitEndpoints_of_branch`).
   - On the upper semicircle from `-1` to `1` at `x = i / 2` (`N_x = -1`), literal eq. (9c) fails
     for every continuous branch `L` (`upperSemicircle_log_recurrence_ne_of_slitPlane_false`) and
     for principal `Complex.log (γ t - x)`, whose real part differs by `π ≠ 0`
     (`upperSemicircle_principalLog_recurrence_false`).
-/

public section

namespace Papers.arxiv_2208_10443

open MeasureTheory Set
open scoped Topology

/-! ### Section 2.2: `[-1, 1]` Endpoint Specialization and Winding-Number Correction -/

section HelsingOjalaUnitEndpoints

/-- Closed return loop joining `γ` on `[a, b]` with the reverse straight segment `[1, -1]`
parametrized linearly on `[b, b + 1]` by $t \mapsto 1 - 2(t - b)$. -/
@[expose] noncomputable def unitReturnLoop (γ : ℝ → ℂ) (b t : ℝ) : ℂ :=
  if t ≤ b then γ t else (1 : ℂ) - 2 * ((t - b : ℝ) : ℂ)

/-- Definitional expansion of `unitReturnLoop`. -/
theorem unitReturnLoop_def (γ : ℝ → ℂ) (b t : ℝ) :
    unitReturnLoop γ b t =
      if t ≤ b then γ t else (1 : ℂ) - 2 * ((t - b : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem unitReturnLoop_apply_le (γ : ℝ → ℂ) (b : ℝ) {t : ℝ} (ht : t ≤ b) :
    unitReturnLoop γ b t = γ t := by
  rw [unitReturnLoop_def, ite_eq_left_iff]; exact fun hnot ↦ absurd ht hnot

@[simp, grind =]
theorem unitReturnLoop_apply_gt (γ : ℝ → ℂ) (b : ℝ) {t : ℝ} (ht : b < t) :
    unitReturnLoop γ b t = (1 : ℂ) - 2 * ((t - b : ℝ) : ℂ) := by
  rw [unitReturnLoop_def, ite_eq_right_iff]; exact fun hle ↦ absurd ht (not_lt.mpr hle)

private lemma mem_segment_neg_one_one_iff (x : ℂ) :
    x ∈ segment ℝ (-1 : ℂ) 1 ↔ x.im = 0 ∧ -1 ≤ x.re ∧ x.re ≤ 1 := by
  rw [segment_eq_image_lineMap, uIcc_of_le zero_le_one]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨by simp, ?_, ?_⟩ <;>
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, Complex.sub_re,
        Complex.sub_im, mul_zero, sub_zero]; linarith [ht.1, ht.2]
  · rintro ⟨him, hlo, hhi⟩
    refine ⟨(x.re + 1) / 2, ⟨by linarith, by linarith⟩, Complex.ext ?_ (by simp [him])⟩
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, Complex.sub_re,
      Complex.sub_im, mul_zero, sub_zero]; ring

private lemma complex_log_neg_ofReal_pos {r : ℝ} (hr : 0 < r) :
    Complex.log (-(r : ℂ)) = Complex.log (r : ℂ) + Real.pi * Complex.I := by
  have harg := Complex.arg_neg_eq_arg_add_pi_iff.mpr (Or.inr ⟨Complex.ofReal_im r, hr⟩)
  apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, harg]

private lemma complex_log_neg_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    Complex.log (-w) = Complex.log w - Real.pi * Complex.I := by
  apply Complex.ext <;> simp [Complex.log_re, Complex.log_im,
    Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw]

private lemma complex_log_neg_of_im_neg {w : ℂ} (hw : w.im < 0) :
    Complex.log (-w) = Complex.log w + Real.pi * Complex.I := by
  apply Complex.ext <;> simp [Complex.log_re, Complex.log_im,
    Complex.arg_neg_eq_arg_add_pi_of_im_neg hw]

private lemma integral_inv_sub_unitInterval {x : ℂ} (hx : x ∉ segment ℝ (-1 : ℂ) 1) :
    ∫ s in (-1 : ℝ)..1, (1 : ℂ) / ((s : ℂ) - x) =
      Complex.log (1 - x) - Complex.log (-1 - x) := by
  have hnot : ¬ (x.im = 0 ∧ -1 ≤ x.re ∧ x.re ≤ 1) := by
    rwa [← mem_segment_neg_one_one_iff]
  by_cases hcond : x.im ≠ 0 ∨ x.re < -1
  · let γ₀ : ℝ → ℂ := fun s ↦ (s : ℂ)
    have hγ₀_d : ∀ s : ℝ, deriv γ₀ s = 1 := fun s ↦ ((hasDerivAt_id (s : ℂ)).comp_ofReal).deriv
    have hslit : ∀ s ∈ uIcc (-1 : ℝ) 1, γ₀ s - x ∈ Complex.slitPlane := by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; intro s hs
      rw [Complex.mem_slitPlane_iff]
      rcases hcond with him | hre
      · right; simpa [γ₀] using neg_ne_zero.mpr him
      · left; simp only [γ₀, Complex.sub_re, Complex.ofReal_re]; linarith [hs.1]
    have hmc := monomialCauchyContour_zero_eq_log_sub Complex.continuous_ofReal.continuousOn
      (fun _ _ ↦ Complex.ofRealCLM.differentiableAt)
      (by rw [show deriv γ₀ = fun _ ↦ (1 : ℂ) from funext hγ₀_d]; exact intervalIntegrable_const)
      hslit
    rw [monomialCauchyContour_zero] at hmc; simpa [γ₀, hγ₀_d] using hmc
  · push Not at hcond
    have h1x : 1 < x.re := by by_contra hle; exact hnot ⟨hcond.1, hcond.2, not_lt.mp hle⟩
    set r : ℝ := x.re
    have hx_eq : x = (r : ℂ) := by apply Complex.ext <;> simp [r, hcond.1]
    let γ₁ : ℝ → ℂ := fun s ↦ (r : ℂ) - (s : ℂ)
    have hγ₁_d : ∀ s : ℝ, deriv γ₁ s = -1 := fun s ↦
      ((((hasDerivAt_const (s : ℂ) (r : ℂ)).sub (hasDerivAt_id (s : ℂ))).comp_ofReal).congr_deriv
        (by ring)).deriv
    have hslit : ∀ s ∈ uIcc (-1 : ℝ) 1, γ₁ s - 0 ∈ Complex.slitPlane := by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      intro s hs; rw [Complex.mem_slitPlane_iff]; left
      simp only [γ₁, sub_zero, Complex.sub_re, Complex.ofReal_re]; linarith [hs.2]
    have hmc := monomialCauchyContour_zero_eq_log_sub
      (show ContinuousOn γ₁ _ from continuousOn_const.sub Complex.continuous_ofReal.continuousOn)
      (fun _ _ ↦ (differentiableAt_const _).sub Complex.ofRealCLM.differentiableAt)
      (by rw [show deriv γ₁ = fun _ ↦ (-1 : ℂ) from funext hγ₁_d]; exact intervalIntegrable_const)
      hslit
    rw [monomialCauchyContour_zero] at hmc
    have hlhs : (∫ s in (-1 : ℝ)..1, (1 : ℂ) / ((s : ℂ) - x)) =
        ∫ s in (-1 : ℝ)..1, (1 : ℂ) / (γ₁ s - 0) * deriv γ₁ s :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [hγ₁_d, hx_eq]; simp only [γ₁, sub_zero]; rw [← neg_sub (r : ℂ) (s : ℂ), div_neg]; ring
    have hlog1 : Complex.log (1 - x) = Complex.log ((r - 1 : ℝ) : ℂ) + Real.pi * Complex.I := by
      rw [show 1 - x = -((r - 1 : ℝ) : ℂ) by rw [hx_eq]; push_cast; ring,
        complex_log_neg_ofReal_pos (by linarith)]
    have hlog2 : Complex.log (-1 - x) = Complex.log ((r + 1 : ℝ) : ℂ) + Real.pi * Complex.I := by
      rw [show -1 - x = -((r + 1 : ℝ) : ℂ) by rw [hx_eq]; push_cast; ring,
        complex_log_neg_ofReal_pos (by linarith)]
    have h1 : γ₁ 1 - 0 = ((r - 1 : ℝ) : ℂ) := by simp [γ₁]
    have h2 : γ₁ (-1) - 0 = ((r + 1 : ℝ) : ℂ) := by simp [γ₁]
    rw [hlhs, hmc, h1, h2, hlog1, hlog2]; ring

/-- Base case (`k = 0`) of the Helsing–Ojala Cauchy contour recurrence on curves with endpoints
$\gamma(a) = -1$ and $\gamma(b) = 1$, including the integer winding-number correction
$2\pi i\,\mathcal{N}_x$ for the closed loop `unitReturnLoop γ b` (eq. (9a),
`test225.tex:450–451`). -/
theorem helsingOjala_cauchy_unitEndpoints_zero
    {γ : ℝ → ℂ} {a b : ℝ} {x : ℂ}
    (hab : a < b)
    (hγ : ContinuousOn γ (uIcc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ γ t)
    (hint : IntervalIntegrable (deriv γ) volume a b)
    (hga : γ a = -1) (hgb : γ b = 1)
    (hx_curve : ∀ t ∈ uIcc a b, γ t ≠ x)
    (hx_seg : x ∉ segment ℝ (-1 : ℂ) 1) :
    monomialCauchyContour γ a b x 0 =
      Complex.log (1 - x) - Complex.log (-1 - x) +
        2 * Real.pi * Complex.I *
          TauCeti.Contour.windingNumber (unitReturnLoop γ b) a (b + 1) x ∧
      ∃ n : ℤ, TauCeti.Contour.windingNumber (unitReturnLoop γ b) a (b + 1) x = n := by
  let η := unitReturnLoop γ b
  let seg : ℝ → ℂ := fun t ↦ (1 : ℂ) - 2 * ((t - b : ℝ) : ℂ)
  have hseg_cont : Continuous seg := continuous_const.sub
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
  have hseg_deriv : ∀ t : ℝ, HasDerivAt seg (-2) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ ((s - b : ℝ) : ℂ)) 1 t := by
      simpa using ((hasDerivAt_id t).sub_const b).ofReal_comp
    exact ((hasDerivAt_const t (1 : ℂ)).sub (hlin.const_mul (2 : ℂ))).congr_deriv (by norm_num)
  have hseg_ne : ∀ t ∈ Icc b (b + 1), seg t ≠ x := fun t ht heq ↦ by
    apply hx_seg
    rw [← heq, segment_symm ℝ (-1 : ℂ) 1, _root_.segment_eq_image ℝ (1 : ℂ) (-1 : ℂ)]
    refine ⟨t - b, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    simp only [seg, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
  have hη_cont : ContinuousOn η (uIcc a (b + 1)) := by
    rw [uIcc_of_le (by linarith : a ≤ b + 1),
      ← Icc_union_Icc_eq_Icc hab.le (by linarith : b ≤ b + 1)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (hγ.mono (by rw [uIcc_of_le hab.le])).congr fun t ht ↦ unitReturnLoop_apply_le γ b ht.2
    · refine (hseg_cont.continuousOn.mono (subset_univ _)).congr fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · simp [η, seg, hgb]
      · exact unitReturnLoop_apply_gt γ b hgt
  have hη_avoid : ∀ t ∈ uIcc a (b + 1), η t ≠ x := by
    rw [uIcc_of_le (by linarith : a ≤ b + 1)]; intro t ht; dsimp only [η]
    by_cases htb : t ≤ b
    · rw [unitReturnLoop_apply_le γ b htb]
      exact hx_curve t ((uIcc_of_le hab.le).symm ▸ ⟨ht.1, htb⟩)
    · push Not at htb
      rw [unitReturnLoop_apply_gt γ b htb]
      exact hseg_ne t ⟨htb.le, ht.2⟩
  have hres_ab : (fun t ↦ (η t - x)⁻¹ * deriv η t) =ᵐ[volume.restrict (uIoc a b)]
      fun t ↦ (γ t - x)⁻¹ * deriv γ t := by
    have hne_b : ∀ᵐ t ∂volume, t ≠ b := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne_b] with t ht htb
    rw [uIoc_of_le hab.le] at ht
    have hev : η =ᶠ[𝓝 t] γ := Filter.mem_of_superset
      (isOpen_Ioo.mem_nhds ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩)
      fun s hs ↦ unitReturnLoop_apply_le γ b hs.2.le
    rw [hev.self_of_nhds, hev.deriv_eq]
  have hres_b1 : (fun t ↦ (η t - x)⁻¹ * deriv η t) =ᵐ[volume.restrict (uIoc b (b + 1))]
      fun t ↦ (seg t - x)⁻¹ * (-2) := by
    have hne_b1 : ∀ᵐ t ∂volume, t ≠ b + 1 := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne_b1] with t ht htb1
    rw [uIoc_of_le (by linarith : b ≤ b + 1)] at ht
    have hev : η =ᶠ[𝓝 t] seg := Filter.mem_of_superset
      (isOpen_Ioo.mem_nhds ⟨ht.1, lt_of_le_of_ne ht.2 htb1⟩)
      fun s hs ↦ unitReturnLoop_apply_gt γ b hs.1
    rw [hev.self_of_nhds, hev.deriv_eq, (hseg_deriv t).deriv]
  have hint_ab :=
    (TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγ hx_curve hint).congr_ae hres_ab.symm
  have hint_b1 : IntervalIntegrable (fun t ↦ (η t - x)⁻¹ * deriv η t) volume b (b + 1) :=
    (((hseg_cont.continuousOn.sub continuousOn_const).inv₀ fun t ht ↦ sub_ne_zero.mpr
      (hseg_ne t ((uIcc_of_le (by linarith : b ≤ b + 1)) ▸ ht))).mul
      continuousOn_const).intervalIntegrable.congr_ae hres_b1.symm
  have hwn := TauCeti.Contour.windingNumber_eq_integral_of_avoidance
    hη_cont hη_avoid (hint_ab.trans hint_b1)
  have hpart1 : (∫ t in a..b, (η t - x)⁻¹ * deriv η t) = monomialCauchyContour γ a b x 0 := by
    rw [intervalIntegral.integral_congr_ae_restrict hres_ab, monomialCauchyContour_zero]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [one_div]
  have hpart2 : (∫ t in b..(b + 1), (η t - x)⁻¹ * deriv η t) =
      -(Complex.log (1 - x) - Complex.log (-1 - x)) := by
    rw [intervalIntegral.integral_congr_ae_restrict hres_b1]
    have hshift : (∫ t in b..(b + 1), (seg t - x)⁻¹ * (-2)) =
        (-2 : ℂ) * ∫ u in (0 : ℝ)..1, ((1 : ℂ) - ((2 * u : ℝ) : ℂ) - x)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      have hcomp := intervalIntegral.integral_comp_sub_right (a := b) (b := b + 1)
        (f := fun u : ℝ ↦ (-2 : ℂ) * ((1 : ℂ) - ((2 * u : ℝ) : ℂ) - x)⁻¹) b
      simp only [sub_self, add_sub_cancel_left] at hcomp; rw [← hcomp]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        simp only [seg, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
    have hscale := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := fun y : ℝ ↦ ((1 : ℂ) - (y : ℂ) - x)⁻¹) (by norm_num : (2 : ℝ) ≠ 0)
    have hrefl := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 2)
      (f := fun s : ℝ ↦ ((s : ℂ) - x)⁻¹) 1
    simp only [mul_zero, mul_one, sub_zero] at hscale hrefl
    have hrefl' : (∫ y in (0 : ℝ)..2, ((1 : ℂ) - (y : ℂ) - x)⁻¹) =
        ∫ s in (-1 : ℝ)..1, (1 : ℂ) / ((s : ℂ) - x) := by
      have hcongr : (∫ y in (0 : ℝ)..2, ((1 : ℂ) - (y : ℂ) - x)⁻¹) =
          ∫ y in (0 : ℝ)..2, (((1 - y : ℝ) : ℂ) - x)⁻¹ :=
        intervalIntegral.integral_congr fun y _ ↦ by push_cast; rfl
      rw [hcongr, hrefl, show (1 - 2 : ℝ) = -1 by norm_num]
      exact intervalIntegral.integral_congr fun s _ ↦ (one_div _).symm
    rw [hshift, hscale, Complex.real_smul, hrefl', integral_inv_sub_unitInterval hx_seg]
    push_cast; ring
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : 2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.windingNumber η a (b + 1) x =
      monomialCauchyContour γ a b x 0 - (Complex.log (1 - x) - Complex.log (-1 - x)) := by
    rw [hwn, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul,
      ← intervalIntegral.integral_add_adjacent_intervals hint_ab hint_b1, hpart1, hpart2,
      ← sub_eq_add_neg]
  have hclosed : η a = η (b + 1) := by
    dsimp only [η]
    rw [unitReturnLoop_apply_le γ b hab.le, unitReturnLoop_apply_gt γ b (lt_add_one b), hga]
    push_cast; ring
  have hη_diff : ∀ t ∈ Ioo (min a (b + 1)) (max a (b + 1)) \ ({b} : Set ℝ),
      DifferentiableAt ℝ η t := by
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    rintro t ⟨ht, htb⟩
    rcases lt_or_gt_of_ne htb with hlt | hgt
    · have hev : η =ᶠ[𝓝 t] γ := Filter.mem_of_superset
        (isOpen_Iio.mem_nhds hlt) fun s hs ↦ unitReturnLoop_apply_le γ b hs.le
      exact (hd t ⟨ht.1, hlt⟩).congr_of_eventuallyEq hev
    · have hev : η =ᶠ[𝓝 t] seg := Filter.mem_of_superset
        (isOpen_Ioi.mem_nhds hgt) fun s hs ↦ unitReturnLoop_apply_gt γ b hs
      exact (hseg_deriv t).differentiableAt.congr_of_eventuallyEq hev
  exact ⟨by linear_combination -hmul,
    TauCeti.Contour.exists_int_windingNumber_of_closed hclosed (Set.countable_singleton b)
      hη_cont hη_diff hη_avoid⟩

/-- One-step recurrence (`k ↦ k + 1`) of the Helsing–Ojala Cauchy contour integral on curves
with endpoints $\gamma(a) = -1$ and $\gamma(b) = 1$ (eq. (9b),
`test225.tex:453–455`). -/
theorem helsingOjala_cauchy_unitEndpoints_succ
    {γ : ℝ → ℂ} {a b : ℝ} {x : ℂ} (k : ℕ)
    (hγ : ContinuousOn γ (uIcc a b))
    (hd : ∀ t ∈ Ioo (min a b) (max a b), DifferentiableAt ℝ γ t)
    (hint : IntervalIntegrable (deriv γ) volume a b)
    (hga : γ a = -1) (hgb : γ b = 1)
    (hx : ∀ t ∈ uIcc a b, γ t ≠ x) :
    monomialCauchyContour γ a b x (k + 1) =
      x * monomialCauchyContour γ a b x k + (1 + (-1 : ℂ) ^ k) / (k + 1 : ℂ) := by
  rw [monomialCauchyContour_succ k hγ hd hint hx, hga, hgb, one_pow, pow_succ]; ring

/-- Logarithmic monomial recurrence on curves with endpoints $\gamma(a) = -1$ and $\gamma(b) = 1$
when $\gamma(t) - x \in \mathrm{Complex.slitPlane}$ along `uIcc a b` (eq. (9c),
`test225.tex:457–460`). -/
theorem helsingOjala_log_unitEndpoints_of_slitPlane
    {γ : ℝ → ℂ} {a b : ℝ} {x : ℂ} (k : ℕ)
    (hγ : ContinuousOn γ (uIcc a b))
    (hd : ∀ t ∈ Ioo (min a b) (max a b), DifferentiableAt ℝ γ t)
    (hint : IntervalIntegrable (deriv γ) volume a b)
    (hga : γ a = -1) (hgb : γ b = 1)
    (hslit : ∀ t ∈ uIcc a b, γ t - x ∈ Complex.slitPlane) :
    monomialLogContour γ (fun t ↦ Complex.log (γ t - x)) a b k =
      (Complex.log (1 - x) + (-1 : ℂ) ^ k * Complex.log (-1 - x) -
        monomialCauchyContour γ a b x (k + 1)) / (k + 1 : ℂ) := by
  rw [monomialLogContour_complexLog_eq k hγ hd hint hslit, hga, hgb, one_pow, pow_succ]; ring

/-- Corrected logarithmic endpoint identity and monomial recurrence for any continuous branch
`L : ℝ → ℂ` of $\log(\gamma(t) - x)$ initialized by $L(a) = \log(-1 - x)$ on a curve with
endpoints $\gamma(a) = -1$ and $\gamma(b) = 1$: when the winding number `N_x` of
`unitReturnLoop γ b` about `x` is nonzero, `L b` shifts by $2\pi i\,\mathcal{N}_x$ and the
numerator of eq. (9c) acquires $+ 2\pi i\,\mathcal{N}_x$. -/
theorem helsingOjala_log_unitEndpoints_of_branch
    {γ L : ℝ → ℂ} {a b : ℝ} {x : ℂ}
    (hab : a < b)
    (hγ : ContinuousOn γ (uIcc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ γ t)
    (hint : IntervalIntegrable (deriv γ) volume a b)
    (hga : γ a = -1) (hgb : γ b = 1)
    (hx_curve : ∀ t ∈ uIcc a b, γ t ≠ x)
    (hx_seg : x ∉ segment ℝ (-1 : ℂ) 1)
    (hLa : L a = Complex.log (-1 - x))
    (hL : ∀ t ∈ uIcc a b, HasDerivWithinAt L (deriv γ t / (γ t - x)) (uIcc a b) t) :
    L b = Complex.log (1 - x) +
        2 * Real.pi * Complex.I *
          TauCeti.Contour.windingNumber (unitReturnLoop γ b) a (b + 1) x ∧
      ∀ k : ℕ,
        monomialLogContour γ L a b k =
          (Complex.log (1 - x) + (-1 : ℂ) ^ k * Complex.log (-1 - x) +
              2 * Real.pi * Complex.I *
                TauCeti.Contour.windingNumber (unitReturnLoop γ b) a (b + 1) x -
            monomialCauchyContour γ a b x (k + 1)) / (k + 1 : ℂ) := by
  have hd' : ∀ t ∈ Ioo (min a b) (max a b), DifferentiableAt ℝ γ t := by
    simpa [min_eq_left hab.le, max_eq_right hab.le] using hd
  have hint_deriv : IntervalIntegrable (fun t ↦ deriv γ t / (γ t - x)) volume a b := by
    rw [show (fun t ↦ deriv γ t / (γ t - x)) = fun t ↦ (γ t - x)⁻¹ * deriv γ t from
      funext fun t ↦ div_eq_inv_mul _ _]
    exact TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγ hx_curve hint
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (fun t ht ↦ (hL t ht).continuousWithinAt)
    (fun t ht ↦ ((hL t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt) hint_deriv
  have hmc0 : monomialCauchyContour γ a b x 0 = ∫ t in a..b, deriv γ t / (γ t - x) := by
    rw [monomialCauchyContour_zero]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hbase :=
    (helsingOjala_cauchy_unitEndpoints_zero hab hγ hd hint hga hgb hx_curve hx_seg).1
  have hLb : L b = Complex.log (1 - x) +
      2 * Real.pi * Complex.I *
        TauCeti.Contour.windingNumber (unitReturnLoop γ b) a (b + 1) x := by
    rw [hmc0, hftc, hLa] at hbase; linear_combination hbase
  refine ⟨hLb, fun k ↦ ?_⟩
  rw [monomialLogContour_eq k hγ hd' hint hx_curve hL, hga, hgb, hLa, hLb, one_pow, pow_succ]
  ring

private noncomputable def upperSemicircleCurve (t : ℝ) : ℂ :=
  Complex.exp (((Real.pi * (1 - t) : ℝ) : ℂ) * Complex.I)

private lemma upperSemicircleCurve_hasDerivAt (t : ℝ) :
    HasDerivAt upperSemicircleCurve
      (-(Real.pi : ℂ) * Complex.I * upperSemicircleCurve t) t := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp ((Real.pi : ℂ) * (1 - z) * Complex.I)
  have hlin : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * (1 - z) * Complex.I)
      (-(Real.pi : ℂ) * Complex.I) (t : ℂ) :=
    ((((hasDerivAt_const (t : ℂ) (1 : ℂ)).sub (hasDerivAt_id (t : ℂ))).const_mul
      (Real.pi : ℂ)).mul_const Complex.I).congr_deriv (by ring)
  have hf : HasDerivAt f (f (t : ℂ) * (-(Real.pi : ℂ) * Complex.I)) (t : ℂ) :=
    (Complex.hasDerivAt_exp _).comp (t : ℂ) hlin
  have hcomp := hf.comp_ofReal
  have heq : (fun y : ℝ ↦ f (y : ℂ)) = upperSemicircleCurve := funext fun y ↦ by
    simp [f, upperSemicircleCurve]
  rw [heq] at hcomp
  simpa [f, upperSemicircleCurve, mul_comm] using hcomp

private lemma upperSemicircleCurve_cont : Continuous upperSemicircleCurve :=
  continuous_iff_continuousAt.mpr fun t ↦ (upperSemicircleCurve_hasDerivAt t).continuousAt

private lemma upperSemicircleCurve_deriv_int :
    IntervalIntegrable (deriv upperSemicircleCurve) volume (0 : ℝ) 1 := by
  rw [show deriv upperSemicircleCurve =
      fun t ↦ -(Real.pi : ℂ) * Complex.I * upperSemicircleCurve t
    from funext fun t ↦ (upperSemicircleCurve_hasDerivAt t).deriv]
  exact (continuous_const.mul upperSemicircleCurve_cont).continuousOn.intervalIntegrable

private lemma upperSemicircleCurve_zero : upperSemicircleCurve 0 = -1 := by
  simp [upperSemicircleCurve, Complex.exp_pi_mul_I]

private lemma upperSemicircleCurve_one : upperSemicircleCurve 1 = 1 := by
  simp [upperSemicircleCurve]

private lemma upperSemicircleCurve_ne (t : ℝ) : upperSemicircleCurve t ≠ Complex.I / 2 := by
  intro heq
  have hn := congrArg norm heq
  have h1 : ‖upperSemicircleCurve t‖ = 1 := by
    simpa [upperSemicircleCurve] using Complex.norm_exp_ofReal_mul_I (Real.pi * (1 - t))
  rw [h1, norm_div, Complex.norm_I] at hn; norm_num at hn

private lemma upperSemicircleCurve_im_sub_eq (t : ℝ) :
    (upperSemicircleCurve t - Complex.I / 2).im = Real.sin (Real.pi * t) - 1 / 2 := by
  rw [upperSemicircleCurve, Complex.sub_im, Complex.exp_ofReal_mul_I_im]
  simp [Real.sin_pi_sub, show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring]

private lemma upperSemicircleCurve_re_sub_eq (t : ℝ) :
    (upperSemicircleCurve t - Complex.I / 2).re = Real.cos (Real.pi * (1 - t)) := by
  rw [upperSemicircleCurve, Complex.sub_re, Complex.exp_ofReal_mul_I_re]; simp

private lemma sin_pi_mul_gt_half {t : ℝ} (ht : t ∈ Ioo (1 / 6 : ℝ) (5 / 6)) :
    (1 / 2 : ℝ) < Real.sin (Real.pi * t) := by
  by_cases hhalf : Real.pi * t ≤ Real.pi / 2
  · have hsin := Real.strictMonoOn_sin (a := Real.pi / 6) (b := Real.pi * t)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by nlinarith [ht.1, Real.pi_pos], hhalf⟩ (by nlinarith [ht.1, Real.pi_pos])
    rwa [Real.sin_pi_div_six] at hsin
  · push Not at hhalf
    have hsin := Real.strictMonoOn_sin (a := Real.pi / 6) (b := Real.pi - Real.pi * t)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by nlinarith [ht.2, Real.pi_pos], by linarith⟩ (by nlinarith [ht.2, Real.pi_pos])
    rwa [Real.sin_pi_div_six, Real.sin_pi_sub] at hsin

private lemma neg_upperSemicircle_slitPlane {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (5 / 6)) :
    -(upperSemicircleCurve t - Complex.I / 2) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hlt : t < 1 / 2
  · left
    simp only [Complex.neg_re, upperSemicircleCurve_re_sub_eq,
      show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.cos_pi_sub, neg_neg]
    exact Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [hlt, Real.pi_pos]⟩
  · right; push Not at hlt
    simp only [Complex.neg_im, upperSemicircleCurve_im_sub_eq]
    linarith [sin_pi_mul_gt_half ⟨by linarith, ht.2⟩]

private lemma upperSemicircle_slitPlane {t : ℝ} (ht : t ∈ Ioo (1 / 6 : ℝ) (3 / 2)) :
    upperSemicircleCurve t - Complex.I / 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hlt : t < 5 / 6
  · right; rw [upperSemicircleCurve_im_sub_eq]; linarith [sin_pi_mul_gt_half ⟨ht.1, hlt⟩]
  · left; push Not at hlt; rw [upperSemicircleCurve_re_sub_eq]
    exact Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [ht.2, Real.pi_pos], by nlinarith [hlt, Real.pi_pos]⟩

private noncomputable def upperSemicircleBranch0 (t : ℝ) : ℂ :=
  Complex.log (-(upperSemicircleCurve t - Complex.I / 2)) - (Real.pi : ℂ) * Complex.I

private noncomputable def upperSemicircleBranch1 (t : ℝ) : ℂ :=
  Complex.log (upperSemicircleCurve t - Complex.I / 2) - 2 * (Real.pi : ℂ) * Complex.I

private noncomputable def upperSemicircleBranch (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then upperSemicircleBranch0 t else upperSemicircleBranch1 t

private lemma upperSemicircleBranch_eq_on_overlap {t : ℝ} (ht : t ∈ Ioo (1 / 6 : ℝ) (5 / 6)) :
    upperSemicircleBranch0 t = upperSemicircleBranch1 t := by
  have him : 0 < (upperSemicircleCurve t - Complex.I / 2).im := by
    rw [upperSemicircleCurve_im_sub_eq]; linarith [sin_pi_mul_gt_half ht]
  simp only [upperSemicircleBranch0, upperSemicircleBranch1, complex_log_neg_of_im_pos him]; ring

private lemma upperSemicircleBranch_hasDerivAt {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) :
    HasDerivAt upperSemicircleBranch
      (deriv upperSemicircleCurve t / (upperSemicircleCurve t - Complex.I / 2)) t := by
  by_cases hlt : t < 5 / 6
  · have hmem : t ∈ Ioo (-1 / 2 : ℝ) (5 / 6) := ⟨ht.1, hlt⟩
    have h0 : HasDerivAt upperSemicircleBranch0
        (deriv upperSemicircleCurve t / (upperSemicircleCurve t - Complex.I / 2)) t := by
      have hd_log := (((upperSemicircleCurve_hasDerivAt t).sub_const
        (Complex.I / 2)).neg).clog_real (neg_upperSemicircle_slitPlane hmem)
      dsimp only [Pi.neg_apply] at hd_log
      rw [neg_div_neg_eq, ← (upperSemicircleCurve_hasDerivAt t).deriv] at hd_log
      exact hd_log.sub_const ((Real.pi : ℂ) * Complex.I)
    refine h0.congr_of_eventuallyEq
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hmem) fun s hs ↦ ?_)
    dsimp only [upperSemicircleBranch]
    change (if s ≤ 1 / 2 then upperSemicircleBranch0 s else upperSemicircleBranch1 s) =
      upperSemicircleBranch0 s
    by_cases hsle : s ≤ 1 / 2
    · exact ite_eq_left_iff.mpr fun hn ↦ absurd hsle hn
    · rw [ite_eq_right_iff.mpr fun hl ↦ absurd hl hsle]
      exact (upperSemicircleBranch_eq_on_overlap ⟨by linarith, hs.2⟩).symm
  · push Not at hlt
    have hmem : t ∈ Ioo (1 / 6 : ℝ) (3 / 2) := ⟨by linarith, ht.2⟩
    have h1 : HasDerivAt upperSemicircleBranch1
        (deriv upperSemicircleCurve t / (upperSemicircleCurve t - Complex.I / 2)) t := by
      have hd_log := ((upperSemicircleCurve_hasDerivAt t).sub_const (Complex.I / 2)).clog_real
        (upperSemicircle_slitPlane hmem)
      rw [← (upperSemicircleCurve_hasDerivAt t).deriv] at hd_log
      exact hd_log.sub_const (2 * (Real.pi : ℂ) * Complex.I)
    refine h1.congr_of_eventuallyEq
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hmem) fun s hs ↦ ?_)
    dsimp only [upperSemicircleBranch]
    change (if s ≤ 1 / 2 then upperSemicircleBranch0 s else upperSemicircleBranch1 s) =
      upperSemicircleBranch1 s
    by_cases hsle : s ≤ 1 / 2
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hsle hn]
      exact upperSemicircleBranch_eq_on_overlap ⟨hs.1, by linarith⟩
    · exact ite_eq_right_iff.mpr fun hl ↦ absurd hl hsle

private lemma upperSemicircleBranch_zero :
    upperSemicircleBranch 0 = Complex.log (-1 - Complex.I / 2) := by
  have hneg : Complex.log (-1 - Complex.I / 2) =
      Complex.log (1 + Complex.I / 2) - (Real.pi : ℂ) * Complex.I := by
    rw [show (-1 - Complex.I / 2 : ℂ) = -(1 + Complex.I / 2) by ring,
      complex_log_neg_of_im_pos (by simp)]
  dsimp only [upperSemicircleBranch]
  rw [ite_eq_left_iff.mpr (by norm_num), upperSemicircleBranch0, upperSemicircleCurve_zero, hneg]
  ring_nf

private lemma upperSemicircleBranch_one :
    upperSemicircleBranch 1 = Complex.log (1 - Complex.I / 2) - 2 * Real.pi * Complex.I := by
  dsimp only [upperSemicircleBranch]
  rw [ite_eq_right_iff.mpr (by norm_num), upperSemicircleBranch1, upperSemicircleCurve_one]

private lemma upperSemicircle_hx_seg : Complex.I / 2 ∉ segment ℝ (-1 : ℂ) 1 := by
  rw [mem_segment_neg_one_one_iff]; rintro ⟨h, _⟩
  have him : (Complex.I / 2).im = 1 / 2 := by simp
  linarith

private lemma upperSemicircleBranch_derivWithin :
    ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivWithinAt upperSemicircleBranch
      (deriv upperSemicircleCurve t / (upperSemicircleCurve t - Complex.I / 2))
      (uIcc (0 : ℝ) 1) t := by
  rw [uIcc_of_le zero_le_one]
  exact fun t ht ↦
    (upperSemicircleBranch_hasDerivAt ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt

private lemma upperSemicircle_windingNumber_eq :
    TauCeti.Contour.windingNumber (unitReturnLoop upperSemicircleCurve 1) 0 2
      (Complex.I / 2) = -1 := by
  have h1 := (helsingOjala_log_unitEndpoints_of_branch zero_lt_one
    upperSemicircleCurve_cont.continuousOn
    (fun t _ ↦ (upperSemicircleCurve_hasDerivAt t).differentiableAt)
    upperSemicircleCurve_deriv_int upperSemicircleCurve_zero upperSemicircleCurve_one
    (fun t _ ↦ upperSemicircleCurve_ne t) upperSemicircle_hx_seg
    upperSemicircleBranch_zero upperSemicircleBranch_derivWithin).1
  rw [upperSemicircleBranch_one, show (1 : ℝ) + 1 = 2 by norm_num] at h1
  have hpi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact mul_left_cancel₀ hpi <| by
    have hmul : 2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.windingNumber
        (unitReturnLoop upperSemicircleCurve 1) 0 2 (Complex.I / 2) =
        -(2 * (Real.pi : ℂ) * Complex.I) := by linear_combination -h1
    simpa [mul_neg_one] using hmul

/-- Concrete upper-semicircle witness for the `[-1, 1]` endpoint Helsing–Ojala formulas at
$x = i / 2$ ($\gamma(t) = e^{i\pi(1 - t)}$ on $[0, 1]$): verifies all joint regularity and
avoidance hypotheses, evaluates the winding number `N_x = -1`, proves the exact base value
`monomialCauchyContour γ 0 1 (i / 2) 0`, and exhibits a continuous branch `L` satisfying the
winding-corrected eq. (9c) for every $k \in \mathbb{N}$. -/
theorem upperSemicircle_unitEndpoints_witness :
    let γ : ℝ → ℂ := fun t ↦ Complex.exp (((Real.pi * (1 - t) : ℝ) : ℂ) * Complex.I)
    let x : ℂ := Complex.I / 2
    ContinuousOn γ (uIcc (0 : ℝ) 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ γ t) ∧
      IntervalIntegrable (deriv γ) volume (0 : ℝ) 1 ∧
      γ 0 = -1 ∧ γ 1 = 1 ∧
      (∀ t ∈ uIcc (0 : ℝ) 1, γ t ≠ x) ∧
      x ∉ segment ℝ (-1 : ℂ) 1 ∧
      TauCeti.Contour.windingNumber (unitReturnLoop γ 1) 0 2 x = -1 ∧
      monomialCauchyContour γ 0 1 x 0 =
        Complex.log (1 - x) - Complex.log (-1 - x) - 2 * Real.pi * Complex.I ∧
      ∃ L : ℝ → ℂ,
        L 0 = Complex.log (-1 - x) ∧
        (∀ t ∈ uIcc (0 : ℝ) 1, HasDerivWithinAt L (deriv γ t / (γ t - x)) (uIcc (0 : ℝ) 1) t) ∧
        L 1 = Complex.log (1 - x) - 2 * Real.pi * Complex.I ∧
        ∀ k : ℕ,
          monomialLogContour γ L 0 1 k =
            (Complex.log (1 - x) + (-1 : ℂ) ^ k * Complex.log (-1 - x) -
                2 * Real.pi * Complex.I -
              monomialCauchyContour γ 0 1 x (k + 1)) / (k + 1 : ℂ) := by
  intro γ x
  change ContinuousOn upperSemicircleCurve (uIcc (0 : ℝ) 1) ∧ _
  have hcont := upperSemicircleCurve_cont.continuousOn (s := uIcc (0 : ℝ) 1)
  have hdiff : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ upperSemicircleCurve t := fun t _ ↦
    (upperSemicircleCurve_hasDerivAt t).differentiableAt
  have hbranch := helsingOjala_log_unitEndpoints_of_branch zero_lt_one hcont hdiff
    upperSemicircleCurve_deriv_int upperSemicircleCurve_zero upperSemicircleCurve_one
    (fun t _ ↦ upperSemicircleCurve_ne t) upperSemicircle_hx_seg
    upperSemicircleBranch_zero upperSemicircleBranch_derivWithin
  have hmc0 := (helsingOjala_cauchy_unitEndpoints_zero zero_lt_one hcont hdiff
    upperSemicircleCurve_deriv_int upperSemicircleCurve_zero upperSemicircleCurve_one
    (fun t _ ↦ upperSemicircleCurve_ne t) upperSemicircle_hx_seg).1
  rw [show (1 : ℝ) + 1 = 2 by norm_num, upperSemicircle_windingNumber_eq] at hmc0
  refine ⟨hcont, hdiff, upperSemicircleCurve_deriv_int, upperSemicircleCurve_zero,
    upperSemicircleCurve_one, fun t _ ↦ upperSemicircleCurve_ne t, upperSemicircle_hx_seg,
    upperSemicircle_windingNumber_eq, ?_, upperSemicircleBranch, upperSemicircleBranch_zero,
    upperSemicircleBranch_derivWithin, upperSemicircleBranch_one, fun k ↦ ?_⟩
  · change monomialCauchyContour upperSemicircleCurve 0 1 x 0 = _; linear_combination hmc0
  · have hk := hbranch.2 k
    rw [show (1 : ℝ) + 1 = 2 by norm_num, upperSemicircle_windingNumber_eq] at hk
    change monomialLogContour upperSemicircleCurve upperSemicircleBranch 0 1 k =
      (Complex.log (1 - Complex.I / 2) + (-1 : ℂ) ^ k * Complex.log (-1 - Complex.I / 2) -
          2 * Real.pi * Complex.I -
        monomialCauchyContour upperSemicircleCurve 0 1 (Complex.I / 2) (k + 1)) / (k + 1 : ℂ)
    rw [hk]; ring

/-- Counterexample showing that for the upper semicircle from `-1` to `1` at $x = i / 2$ ($k = 0$),
where a continuous logarithm branch exists, literal eq. (9c) without the winding-number correction
fails for every continuous branch `L` with $L(0) = \log(-1 - i/2)$. -/
theorem upperSemicircle_log_recurrence_ne_of_slitPlane_false :
    let γ : ℝ → ℂ := fun t ↦ Complex.exp (((Real.pi * (1 - t) : ℝ) : ℂ) * Complex.I)
    let x : ℂ := Complex.I / 2
    (∃ L : ℝ → ℂ,
      L 0 = Complex.log (-1 - x) ∧
      ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivWithinAt L (deriv γ t / (γ t - x)) (uIcc (0 : ℝ) 1) t) ∧
    ∀ L : ℝ → ℂ,
      L 0 = Complex.log (-1 - x) →
      (∀ t ∈ uIcc (0 : ℝ) 1, HasDerivWithinAt L (deriv γ t / (γ t - x)) (uIcc (0 : ℝ) 1) t) →
      monomialLogContour γ L 0 1 0 ≠
        (Complex.log (1 - x) + (-1 : ℂ) ^ 0 * Complex.log (-1 - x) -
          monomialCauchyContour γ 0 1 x 1) / (0 + 1 : ℂ) := by
  intro γ x
  obtain ⟨hcont, hdiff, hint, hga, hgb, hne, hx_seg, hwn, _, L₀, hL₀_0, hL₀_d, _⟩ :=
    upperSemicircle_unitEndpoints_witness
  refine ⟨⟨L₀, hL₀_0, hL₀_d⟩, fun L hLa hLd heq ↦ ?_⟩
  have hbranch := (helsingOjala_log_unitEndpoints_of_branch zero_lt_one hcont hdiff hint hga hgb hne
    hx_seg hLa hLd).2 0
  rw [show (1 : ℝ) + 1 = 2 by norm_num, hwn] at hbranch
  have hdiff_zero : (2 * (Real.pi : ℂ) * Complex.I) = 0 := by
    linear_combination -(hbranch.symm.trans heq)
  simp [Real.pi_ne_zero, Complex.I_ne_zero] at hdiff_zero

/-- Counterexample showing that substituting the principal logarithm `Complex.log (γ t - x)`
directly into literal eq. (9c) along the upper semicircle at $x = i / 2$, $k = 0$ fails both as a
complex identity and even in its real part (by $\pi \ne 0$). -/
theorem upperSemicircle_principalLog_recurrence_false :
    let γ : ℝ → ℂ := fun t ↦ Complex.exp (((Real.pi * (1 - t) : ℝ) : ℂ) * Complex.I)
    let x : ℂ := Complex.I / 2
    monomialLogContour γ (fun t ↦ Complex.log (γ t - x)) 0 1 0 ≠
        (Complex.log (1 - x) + (-1 : ℂ) ^ 0 * Complex.log (-1 - x) -
          monomialCauchyContour γ 0 1 x 1) / (0 + 1 : ℂ) ∧
      (monomialLogContour γ (fun t ↦ Complex.log (γ t - x)) 0 1 0).re ≠
        ((Complex.log (1 - x) + (-1 : ℂ) ^ 0 * Complex.log (-1 - x) -
          monomialCauchyContour γ 0 1 x 1) / (0 + 1 : ℂ)).re := by
  intro γ x
  have hL0 := (helsingOjala_log_unitEndpoints_of_branch zero_lt_one
    upperSemicircleCurve_cont.continuousOn
    (fun t _ ↦ (upperSemicircleCurve_hasDerivAt t).differentiableAt)
    upperSemicircleCurve_deriv_int upperSemicircleCurve_zero upperSemicircleCurve_one
    (fun t _ ↦ upperSemicircleCurve_ne t) upperSemicircle_hx_seg
    upperSemicircleBranch_zero upperSemicircleBranch_derivWithin).2 0
  rw [show (1 : ℝ) + 1 = 2 by norm_num, upperSemicircle_windingNumber_eq] at hL0
  have hp1 : ∀ t ∈ Ico (0 : ℝ) (1 / 6),
      Complex.log (upperSemicircleCurve t - x) = upperSemicircleBranch t := by
    intro t ht
    have him : (upperSemicircleCurve t - x).im < 0 := by
      dsimp only [x]; rw [upperSemicircleCurve_im_sub_eq]
      rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · norm_num
      · have hsin := Real.strictMonoOn_sin (a := Real.pi * t) (b := Real.pi / 6)
          ⟨by nlinarith [hpos, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          (by nlinarith [ht.2, Real.pi_pos])
        rw [Real.sin_pi_div_six] at hsin; linarith
    have hle : t ≤ 1 / 2 := by linarith [ht.2]
    dsimp only [x, upperSemicircleBranch] at him ⊢
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hle hn, upperSemicircleBranch0,
      complex_log_neg_of_im_neg him]
    ring
  have hp2 : ∀ t ∈ Ioc (1 / 6 : ℝ) 1,
      Complex.log (upperSemicircleCurve t - x) =
        upperSemicircleBranch t + 2 * Real.pi * Complex.I := by
    intro t ht; dsimp only [x, upperSemicircleBranch]
    by_cases hle : t ≤ 1 / 2
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hle hn,
        upperSemicircleBranch_eq_on_overlap ⟨ht.1, by linarith⟩, upperSemicircleBranch1]; ring
    · rw [ite_eq_right_iff.mpr fun hl ↦ absurd hl hle, upperSemicircleBranch1]; ring
  have hint_L : IntervalIntegrable
      (fun t ↦ upperSemicircleBranch t * deriv upperSemicircleCurve t) volume 0 1 :=
    upperSemicircleCurve_deriv_int.continuousOn_mul (by
      rw [uIcc_of_le zero_le_one]
      intro t ht
      exact (upperSemicircleBranch_hasDerivAt
        ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
  have hsub1 : uIcc (0 : ℝ) (1 / 6) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right (by norm_num)
  have hsub2 : uIcc (1 / 6 : ℝ) 1 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left (by norm_num)
  have hint_L1 := hint_L.mono_set hsub1
  have hint_L2 := hint_L.mono_set hsub2
  have hint_d2 := upperSemicircleCurve_deriv_int.mono_set hsub2
  have hres1 : (fun t ↦ Complex.log (upperSemicircleCurve t - x) * deriv upperSemicircleCurve t) =ᵐ[
      volume.restrict (uIoc (0 : ℝ) (1 / 6))]
      fun t ↦ upperSemicircleBranch t * deriv upperSemicircleCurve t := by
    have hne : ∀ᵐ t ∂volume, t ≠ (1 / 6 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with t ht htne
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 6)] at ht
    rw [hp1 t ⟨ht.1.le, lt_of_le_of_ne ht.2 htne⟩]
  have hres2 : (fun t ↦ Complex.log (upperSemicircleCurve t - x) * deriv upperSemicircleCurve t) =ᵐ[
      volume.restrict (uIoc (1 / 6) 1)]
      fun t ↦ upperSemicircleBranch t * deriv upperSemicircleCurve t +
        2 * Real.pi * Complex.I * deriv upperSemicircleCurve t := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le (by norm_num : (1 / 6 : ℝ) ≤ 1)] at ht; rw [hp2 t ht, add_mul]
  have hsplit : monomialLogContour upperSemicircleCurve
      (fun t ↦ Complex.log (upperSemicircleCurve t - x)) 0 1 0 =
      monomialLogContour upperSemicircleCurve upperSemicircleBranch 0 1 0 +
        2 * Real.pi * Complex.I * (upperSemicircleCurve 1 - upperSemicircleCurve (1 / 6)) := by
    rw [monomialLogContour_zero,
      ← intervalIntegral.integral_add_adjacent_intervals (hint_L1.congr_ae hres1.symm)
        ((hint_L2.add (hint_d2.const_mul (2 * Real.pi * Complex.I))).congr_ae hres2.symm),
      intervalIntegral.integral_congr_ae_restrict hres1,
      intervalIntegral.integral_congr_ae_restrict hres2,
      intervalIntegral.integral_add hint_L2 (hint_d2.const_mul _), ← add_assoc,
      intervalIntegral.integral_add_adjacent_intervals hint_L1 hint_L2,
      ← monomialLogContour_zero, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDeriv_right upperSemicircleCurve_cont.continuousOn
        (fun t _ ↦
          (upperSemicircleCurve_hasDerivAt t).differentiableAt.hasDerivAt.hasDerivWithinAt)
        hint_d2]
  have hγ_sixth : upperSemicircleCurve (1 / 6) =
      -((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [upperSemicircleCurve, show Real.pi * (1 - (1 / 6 : ℝ)) = Real.pi - Real.pi / 6 by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
    apply Complex.ext <;> simp
  have hval : monomialLogContour upperSemicircleCurve
      (fun t ↦ Complex.log (upperSemicircleCurve t - x)) 0 1 0 =
      (Complex.log (1 - x) + (-1 : ℂ) ^ 0 * Complex.log (-1 - x) -
          monomialCauchyContour upperSemicircleCurve 0 1 x 1) / (0 + 1 : ℂ) +
        (Real.pi : ℂ) + ((Real.sqrt 3 * Real.pi : ℝ) : ℂ) * Complex.I := by
    dsimp only [x] at hsplit ⊢
    rw [hsplit, hL0, upperSemicircleCurve_one, hγ_sixth]
    push_cast; linear_combination -(Real.pi : ℂ) * Complex.I_mul_I
  have hre : (monomialLogContour γ (fun t ↦ Complex.log (γ t - x)) 0 1 0).re =
      ((Complex.log (1 - x) + (-1 : ℂ) ^ 0 * Complex.log (-1 - x) -
          monomialCauchyContour γ 0 1 x 1) / (0 + 1 : ℂ)).re + Real.pi := by
    rw [show γ = upperSemicircleCurve from rfl]
    simpa [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, add_assoc] using congrArg Complex.re hval
  refine ⟨fun heq ↦ ?_, by rw [hre]; linarith [Real.pi_pos]⟩
  have h0 := congrArg Complex.re heq
  rw [hre] at h0; linarith [Real.pi_pos]

end HelsingOjalaUnitEndpoints

end Papers.arxiv_2208_10443
