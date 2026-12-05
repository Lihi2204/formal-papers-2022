module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhriti Ranjan Dolai, M. krishna,
   "Smoothness of integrated density of states of the Anderson model on Bethe lattice in high
   disorder", arXiv:2204.08660, https://arxiv.org/abs/2204.08660. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rank-One Fractional Moment Bound

Analytic core of the rank-one resolvent comparison estimate in Lean with standard axioms.
For a compactly supported `C^1` real-valued density `g` and `lam > 0`, we establish uniform
boundedness and Hölder continuity of the Cauchy transform `cauchySmoothIntegral g lam` on the
open lower half-plane, and combine these with lower bounds on the fractional-moment integral
weighted by an explicit smooth bump `smoothBump` to bound the averaged resolvent difference in
terms of its `(s / 2)`-th fractional moment.

## Main declarations
- `smoothBump`: explicit smooth compactly supported bump equal to `1` on `[-R, R]`.
- `cauchySmoothIntegral`: Cauchy-type integral `∫ t, (lam * t + a)⁻¹ * g t`.
- `norm_cauchySmoothIntegral_le`: uniform bound on the open lower half-plane.
- `norm_integral_inv_mul_deriv_le`, `hasDerivAt_cauchySmoothIntegral`,
  `norm_deriv_cauchySmoothIntegral_le`: derivative identity and power-law bound.
- `norm_cauchySmoothIntegral_sub_le`: global Hölder bound on the open lower half-plane.
- `norm_integral_resolventDiff_mul_le`: fractional-moment comparison bound.

## Source correspondence
- Analytic core of Proposition 2.4 (`bdd-frac`) of `arXiv:2204.08660` (Theorem 2.2 of `[DKM]`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2204_08660

open MeasureTheory Set Filter
open scoped Topology ContDiff

section SmoothBump

/-- Smooth nonnegative bump function equal to `1` on `[-R, R]` and vanishing for `R + 1 ≤ |t|`. -/
noncomputable def smoothBump (R t : ℝ) : ℝ :=
  Real.smoothTransition (t + (R + 1)) * Real.smoothTransition ((R + 1) - t)

/-- Definitional unfolding lemma for `smoothBump`. -/
theorem smoothBump_def (R t : ℝ) :
    smoothBump R t =
      Real.smoothTransition (t + (R + 1)) * Real.smoothTransition ((R + 1) - t) := by
  rfl

/-- `smoothBump R` is everywhere nonnegative. -/
theorem smoothBump_nonneg (R t : ℝ) : 0 ≤ smoothBump R t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- `smoothBump R` is bounded above by `1`. -/
theorem smoothBump_le_one (R t : ℝ) : smoothBump R t ≤ 1 := by
  unfold smoothBump
  simpa using mul_le_mul (Real.smoothTransition.le_one (t + (R + 1)))
    (Real.smoothTransition.le_one ((R + 1) - t)) (Real.smoothTransition.nonneg _) zero_le_one

/-- `smoothBump R` equals `1` on the closed interval `[-R, R]`. -/
theorem smoothBump_eq_one_of_mem_Icc {R t : ℝ} (ht : t ∈ Set.Icc (-R) R) :
    smoothBump R t = 1 := by
  simp [smoothBump, Real.smoothTransition.one_of_one_le (by linarith [ht.1] : 1 ≤ t + (R + 1)),
    Real.smoothTransition.one_of_one_le (by linarith [ht.2] : 1 ≤ (R + 1) - t)]

/-- `smoothBump R` vanishes whenever `R + 1 ≤ |t|`. -/
theorem smoothBump_eq_zero_of_abs_ge {R t : ℝ} (ht : R + 1 ≤ |t|) : smoothBump R t = 0 := by
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht
    simp [smoothBump, Real.smoothTransition.zero_of_nonpos (by linarith : (R + 1) - t ≤ 0)]
  · rw [abs_of_neg h0] at ht
    simp [smoothBump, Real.smoothTransition.zero_of_nonpos (by linarith : t + (R + 1) ≤ 0)]

/-- `smoothBump R` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_smoothBump (R : ℝ) : ContDiff ℝ ∞ (smoothBump R) := by
  unfold smoothBump
  exact ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_id.add contDiff_const)).mul
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.sub contDiff_id))

/-- `smoothBump R` is `C^n` for every `n : ℕ∞`. -/
theorem contDiff_smoothBump_of_enat (R : ℝ) (n : ℕ∞) : ContDiff ℝ n (smoothBump R) :=
  (contDiff_smoothBump R).of_le (mod_cast le_top)

/-- `smoothBump R` has compact support. -/
theorem hasCompactSupport_smoothBump (R : ℝ) : HasCompactSupport (smoothBump R) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(R + 1)) (b := R + 1)) fun t ht => ?_
  by_contra hnot
  apply Function.mem_support.mp ht
  refine smoothBump_eq_zero_of_abs_ge ?_
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with h1 | h2
  · exact le_trans (by linarith) (neg_le_abs t)
  · exact le_trans h2.le (le_abs_self t)

/-- For `R ≥ 0`, the integral of `smoothBump R` over `ℝ` is strictly positive. -/
theorem integral_smoothBump_pos {R : ℝ} (hR : 0 ≤ R) : 0 < ∫ t : ℝ, smoothBump R t := by
  refine (contDiff_smoothBump R).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hasCompactSupport_smoothBump R) (smoothBump_nonneg R) (x := 0) ?_
  rw [smoothBump_eq_one_of_mem_Icc ⟨by linarith, hR⟩]
  exact one_ne_zero

end SmoothBump

section CauchySmoothIntegral

/-- Cauchy-type integral of a real density `g` against `(lam * t + a)⁻¹`. -/
noncomputable def cauchySmoothIntegral (g : ℝ → ℝ) (lam : ℝ) (a : ℂ) : ℂ :=
  ∫ t : ℝ, ((lam : ℂ) * (t : ℂ) + a)⁻¹ * (g t : ℂ)

/-- Definitional unfolding lemma for `cauchySmoothIntegral`. -/
theorem cauchySmoothIntegral_def (g : ℝ → ℝ) (lam : ℝ) (a : ℂ) :
    cauchySmoothIntegral g lam a = ∫ t : ℝ, ((lam : ℂ) * (t : ℂ) + a)⁻¹ * (g t : ℂ) := by
  rfl

private lemma tsupport_deriv_subset_of_contDiff {g : ℝ → ℝ} :
    tsupport (deriv g) ⊆ tsupport g := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport g)
  by_contra hnot
  exact hx ((notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq.trans (by simp))

private lemma exists_radius_and_deriv_bound {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) :
    ∃ R D : ℝ, 1 ≤ R ∧ 0 ≤ D ∧ tsupport g ⊆ Set.Ioo (-R) R ∧
      (∀ t : ℝ, |deriv g t| ≤ D) ∧ (∀ t₁ t₂ : ℝ, |g t₁ - g t₂| ≤ D * |t₁ - t₂|) := by
  obtain ⟨r, hr⟩ := hgs.isCompact.isBounded.subset_ball 0
  let R : ℝ := max 1 (r + 1)
  have hsub_Ioo : tsupport g ⊆ Set.Ioo (-R) R := fun t ht => by
    have hball := hr ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hball
    have hrR : r < R := lt_of_lt_of_le (lt_add_one r) (le_max_right 1 (r + 1))
    exact ⟨by linarith, by linarith⟩
  have hsub_Icc : tsupport g ⊆ Set.Icc (-R) R := hsub_Ioo.trans Set.Ioo_subset_Icc_self
  obtain ⟨D₀, hD₀⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hg.continuous_deriv_one.continuousOn
  let D : ℝ := max D₀ 0
  have hD_nonneg : 0 ≤ D := le_max_right D₀ 0
  have hderiv_bound : ∀ t : ℝ, |deriv g t| ≤ D := fun t => by
    by_cases ht : t ∈ Set.Icc (-R) R
    · exact (Real.norm_eq_abs (deriv g t) ▸ hD₀ t ht).trans (le_max_left D₀ 0)
    · have hzero : deriv g t = 0 := image_eq_zero_of_notMem_tsupport fun hmem =>
        ht (hsub_Icc (tsupport_deriv_subset_of_contDiff hmem))
      simpa [hzero] using hD_nonneg
  have hlip : ∀ t₁ t₂ : ℝ, |g t₁ - g t₂| ≤ D * |t₁ - t₂| := fun t₁ t₂ => by
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hg.differentiable_one t)
      (fun t _ => by simpa [Real.norm_eq_abs] using hderiv_bound t)
      (Set.mem_univ t₂) (Set.mem_univ t₁)
  exact ⟨R, D, le_max_left 1 (r + 1), hD_nonneg, hsub_Ioo, hderiv_bound, hlip⟩

private lemma complex_sub_im_ne_zero {u : ℂ} (hu : 0 < u.im) (t : ℝ) : (t : ℂ) - u ≠ 0 := by
  intro h; have him : ((t : ℂ) - u).im = 0 := by simp [h]
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_eq_zero] at him; linarith

private lemma complex_linear_ne_zero {lam : ℝ} {a : ℂ} (ha : a.im < 0) (t : ℝ) :
    (lam : ℂ) * (t : ℂ) + a ≠ 0 := by
  intro h; have him : ((lam : ℂ) * (t : ℂ) + a).im = 0 := by simp [h]
  rw [Complex.add_im, ← Complex.ofReal_mul, Complex.ofReal_im, zero_add] at him; linarith

private lemma inv_sub_cont {u : ℂ} (hu : 0 < u.im) : Continuous (fun t : ℝ => ((t : ℂ) - u)⁻¹) :=
  Continuous.inv₀ (Complex.continuous_ofReal.sub continuous_const) (complex_sub_im_ne_zero hu)

private lemma inv_linear_cont {lam : ℝ} {a : ℂ} (ha : a.im < 0) :
    Continuous (fun t : ℝ => ((lam : ℂ) * (t : ℂ) + a)⁻¹) :=
  Continuous.inv₀ ((continuous_const.mul Complex.continuous_ofReal).add continuous_const)
    (complex_linear_ne_zero ha)

private lemma neg_div_im_eq (w : ℂ) (lam : ℝ) : (-w / (lam : ℂ)).im = -w.im / lam := by
  simp [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im]

private lemma neg_div_im_pos {lam : ℝ} {a : ℂ} (hlam : 0 < lam) (ha : a.im < 0) :
    0 < (-a / (lam : ℂ)).im := by rw [neg_div_im_eq]; exact div_pos (neg_pos.mpr ha) hlam

private lemma cauchyIntegral_eq_intervalIntegral {g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hsupp : tsupport g ⊆ Set.Icc (-R) R) (f : ℝ → ℂ) :
    ∫ t : ℝ, f t * (g t : ℂ) = ∫ t in (-R)..R, f t * (g t : ℂ) := by
  have hzero : ∀ t : ℝ, t ∉ Set.Icc (-R) R → f t * (g t : ℂ) = 0 := fun t ht => by
    simp [image_eq_zero_of_notMem_tsupport fun hmem => ht (hsupp hmem)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]

private lemma inv_sub_complex_eq {x y t : ℝ} :
    ((t : ℂ) - ((x : ℂ) + (y : ℂ) * Complex.I))⁻¹ =
      (((t - x) / (y ^ 2 + (t - x) ^ 2) : ℝ) : ℂ) +
        (((y / (y ^ 2 + (t - x) ^ 2) : ℝ) : ℂ) * Complex.I) := by
  by_cases hsum : y ^ 2 + (t - x) ^ 2 = 0
  · have hy0 : y = 0 := by nlinarith
    have htx : t = x := by nlinarith
    simp [hy0, htx]
  · have hC : ((y ^ 2 + (t - x) ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsum
    apply inv_eq_of_mul_eq_one_right
    rw [show (t : ℂ) - ((x : ℂ) + (y : ℂ) * Complex.I) =
      (((t - x : ℝ) : ℂ) - (y : ℂ) * Complex.I) by push_cast; ring,
      show (((t - x) / (y ^ 2 + (t - x) ^ 2) : ℝ) : ℂ) +
        (((y / (y ^ 2 + (t - x) ^ 2) : ℝ) : ℂ) * Complex.I) =
      (((t - x : ℝ) : ℂ) + (y : ℂ) * Complex.I) / ((y ^ 2 + (t - x) ^ 2 : ℝ) : ℂ) by
        push_cast; ring]
    calc ((((t - x : ℝ) : ℂ) - (y : ℂ) * Complex.I)) *
          ((((t - x : ℝ) : ℂ) + (y : ℂ) * Complex.I) / ((y ^ 2 + (t - x) ^ 2 : ℝ) : ℂ))
        = ((((t - x : ℝ) : ℂ) ^ 2 - ((y : ℂ) * Complex.I) ^ 2) /
            ((y ^ 2 + (t - x) ^ 2 : ℝ) : ℂ)) := by ring
      _ = ((y ^ 2 + (t - x) ^ 2 : ℝ) : ℂ) / ((y ^ 2 + (t - x) ^ 2 : ℝ) : ℂ) := by
          rw [mul_pow, Complex.I_sq]; push_cast; ring
      _ = 1 := div_self hC

private lemma log_ratio_bound {d₁ d₂ R y : ℝ}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) (hd₂R : d₂ ≤ 2 * R) :
    d₁ * |Real.log (y ^ 2 + d₁ ^ 2) - Real.log (y ^ 2 + d₂ ^ 2)| ≤ 4 * R := by
  have hy1 : 0 < y ^ 2 + d₁ ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg y) (sq_pos_of_pos hd₁)
  have hy2 : 0 < y ^ 2 + d₂ ^ 2 := by linarith [sq_le_sq' (by linarith) hd₁₂]
  have hlog_le : Real.log (y ^ 2 + d₁ ^ 2) ≤ Real.log (y ^ 2 + d₂ ^ 2) :=
    Real.log_le_log hy1 (by linarith [sq_le_sq' (by linarith) hd₁₂])
  rw [abs_of_nonpos (sub_nonpos.mpr hlog_le), neg_sub, ← Real.log_div hy2.ne' hy1.ne']
  have hfrac_le : (y ^ 2 + d₂ ^ 2) / (y ^ 2 + d₁ ^ 2) ≤ (2 * R / d₁) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hy1 (sq_pos_of_pos hd₁)]
    have hsq1 := mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) (hd₁₂.trans hd₂R))
      (sq_nonneg y)
    have hsq2 := mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hd₂R) (sq_nonneg d₁)
    nlinarith
  have hlog_bound : Real.log ((y ^ 2 + d₂ ^ 2) / (y ^ 2 + d₁ ^ 2)) ≤ 2 * Real.log (2 * R / d₁) := by
    calc Real.log ((y ^ 2 + d₂ ^ 2) / (y ^ 2 + d₁ ^ 2))
        ≤ Real.log ((2 * R / d₁) ^ 2) := Real.log_le_log (div_pos hy2 hy1) hfrac_le
      _ = 2 * Real.log (2 * R / d₁) := by rw [Real.log_pow]; norm_num
  have hlog_lin : Real.log (2 * R / d₁) ≤ 2 * R / d₁ :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) hd₁)).trans (by linarith)
  calc d₁ * Real.log ((y ^ 2 + d₂ ^ 2) / (y ^ 2 + d₁ ^ 2))
      ≤ d₁ * (2 * (2 * R / d₁)) := by gcongr; exact hlog_bound.trans (by gcongr)
    _ = 4 * R := by field_simp; ring

private lemma norm_mul_integral_inv_sub_Icc_le {g : ℝ → ℝ} {R D : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D) (hgR : g R = 0) (hgmR : g (-R) = 0)
    (hlip : ∀ t₁ t₂ : ℝ, |g t₁ - g t₂| ≤ D * |t₁ - t₂|)
    {u : ℂ} (hu : 0 < u.im) (hx : u.re ∈ Set.Icc (-R) R) :
    ‖(g u.re : ℂ) * ∫ t in (-R)..R, ((t : ℂ) - u)⁻¹‖ ≤ (2 + Real.pi) * R * D := by
  let x := u.re; let y := u.im
  have hy : 0 < y := hu
  have hden : ∀ t : ℝ, y ^ 2 + (t - x) ^ 2 ≠ 0 := fun t => (by positivity : 0 < y ^ 2 + _).ne'
  have h1 : IntervalIntegrable (fun t : ℝ => (((t - x) / (y ^ 2 + (t - x) ^ 2) : ℝ) : ℂ))
      volume (-R) R := Continuous.intervalIntegrable (Complex.continuous_ofReal.comp
    (Continuous.div (continuous_id.sub continuous_const)
      (continuous_const.add ((continuous_id.sub continuous_const).pow 2)) hden)) _ _
  have h2 : IntervalIntegrable (fun t : ℝ =>
      (((y / (y ^ 2 + (t - x) ^ 2) : ℝ) : ℂ) * Complex.I)) volume (-R) R :=
    Continuous.intervalIntegrable ((Complex.continuous_ofReal.comp (Continuous.div continuous_const
      (continuous_const.add ((continuous_id.sub continuous_const).pow 2)) hden)).mul
      continuous_const) _ _
  have hint_eq : ∫ t in (-R)..R, ((t : ℂ) - u)⁻¹ =
      ((∫ s in (-R - x)..(R - x), s / (y ^ 2 + s ^ 2) : ℝ) : ℂ) +
        ((∫ s in (-R - x)..(R - x), y / (y ^ 2 + s ^ 2) : ℝ) : ℂ) * Complex.I := by
    calc ∫ t in (-R)..R, ((t : ℂ) - u)⁻¹
        = ∫ t in (-R)..R, ((((t - x) / (y ^ 2 + (t - x) ^ 2) : ℝ) : ℂ) +
            (((y / (y ^ 2 + (t - x) ^ 2) : ℝ) : ℂ) * Complex.I)) :=
          intervalIntegral.integral_congr fun t _ => by
            rw [← Complex.re_add_im u, inv_sub_complex_eq]
      _ = (∫ t in (-R)..R, (((t - x) / (y ^ 2 + (t - x) ^ 2) : ℝ) : ℂ)) +
            ∫ t in (-R)..R, (((y / (y ^ 2 + (t - x) ^ 2) : ℝ) : ℂ) * Complex.I) :=
          intervalIntegral.integral_add h1 h2
      _ = ((∫ s in (-R - x)..(R - x), s / (y ^ 2 + s ^ 2) : ℝ) : ℂ) +
            ((∫ s in (-R - x)..(R - x), y / (y ^ 2 + s ^ 2) : ℝ) : ℂ) * Complex.I := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
            intervalIntegral.integral_ofReal]
          simp_rw [intervalIntegral.integral_comp_sub_right (fun s => s / (y ^ 2 + s ^ 2)) x,
            intervalIntegral.integral_comp_sub_right (fun s => y / (y ^ 2 + s ^ 2)) x]
  have hgx_R : |g x| ≤ D * (R - x) := by
    have h := hlip x R
    rwa [hgR, sub_zero, abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub] at h
  have hgx_mR : |g x| ≤ D * (R + x) := by
    have h := hlip x (-R)
    rw [hgmR, sub_zero, show x - -R = R + x by ring] at h
    rwa [abs_of_nonneg (by linarith [hx.1] : 0 ≤ R + x)] at h
  have hre_bound : |g x| * |∫ s in (-R - x)..(R - x), s / (y ^ 2 + s ^ 2)| ≤ 2 * R * D := by
    rw [integral_id_div_sq_add_sq hy.ne', show (-R - x) ^ 2 = (R + x) ^ 2 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsym : ∀ d₁ d₂ : ℝ, d₁ ≤ d₂ → d₂ ≤ 2 * R → 0 ≤ d₁ → |g x| ≤ D * d₁ →
        |g x| * (|Real.log (y ^ 2 + d₁ ^ 2) - Real.log (y ^ 2 + d₂ ^ 2)| / 2) ≤
          2 * R * D := fun d₁ d₂ hd12 hd2R hd1_nn hgx_d => by
      by_cases hd1 : d₁ = 0
      · have hgx0 : g x = 0 :=
          abs_eq_zero.mp (le_antisymm (by simpa [hd1] using hgx_d) (abs_nonneg _))
        rw [hgx0, abs_zero, zero_mul]; positivity
      · have hlog :=
          log_ratio_bound (R := R) (lt_of_le_of_ne hd1_nn (Ne.symm hd1)) hd12 hd2R (y := y)
        calc |g x| * (|Real.log (y ^ 2 + d₁ ^ 2) - Real.log (y ^ 2 + d₂ ^ 2)| / 2)
            ≤ D * (d₁ * |Real.log (y ^ 2 + d₁ ^ 2) - Real.log (y ^ 2 + d₂ ^ 2)|) / 2 := by
              nlinarith [abs_nonneg (Real.log (y ^ 2 + d₁ ^ 2) - Real.log (y ^ 2 + d₂ ^ 2))]
          _ ≤ D * (4 * R) / 2 := by gcongr
          _ = 2 * R * D := by ring
    rcases le_or_gt (R - x) (R + x) with hcmp | hcmp
    · exact hsym (R - x) (R + x) hcmp (by linarith [hx.2]) (by linarith [hx.2]) hgx_R
    · rw [abs_sub_comm]
      exact hsym (R + x) (R - x) hcmp.le (by linarith [hx.1]) (by linarith [hx.1]) hgx_mR
  have hgx_le_RD : |g x| ≤ D * R := by
    rcases le_or_gt 0 x with hx0 | hx0
    · exact hgx_R.trans (mul_le_mul_of_nonneg_left (by linarith) hD)
    · exact hgx_mR.trans (mul_le_mul_of_nonneg_left (by linarith) hD)
  have him_bound : |g x| * |∫ s in (-R - x)..(R - x), y / (y ^ 2 + s ^ 2)| ≤ Real.pi * R * D := by
    rw [integral_div_sq_add_sq]
    have hbd : ∀ z : ℝ, |Real.arctan z| ≤ Real.pi / 2 := fun z =>
      abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan z).le, (Real.arctan_lt_pi_div_two z).le⟩
    have harctan : |Real.arctan ((R - x) / y) - Real.arctan ((-R - x) / y)| ≤ Real.pi :=
      (abs_sub _ _).trans ((add_le_add (hbd _) (hbd _)).trans_eq (add_halves Real.pi))
    calc |g x| * |Real.arctan ((R - x) / y) - Real.arctan ((-R - x) / y)|
        ≤ (D * R) * Real.pi := mul_le_mul hgx_le_RD harctan (abs_nonneg _) (mul_nonneg hD hR.le)
      _ = Real.pi * R * D := by ring
  rw [hint_eq, mul_add, ← mul_assoc]
  calc ‖(g x : ℂ) * ((∫ s in (-R - x)..(R - x), s / (y ^ 2 + s ^ 2) : ℝ) : ℂ) +
        ((g x : ℂ) * ((∫ s in (-R - x)..(R - x), y / (y ^ 2 + s ^ 2) : ℝ) : ℂ)) * Complex.I‖
      ≤ ‖(g x : ℂ) * ((∫ s in (-R - x)..(R - x), s / (y ^ 2 + s ^ 2) : ℝ) : ℂ)‖ +
        ‖((g x : ℂ) * ((∫ s in (-R - x)..(R - x), y / (y ^ 2 + s ^ 2) : ℝ) : ℂ)) *
          Complex.I‖ := norm_add_le _ _
    _ = |g x| * |∫ s in (-R - x)..(R - x), s / (y ^ 2 + s ^ 2)| +
        |g x| * |∫ s in (-R - x)..(R - x), y / (y ^ 2 + s ^ 2)| := by simp [Complex.norm_real]
    _ ≤ 2 * R * D + Real.pi * R * D := add_le_add hre_bound him_bound
    _ = (2 + Real.pi) * R * D := by ring

private lemma norm_cauchyUnit_le {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) :
    ∃ M₀ > 0, ∀ u : ℂ, 0 < u.im → ‖∫ t : ℝ, ((t : ℂ) - u)⁻¹ * (g t : ℂ)‖ ≤ M₀ := by
  obtain ⟨R, D, hR1, hD, hsupp_Ioo, _, hlip⟩ := exists_radius_and_deriv_bound hg hgs
  have hR : 0 < R := by linarith
  have hsupp : tsupport g ⊆ Set.Icc (-R) R := hsupp_Ioo.trans Set.Ioo_subset_Icc_self
  have hgR : g R = 0 := image_eq_zero_of_notMem_tsupport fun h => (hsupp_Ioo h).2.ne rfl
  have hgmR : g (-R) = 0 := image_eq_zero_of_notMem_tsupport fun h => (hsupp_Ioo h).1.ne' rfl
  refine ⟨(4 + Real.pi) * R * D + 1, by positivity, fun u hu => ?_⟩
  rw [cauchyIntegral_eq_intervalIntegral hR.le hsupp]
  have hne : ∀ t : ℝ, (t : ℂ) - u ≠ 0 := complex_sub_im_ne_zero hu
  have hre_le : ∀ t : ℝ, |t - u.re| ≤ ‖(t : ℂ) - u‖ := fun t => by
    simpa [Complex.sub_re, Complex.ofReal_re, Real.norm_eq_abs] using
      Complex.abs_re_le_norm ((t : ℂ) - u)
  by_cases hx : u.re ∈ Set.Icc (-R) R
  · have hdiff_int : IntervalIntegrable
        (fun t : ℝ => ((t : ℂ) - u)⁻¹ * ((g t - g u.re : ℝ) : ℂ)) volume (-R) R :=
      Continuous.intervalIntegrable ((inv_sub_cont hu).mul
        (Complex.continuous_ofReal.comp (hg.continuous.sub continuous_const))) _ _
    have hconst_int : IntervalIntegrable
        (fun t : ℝ => ((t : ℂ) - u)⁻¹ * (g u.re : ℂ)) volume (-R) R :=
      Continuous.intervalIntegrable ((inv_sub_cont hu).mul continuous_const) _ _
    have hsplit : ∫ t in (-R)..R, ((t : ℂ) - u)⁻¹ * (g t : ℂ) =
        (∫ t in (-R)..R, ((t : ℂ) - u)⁻¹ * ((g t - g u.re : ℝ) : ℂ)) +
          (g u.re : ℂ) * ∫ t in (-R)..R, ((t : ℂ) - u)⁻¹ := by
      calc ∫ t in (-R)..R, ((t : ℂ) - u)⁻¹ * (g t : ℂ)
          = ∫ t in (-R)..R, (((t : ℂ) - u)⁻¹ * ((g t - g u.re : ℝ) : ℂ) +
              ((t : ℂ) - u)⁻¹ * (g u.re : ℂ)) :=
            intervalIntegral.integral_congr fun t _ => by push_cast; ring
        _ = (∫ t in (-R)..R, ((t : ℂ) - u)⁻¹ * ((g t - g u.re : ℝ) : ℂ)) +
              (g u.re : ℂ) * ∫ t in (-R)..R, ((t : ℂ) - u)⁻¹ := by
            rw [intervalIntegral.integral_add hdiff_int hconst_int,
              intervalIntegral.integral_mul_const, mul_comm]
    have hfirst : ‖∫ t in (-R)..R, ((t : ℂ) - u)⁻¹ * ((g t - g u.re : ℝ) : ℂ)‖ ≤ 2 * R * D := by
      have hbound : ∀ t ∈ Set.uIoc (-R) R,
          ‖((t : ℂ) - u)⁻¹ * ((g t - g u.re : ℝ) : ℂ)‖ ≤ D := fun t _ => by
        have hpos_norm : 0 < ‖(t : ℂ) - u‖ := norm_pos_iff.mpr (hne t)
        calc ‖((t : ℂ) - u)⁻¹ * ((g t - g u.re : ℝ) : ℂ)‖
            = ‖(t : ℂ) - u‖⁻¹ * |g t - g u.re| := by
              rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ ‖(t : ℂ) - u‖⁻¹ * (D * ‖(t : ℂ) - u‖) := by
              gcongr; exact (hlip t u.re).trans (mul_le_mul_of_nonneg_left (hre_le t) hD)
          _ = D := by field_simp
      calc ‖∫ t in (-R)..R, ((t : ℂ) - u)⁻¹ * ((g t - g u.re : ℝ) : ℂ)‖
          ≤ D * |R - (-R)| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
        _ = 2 * R * D := by rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring
    have hsecond := norm_mul_integral_inv_sub_Icc_le hR hD hgR hgmR hlip hu hx
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith [hfirst, hsecond])
  · have hbound : ∀ t ∈ Set.uIoc (-R) R, ‖((t : ℂ) - u)⁻¹ * (g t : ℂ)‖ ≤ D := fun t ht => by
      rw [Set.uIoc_of_le (by linarith)] at ht
      have hpos_norm : 0 < ‖(t : ℂ) - u‖ := norm_pos_iff.mpr (hne t)
      have hgt_le : |g t| ≤ D * |t - u.re| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hx_lt | hx_gt
        · calc |g t| = |g t - g (-R)| := by rw [hgmR, sub_zero]
            _ ≤ D * |t - (-R)| := hlip t (-R)
            _ = D * (t + R) := by rw [sub_neg_eq_add, abs_of_nonneg (by linarith [ht.1])]
            _ ≤ D * |t - u.re| := by gcongr; exact le_trans (by linarith) (le_abs_self _)
        · calc |g t| = |g t - g R| := by rw [hgR, sub_zero]
            _ ≤ D * |t - R| := hlip t R
            _ = D * (R - t) := by rw [abs_of_nonpos (by linarith [ht.2]), neg_sub]
            _ ≤ D * |t - u.re| := by gcongr; exact le_trans (by linarith) (neg_le_abs _)
      calc ‖((t : ℂ) - u)⁻¹ * (g t : ℂ)‖
          = ‖(t : ℂ) - u‖⁻¹ * |g t| := by simp [Complex.norm_real]
        _ ≤ ‖(t : ℂ) - u‖⁻¹ * (D * ‖(t : ℂ) - u‖) := by
          gcongr; exact hgt_le.trans (mul_le_mul_of_nonneg_left (hre_le t) hD)
        _ = D := by field_simp
    calc ‖∫ t in (-R)..R, ((t : ℂ) - u)⁻¹ * (g t : ℂ)‖
        ≤ D * |R - (-R)| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = 2 * R * D := by rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring
      _ ≤ (4 + Real.pi) * R * D + 1 := by nlinarith [Real.pi_pos, mul_nonneg hR.le hD]

/-- `cauchySmoothIntegral g lam` is uniformly bounded on the open lower half-plane. -/
theorem norm_cauchySmoothIntegral_le {g : ℝ → ℝ} {lam : ℝ}
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) (hlam : 0 < lam) :
    ∃ M > 0, ∀ a : ℂ, a.im < 0 → ‖cauchySmoothIntegral g lam a‖ ≤ M := by
  obtain ⟨M₀, hM₀, hbound⟩ := norm_cauchyUnit_le hg hgs
  refine ⟨M₀ / lam, div_pos hM₀ hlam, fun a ha => ?_⟩
  let u : ℂ := -a / (lam : ℂ)
  have hrewrite : cauchySmoothIntegral g lam a =
      (lam : ℂ)⁻¹ * ∫ t : ℝ, ((t : ℂ) - u)⁻¹ * (g t : ℂ) := by
    rw [cauchySmoothIntegral_def, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    have hmul : (lam : ℂ) * (t : ℂ) + a = (lam : ℂ) * ((t : ℂ) - u) := by
      simp only [u]; field_simp; ring
    dsimp only; rw [hmul, mul_inv, mul_assoc]
  rw [hrewrite, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hlam.le, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hbound u (neg_div_im_pos hlam ha)) hlam.le

private lemma intervalIntegral_inv_add_abs_le {y R x : ℝ} (hy : 0 < y) (hR : 0 < R) :
    ∫ s in (-R - x)..(R - x), (y + |s|)⁻¹ ≤ 2 * Real.log (1 + 2 * R / y) := by
  have hint_shift : ∫ u in (0 : ℝ)..(2 * R), (y + u)⁻¹ = Real.log (1 + 2 * R / y) := by
    have hval : ∫ u in (0 : ℝ)..(2 * R), (y + u)⁻¹ = Real.log (y + 2 * R) - Real.log y := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * R)
        (f := fun u => Real.log (y + u)) (f' := fun u => (y + u)⁻¹) (fun u hu => ?_) ?_
      · simpa only [add_zero] using h
      · rw [Set.uIcc_of_le (by linarith)] at hu
        simpa using ((hasDerivAt_id' u).const_add y).log (by linarith [hu.1])
      · exact ContinuousOn.intervalIntegrable (ContinuousOn.inv₀
          (continuousOn_const.add continuousOn_id) fun u hu => by
            rw [Set.uIcc_of_le (by linarith)] at hu; linarith [hu.1])
    rw [hval, ← Real.log_div (by linarith) hy.ne']; congr 1; field_simp
  have hcont_abs : ∀ c d : ℝ, IntervalIntegrable (fun s : ℝ => (y + |s|)⁻¹) volume c d :=
    fun c d => Continuous.intervalIntegrable (Continuous.inv₀ (continuous_const.add continuous_abs)
      fun s => (add_pos_of_pos_of_nonneg hy (abs_nonneg s)).ne') c d
  have hcont_pos : IntervalIntegrable (fun u : ℝ => (y + u)⁻¹) volume 0 (2 * R) :=
    ContinuousOn.intervalIntegrable (ContinuousOn.inv₀
      (continuousOn_const.add continuousOn_id) fun u hu => by
        rw [Set.uIcc_of_le (by linarith)] at hu; linarith [hu.1])
  rw [← hint_shift]
  have hpos_int : 0 ≤ ∫ u in (0 : ℝ)..(2 * R), (y + u)⁻¹ :=
    intervalIntegral.integral_nonneg (by linarith) fun u hu => (inv_pos.mpr (by linarith [hu.1])).le
  let a := -R - x; let b := R - x
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hba : b - a = 2 * R := by dsimp [a, b]; ring
  rcases le_or_gt 0 a with ha0 | ha0
  · have h1 : ∫ s in a..b, (y + |s|)⁻¹ ≤ ∫ s in a..b, (y + (s - a))⁻¹ :=
      intervalIntegral.integral_mono_on hab (hcont_abs a b) (ContinuousOn.intervalIntegrable
        (ContinuousOn.inv₀ (continuousOn_const.add (continuousOn_id.sub continuousOn_const))
          fun s hs => by rw [Set.uIcc_of_le hab] at hs; linarith [hs.1])) fun s hs => by
        rw [abs_of_nonneg (by linarith [hs.1])]; exact inv_anti₀ (by linarith [hs.1]) (by linarith)
    have h2 : ∫ s in a..b, (y + (s - a))⁻¹ = ∫ u in (0 : ℝ)..(2 * R), (y + u)⁻¹ := by
      rw [intervalIntegral.integral_comp_sub_right (fun u => (y + u)⁻¹) a, sub_self, hba]
    linarith [h1, h2, hpos_int]
  · rcases le_or_gt b 0 with hb0 | hb0
    · have h1 : ∫ s in a..b, (y + |s|)⁻¹ ≤ ∫ s in a..b, (y + (b - s))⁻¹ :=
        intervalIntegral.integral_mono_on hab (hcont_abs a b) (ContinuousOn.intervalIntegrable
          (ContinuousOn.inv₀ (continuousOn_const.add (continuousOn_const.sub continuousOn_id))
            fun s hs => by rw [Set.uIcc_of_le hab] at hs; linarith [hs.2])) fun s hs => by
          rw [abs_of_nonpos (by linarith [hs.2])]
          exact inv_anti₀ (by linarith [hs.2]) (by linarith)
      have h2 : ∫ s in a..b, (y + (b - s))⁻¹ = ∫ u in (0 : ℝ)..(2 * R), (y + u)⁻¹ := by
        rw [intervalIntegral.integral_comp_sub_left (fun u => (y + u)⁻¹) b, sub_self, hba]
      linarith [h1, h2, hpos_int]
    · have hsplit : ∫ s in a..b, (y + |s|)⁻¹ =
          (∫ s in a..0, (y + |s|)⁻¹) + ∫ s in (0 : ℝ)..b, (y + |s|)⁻¹ :=
        (intervalIntegral.integral_add_adjacent_intervals (hcont_abs a 0) (hcont_abs 0 b)).symm
      have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 (2 * R))] fun u : ℝ => (y + u)⁻¹ :=
        (ae_restrict_iff' measurableSet_Ioc).mpr
          (Eventually.of_forall fun u hu => (inv_pos.mpr (by linarith [hu.1])).le)
      have hleft : ∫ s in a..0, (y + |s|)⁻¹ ≤ ∫ u in (0 : ℝ)..(2 * R), (y + u)⁻¹ := by
        have heq1 : ∫ s in a..0, (y + |s|)⁻¹ = ∫ s in a..0, (y + (-s))⁻¹ :=
          intervalIntegral.integral_congr fun s hs => by
            rw [Set.uIcc_of_le ha0.le] at hs; rw [abs_of_nonpos hs.2]
        have heq2 : ∫ s in a..0, (y + (-s))⁻¹ = ∫ u in (0 : ℝ)..(-a), (y + u)⁻¹ := by
          simpa using intervalIntegral.integral_comp_neg (fun u => (y + u)⁻¹) (a := a) (b := 0)
        rw [heq1, heq2]
        exact intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith) hnonneg
          hcont_pos
      have hright : ∫ s in (0 : ℝ)..b, (y + |s|)⁻¹ ≤ ∫ u in (0 : ℝ)..(2 * R), (y + u)⁻¹ := by
        have heq1 : ∫ s in (0 : ℝ)..b, (y + |s|)⁻¹ = ∫ s in (0 : ℝ)..b, (y + s)⁻¹ :=
          intervalIntegral.integral_congr fun s hs => by
            rw [Set.uIcc_of_le hb0.le] at hs; rw [abs_of_nonneg hs.1]
        rw [heq1]
        exact intervalIntegral.integral_mono_interval le_rfl hb0.le (by linarith) hnonneg hcont_pos
      linarith [hsplit, hleft, hright]

/-- Power-law upper bound for the integral of `((t : ℂ) - u)⁻¹ * deriv g t` on the upper
half-plane. -/
theorem norm_integral_inv_mul_deriv_le {g : ℝ → ℝ} {α : ℝ}
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ u : ℂ, 0 < u.im →
      ‖∫ t : ℝ, ((t : ℂ) - u)⁻¹ * ((deriv g t : ℝ) : ℂ)‖ ≤ C * u.im ^ (α - 1) := by
  obtain ⟨R, D, hR1, hD, hsupp_Ioo, hderiv_bound, _⟩ := exists_radius_and_deriv_bound hg hgs
  have hR : 0 < R := by linarith
  have hsupp_g' : tsupport (deriv g) ⊆ Set.Icc (-R) R :=
    tsupport_deriv_subset_of_contDiff.trans (hsupp_Ioo.trans Set.Ioo_subset_Icc_self)
  let C₁ : ℝ := 2 * Real.sqrt 2 * D * ((1 + 2 * R) ^ (1 - α) / (1 - α))
  let C : ℝ := max C₁ (max (2 * R * D) 1)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨C, hC_pos, fun u hu => ?_⟩
  have hzero : ∀ t : ℝ, t ∉ Set.Icc (-R) R → ((t : ℂ) - u)⁻¹ * ((deriv g t : ℝ) : ℂ) = 0 :=
    fun t ht => by simp [image_eq_zero_of_notMem_tsupport fun hmem => ht (hsupp_g' hmem)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  rcases le_or_gt u.im 1 with hy1 | hy1
  · have hnorm_ge : ∀ t : ℝ, (u.im + |t - u.re|) / Real.sqrt 2 ≤ ‖(t : ℂ) - u‖ := fun t => by
      have hsq : ‖(t : ℂ) - u‖ ^ 2 = (t - u.re) ^ 2 + u.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sub_mul, mul_sub]; ring
      have hineq : (u.im + |t - u.re|) ^ 2 ≤ 2 * ‖(t : ℂ) - u‖ ^ 2 := by
        rw [hsq]; nlinarith [sq_abs (t - u.re), sq_nonneg (|t - u.re| - u.im)]
      have hsqrt_le := Real.sqrt_le_sqrt hineq
      rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (norm_nonneg _)] at hsqrt_le
      exact (div_le_iff₀ (by positivity)).mpr (by linarith [hsqrt_le])
    have hpt_le : ∀ t ∈ Set.Ioc (-R) R,
        ‖((t : ℂ) - u)⁻¹ * ((deriv g t : ℝ) : ℂ)‖ ≤ Real.sqrt 2 * D * (u.im + |t - u.re|)⁻¹ :=
      fun t _ => by
        have hinv : ‖((t : ℂ) - u)⁻¹‖ ≤ Real.sqrt 2 * (u.im + |t - u.re|)⁻¹ := by
          rw [norm_inv]
          exact (inv_anti₀ (by positivity) (hnorm_ge t)).trans_eq (by rw [inv_div, div_eq_mul_inv])
        calc ‖((t : ℂ) - u)⁻¹ * ((deriv g t : ℝ) : ℂ)‖
            = ‖((t : ℂ) - u)⁻¹‖ * |deriv g t| := by simp [Complex.norm_real]
          _ ≤ (Real.sqrt 2 * (u.im + |t - u.re|)⁻¹) * D :=
              mul_le_mul hinv (hderiv_bound t) (abs_nonneg _) (by positivity)
          _ = Real.sqrt 2 * D * (u.im + |t - u.re|)⁻¹ := by ring
    have hint_inv : IntervalIntegrable (fun t : ℝ => Real.sqrt 2 * D * (u.im + |t - u.re|)⁻¹)
        volume (-R) R := Continuous.intervalIntegrable (continuous_const.mul (Continuous.inv₀
      (continuous_const.add (continuous_abs.comp (continuous_id.sub continuous_const)))
      fun t => (add_pos_of_pos_of_nonneg hu (abs_nonneg _)).ne')) _ _
    have hlog_pow : Real.log (1 + 2 * R / u.im) ≤
        ((1 + 2 * R) ^ (1 - α) / (1 - α)) * u.im ^ (α - 1) := by
      have h1α : 0 < 1 - α := sub_pos.mpr hα1
      have hle_frac : 1 + 2 * R / u.im ≤ (1 + 2 * R) / u.im := by
        rw [add_div]; exact add_le_add (one_le_one_div hu hy1) le_rfl
      have hrpow_le := Real.rpow_le_rpow (by positivity) hle_frac h1α.le
      calc Real.log (1 + 2 * R / u.im)
          ≤ (1 + 2 * R / u.im) ^ (1 - α) / (1 - α) := Real.log_le_rpow_div (by positivity) h1α
        _ ≤ ((1 + 2 * R) / u.im) ^ (1 - α) / (1 - α) := by gcongr
        _ = ((1 + 2 * R) ^ (1 - α) / (1 - α)) * u.im ^ (α - 1) := by
            rw [Real.div_rpow (by positivity) hu.le, div_eq_mul_inv _ (u.im ^ (1 - α)),
              ← Real.rpow_neg hu.le, neg_sub]
            ring
    calc ‖∫ t in (-R)..R, ((t : ℂ) - u)⁻¹ * ((deriv g t : ℝ) : ℂ)‖
        ≤ ∫ t in (-R)..R, Real.sqrt 2 * D * (u.im + |t - u.re|)⁻¹ :=
          intervalIntegral.norm_integral_le_of_norm_le (by linarith) (Eventually.of_forall hpt_le)
            hint_inv
      _ = Real.sqrt 2 * D * ∫ s in (-R - u.re)..(R - u.re), (u.im + |s|)⁻¹ := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_sub_right (fun s => (u.im + |s|)⁻¹) u.re]
      _ ≤ Real.sqrt 2 * D * (2 * Real.log (1 + 2 * R / u.im)) := by
          gcongr; exact intervalIntegral_inv_add_abs_le hu hR
      _ ≤ Real.sqrt 2 * D * (2 * (((1 + 2 * R) ^ (1 - α) / (1 - α)) * u.im ^ (α - 1))) := by
          gcongr
      _ = C₁ * u.im ^ (α - 1) := by dsimp [C₁]; ring
      _ ≤ C * u.im ^ (α - 1) := by gcongr; exact le_max_left _ _
  · have hbound : ∀ t ∈ Set.uIoc (-R) R,
        ‖((t : ℂ) - u)⁻¹ * ((deriv g t : ℝ) : ℂ)‖ ≤ u.im⁻¹ * D := fun t _ => by
      have him_le : u.im ≤ ‖(t : ℂ) - u‖ := by
        have him : ((t : ℂ) - u).im = -u.im := by simp
        calc u.im = |-u.im| := by rw [abs_neg, abs_of_pos hu]
          _ = |((t : ℂ) - u).im| := by rw [him]
          _ ≤ ‖(t : ℂ) - u‖ := Complex.abs_im_le_norm _
      calc ‖((t : ℂ) - u)⁻¹ * ((deriv g t : ℝ) : ℂ)‖
          = ‖(t : ℂ) - u‖⁻¹ * |deriv g t| := by simp [Complex.norm_real]
        _ ≤ u.im⁻¹ * D :=
            mul_le_mul (inv_anti₀ hu him_le) (hderiv_bound t) (abs_nonneg _) (inv_nonneg.mpr hu.le)
    have hrpow_le : u.im⁻¹ ≤ u.im ^ (α - 1) := by
      rw [← Real.rpow_neg_one u.im]
      exact Real.rpow_le_rpow_of_exponent_le hy1.le (by linarith)
    calc ‖∫ t in (-R)..R, ((t : ℂ) - u)⁻¹ * ((deriv g t : ℝ) : ℂ)‖
        ≤ (u.im⁻¹ * D) * |R - (-R)| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = 2 * R * D * u.im⁻¹ := by rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring
      _ ≤ C * u.im ^ (α - 1) := by gcongr; exact le_trans (le_max_left _ _) (le_max_right _ _)

private lemma ball_im_lt {w₀ : ℂ} :
    ∀ z ∈ Metric.ball w₀ ((-w₀.im) / 2), (-w₀.im) / 2 < -z.im := fun z hz => by
  rw [Metric.mem_ball, Complex.dist_eq] at hz
  have him : |z.im - w₀.im| ≤ ‖z - w₀‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - w₀)
  linarith [(abs_lt.mp (him.trans_lt hz)).2]

/-- Exact complex derivative of `cauchySmoothIntegral g lam` on the open lower half-plane. -/
theorem hasDerivAt_cauchySmoothIntegral {g : ℝ → ℝ} {lam : ℝ}
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) (hlam : 0 < lam)
    {a : ℂ} (ha : a.im < 0) :
    HasDerivAt (cauchySmoothIntegral g lam)
      (-(lam : ℂ)⁻¹ ^ 2 *
        ∫ t : ℝ, ((t : ℂ) - (-a / (lam : ℂ)))⁻¹ * ((deriv g t : ℝ) : ℂ)) a := by
  let δ : ℝ := (-a.im) / 2
  have hδ : 0 < δ := div_pos (neg_pos.mpr ha) zero_lt_two
  let F : ℂ → ℝ → ℂ := fun z t => ((lam : ℂ) * (t : ℂ) + z)⁻¹ * (g t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z t => -(((lam : ℂ) * (t : ℂ) + z) ^ 2)⁻¹ * (g t : ℂ)
  have hF_meas : ∀ᶠ z in 𝓝 a, AEStronglyMeasurable (F z) volume := by
    filter_upwards [Metric.ball_mem_nhds a hδ] with z hz
    exact ((inv_linear_cont (by linarith [ball_im_lt z hz])).mul
      (Complex.continuous_ofReal.comp hg.continuous)).aestronglyMeasurable
  have hF_int : Integrable (F a) volume :=
    ((inv_linear_cont ha).mul
      (Complex.continuous_ofReal.comp hg.continuous)).integrable_of_hasCompactSupport
      (hgs.comp_left Complex.ofReal_zero).mul_left
  have hF'_meas : AEStronglyMeasurable (F' a) volume :=
    ((Continuous.neg (Continuous.inv₀
      (((continuous_const.mul Complex.continuous_ofReal).add continuous_const).pow 2)
      fun t => pow_ne_zero 2 (complex_linear_ne_zero ha t))).mul
      (Complex.continuous_ofReal.comp hg.continuous)).aestronglyMeasurable
  have hbound_int : Integrable (fun t : ℝ => δ⁻¹ ^ 2 * |g t|) volume :=
    (continuous_const.mul (continuous_abs.comp hg.continuous)).integrable_of_hasCompactSupport
      (hgs.comp_left abs_zero).mul_left
  have h_bound : ∀ᵐ t ∂volume, ∀ z ∈ Metric.ball a δ, ‖F' z t‖ ≤ δ⁻¹ ^ 2 * |g t| :=
    Eventually.of_forall fun t z hz => by
      have hz_lt := ball_im_lt z hz
      have hnorm_ge : δ ≤ ‖(lam : ℂ) * (t : ℂ) + z‖ := by
        have him : ((lam : ℂ) * (t : ℂ) + z).im = z.im := by
          rw [Complex.add_im, ← Complex.ofReal_mul, Complex.ofReal_im, zero_add]
        calc δ ≤ -z.im := hz_lt.le
          _ = |((lam : ℂ) * (t : ℂ) + z).im| := by rw [him, abs_of_neg (by linarith)]
          _ ≤ ‖(lam : ℂ) * (t : ℂ) + z‖ := Complex.abs_im_le_norm _
      have hinv := inv_anti₀ hδ hnorm_ge
      calc ‖F' z t‖ = ‖(lam : ℂ) * (t : ℂ) + z‖⁻¹ ^ 2 * |g t| := by
            simp [F', Complex.norm_real]
        _ ≤ δ⁻¹ ^ 2 * |g t| := by gcongr
  have h_diff : ∀ᵐ t ∂volume, ∀ z ∈ Metric.ball a δ, HasDerivAt (F · t) (F' z t) z :=
    Eventually.of_forall fun t z hz => by
      have hz_im : z.im < 0 := by linarith [ball_im_lt z hz]
      simpa [F, F', div_eq_mul_inv] using (((hasDerivAt_id z).const_add ((lam : ℂ) * (t : ℂ))).inv
        (complex_linear_ne_zero hz_im t)).mul_const (g t : ℂ)
  have hderiv_param := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds a hδ)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have hibp : ∫ t : ℝ, F' a t =
      -(lam : ℂ)⁻¹ ^ 2 * ∫ t : ℝ, ((t : ℂ) - (-a / (lam : ℂ)))⁻¹ * ((deriv g t : ℝ) : ℂ) := by
    let u : ℝ → ℂ := fun t => ((lam : ℂ) * (t : ℂ) + a)⁻¹
    let u' : ℝ → ℂ := fun t => -((lam : ℂ) * (((lam : ℂ) * (t : ℂ) + a) ^ 2)⁻¹)
    let v : ℝ → ℂ := fun t => (g t : ℂ)
    let v' : ℝ → ℂ := fun t => ((deriv g t : ℝ) : ℂ)
    have hcont_u' : Continuous u' := Continuous.neg (continuous_const.mul (Continuous.inv₀
      (((continuous_const.mul Complex.continuous_ofReal).add continuous_const).pow 2)
      fun t => pow_ne_zero 2 (complex_linear_ne_zero ha t)))
    have hsupp_v' : HasCompactSupport v' :=
      (HasCompactSupport.of_support_subset_isCompact hgs.isCompact
        ((subset_tsupport _).trans tsupport_deriv_subset_of_contDiff)).comp_left
        Complex.ofReal_zero
    have hEq := integral_mul_deriv_eq_deriv_mul_of_integrable (u := u) (v := v) (u' := u')
      (v' := v')
      (fun t _ => by
        have hlin : HasDerivAt (fun s : ℝ => (lam : ℂ) * (s : ℂ) + a) (lam : ℂ) t := by
          simpa using (((hasDerivAt_id t).ofReal_comp.const_mul (lam : ℂ)).add_const a)
        convert hlin.inv (complex_linear_ne_zero ha t) using 1; dsimp [u']; ring)
      (fun t _ => (hg.differentiable_one t).hasDerivAt.ofReal_comp)
      (((inv_linear_cont ha).mul (Complex.continuous_ofReal.comp
        hg.continuous_deriv_one)).integrable_of_hasCompactSupport hsupp_v'.mul_left)
      ((hcont_u'.mul (Complex.continuous_ofReal.comp hg.continuous)).integrable_of_hasCompactSupport
        (hgs.comp_left Complex.ofReal_zero).mul_left)
      (((inv_linear_cont ha).mul
        (Complex.continuous_ofReal.comp hg.continuous)).integrable_of_hasCompactSupport
        (hgs.comp_left Complex.ofReal_zero).mul_left)
    have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    have hu'v_eq : ∫ t : ℝ, u' t * v t = (lam : ℂ) * ∫ t : ℝ, F' a t := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun t => by dsimp [u', v, F']; ring)
    have huv'_eq : ∫ t : ℝ, u t * v' t =
        (lam : ℂ)⁻¹ * ∫ t : ℝ, ((t : ℂ) - (-a / (lam : ℂ)))⁻¹ * ((deriv g t : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      have hmul : (lam : ℂ) * (t : ℂ) + a = (lam : ℂ) * ((t : ℂ) - (-a / (lam : ℂ))) := by
        field_simp; ring
      dsimp [u, v']; rw [hmul, mul_inv, mul_assoc]
    rw [huv'_eq, hu'v_eq] at hEq
    have hneg : -(lam : ℂ) * ∫ t : ℝ, F' a t =
        (lam : ℂ)⁻¹ * ∫ t : ℝ, ((t : ℂ) - (-a / (lam : ℂ)))⁻¹ * ((deriv g t : ℝ) : ℂ) := by
      linear_combination -hEq
    calc ∫ t : ℝ, F' a t
        = (-(lam : ℂ))⁻¹ * ((lam : ℂ)⁻¹ *
            ∫ t : ℝ, ((t : ℂ) - (-a / (lam : ℂ)))⁻¹ * ((deriv g t : ℝ) : ℂ)) := by
          rw [← hneg]; field_simp
      _ = -(lam : ℂ)⁻¹ ^ 2 *
            ∫ t : ℝ, ((t : ℂ) - (-a / (lam : ℂ)))⁻¹ * ((deriv g t : ℝ) : ℂ) := by ring
  rw [hibp] at hderiv_param
  exact hderiv_param

/-- Power-law upper bound for `‖deriv (cauchySmoothIntegral g lam) a‖` on the lower half-plane. -/
theorem norm_deriv_cauchySmoothIntegral_le {g : ℝ → ℝ} {lam α : ℝ}
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) (hlam : 0 < lam)
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ a : ℂ, a.im < 0 →
      ‖deriv (cauchySmoothIntegral g lam) a‖ ≤ C * (-a.im) ^ (α - 1) := by
  obtain ⟨C₀, hC₀, hbound⟩ := norm_integral_inv_mul_deriv_le hg hgs hα0 hα1
  let C : ℝ := C₀ * lam⁻¹ ^ 2 * lam ^ (1 - α)
  refine ⟨C, by positivity, fun a ha => ?_⟩
  have hderiv := (hasDerivAt_cauchySmoothIntegral hg hgs hlam ha).deriv
  have hurpow : (-a / (lam : ℂ)).im ^ (α - 1) = lam ^ (1 - α) * (-a.im) ^ (α - 1) := by
    rw [neg_div_im_eq, Real.div_rpow (neg_pos.mpr ha).le hlam.le, div_eq_mul_inv,
      ← Real.rpow_neg hlam.le, neg_sub, mul_comm]
  rw [hderiv, norm_mul, norm_neg, norm_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hlam.le]
  calc lam⁻¹ ^ 2 * ‖∫ t : ℝ, ((t : ℂ) - (-a / (lam : ℂ)))⁻¹ * ((deriv g t : ℝ) : ℂ)‖
      ≤ lam⁻¹ ^ 2 * (C₀ * (-a / (lam : ℂ)).im ^ (α - 1)) := by
        gcongr; exact hbound (-a / (lam : ℂ)) (neg_div_im_pos hlam ha)
    _ = C * (-a.im) ^ (α - 1) := by rw [hurpow]; dsimp [C]; ring

private lemma continuousOn_deriv_cauchySmoothIntegral {g : ℝ → ℝ} {lam : ℝ}
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) (hlam : 0 < lam) :
    ContinuousOn (deriv (cauchySmoothIntegral g lam)) {w : ℂ | w.im < 0} := by
  intro w₀ hw₀
  have hw₀' : w₀.im < 0 := hw₀
  refine ContinuousAt.continuousWithinAt ?_
  let δ : ℝ := (-w₀.im) / 2
  have hδ : 0 < δ := div_pos (neg_pos.mpr hw₀') zero_lt_two
  have hcont_int : ContinuousAt
      (fun w : ℂ => -(lam : ℂ)⁻¹ ^ 2 *
        ∫ t : ℝ, ((t : ℂ) - (-w / (lam : ℂ)))⁻¹ * ((deriv g t : ℝ) : ℂ)) w₀ := by
    refine ContinuousAt.mul continuousAt_const (continuousAt_of_dominated
      (F := fun (w : ℂ) (t : ℝ) => ((t : ℂ) - (-w / (lam : ℂ)))⁻¹ * ((deriv g t : ℝ) : ℂ))
      (bound := fun t : ℝ => (δ / lam)⁻¹ * |deriv g t|) ?_ ?_ ?_ ?_)
    · filter_upwards [Metric.ball_mem_nhds w₀ hδ] with w hw
      exact ((inv_sub_cont (neg_div_im_pos hlam (by linarith [ball_im_lt w hw, hw₀']))).mul
        (Complex.continuous_ofReal.comp hg.continuous_deriv_one)).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds w₀ hδ] with w hw
      refine Eventually.of_forall fun t => ?_
      have hnorm_ge : δ / lam ≤ ‖(t : ℂ) - (-w / (lam : ℂ))‖ := by
        have him : ((t : ℂ) - (-w / (lam : ℂ))).im = -((-w / (lam : ℂ)).im) := by simp
        calc δ / lam ≤ -w.im / lam := div_le_div_of_nonneg_right (ball_im_lt w hw).le hlam.le
          _ = (-w / (lam : ℂ)).im := (neg_div_im_eq w lam).symm
          _ ≤ |((t : ℂ) - (-w / (lam : ℂ))).im| := by rw [him, abs_neg]; exact le_abs_self _
          _ ≤ ‖(t : ℂ) - (-w / (lam : ℂ))‖ := Complex.abs_im_le_norm _
      have hinv := inv_anti₀ (div_pos hδ hlam) hnorm_ge
      calc ‖((t : ℂ) - (-w / (lam : ℂ)))⁻¹ * ((deriv g t : ℝ) : ℂ)‖
          = ‖(t : ℂ) - (-w / (lam : ℂ))‖⁻¹ * |deriv g t| := by simp [Complex.norm_real]
        _ ≤ (δ / lam)⁻¹ * |deriv g t| := by gcongr
    · refine (continuous_const.mul (continuous_abs.comp
        hg.continuous_deriv_one)).integrable_of_hasCompactSupport ?_
      exact ((HasCompactSupport.of_support_subset_isCompact hgs.isCompact
        ((subset_tsupport _).trans tsupport_deriv_subset_of_contDiff)).comp_left
        abs_zero).mul_left
    · exact Eventually.of_forall fun t => ContinuousAt.mul
        ((continuousAt_const.sub (continuousAt_id.neg.div_const (lam : ℂ))).inv₀
          (complex_sub_im_ne_zero (neg_div_im_pos hlam hw₀') t)) continuousAt_const
  refine hcont_int.congr ?_
  filter_upwards [IsOpen.mem_nhds (isOpen_lt Complex.continuous_im continuous_const) hw₀'] with w hw
  exact ((hasDerivAt_cauchySmoothIntegral hg hgs hlam hw).deriv).symm

/-- Global Hölder continuity of `cauchySmoothIntegral g lam` on the open lower half-plane. -/
theorem norm_cauchySmoothIntegral_sub_le {g : ℝ → ℝ} {lam α : ℝ}
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) (hlam : 0 < lam)
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ a b : ℂ, a.im < 0 → b.im < 0 →
      ‖cauchySmoothIntegral g lam a - cauchySmoothIntegral g lam b‖ ≤ C * ‖a - b‖ ^ α := by
  obtain ⟨C₁, hC₁, hderiv_le⟩ := norm_deriv_cauchySmoothIntegral_le hg hgs hlam hα0 hα1
  have hcont_deriv := continuousOn_deriv_cauchySmoothIntegral hg hgs hlam
  let F := cauchySmoothIntegral g lam
  refine ⟨C₁ * (2 / α + 1), by positivity, fun a b ha hb => ?_⟩
  by_cases hab : a = b
  · simp [hab, Real.zero_rpow hα0.ne']
  have hΔ : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  let Δ := ‖a - b‖; let a' := a - (Δ : ℂ) * Complex.I; let b' := b - (Δ : ℂ) * Complex.I
  have hvert : ∀ z : ℂ, z.im < 0 → ‖F z - F (z - (Δ : ℂ) * Complex.I)‖ ≤ (C₁ / α) * Δ ^ α := by
    intro z hz
    let γ : ℝ → ℂ := fun s => z - (s : ℂ) * Complex.I
    have hγ_im : ∀ s ∈ Set.Icc (0 : ℝ) Δ, (γ s).im < 0 := fun s hs => by
      have him : (γ s).im = z.im - s := by simp [γ]
      linarith [hs.1]
    have hγ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) Δ,
        HasDerivAt (fun s => F (γ s)) (deriv F (γ s) * (-Complex.I)) s := fun s hs => by
      have hF :=
        (hasDerivAt_cauchySmoothIntegral hg hgs hlam (hγ_im s hs)).differentiableAt.hasDerivAt
      have hγ_d : HasDerivAt γ (-Complex.I) s := by
        simpa [γ] using ((hasDerivAt_id s).ofReal_comp.mul_const Complex.I).const_sub z
      simpa [F, Function.comp_def, smul_eq_mul, mul_comm] using hF.scomp s hγ_d
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hγ_deriv s (by rwa [Set.uIcc_of_le hΔ.le] at hs))
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hΔ.le]
        exact (hcont_deriv.comp (continuous_const.sub (Complex.continuous_ofReal.mul
          continuous_const)).continuousOn hγ_im).mul continuousOn_const))
    have hsub_eq : F z - F (z - (Δ : ℂ) * Complex.I) =
        -∫ s in (0 : ℝ)..Δ, deriv F (γ s) * (-Complex.I) := by
      have h0 : F (γ 0) = F z := by simp [γ]
      rw [← h0, show F (γ Δ) = F (z - (Δ : ℂ) * Complex.I) from rfl, hftc, neg_sub]
    have hpt_le : ∀ s ∈ Set.Ioc (0 : ℝ) Δ,
        ‖deriv F (γ s) * (-Complex.I)‖ ≤ C₁ * s ^ (α - 1) := fun s hs => by
      have him : (γ s).im = z.im - s := by simp [γ]
      have hrpow_le : (-(γ s).im) ^ (α - 1) ≤ s ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos hs.1 (by linarith) (by linarith)
      rw [norm_mul, norm_neg, Complex.norm_I, mul_one]
      exact (hderiv_le (γ s) (by linarith [hs.1])).trans (by gcongr)
    have hrpow_val : ∫ s in (0 : ℝ)..Δ, C₁ * s ^ (α - 1) = (C₁ / α) * Δ ^ α := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith)]
      ring_nf
    rw [hsub_eq, norm_neg]
    exact (intervalIntegral.norm_integral_le_of_norm_le hΔ.le (Eventually.of_forall hpt_le)
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C₁)).trans_eq hrpow_val
  have hhoriz : ‖F a' - F b'‖ ≤ C₁ * Δ ^ α := by
    let γ : ℝ → ℂ := fun s => a' + (s : ℂ) * (b - a)
    have hγ_im : ∀ s ∈ Set.Icc (0 : ℝ) 1, (γ s).im < -Δ := fun s hs => by
      have him : (γ s).im = (1 - s) * a.im + s * b.im - Δ := by
        simp [γ, a', Complex.add_im, Complex.sub_im, Complex.mul_im]; ring
      have hconv : (1 - s) * a.im + s * b.im < 0 := by
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · simpa using ha
        · have h1 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hs.2] : 0 ≤ 1 - s) ha.le
          have h2 := mul_neg_of_pos_of_neg hs0 hb
          linarith
      linarith
    have hγ_im0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, (γ s).im < 0 := fun s hs =>
      lt_trans (hγ_im s hs) (by linarith)
    have hγ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s => F (γ s)) (deriv F (γ s) * (b - a)) s := fun s hs => by
      have hF :=
        (hasDerivAt_cauchySmoothIntegral hg hgs hlam (hγ_im0 s hs)).differentiableAt.hasDerivAt
      have hγ_d : HasDerivAt γ (b - a) s := by
        simpa [γ] using ((hasDerivAt_id s).ofReal_comp.mul_const (b - a)).const_add a'
      simpa [F, Function.comp_def, smul_eq_mul, mul_comm] using hF.scomp s hγ_d
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hγ_deriv s (by rwa [Set.uIcc_of_le zero_le_one] at hs))
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le zero_le_one]
        exact (hcont_deriv.comp (continuous_const.add (Complex.continuous_ofReal.mul
          continuous_const)).continuousOn hγ_im0).mul continuousOn_const))
    have hsub_eq : F a' - F b' = -∫ s in (0 : ℝ)..1, deriv F (γ s) * (b - a) := by
      have h0 : F (γ 0) = F a' := by simp [γ]
      have h1 : F (γ 1) = F b' := by congr 1; simp [γ, a', b']
      rw [← h0, ← h1, hftc, neg_sub]
    have hpt_le : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖deriv F (γ s) * (b - a)‖ ≤ C₁ * Δ ^ α := fun s hs => by
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      have hrpow_le : (-(γ s).im) ^ (α - 1) ≤ Δ ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos hΔ (by linarith [hγ_im s hs_mem]) (by linarith)
      rw [norm_mul]
      calc ‖deriv F (γ s)‖ * ‖b - a‖
          ≤ (C₁ * (-(γ s).im) ^ (α - 1)) * Δ :=
            mul_le_mul (hderiv_le _ (hγ_im0 s hs_mem)) (by rw [norm_sub_rev]) (norm_nonneg _)
              (mul_nonneg hC₁.le (Real.rpow_nonneg (neg_pos.mpr (hγ_im0 s hs_mem)).le _))
        _ ≤ (C₁ * Δ ^ (α - 1)) * Δ := by gcongr
        _ = C₁ * (Δ ^ (α - 1) * Δ ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = C₁ * Δ ^ α := by rw [← Real.rpow_add hΔ, show α - 1 + 1 = α by ring]
    rw [hsub_eq, norm_neg]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt_le
  have hsum : F a - F b = (F a - F a') + (F a' - F b') + (F b' - F b) := by ring
  calc ‖F a - F b‖
      = ‖(F a - F a') + (F a' - F b') + (F b' - F b)‖ := by rw [hsum]
    _ ≤ ‖F a - F a'‖ + ‖F a' - F b'‖ + ‖F b' - F b‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (C₁ / α) * Δ ^ α + C₁ * Δ ^ α + (C₁ / α) * Δ ^ α := by
        have hv1 := hvert a ha
        have hv2 : ‖F b' - F b‖ ≤ (C₁ / α) * Δ ^ α := by rw [norm_sub_rev]; exact hvert b hb
        exact add_le_add (add_le_add hv1 hhoriz) hv2
    _ = C₁ * (2 / α + 1) * ‖a - b‖ ^ α := by dsimp [Δ]; ring

end CauchySmoothIntegral

section FractionalBound

private lemma resolventDiff_eq_mul_inv {lam : ℝ} {a b : ℂ} (hlam : 0 < lam) (t : ℝ) :
    ((lam : ℂ) * (t : ℂ) + a)⁻¹ - ((lam : ℂ) * (t : ℂ) + b)⁻¹ =
      (lam : ℂ)⁻¹ * (((t : ℂ) - (-a / (lam : ℂ)))⁻¹ - ((t : ℂ) - (-b / (lam : ℂ)))⁻¹) := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have h1 : (lam : ℂ) * (t : ℂ) + a = (lam : ℂ) * ((t : ℂ) - (-a / (lam : ℂ))) := by
    field_simp; ring
  have h2 : (lam : ℂ) * (t : ℂ) + b = (lam : ℂ) * ((t : ℂ) - (-b / (lam : ℂ))) := by
    field_simp; ring
  rw [h1, h2, mul_inv, mul_inv, ← mul_sub]

private lemma inv_sub_inv_eq_div {t : ℝ} {u₁ u₂ : ℂ}
    (hu₁ : (t : ℂ) - u₁ ≠ 0) (hu₂ : (t : ℂ) - u₂ ≠ 0) :
    ((t : ℂ) - u₁)⁻¹ - ((t : ℂ) - u₂)⁻¹ = (u₁ - u₂) / (((t : ℂ) - u₁) * ((t : ℂ) - u₂)) := by
  field_simp; ring

private lemma intervalIntegrable_rpow_inv_sub {v₁ v₂ : ℂ} {α R₀ : ℝ}
    (hv₁ : 0 < v₁.im) (hv₂ : 0 < v₂.im) (hα : 0 ≤ α) :
    IntervalIntegrable (fun t : ℝ => ‖((t : ℂ) - v₁)⁻¹ - ((t : ℂ) - v₂)⁻¹‖ ^ α)
      volume (-R₀) R₀ :=
  Continuous.intervalIntegrable (Continuous.rpow_const
    (Continuous.norm (Continuous.sub (inv_sub_cont hv₁) (inv_sub_cont hv₂)))
    fun _ => Or.inr hα) _ _

private lemma rhs_integral_ge_Icc {lam α R₀ : ℝ} {a b : ℂ}
    (hlam : 0 < lam) (hα : 0 ≤ α) (hR₀ : 0 < R₀) (ha : a.im < 0) (hb : b.im < 0) :
    lam ^ (-α) * ∫ t in (-R₀)..R₀,
        ‖((t : ℂ) - (-a / (lam : ℂ)))⁻¹ - ((t : ℂ) - (-b / (lam : ℂ)))⁻¹‖ ^ α ≤
      ∫ t : ℝ, ‖((lam : ℂ) * (t : ℂ) + a)⁻¹ - ((lam : ℂ) * (t : ℂ) + b)⁻¹‖ ^ α *
        smoothBump R₀ t := by
  let f : ℝ → ℝ := fun t =>
    ‖((lam : ℂ) * (t : ℂ) + a)⁻¹ - ((lam : ℂ) * (t : ℂ) + b)⁻¹‖ ^ α * smoothBump R₀ t
  have hf_cont : Continuous f :=
    (Continuous.rpow_const (Continuous.norm ((inv_linear_cont ha).sub (inv_linear_cont hb)))
      fun _ => Or.inr hα).mul (contDiff_smoothBump R₀).continuous
  have hf_int : Integrable f volume :=
    hf_cont.integrable_of_hasCompactSupport (hasCompactSupport_smoothBump R₀).mul_left
  have hset_le : ∫ t in Set.Icc (-R₀) R₀, f t ≤ ∫ t : ℝ, f t :=
    setIntegral_le_integral hf_int (Eventually.of_forall fun t =>
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) α) (smoothBump_nonneg R₀ t))
  have hIcc_eq : ∫ t in Set.Icc (-R₀) R₀, f t =
      lam ^ (-α) * ∫ t in (-R₀)..R₀,
        ‖((t : ℂ) - (-a / (lam : ℂ)))⁻¹ - ((t : ℂ) - (-b / (lam : ℂ)))⁻¹‖ ^ α := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    dsimp [f]
    rw [smoothBump_eq_one_of_mem_Icc ht, mul_one, resolventDiff_eq_mul_inv hlam t, norm_mul,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg hlam.le,
      Real.mul_rpow (inv_nonneg.mpr hlam.le) (norm_nonneg _), Real.inv_rpow hlam.le,
      ← Real.rpow_neg hlam.le]
  linarith [hset_le, hIcc_eq]

private lemma resolventDiff_case3_lb {lam α R₀ : ℝ} {v₁ v₂ : ℂ}
    (hlam : 0 < lam) (hα : 0 ≤ α) (hR₀ : 0 < R₀) (hv₁ : 0 < v₁.im) (hv₂ : 0 < v₂.im)
    (hv1_le : ‖v₁‖ ≤ 4 * R₀) (hv2_gt : 10 * R₀ < ‖v₂‖) :
    2 * R₀ * (6 / (55 * lam * R₀)) ^ α ≤
      lam ^ (-α) * ∫ t in (-R₀)..R₀, ‖((t : ℂ) - v₁)⁻¹ - ((t : ℂ) - v₂)⁻¹‖ ^ α := by
  have hv2_pos : 0 < ‖v₂‖ := by linarith
  have hpt : ∀ t ∈ Set.Icc (-R₀) R₀,
      (6 / (55 * R₀)) ^ α ≤ ‖((t : ℂ) - v₁)⁻¹ - ((t : ℂ) - v₂)⁻¹‖ ^ α := fun t ht => by
    have ht_abs : |t| ≤ R₀ := abs_le.mpr ht
    have hn1 : ‖(t : ℂ) - v₁‖ ≤ 5 * R₀ :=
      (norm_sub_le _ _).trans (by simp [Complex.norm_real]; linarith)
    have hn2 : ‖(t : ℂ) - v₂‖ ≤ (11 / 10 : ℝ) * ‖v₂‖ :=
      (norm_sub_le _ _).trans (by simp [Complex.norm_real]; linarith)
    have hdiff : (3 / 5 : ℝ) * ‖v₂‖ ≤ ‖v₁ - v₂‖ := by
      have htri : ‖v₂‖ - ‖v₁‖ ≤ ‖v₁ - v₂‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      linarith
    have hpos1 : 0 < ‖(t : ℂ) - v₁‖ := norm_pos_iff.mpr (complex_sub_im_ne_zero hv₁ t)
    have hpos2 : 0 < ‖(t : ℂ) - v₂‖ := norm_pos_iff.mpr (complex_sub_im_ne_zero hv₂ t)
    have hbase : 6 / (55 * R₀) ≤ ‖((t : ℂ) - v₁)⁻¹ - ((t : ℂ) - v₂)⁻¹‖ := by
      rw [inv_sub_inv_eq_div (complex_sub_im_ne_zero hv₁ t) (complex_sub_im_ne_zero hv₂ t),
        norm_div, norm_mul, div_le_div_iff₀ (by positivity) (mul_pos hpos1 hpos2)]
      have hprod := mul_le_mul hn1 hn2 hpos2.le (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hdiff
        (by positivity : 0 ≤ 5 * R₀ * ((11 / 10 : ℝ) * ‖v₂‖))
      nlinarith
    exact Real.rpow_le_rpow (by positivity) hbase hα
  have hint_lb := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
    (intervalIntegrable_rpow_inv_sub (R₀ := R₀) hv₁ hv₂ hα) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, ← two_mul] at hint_lb
  have hrpow_eq : lam ^ (-α) * (2 * R₀ * (6 / (55 * R₀)) ^ α) =
      2 * R₀ * (6 / (55 * lam * R₀)) ^ α := by
    rw [show 6 / (55 * lam * R₀) = lam⁻¹ * (6 / (55 * R₀)) by ring,
      Real.mul_rpow (inv_nonneg.mpr hlam.le) (by positivity), Real.inv_rpow hlam.le,
      ← Real.rpow_neg hlam.le]
    ring
  exact hrpow_eq.symm.trans_le
    (mul_le_mul_of_nonneg_left hint_lb (Real.rpow_nonneg hlam.le (-α)))

/-- Rank-one fractional moment comparison bound for compactly supported `C^1` densities. -/
theorem norm_integral_resolventDiff_mul_le {g : ℝ → ℝ} {lam s R₀ : ℝ}
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) (hlam : 0 < lam)
    (hs0 : 0 < s) (hs2 : s < 2) (hR₀ : 0 < R₀) (hsupp : tsupport g ⊆ Set.Icc (-R₀) R₀) :
    ∃ Ξ > 0, ∀ a b : ℂ, a.im < 0 → b.im < 0 →
      ‖∫ t : ℝ, (((lam : ℂ) * (t : ℂ) + a)⁻¹ - ((lam : ℂ) * (t : ℂ) + b)⁻¹) * (g t : ℂ)‖ ≤
        Ξ * ∫ t : ℝ, ‖((lam : ℂ) * (t : ℂ) + a)⁻¹ - ((lam : ℂ) * (t : ℂ) + b)⁻¹‖ ^ (s / 2) *
          smoothBump R₀ t := by
  let α : ℝ := s / 2
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
  obtain ⟨M, hM, hbound_M⟩ := norm_cauchySmoothIntegral_le hg hgs hlam
  obtain ⟨C, hC, hbound_C⟩ := norm_cauchySmoothIntegral_sub_le hg hgs hlam hα0 hα1
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := -R₀) (b := R₀)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  let B : ℝ := max B₀ 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1)
  have hg_bound : ∀ t ∈ Set.Icc (-R₀) R₀, |g t| ≤ B := fun t ht =>
    (Real.norm_eq_abs (g t) ▸ hB₀ t ht).trans (le_max_left B₀ 1)
  let Ξ₁ : ℝ := C * lam ^ (2 * α) * (11 * R₀) ^ (2 * α) / (2 * R₀)
  let Ξ₂ : ℝ := (16 / 9 : ℝ) * B * lam ^ (α - 1) * (1 / (2 * R₀)) ^ (1 - α) * (25 / 16 : ℝ) ^ α
  let Ξ₃ : ℝ := 2 * M / (2 * R₀ * (6 / (55 * lam * R₀)) ^ α)
  let Ξ : ℝ := max Ξ₁ (max Ξ₂ Ξ₃)
  have hΞ : 0 < Ξ := lt_of_lt_of_le (by positivity : 0 < Ξ₁) (le_max_left _ _)
  refine ⟨Ξ, hΞ, fun a b ha hb => ?_⟩
  have hInt : ∀ z : ℂ, z.im < 0 →
      Integrable (fun t : ℝ => ((lam : ℂ) * (t : ℂ) + z)⁻¹ * (g t : ℂ)) volume := fun z hz =>
    ((inv_linear_cont hz).mul
      (Complex.continuous_ofReal.comp hg.continuous)).integrable_of_hasCompactSupport
      (hgs.comp_left Complex.ofReal_zero).mul_left
  have hLHS_eq : ∫ t : ℝ, (((lam : ℂ) * (t : ℂ) + a)⁻¹ - ((lam : ℂ) * (t : ℂ) + b)⁻¹) *
        (g t : ℂ) = cauchySmoothIntegral g lam a - cauchySmoothIntegral g lam b := by
    simp_rw [sub_mul]; exact integral_sub (hInt a ha) (hInt b hb)
  let u₁ : ℂ := -a / (lam : ℂ); let u₂ : ℂ := -b / (lam : ℂ)
  have hu₁ : 0 < u₁.im := neg_div_im_pos hlam ha
  have hu₂ : 0 < u₂.im := neg_div_im_pos hlam hb
  have hRHS_ge := rhs_integral_ge_Icc hlam hα0.le hR₀ ha hb
  have hIcc_int : ∀ c : ℝ, ∫ _ in (-R₀)..R₀, (c : ℝ) = 2 * R₀ * c := fun c => by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hRHS_rpow_int := intervalIntegrable_rpow_inv_sub (R₀ := R₀) hu₁ hu₂ hα0.le
  by_cases hcase1 : ‖u₁‖ ≤ 10 * R₀ ∧ ‖u₂‖ ≤ 10 * R₀
  · have hab_eq : ‖a - b‖ = lam * ‖u₁ - u₂‖ := by
      have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
      have hsub : a - b = -(lam : ℂ) * (u₁ - u₂) := by dsimp [u₁, u₂]; field_simp; ring
      rw [hsub, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hlam.le]
    have hLHS_le : ‖cauchySmoothIntegral g lam a - cauchySmoothIntegral g lam b‖ ≤
        C * lam ^ α * ‖u₁ - u₂‖ ^ α :=
      (hbound_C a b ha hb).trans_eq (by
        rw [hab_eq, Real.mul_rpow hlam.le (norm_nonneg _), mul_assoc])
    have hpt : ∀ t ∈ Set.Icc (-R₀) R₀,
        ‖u₁ - u₂‖ ^ α * (11 * R₀) ^ (-2 * α) ≤ ‖((t : ℂ) - u₁)⁻¹ - ((t : ℂ) - u₂)⁻¹‖ ^ α :=
      fun t ht => by
        have ht_abs : |t| ≤ R₀ := abs_le.mpr ht
        have hn1 : ‖(t : ℂ) - u₁‖ ≤ 11 * R₀ :=
          (norm_sub_le _ _).trans (by simp [Complex.norm_real]; linarith [hcase1.1])
        have hn2 : ‖(t : ℂ) - u₂‖ ≤ 11 * R₀ :=
          (norm_sub_le _ _).trans (by simp [Complex.norm_real]; linarith [hcase1.2])
        have hpos1 : 0 < ‖(t : ℂ) - u₁‖ := norm_pos_iff.mpr (complex_sub_im_ne_zero hu₁ t)
        have hpos2 : 0 < ‖(t : ℂ) - u₂‖ := norm_pos_iff.mpr (complex_sub_im_ne_zero hu₂ t)
        have hbase : ‖u₁ - u₂‖ / (11 * R₀) ^ 2 ≤ ‖((t : ℂ) - u₁)⁻¹ - ((t : ℂ) - u₂)⁻¹‖ := by
          rw [inv_sub_inv_eq_div (complex_sub_im_ne_zero hu₁ t) (complex_sub_im_ne_zero hu₂ t),
            norm_div, norm_mul]
          exact div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hpos1 hpos2)
            (by nlinarith [mul_le_mul hn1 hn2 hpos2.le (by positivity)])
        have hrpow := Real.rpow_le_rpow (by positivity) hbase hα0.le
        rw [Real.div_rpow (norm_nonneg _) (by positivity), div_eq_mul_inv,
          ← Real.rpow_neg (by positivity), ← Real.rpow_natCast (11 * R₀) 2,
          ← Real.rpow_mul (by positivity)] at hrpow
        simpa [mul_comm (2 : ℝ) α, neg_mul] using hrpow
    have hint_lb := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      hRHS_rpow_int hpt
    rw [hIcc_int] at hint_lb
    have hRHS_lb := (mul_le_mul_of_nonneg_left hint_lb (Real.rpow_nonneg hlam.le (-α))).trans
      hRHS_ge
    have hΞ₁_eq : Ξ₁ * (lam ^ (-α) * (2 * R₀ * (‖u₁ - u₂‖ ^ α * (11 * R₀) ^ (-2 * α)))) =
        C * lam ^ α * ‖u₁ - u₂‖ ^ α := by
      have hlam_r : lam ^ (2 * α) * lam ^ (-α) = lam ^ α := by rw [← Real.rpow_add hlam]; ring_nf
      have h11_r : (11 * R₀) ^ (2 * α) * (11 * R₀) ^ (-2 * α) = 1 := by
        rw [← Real.rpow_add (by positivity)]; simp
      dsimp [Ξ₁]
      calc (C * lam ^ (2 * α) * (11 * R₀) ^ (2 * α) / (2 * R₀)) *
            (lam ^ (-α) * (2 * R₀ * (‖u₁ - u₂‖ ^ α * (11 * R₀) ^ (-2 * α))))
          = C * (lam ^ (2 * α) * lam ^ (-α)) *
              ((11 * R₀) ^ (2 * α) * (11 * R₀) ^ (-2 * α)) * ‖u₁ - u₂‖ ^ α := by field_simp
        _ = C * lam ^ α * ‖u₁ - u₂‖ ^ α := by rw [hlam_r, h11_r, mul_one]
    rw [hLHS_eq]
    exact hLHS_le.trans (hΞ₁_eq.symm.trans_le
      (mul_le_mul (le_max_left _ _) hRHS_lb (by positivity) hΞ.le))
  · by_cases hcase2 : 4 * R₀ < ‖u₁‖ ∧ 4 * R₀ < ‖u₂‖
    · let q : ℝ := ‖u₁ - u₂‖ / (‖u₁‖ * ‖u₂‖)
      have hnorm1 : 0 < ‖u₁‖ := by linarith [hcase2.1]
      have hnorm2 : 0 < ‖u₂‖ := by linarith [hcase2.2]
      have hq_nonneg : 0 ≤ q := by positivity
      have hq_le : q ≤ 1 / (2 * R₀) := by
        calc q ≤ (‖u₁‖ + ‖u₂‖) / (‖u₁‖ * ‖u₂‖) :=
              div_le_div_of_nonneg_right (norm_sub_le u₁ u₂)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = 1 / ‖u₂‖ + 1 / ‖u₁‖ := by field_simp
          _ ≤ 1 / (4 * R₀) + 1 / (4 * R₀) := by gcongr <;> linarith [hcase2.1, hcase2.2]
          _ = 1 / (2 * R₀) := by ring
      have hLHS_le : ‖cauchySmoothIntegral g lam a - cauchySmoothIntegral g lam b‖ ≤
          2 * R₀ * ((16 / 9 : ℝ) * B * lam⁻¹ * q) := by
        rw [← hLHS_eq, cauchyIntegral_eq_intervalIntegral hR₀.le hsupp]
        have hpt : ∀ t ∈ Set.uIoc (-R₀) R₀,
            ‖(((lam : ℂ) * (t : ℂ) + a)⁻¹ - ((lam : ℂ) * (t : ℂ) + b)⁻¹) * (g t : ℂ)‖ ≤
              (16 / 9 : ℝ) * B * lam⁻¹ * q := fun t ht => by
          rw [Set.uIoc_of_le (by linarith)] at ht
          have ht_Icc := Set.Ioc_subset_Icc_self ht
          have ht_norm : ‖(t : ℂ)‖ ≤ R₀ := by simpa [Complex.norm_real] using abs_le.mpr ht_Icc
          have hl1 : (3 / 4 : ℝ) * ‖u₁‖ ≤ ‖(t : ℂ) - u₁‖ := by
            rw [norm_sub_rev] at *; linarith [norm_sub_norm_le u₁ (t : ℂ), hcase2.1]
          have hl2 : (3 / 4 : ℝ) * ‖u₂‖ ≤ ‖(t : ℂ) - u₂‖ := by
            rw [norm_sub_rev] at *; linarith [norm_sub_norm_le u₂ (t : ℂ), hcase2.2]
          rw [norm_mul, resolventDiff_eq_mul_inv hlam t, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hlam.le,
            inv_sub_inv_eq_div (complex_sub_im_ne_zero hu₁ t) (complex_sub_im_ne_zero hu₂ t),
            norm_div, norm_mul]
          have hdiv : ‖u₁ - u₂‖ / (‖(t : ℂ) - u₁‖ * ‖(t : ℂ) - u₂‖) ≤ (16 / 9 : ℝ) * q :=
            (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
              (mul_le_mul hl1 hl2 (by positivity) (by positivity))).trans_eq
              (by dsimp [q]; ring)
          have hgt : ‖(g t : ℂ)‖ ≤ B := by simpa [Complex.norm_real] using hg_bound t ht_Icc
          calc lam⁻¹ * (‖u₁ - u₂‖ / (‖(t : ℂ) - u₁‖ * ‖(t : ℂ) - u₂‖)) * ‖(g t : ℂ)‖
              ≤ lam⁻¹ * ((16 / 9 : ℝ) * q) * B := by gcongr
            _ = (16 / 9 : ℝ) * B * lam⁻¹ * q := by ring
        calc ‖∫ t in (-R₀)..R₀,
              (((lam : ℂ) * (t : ℂ) + a)⁻¹ - ((lam : ℂ) * (t : ℂ) + b)⁻¹) * (g t : ℂ)‖
            ≤ ((16 / 9 : ℝ) * B * lam⁻¹ * q) * |R₀ - (-R₀)| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hpt
          _ = 2 * R₀ * ((16 / 9 : ℝ) * B * lam⁻¹ * q) := by
              rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring
      have hRHS_lb : lam ^ (-α) * (2 * R₀ * ((16 / 25 : ℝ) ^ α * q ^ α)) ≤
          ∫ t : ℝ, ‖((lam : ℂ) * (t : ℂ) + a)⁻¹ - ((lam : ℂ) * (t : ℂ) + b)⁻¹‖ ^ α *
            smoothBump R₀ t := by
        have hpt : ∀ t ∈ Set.Icc (-R₀) R₀,
            (16 / 25 : ℝ) ^ α * q ^ α ≤ ‖((t : ℂ) - u₁)⁻¹ - ((t : ℂ) - u₂)⁻¹‖ ^ α := fun t ht => by
          have ht_abs : |t| ≤ R₀ := abs_le.mpr ht
          have hu1_ub : ‖(t : ℂ) - u₁‖ ≤ (5 / 4 : ℝ) * ‖u₁‖ :=
            (norm_sub_le _ _).trans (by simp [Complex.norm_real]; linarith [hcase2.1])
          have hu2_ub : ‖(t : ℂ) - u₂‖ ≤ (5 / 4 : ℝ) * ‖u₂‖ :=
            (norm_sub_le _ _).trans (by simp [Complex.norm_real]; linarith [hcase2.2])
          have hpos1 : 0 < ‖(t : ℂ) - u₁‖ := norm_pos_iff.mpr (complex_sub_im_ne_zero hu₁ t)
          have hpos2 : 0 < ‖(t : ℂ) - u₂‖ := norm_pos_iff.mpr (complex_sub_im_ne_zero hu₂ t)
          have hbase : (16 / 25 : ℝ) * q ≤ ‖((t : ℂ) - u₁)⁻¹ - ((t : ℂ) - u₂)⁻¹‖ := by
            rw [inv_sub_inv_eq_div (complex_sub_im_ne_zero hu₁ t) (complex_sub_im_ne_zero hu₂ t),
              norm_div, norm_mul]
            calc (16 / 25 : ℝ) * q
                = ‖u₁ - u₂‖ / (((5 / 4 : ℝ) * ‖u₁‖) * ((5 / 4 : ℝ) * ‖u₂‖)) := by
                  dsimp [q]; ring
              _ ≤ ‖u₁ - u₂‖ / (‖(t : ℂ) - u₁‖ * ‖(t : ℂ) - u₂‖) := by gcongr
          have hrpow := Real.rpow_le_rpow (by positivity) hbase hα0.le
          rwa [Real.mul_rpow (by positivity) hq_nonneg] at hrpow
        have hint_lb := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          hRHS_rpow_int hpt
        rw [hIcc_int] at hint_lb
        exact (mul_le_mul_of_nonneg_left hint_lb (Real.rpow_nonneg hlam.le (-α))).trans hRHS_ge
      have hq_rpow : q ≤ (1 / (2 * R₀)) ^ (1 - α) * q ^ α := by
        rcases eq_or_lt_of_le hq_nonneg with hq0 | hq_pos
        · rw [← hq0, Real.zero_rpow hα0.ne', mul_zero]
        · calc q = q ^ ((1 - α) + α) := by ring_nf; exact (Real.rpow_one q).symm
            _ = q ^ (1 - α) * q ^ α := Real.rpow_add hq_pos _ _
            _ ≤ (1 / (2 * R₀)) ^ (1 - α) * q ^ α := by gcongr
      have hLHS_q : 2 * R₀ * ((16 / 9 : ℝ) * B * lam⁻¹ * q) ≤
          Ξ₂ * (lam ^ (-α) * (2 * R₀ * ((16 / 25 : ℝ) ^ α * q ^ α))) := by
        have hlam_pow : lam ^ (α - 1) * lam ^ (-α) = lam⁻¹ := by
          rw [← Real.rpow_add hlam, show α - 1 + -α = -1 by ring, Real.rpow_neg_one]
        have h25_pow : (25 / 16 : ℝ) ^ α * (16 / 25 : ℝ) ^ α = 1 := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]; norm_num
        calc 2 * R₀ * ((16 / 9 : ℝ) * B * lam⁻¹ * q)
            ≤ 2 * R₀ * ((16 / 9 : ℝ) * B * lam⁻¹ * ((1 / (2 * R₀)) ^ (1 - α) * q ^ α)) := by
              gcongr
          _ = Ξ₂ * (lam ^ (-α) * (2 * R₀ * ((16 / 25 : ℝ) ^ α * q ^ α))) := by
              dsimp [Ξ₂]; rw [← hlam_pow]
              calc 2 * R₀ * ((16 / 9 : ℝ) * B * (lam ^ (α - 1) * lam ^ (-α)) *
                    ((1 / (2 * R₀)) ^ (1 - α) * q ^ α))
                  = (16 / 9 : ℝ) * B * lam ^ (α - 1) * (1 / (2 * R₀)) ^ (1 - α) *
                      ((25 / 16 : ℝ) ^ α * (16 / 25 : ℝ) ^ α) *
                      (lam ^ (-α) * (2 * R₀ * q ^ α)) := by rw [h25_pow, mul_one]; ring
                _ = ((16 / 9 : ℝ) * B * lam ^ (α - 1) * (1 / (2 * R₀)) ^ (1 - α) *
                      (25 / 16 : ℝ) ^ α) *
                      (lam ^ (-α) * (2 * R₀ * ((16 / 25 : ℝ) ^ α * q ^ α))) := by ring
      rw [hLHS_eq]
      exact hLHS_le.trans (hLHS_q.trans (mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _))
        hRHS_lb (by positivity) hΞ.le))
    · have hsep : (‖u₁‖ ≤ 4 * R₀ ∧ 10 * R₀ < ‖u₂‖) ∨ (‖u₂‖ ≤ 4 * R₀ ∧ 10 * R₀ < ‖u₁‖) := by
        simp only [not_and_or, not_le, not_lt] at hcase1 hcase2
        rcases hcase1 with h1 | h2 <;> rcases hcase2 with h3 | h4
        · exfalso; linarith
        · exact Or.inr ⟨h4, h1⟩
        · exact Or.inl ⟨h3, h2⟩
        · exfalso; linarith
      have hRHS_lb : 2 * R₀ * (6 / (55 * lam * R₀)) ^ α ≤
          ∫ t : ℝ, ‖((lam : ℂ) * (t : ℂ) + a)⁻¹ - ((lam : ℂ) * (t : ℂ) + b)⁻¹‖ ^ α *
            smoothBump R₀ t := by
        rcases hsep with ⟨h1_le, h2_gt⟩ | ⟨h2_le, h1_gt⟩
        · exact (resolventDiff_case3_lb hlam hα0.le hR₀ hu₁ hu₂ h1_le h2_gt).trans hRHS_ge
        · have hsym : ∫ t in (-R₀)..R₀, ‖((t : ℂ) - u₂)⁻¹ - ((t : ℂ) - u₁)⁻¹‖ ^ α =
              ∫ t in (-R₀)..R₀, ‖((t : ℂ) - u₁)⁻¹ - ((t : ℂ) - u₂)⁻¹‖ ^ α :=
            intervalIntegral.integral_congr fun t _ => by rw [norm_sub_rev]
          have h := resolventDiff_case3_lb hlam hα0.le hR₀ hu₂ hu₁ h2_le h1_gt
          rw [hsym] at h; exact h.trans hRHS_ge
      have hLHS_le : ‖cauchySmoothIntegral g lam a - cauchySmoothIntegral g lam b‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith [hbound_M a ha, hbound_M b hb])
      have hΞ₃_eq : Ξ₃ * (2 * R₀ * (6 / (55 * lam * R₀)) ^ α) = 2 * M := by
        dsimp [Ξ₃]; exact div_mul_cancel₀ _ (by positivity)
      rw [hLHS_eq]
      exact hLHS_le.trans (hΞ₃_eq.symm.trans_le (mul_le_mul
        (le_trans (le_max_right _ _) (le_max_right _ _)) hRHS_lb (by positivity) hΞ.le))

end FractionalBound

end Papers.arxiv_2204_08660
