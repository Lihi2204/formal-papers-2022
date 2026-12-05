module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Lang, Hamilton Wan, Nancy Xu,
   "Distributions of hook lengths divisible by two or three", arXiv:2207.06486,
   https://arxiv.org/abs/2207.06486, DOI: https://doi.org/10.1016/j.jnt.2022.11.016. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Papers.arxiv_2207_06486.Defs

import PaperLib.NumberTheory.QSeries.EtaAsymptotics
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Major-Arc Saddle-Point Asymptotics for Hook-Divisibility Polynomials

This module establishes the Cauchy contour representation, Dedekind-eta modular decomposition,
and Gaussian major-arc error estimate for $P_t(n, \exp(\alpha / \sqrt{n}))$ for all integers
$t \ge 1$ and $\alpha \in i\mathbb{R}$ (`α.re = 0`), supporting the full saddle-point asymptotic
in `Papers.arxiv_2207_06486.SaddlePoint`.

## Main declarations

- `hookDivPolyAsymptoticMain`: main saddle-point asymptotic term for
  $P_t(n, \exp(\alpha / \sqrt{n}))$, with `hookDivPolyAsymptoticMain_def`,
  `hookDivPolyAsymptoticMain_apply`, `hookDivPolyAsymptoticMain_zero_alpha`,
  `hookDivPolyAsymptoticMain_ratio_zero_alpha`, `norm_hookDivPolyAsymptoticMain`, and
  `hookDivPolyAsymptoticMain_ne_zero`.
- `saddleRadius`, `majorCutoff`, `shiftedSaddleZ`, `quotientSaddleZ`, `saddleIntegrand`:
  saddle-point parameters, shifted contour coordinates, and Cauchy integrand.
- `eval_hookDivPoly_eq_shifted_integral`, `hookDivGenFun_eq_qPochhammerInf`,
  `norm_hookDivGenFun_zero_le`, `continuous_saddleIntegrand`, `rpow_neg_le_of_exp_bound`:
  Cauchy integral extraction, $q$-Pochhammer factorization, and exponential-to-power bounds.
- `major_arc_integral_sub_main_bound`: $O_\alpha(n^{-1/7})$ major-arc Gaussian approximation on
  $[-n^{-5/7}, n^{-5/7}]$.

## Source correspondence

Source file: `hooklengthdistributionsv2.tex`
(`arXiv:2207.06486v2`):
- `\label{prop:formula_P(n, x)}` (lines 601–624): `hookDivPolyAsymptoticMain`,
  `hookDivPolyAsymptoticMain_zero_alpha`, `eval_hookDivPoly_eq_shifted_integral`,
  `major_arc_integral_sub_main_bound`.
-/

public section

open Filter MeasureTheory
open scoped BigOperators Real Topology

namespace Papers.arxiv_2207_06486

/-! ### Main saddle-point asymptotic term and exact algebraic specializations -/

/-- Main saddle-point asymptotic term for $P_t(n, \exp(\alpha / \sqrt{n}))$. -/
noncomputable def hookDivPolyAsymptoticMain (t : ℕ) (α : ℂ) (n : ℕ) : ℂ :=
  (((2 : ℝ) ^ ((7 : ℝ) / 4) * (3 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) : ℝ) : ℂ)⁻¹ *
    ((1 / (Real.sqrt 6 : ℂ) + α / ((Real.pi : ℂ) * (t : ℂ))) ^ ((1 : ℂ) / 2)) *
    (((Real.pi : ℂ) * (t : ℂ) /
      ((Real.pi : ℂ) * (t : ℂ) + α * (Real.sqrt 6 : ℂ))) ^ ((t : ℂ) / 2)) *
    Complex.exp ((Real.pi : ℂ) * (Real.sqrt (n : ℝ) : ℂ) *
      ((Real.sqrt (2 / 3 : ℝ) : ℂ) + α / ((Real.pi : ℂ) * (t : ℂ))))

/-- Definitional equality for `hookDivPolyAsymptoticMain`. -/
theorem hookDivPolyAsymptoticMain_def :
    hookDivPolyAsymptoticMain = fun (t : ℕ) (α : ℂ) (n : ℕ) ↦
      (((2 : ℝ) ^ ((7 : ℝ) / 4) * (3 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) : ℝ) : ℂ)⁻¹ *
        ((1 / (Real.sqrt 6 : ℂ) + α / ((Real.pi : ℂ) * (t : ℂ))) ^ ((1 : ℂ) / 2)) *
        (((Real.pi : ℂ) * (t : ℂ) /
          ((Real.pi : ℂ) * (t : ℂ) + α * (Real.sqrt 6 : ℂ))) ^ ((t : ℂ) / 2)) *
        Complex.exp ((Real.pi : ℂ) * (Real.sqrt (n : ℝ) : ℂ) *
          ((Real.sqrt (2 / 3 : ℝ) : ℂ) + α / ((Real.pi : ℂ) * (t : ℂ)))) := by rfl

/-- Evaluation lemma for `hookDivPolyAsymptoticMain`. -/
@[simp, grind =] theorem hookDivPolyAsymptoticMain_apply (t : ℕ) (α : ℂ) (n : ℕ) :
    hookDivPolyAsymptoticMain t α n =
      (((2 : ℝ) ^ ((7 : ℝ) / 4) * (3 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) : ℝ) : ℂ)⁻¹ *
        ((1 / (Real.sqrt 6 : ℂ) + α / ((Real.pi : ℂ) * (t : ℂ))) ^ ((1 : ℂ) / 2)) *
        (((Real.pi : ℂ) * (t : ℂ) /
          ((Real.pi : ℂ) * (t : ℂ) + α * (Real.sqrt 6 : ℂ))) ^ ((t : ℂ) / 2)) *
        Complex.exp ((Real.pi : ℂ) * (Real.sqrt (n : ℝ) : ℂ) *
          ((Real.sqrt (2 / 3 : ℝ) : ℂ) + α / ((Real.pi : ℂ) * (t : ℂ)))) := by rfl

private lemma rpow_two_seven_four_mul_sqrt_sqrt_six :
    (2 : ℝ) ^ ((7 : ℝ) / 4) * (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.sqrt 6) =
      4 * Real.sqrt 3 := by
  refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)).mp ?_
  rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_mul_natCast (by norm_num),
    ← Real.rpow_mul_natCast (by norm_num)]
  have hsq6 : Real.sqrt (Real.sqrt 6) ^ 4 = 6 := by
    rw [show Real.sqrt (Real.sqrt 6) ^ 4 = (Real.sqrt (Real.sqrt 6) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (Real.sqrt_nonneg 6), Real.sq_sqrt (by norm_num)]
  have hsq3 : Real.sqrt 3 ^ 4 = 9 := by
    rw [show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by norm_num)]; norm_num
  rw [hsq6, hsq3]; norm_num

/-- At $\alpha = 0$, `hookDivPolyAsymptoticMain t 0 n` reduces to the Hardy–Ramanujan main term
$\frac{\exp(\pi \sqrt{2n / 3})}{4 \sqrt{3}\, n}$. -/
theorem hookDivPolyAsymptoticMain_zero_alpha (t n : ℕ) :
    hookDivPolyAsymptoticMain t 0 n =
      ((Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) /
        (4 * Real.sqrt 3 * (n : ℝ)) : ℝ) : ℂ) := by
  rw [hookDivPolyAsymptoticMain_apply, zero_div, add_zero, zero_mul, add_zero, add_zero]
  have hmid : (((Real.pi : ℂ) * (t : ℂ) / ((Real.pi : ℂ) * (t : ℂ))) ^ ((t : ℂ) / 2)) = 1 := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · rw [div_self (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        (Nat.cast_ne_zero.mpr ht.ne')), Complex.one_cpow]
  have hsqrt : ((1 / (Real.sqrt 6 : ℂ)) ^ ((1 : ℂ) / 2)) =
      (((Real.sqrt (Real.sqrt 6))⁻¹ : ℝ) : ℂ) := by
    rw [show (1 / (Real.sqrt 6 : ℂ)) = ((1 / Real.sqrt 6 : ℝ) : ℂ) by push_cast; rfl,
      show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity),
      ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
  have hexp : Complex.exp ((Real.pi : ℂ) * (Real.sqrt (n : ℝ) : ℂ) * (Real.sqrt (2 / 3 : ℝ) : ℂ)) =
      ((Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    congr 2; rw [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg n)]; ring_nf
  rw [hmid, mul_one, hsqrt, hexp, ← rpow_two_seven_four_mul_sqrt_sqrt_six]
  push_cast; ring

private lemma re_eq_of_re_zero {α : ℂ} (hα : α.re = 0) : α = Complex.I * (α.im : ℂ) := by
  apply Complex.ext <;> simp [hα]

private lemma re_one_add_mul_div_eq_one {t : ℕ} (_ht : 1 ≤ t) {α : ℂ} (hα : α.re = 0) :
    (1 + α * (Real.sqrt 6 : ℂ) / ((Real.pi : ℂ) * (t : ℂ))).re = 1 := by
  rw [re_eq_of_re_zero hα,
    show Complex.I * (α.im : ℂ) * (Real.sqrt 6 : ℂ) / ((Real.pi : ℂ) * (t : ℂ)) =
      Complex.I * ((α.im * Real.sqrt 6 / (Real.pi * (t : ℝ)) : ℝ) : ℂ) by push_cast; ring,
    Complex.add_re, Complex.one_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero]

/-- Exact ratio between `hookDivPolyAsymptoticMain t α n` and its $\alpha = 0$ specialization
multiplied by $\exp(\alpha \sqrt{n} / t)$. -/
theorem hookDivPolyAsymptoticMain_ratio_zero_alpha {t : ℕ} (ht : 1 ≤ t) {n : ℕ}
    (hn : 1 ≤ n) {α : ℂ} (hα : α.re = 0) :
    hookDivPolyAsymptoticMain t α n /
        (hookDivPolyAsymptoticMain t 0 n *
          Complex.exp (α * (Real.sqrt (n : ℝ) : ℂ) / (t : ℂ))) =
      (1 + α * (Real.sqrt 6 : ℂ) / ((Real.pi : ℂ) * (t : ℂ))) ^ (-(((t : ℂ) - 1) / 2)) := by
  set w : ℂ := 1 + α * (Real.sqrt 6 : ℂ) / ((Real.pi : ℂ) * (t : ℂ))
  have hw_re : 0 < w.re := by rw [re_one_add_mul_div_eq_one ht hα]; exact one_pos
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have hw_arg : w.arg ≠ Real.pi := fun h ↦ by
    linarith [(abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re))).2, Real.pi_pos]
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht0 : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs6 : (Real.sqrt 6 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hc0_pos : (0 : ℝ) < (2 : ℝ) ^ ((7 : ℝ) / 4) * (3 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hc0 : (((2 : ℝ) ^ ((7 : ℝ) / 4) * (3 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hc0_pos.ne'
  have hw1 : 1 / (Real.sqrt 6 : ℂ) + α / ((Real.pi : ℂ) * (t : ℂ)) =
      ((1 / Real.sqrt 6 : ℝ) : ℂ) * w := by
    dsimp only [w]; push_cast; field_simp [hs6, hpi0, ht0]
  have hw2 : (Real.pi : ℂ) * (t : ℂ) / ((Real.pi : ℂ) * (t : ℂ) + α * (Real.sqrt 6 : ℂ)) =
      w⁻¹ := by
    dsimp only [w]
    rw [show 1 + α * (Real.sqrt 6 : ℂ) / ((Real.pi : ℂ) * (t : ℂ)) =
        ((Real.pi : ℂ) * (t : ℂ) + α * (Real.sqrt 6 : ℂ)) / ((Real.pi : ℂ) * (t : ℂ)) by
      field_simp [hpi0, ht0], inv_div]
  have hs_base : (((1 / Real.sqrt 6 : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨h, -⟩; simp at h
  have hexp_split : Complex.exp ((Real.pi : ℂ) * (Real.sqrt (n : ℝ) : ℂ) *
        ((Real.sqrt (2 / 3 : ℝ) : ℂ) + α / ((Real.pi : ℂ) * (t : ℂ)))) =
      Complex.exp ((Real.pi : ℂ) * (Real.sqrt (n : ℝ) : ℂ) * (Real.sqrt (2 / 3 : ℝ) : ℂ)) *
        Complex.exp (α * (Real.sqrt (n : ℝ) : ℂ) / (t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; field_simp [hpi0, ht0]
  rw [hookDivPolyAsymptoticMain_apply, hookDivPolyAsymptoticMain_apply, zero_div, add_zero,
    zero_mul, add_zero, add_zero, div_self (mul_ne_zero hpi0 ht0), Complex.one_cpow, mul_one,
    hw1, TauCeti.ofReal_mul_cpow (by positivity), hw2, Complex.inv_cpow w _ hw_arg,
    ← Complex.cpow_neg, hexp_split,
    show ((1 / (Real.sqrt 6 : ℂ)) ^ ((1 : ℂ) / 2)) =
      (((1 / Real.sqrt 6 : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) by push_cast; rfl]
  have hexp0 := Complex.exp_ne_zero ((Real.pi : ℂ) * (Real.sqrt (n : ℝ) : ℂ) *
    (Real.sqrt (2 / 3 : ℝ) : ℂ))
  have hexp1 := Complex.exp_ne_zero (α * (Real.sqrt (n : ℝ) : ℂ) / (t : ℂ))
  calc _ = w ^ ((1 : ℂ) / 2) * w ^ (-((t : ℂ) / 2)) := by
        field_simp [hc0, hs_base, hexp0, hexp1]
    _ = w ^ (-(((t : ℂ) - 1) / 2)) := by
        rw [← Complex.cpow_add _ _ hw_ne]; congr 1; ring

/-- $n$-independent prefactor $C(t, \alpha)$ in `hookDivPolyAsymptoticMain`. -/
noncomputable def mainPrefactorConst (t : ℕ) (α : ℂ) : ℂ :=
  (((2 : ℝ) ^ ((7 : ℝ) / 4) * (3 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ)⁻¹ *
    ((1 / (Real.sqrt 6 : ℂ) + α / ((Real.pi : ℂ) * (t : ℂ))) ^ ((1 : ℂ) / 2)) *
    (((Real.pi : ℂ) * (t : ℂ) /
      ((Real.pi : ℂ) * (t : ℂ) + α * (Real.sqrt 6 : ℂ))) ^ ((t : ℂ) / 2))

/-- Definitional equality for `mainPrefactorConst`. -/
theorem mainPrefactorConst_def :
    mainPrefactorConst = fun (t : ℕ) (α : ℂ) ↦
      (((2 : ℝ) ^ ((7 : ℝ) / 4) * (3 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ)⁻¹ *
        ((1 / (Real.sqrt 6 : ℂ) + α / ((Real.pi : ℂ) * (t : ℂ))) ^ ((1 : ℂ) / 2)) *
        (((Real.pi : ℂ) * (t : ℂ) /
          ((Real.pi : ℂ) * (t : ℂ) + α * (Real.sqrt 6 : ℂ))) ^ ((t : ℂ) / 2)) := by rfl

/-- Nonvanishing of `mainPrefactorConst t α` for $1 \le t$ and $\mathrm{Re}\,\alpha = 0$. -/
theorem mainPrefactorConst_ne_zero {t : ℕ} (ht : 1 ≤ t) {α : ℂ} (hα : α.re = 0) :
    mainPrefactorConst t α ≠ 0 := by
  dsimp only [mainPrefactorConst]
  have h1 : (((2 : ℝ) ^ ((7 : ℝ) / 4) * (3 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  have hre2 : 0 < (1 / (Real.sqrt 6 : ℂ) + α / ((Real.pi : ℂ) * (t : ℂ))).re := by
    rw [re_eq_of_re_zero hα,
      show 1 / (Real.sqrt 6 : ℂ) + Complex.I * (α.im : ℂ) / ((Real.pi : ℂ) * (t : ℂ)) =
        ((1 / Real.sqrt 6 : ℝ) : ℂ) +
          Complex.I * ((α.im / (Real.pi * (t : ℝ)) : ℝ) : ℂ) by push_cast; ring,
      Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero]
    positivity
  have h2 : ((1 / (Real.sqrt 6 : ℂ) + α / ((Real.pi : ℂ) * (t : ℂ))) ^ ((1 : ℂ) / 2)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨hz, -⟩; rw [hz] at hre2; simp at hre2
  have h3 : (((Real.pi : ℂ) * (t : ℂ) /
      ((Real.pi : ℂ) * (t : ℂ) + α * (Real.sqrt 6 : ℂ))) ^ ((t : ℂ) / 2)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨hz, -⟩
    have hpi0 : (Real.pi : ℂ) * (t : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (Nat.cast_ne_zero.mpr (by omega))
    have hden : (Real.pi : ℂ) * (t : ℂ) + α * (Real.sqrt 6 : ℂ) ≠ 0 := by
      intro hd
      have hre := re_one_add_mul_div_eq_one ht hα
      rw [show 1 + α * (Real.sqrt 6 : ℂ) / ((Real.pi : ℂ) * (t : ℂ)) =
          ((Real.pi : ℂ) * (t : ℂ) + α * (Real.sqrt 6 : ℂ)) / ((Real.pi : ℂ) * (t : ℂ)) by
        rw [← div_self hpi0, add_div], hd, zero_div, Complex.zero_re] at hre
      norm_num at hre
    exact div_ne_zero hpi0 hden hz
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

/-- Exact norm formula $\lVert \mathrm{hookDivPolyAsymptoticMain}(t, \alpha, n) \rVert =
\lVert C(t, \alpha) \rVert\, n^{-1} \exp(\pi \sqrt{2n / 3})$ for $1 \le t$ and
$\mathrm{Re}\,\alpha = 0$. -/
theorem norm_hookDivPolyAsymptoticMain {t : ℕ} (_ht : 1 ≤ t) {α : ℂ} (hα : α.re = 0)
    (n : ℕ) :
    ‖hookDivPolyAsymptoticMain t α n‖ =
      ‖mainPrefactorConst t α‖ * (n : ℝ)⁻¹ *
        Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by
  have hsplit : hookDivPolyAsymptoticMain t α n =
      mainPrefactorConst t α * (((n : ℝ)⁻¹ : ℝ) : ℂ) *
        Complex.exp ((Real.pi : ℂ) * (Real.sqrt (n : ℝ) : ℂ) *
          ((Real.sqrt (2 / 3 : ℝ) : ℂ) + α / ((Real.pi : ℂ) * (t : ℂ)))) := by
    rw [hookDivPolyAsymptoticMain_apply]; dsimp only [mainPrefactorConst]; push_cast; ring
  have hre : ((Real.pi : ℂ) * (Real.sqrt (n : ℝ) : ℂ) *
      ((Real.sqrt (2 / 3 : ℝ) : ℂ) + α / ((Real.pi : ℂ) * (t : ℂ)))).re =
      Real.pi * Real.sqrt (2 * (n : ℝ) / 3) := by
    rw [re_eq_of_re_zero hα,
      show (Real.pi : ℂ) * (Real.sqrt (n : ℝ) : ℂ) *
          ((Real.sqrt (2 / 3 : ℝ) : ℂ) + Complex.I * (α.im : ℂ) / ((Real.pi : ℂ) * (t : ℂ))) =
        ((Real.pi * (Real.sqrt (n : ℝ) * Real.sqrt (2 / 3 : ℝ)) : ℝ) : ℂ) +
          Complex.I * ((Real.pi * Real.sqrt (n : ℝ) * α.im /
            (Real.pi * (t : ℝ)) : ℝ) : ℂ) by push_cast; ring,
      Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero,
      ← Real.sqrt_mul (Nat.cast_nonneg n)]
    congr 2; ring
  rw [hsplit, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.norm_exp, hre]

/-- Nonvanishing of `hookDivPolyAsymptoticMain t α n` for $1 \le t$, $1 \le n$, and
$\mathrm{Re}\,\alpha = 0$. -/
theorem hookDivPolyAsymptoticMain_ne_zero {t : ℕ} (ht : 1 ≤ t) {n : ℕ} (hn : 1 ≤ n)
    {α : ℂ} (hα : α.re = 0) : hookDivPolyAsymptoticMain t α n ≠ 0 := by
  rw [← norm_pos_iff, norm_hookDivPolyAsymptoticMain ht hα n]
  have h1 : 0 < ‖mainPrefactorConst t α‖ := norm_pos_iff.mpr (mainPrefactorConst_ne_zero ht hα)
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

/-! ### Step 1: Cauchy Fourier inversion, periodic contour shift, and product factorization -/

private lemma intervalIntegral_cexp_I_int_mul (k : ℤ) :
    (∫ τ in -Real.pi..Real.pi, Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ))) =
      if k = 0 then 2 * (Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [sub_neg_eq_add, two_mul]
  · simp only [hk, ↓reduceIte]
    have hc : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun τ ↦ Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) / (Complex.I * (k : ℂ))
    have hderiv : ∀ τ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ))) τ := fun τ _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (k : ℂ) * (x : ℂ))
          (Complex.I * (k : ℂ)) τ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul (Complex.I * (k : ℂ))
      simpa [F, mul_div_cancel_right₀ _ hc] using h1.cexp.div_const (Complex.I * (k : ℂ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    dsimp only [F]
    rw [show Complex.I * (k : ℂ) * (Real.pi : ℂ) =
        Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]

private lemma norm_eval_hookDivPoly_le_card {t m : ℕ} {x : ℂ} (hx : ‖x‖ = 1) :
    ‖Polynomial.eval x (Nat.Partition.hookDivPoly ℂ t m)‖ ≤ (Fintype.card m.Partition : ℝ) := by
  rw [Nat.Partition.eval_hookDivPoly]
  exact (norm_sum_le _ _).trans (by simp [norm_pow, hx])

/-- Shifted Cauchy contour integral representation for `Polynomial.eval x (hookDivPoly ℂ t n)` at
radius $e^{-\rho}$ with $\rho > 0$, $\lVert x \rVert = 1$, and shift $\tau_0 \in \mathbb{R}$. -/
theorem eval_hookDivPoly_eq_shifted_integral {t : ℕ} (ht : 1 ≤ t) (n : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) {x : ℂ} (hx : ‖x‖ = 1) (τ₀ : ℝ) :
    Polynomial.eval x (Nat.Partition.hookDivPoly ℂ t n) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ u in -Real.pi..Real.pi,
          Complex.exp ((n : ℂ) * ((ρ : ℂ) + Complex.I * ((τ₀ + u : ℝ) : ℂ))) *
            hookDivGenFun t x
              (Complex.exp (-((ρ : ℂ) + Complex.I * ((τ₀ + u : ℝ) : ℂ)))) := by
  let z : ℝ → ℂ := fun τ ↦ (ρ : ℂ) + Complex.I * (τ : ℂ)
  let g : ℝ → ℂ := fun τ ↦ Complex.exp ((n : ℂ) * z τ) * hookDivGenFun t x (Complex.exp (-z τ))
  have hq : ∀ τ : ℝ, ‖Complex.exp (-z τ)‖ < 1 := fun τ ↦ by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]; simp [z, hρ]
  have hxq : ∀ τ : ℝ, ‖x * (Complex.exp (-z τ)) ^ t‖ < 1 := fun τ ↦ by
    rw [norm_mul, hx, one_mul, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (hq τ) (by omega)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun τ ↦ by
    have hz1 : Complex.exp (-z (τ + 2 * Real.pi)) = Complex.exp (-z τ) := by
      rw [show -z (τ + 2 * Real.pi) = -z τ + ((-1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        dsimp only [z]; push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hz2 : Complex.exp ((n : ℂ) * z (τ + 2 * Real.pi)) = Complex.exp ((n : ℂ) * z τ) := by
      rw [show (n : ℂ) * z (τ + 2 * Real.pi) =
          (n : ℂ) * z τ + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        dsimp only [z]; push_cast; ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    dsimp only [g]; rw [hz1, hz2]
  have hshift : (∫ u in -Real.pi..Real.pi, g (τ₀ + u)) = ∫ τ in -Real.pi..Real.pi, g τ := by
    rw [intervalIntegral.integral_comp_add_left g τ₀, show τ₀ + -Real.pi = τ₀ - Real.pi by ring,
      show τ₀ + Real.pi = τ₀ - Real.pi + 2 * Real.pi by ring,
      hg_per.intervalIntegral_add_eq (τ₀ - Real.pi) (-Real.pi)]
    congr 1; ring
  change _ = (1 / (2 * (Real.pi : ℂ))) * ∫ u in -Real.pi..Real.pi, g (τ₀ + u)
  rw [hshift]
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  let F : ℕ → ℝ → ℂ := fun m τ ↦
    Polynomial.eval x (Nat.Partition.hookDivPoly ℂ t m) * (Complex.exp (-z τ)) ^ m *
      Complex.exp ((n : ℂ) * z τ)
  have hg_eq : ∀ τ : ℝ, g τ = ∑' m : ℕ, F m τ := fun τ ↦ by
    dsimp only [g, F]
    rw [hookDivGenFun_eq_tsum_eval_hookDivPoly ht (hq τ) (hxq τ), ← tsum_mul_left]
    exact tsum_congr fun m ↦ by ring
  have hF_norm : ∀ m τ, ‖F m τ‖ =
      Real.exp ((n : ℝ) * ρ) *
        (‖Polynomial.eval x (Nat.Partition.hookDivPoly ℂ t m)‖ * Real.exp (-ρ) ^ m) := fun m τ ↦ by
    dsimp only [F, z]; rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp, Complex.norm_exp]
    have h1 : (-((ρ : ℂ) + Complex.I * (τ : ℂ))).re = -ρ := by simp
    have h2 : ((n : ℂ) * ((ρ : ℂ) + Complex.I * (τ : ℂ))).re = (n : ℝ) * ρ := by
      rw [show (n : ℂ) * ((ρ : ℂ) + Complex.I * (τ : ℂ)) =
          (((n : ℝ) * ρ : ℝ) : ℂ) + Complex.I * (((n : ℝ) * τ : ℝ) : ℂ) by push_cast; ring]; simp
    rw [h1, h2]; ring
  have hF_sum : Summable (fun m : ℕ ↦ ∫ τ, ‖F m τ‖ ∂μ) := by
    have hdom := (Combinatorics.summable_real_weightedPartitionCount_mul_pow
      Combinatorics.hasPolyWeightGrowth_const_one (q := Real.exp (-ρ)) (by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith)).mul_left
      (2 * Real.pi * Real.exp ((n : ℝ) * ρ))
    refine hdom.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hvol : μ.real Set.univ = 2 * Real.pi := by
      dsimp only [μ]
      rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring
    simp_rw [hF_norm m]; rw [integral_const, smul_eq_mul, hvol,
      Combinatorics.weightedPartitionCount_const_one]
    have hle1 : ‖Polynomial.eval x (Nat.Partition.hookDivPoly ℂ t m)‖ * Real.exp (-ρ) ^ m ≤
        (Fintype.card m.Partition : ℝ) * Real.exp (-ρ) ^ m :=
      mul_le_mul_of_nonneg_right (norm_eval_hookDivPoly_le_card (m := m) hx) (by positivity)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle1 (by positivity))
      (by positivity)).trans_eq (by ring)
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm
    (fun m ↦ (by fun_prop : Continuous (F m)).integrableOn_Ioc) hF_sum
  have hterm : ∀ m : ℕ, (∫ τ, F m τ ∂μ) =
      if m = n then 2 * (Real.pi : ℂ) * Polynomial.eval x (Nat.Partition.hookDivPoly ℂ t n)
      else 0 := fun m ↦ by
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hrew : ∀ τ : ℝ, F m τ =
        (Polynomial.eval x (Nat.Partition.hookDivPoly ℂ t m) *
          Complex.exp (((n : ℂ) - (m : ℂ)) * (ρ : ℂ))) *
          Complex.exp (Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (τ : ℂ)) := fun τ ↦ by
      dsimp only [F, z]
      rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral_cexp_I_int_mul]
    by_cases hmn : m = n
    · subst hmn; simp only [↓reduceIte, sub_self, zero_mul, Complex.exp_zero, mul_one]; ring
    · have hk : ((n : ℤ) - (m : ℤ)) ≠ 0 := by omega
      simp [hmn, hk]
  have hint_g : (∫ τ in -Real.pi..Real.pi, g τ) =
      2 * (Real.pi : ℂ) * Polynomial.eval x (Nat.Partition.hookDivPoly ℂ t n) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    simp_rw [hg_eq]
    rw [← htsum_int, tsum_eq_single n (fun m hmn ↦ by rw [hterm m, ite_eq_right hmn]),
      hterm n, ite_eq_left rfl]
  rw [hint_g]; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Infinite product identity $(q; q)_\infty = \prod_{n = 0}^\infty (1 - q^{n + 1})$ for
$\lVert q \rVert < 1$. -/
theorem qPochhammerInf_self_eq_tprod_succ {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q = ∏' n : ℕ, (1 - q ^ (n + 1)) := by
  rw [TauCeti.qPochhammerInf_def, tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - q ^ (n + 1))
    (by simpa [pow_succ] using TauCeti.multipliable_one_sub_pow_mul hq q)]
  simp only [zero_add, pow_one]; exact congrArg ((1 - q) * ·) (tprod_congr fun n ↦ by ring)

/-- `HasProd` factorization for $(q; q)_\infty = \prod_{k = 0}^\infty (1 - q^{k + 1})$ when
$\lVert q \rVert < 1$. -/
theorem hasProd_one_sub_pow_succ {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ 1 - q ^ (k + 1)) (TauCeti.qPochhammerInf q q) := by
  have hm : Multipliable (fun k : ℕ ↦ 1 - q ^ (k + 1)) :=
    multipliable_one_sub_of_summable (by
      simpa [norm_pow, pow_succ] using
        (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right ‖q‖)
  exact qPochhammerInf_self_eq_tprod_succ hq ▸ hm.hasProd

/-- Factorization of `hookDivGenFun t x q` in terms of `TauCeti.qPochhammerInf` for $1 \le t$,
$\lVert q \rVert < 1$, and $\lVert x q^t \rVert < 1$. -/
theorem hookDivGenFun_eq_qPochhammerInf {t : ℕ} (ht : 1 ≤ t) {x q : ℂ} (hq : ‖q‖ < 1)
    (hxq : ‖x * q ^ t‖ < 1) :
    hookDivGenFun t x q =
      (TauCeti.qPochhammerInf q q)⁻¹ * (TauCeti.qPochhammerInf (q ^ t) (q ^ t)) ^ t *
        ((TauCeti.qPochhammerInf (x * q ^ t) (x * q ^ t))⁻¹) ^ t := by
  have hqt : ‖q ^ t‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hprod := ((hasProd_one_sub_pow_succ hq).inv₀
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)).mul
    ((hasProd_one_sub_pow_succ hqt).pow t) |>.mul
    (((hasProd_one_sub_pow_succ hxq).inv₀
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hxq hxq)).pow t)
  rw [hookDivGenFun_apply, ← hprod.tprod_eq]
  refine tprod_congr fun k ↦ ?_; rw [← pow_mul, inv_pow, div_eq_mul_inv, mul_inv]; ring

/-- Nonnegative-coefficient majorant $\lVert G_t(0; q) \rVert \le G_t(0; \lVert q \rVert)$ via
`numPCorePartitions` for $1 \le t$ and $\lVert q \rVert < 1$. -/
theorem norm_hookDivGenFun_zero_le {t : ℕ} (ht : 1 ≤ t) {q : ℂ} (hq : ‖q‖ < 1) :
    ‖hookDivGenFun t 0 q‖ ≤
      (TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹ *
        (TauCeti.qPochhammerInf (‖q‖ ^ t) (‖q‖ ^ t)) ^ t := by
  have hqR : |‖q‖| < 1 := by simpa using hq
  have hqC : ‖(‖q‖ : ℂ)‖ < 1 := by simpa using hq
  have hqt : |‖q‖ ^ t| < 1 := by
    rw [abs_of_nonneg (by positivity)]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have htsum_q := hookDivGenFun_eq_tsum_eval_hookDivPoly ht hq (x := 0) (by simp)
  have htsum_r := hookDivGenFun_eq_tsum_eval_hookDivPoly ht hqC (x := 0) (by simp)
  have heval0 : ∀ k : ℕ, Polynomial.eval (0 : ℂ) (Nat.Partition.hookDivPoly ℂ t k) =
      (Nat.Partition.numPCorePartitions t k : ℂ) := fun k ↦ by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Nat.Partition.coeff_hookDivPoly,
      Nat.Partition.numPartitionsWithHookDivCount_zero_mid]
  simp_rw [heval0] at htsum_q htsum_r
  have hsum_r : Summable (fun k : ℕ ↦ (Nat.Partition.numPCorePartitions t k : ℝ) * ‖q‖ ^ k) := by
    refine (Combinatorics.summable_real_weightedPartitionCount_mul_pow
      Combinatorics.hasPolyWeightGrowth_const_one hqR).of_nonneg_of_le
      (fun _ ↦ by positivity) fun k ↦ ?_
    rw [Combinatorics.weightedPartitionCount_const_one, Nat.Partition.numPCorePartitions_def]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_filter_le (Finset.univ : Finset k.Partition) _) (by positivity)
  have hle : ‖hookDivGenFun t 0 q‖ ≤
      ∑' k : ℕ, (Nat.Partition.numPCorePartitions t k : ℝ) * ‖q‖ ^ k := by
    rw [htsum_q]
    refine (norm_tsum_le_tsum_norm (hsum_r.congr fun k ↦ by
      rw [norm_mul, Complex.norm_natCast, norm_pow])).trans_eq (tsum_congr fun k ↦ by
        rw [norm_mul, Complex.norm_natCast, norm_pow])
  have hr_eq : ((∑' k : ℕ, (Nat.Partition.numPCorePartitions t k : ℝ) * ‖q‖ ^ k : ℝ) : ℂ) =
      hookDivGenFun t 0 (‖q‖ : ℂ) := by
    rw [htsum_r, Complex.ofReal_tsum]; exact tsum_congr fun k ↦ by push_cast; rfl
  have hr_prod : hookDivGenFun t 0 (‖q‖ : ℂ) =
      (((TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹ *
        (TauCeti.qPochhammerInf (‖q‖ ^ t) (‖q‖ ^ t)) ^ t : ℝ) : ℂ) := by
    rw [hookDivGenFun_eq_qPochhammerInf ht hqC (by simp), zero_mul,
      TauCeti.qPochhammerInf_zero_left, inv_one, one_pow, mul_one, ← Complex.ofReal_pow,
      ← QSeries.qPochhammerInf_ofReal _ hqR, ← QSeries.qPochhammerInf_ofReal _ hqt]
    push_cast; rfl
  exact hle.trans_eq (Complex.ofReal_injective (hr_eq.trans hr_prod))

/-! ### Step 2 & Step 3: Exact Dedekind-eta decomposition and Gaussian major-arc estimate -/

/-- Saddle-point radius $\rho_n = \pi / \sqrt{6n}$. -/
noncomputable def saddleRadius (n : ℕ) : ℝ :=
  Real.pi / Real.sqrt (6 * (n : ℝ))

/-- Definitional equality for `saddleRadius`. -/
theorem saddleRadius_def : saddleRadius = fun n : ℕ ↦ Real.pi / Real.sqrt (6 * (n : ℝ)) := by rfl

private noncomputable def saddleCurvature (n : ℕ) : ℝ :=
  Real.pi ^ 2 / (6 * saddleRadius n ^ 3)

/-- Major-arc cutoff $u_0(n) = n^{-5/7}$. -/
noncomputable def majorCutoff (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-(5 / 7 : ℝ))

/-- Definitional equality for `majorCutoff`. -/
theorem majorCutoff_def : majorCutoff = fun n : ℕ ↦ (n : ℝ) ^ (-(5 / 7 : ℝ)) := by rfl

/-- Shifted saddle-point contour coordinate $z(u) = \rho_n + i(\mathrm{Im}\,\alpha / (t\sqrt{n}) +
u)$. -/
noncomputable def shiftedSaddleZ (t : ℕ) (α : ℂ) (n : ℕ) (u : ℝ) : ℂ :=
  (saddleRadius n : ℂ) + Complex.I * ((α.im / ((t : ℝ) * Real.sqrt (n : ℝ)) + u : ℝ) : ℂ)

/-- Definitional equality for `shiftedSaddleZ`. -/
theorem shiftedSaddleZ_def :
    shiftedSaddleZ = fun (t : ℕ) (α : ℂ) (n : ℕ) (u : ℝ) ↦
      (saddleRadius n : ℂ) +
        Complex.I * ((α.im / ((t : ℝ) * Real.sqrt (n : ℝ)) + u : ℝ) : ℂ) := by rfl

/-- Shifted quotient coordinate $Z(u) = t(\rho_n + i u)$ appearing in $x_n q^t = e^{-Z(u)}$. -/
noncomputable def quotientSaddleZ (t : ℕ) (n : ℕ) (u : ℝ) : ℂ :=
  (t : ℂ) * ((saddleRadius n : ℂ) + Complex.I * (u : ℂ))

/-- Definitional equality for `quotientSaddleZ`. -/
theorem quotientSaddleZ_def :
    quotientSaddleZ = fun (t n : ℕ) (u : ℝ) ↦
      (t : ℂ) * ((saddleRadius n : ℂ) + Complex.I * (u : ℂ)) := by rfl

private noncomputable def dualQPoch (w : ℂ) : ℂ :=
  TauCeti.qPochhammerInf (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w))
    (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w))

/-- Cauchy contour integrand $e^{n z(u)} G_t(e^{\alpha/\sqrt{n}}; e^{-z(u)})$ on $[-\pi, \pi]$. -/
noncomputable def saddleIntegrand (t : ℕ) (α : ℂ) (n : ℕ) (u : ℝ) : ℂ :=
  Complex.exp ((n : ℂ) * shiftedSaddleZ t α n u) *
    hookDivGenFun t (Complex.exp (α / (Real.sqrt (n : ℝ) : ℂ)))
      (Complex.exp (-shiftedSaddleZ t α n u))

/-- Definitional equality for `saddleIntegrand`. -/
theorem saddleIntegrand_def :
    saddleIntegrand = fun (t : ℕ) (α : ℂ) (n : ℕ) (u : ℝ) ↦
      Complex.exp ((n : ℂ) * shiftedSaddleZ t α n u) *
        hookDivGenFun t (Complex.exp (α / (Real.sqrt (n : ℝ) : ℂ)))
          (Complex.exp (-shiftedSaddleZ t α n u)) := by rfl

/-- Strict positivity of `saddleRadius n` for $1 \le n$. -/
theorem saddleRadius_pos {n : ℕ} (hn : 1 ≤ n) : 0 < saddleRadius n := by
  dsimp only [saddleRadius]
  have : (0 : ℝ) < n := by exact_mod_cast hn
  exact div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))

private lemma saddleCurvature_pos {n : ℕ} (hn : 1 ≤ n) : 0 < saddleCurvature n := by
  dsimp only [saddleCurvature]; have := saddleRadius_pos hn; positivity

/-- Strict positivity of `majorCutoff n` for $1 \le n$. -/
theorem majorCutoff_pos {n : ℕ} (hn : 1 ≤ n) : 0 < majorCutoff n := by
  dsimp only [majorCutoff]
  exact Real.rpow_pos_of_pos (by exact_mod_cast hn) _

/-- Square identity $\rho_n^2 = \pi^2 / (6n)$ for $1 \le n$. -/
theorem saddleRadius_sq {n : ℕ} (hn : 1 ≤ n) :
    saddleRadius n ^ 2 = Real.pi ^ 2 / (6 * (n : ℝ)) := by
  dsimp only [saddleRadius]; rw [div_pow, Real.sq_sqrt (by positivity)]

/-- Reciprocal saddle relation $\pi^2 / (6 \rho_n^2) = n$ for $1 \le n$. -/
theorem pi_sq_div_six_saddleRadius_sq {n : ℕ} (hn : 1 ≤ n) :
    Real.pi ^ 2 / (6 * saddleRadius n ^ 2) = (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [saddleRadius_sq hn]; field_simp [Real.pi_pos.ne', hn0]

/-- Real part $\mathrm{Re}(\mathrm{shiftedSaddleZ}\;t\;\alpha\;n\;u) = \rho_n$. -/
theorem re_shiftedSaddleZ (t : ℕ) (α : ℂ) (n : ℕ) (u : ℝ) :
    (shiftedSaddleZ t α n u).re = saddleRadius n := by
  dsimp only [shiftedSaddleZ]
  rw [Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero]

/-- Imaginary part $\mathrm{Im}(\mathrm{shiftedSaddleZ}\;t\;\alpha\;n\;u) = \mathrm{Im}\,\alpha /
(t \sqrt{n}) + u$. -/
theorem im_shiftedSaddleZ (t : ℕ) (α : ℂ) (n : ℕ) (u : ℝ) :
    (shiftedSaddleZ t α n u).im = α.im / ((t : ℝ) * Real.sqrt (n : ℝ)) + u := by
  dsimp only [shiftedSaddleZ]
  rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.I_mul_im, Complex.ofReal_re]

/-- Real part $\mathrm{Re}(\mathrm{quotientSaddleZ}\;t\;n\;u) = t \rho_n$. -/
theorem re_quotientSaddleZ (t n : ℕ) (u : ℝ) :
    (quotientSaddleZ t n u).re = (t : ℝ) * saddleRadius n := by
  rw [quotientSaddleZ, show (t : ℂ) = ((t : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  simp

/-- Unit-modulus property $\lVert \exp(\alpha / \sqrt{n}) \rVert = 1$ for $\mathrm{Re}\,\alpha = 0$.
-/
theorem norm_exp_div_sqrt_eq_one {α : ℂ} (hα : α.re = 0) (n : ℕ) :
    ‖Complex.exp (α / (Real.sqrt (n : ℝ) : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, re_eq_of_re_zero hα,
    show Complex.I * (α.im : ℂ) / (Real.sqrt (n : ℝ) : ℂ) =
      Complex.I * ((α.im / Real.sqrt (n : ℝ) : ℝ) : ℂ) by push_cast; ring]
  simp

/-- Cancellation of the imaginary shift in the $t$-quotient argument:
$\exp(\alpha / \sqrt{n})\, \exp(-z(u))^t = \exp(-Z(u))$. -/
theorem exp_alpha_mul_exp_neg_shiftedSaddleZ_pow {t : ℕ} (ht : 1 ≤ t) {α : ℂ}
    (hα : α.re = 0) (n : ℕ) (u : ℝ) :
    Complex.exp (α / (Real.sqrt (n : ℝ) : ℂ)) *
        (Complex.exp (-shiftedSaddleZ t α n u)) ^ t =
      Complex.exp (-quotientSaddleZ t n u) := by
  have htC : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  dsimp only [shiftedSaddleZ, quotientSaddleZ]
  nth_rw 1 [re_eq_of_re_zero hα]
  push_cast; field_simp [htC]; ring

private lemma cpow_nat_pow_eq {w s : ℂ} (hw : w ≠ 0) (t : ℕ) :
    (w ^ s) ^ t = w ^ ((t : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul]
  congr 1; ring

private lemma qPochhammerInf_cexp_neg_eq {z : ℂ} (hz : 0 < z.re) :
    TauCeti.qPochhammerInf (Complex.exp (-z)) (Complex.exp (-z)) =
      ((z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2))⁻¹ *
        Complex.exp (-((Real.pi : ℂ) ^ 2 / (6 * z) - z / 24)) *
        dualQPoch z := by
  rw [← inv_inv (TauCeti.qPochhammerInf (Complex.exp (-z)) (Complex.exp (-z))),
    QSeries.inv_qPochhammerInf_cexp_neg_eq hz]
  dsimp only [dualQPoch]
  rw [mul_inv, mul_inv, ← Complex.exp_neg, inv_inv]

private noncomputable def mainIntegrandConst (t : ℕ) (α : ℂ) (n : ℕ) : ℂ :=
  (shiftedSaddleZ t α n 0 / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2) *
    (((((t : ℂ) * shiftedSaddleZ t α n 0 / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2))⁻¹) ^ t) *
    (((quotientSaddleZ t n 0 / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2)) ^ t) *
    Complex.exp ((Real.pi : ℂ) * (Real.sqrt (n : ℝ) : ℂ) *
      ((Real.sqrt (2 / 3 : ℝ) : ℂ) + α / ((Real.pi : ℂ) * (t : ℂ))))

private lemma one_div_two_pi_mul_mainIntegrandConst_mul_gaussian {t : ℕ} (ht : 1 ≤ t)
    {n : ℕ} (hn : 1 ≤ n) {α : ℂ} (hα : α.re = 0) :
    (1 / (2 * (Real.pi : ℂ))) * mainIntegrandConst t α n *
        ((Real.sqrt (Real.pi / saddleCurvature n) : ℝ) : ℂ) =
      hookDivPolyAsymptoticMain t α n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht0 : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsn0 : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hs60 : (Real.sqrt 6 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hα_eq : α = Complex.I * (α.im : ℂ) := re_eq_of_re_zero hα
  have hz0_eq : shiftedSaddleZ t α n 0 / (2 * (Real.pi : ℂ)) =
      ((1 / (2 * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        (1 / (Real.sqrt 6 : ℂ) + α / ((Real.pi : ℂ) * (t : ℂ))) := by
    dsimp only [shiftedSaddleZ, saddleRadius]
    conv_rhs => rw [hα_eq]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    push_cast; field_simp [hpi0, ht0, hsn0, hs60]; ring
  have hfac1 : (shiftedSaddleZ t α n 0 / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2) =
      (((Real.sqrt (2 * Real.sqrt (n : ℝ)))⁻¹ : ℝ) : ℂ) *
        (1 / (Real.sqrt 6 : ℂ) + α / ((Real.pi : ℂ) * (t : ℂ))) ^ ((1 : ℂ) / 2) := by
    rw [hz0_eq, TauCeti.ofReal_mul_cpow (by positivity),
      show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
  set W : ℂ := (Real.pi : ℂ) * (t : ℂ) / ((Real.pi : ℂ) * (t : ℂ) + α * (Real.sqrt 6 : ℂ))
  have hWinv_eq : W⁻¹ = 1 + α * (Real.sqrt 6 : ℂ) / ((Real.pi : ℂ) * (t : ℂ)) := by
    dsimp only [W]; rw [inv_div, add_div, div_self (mul_ne_zero hpi0 ht0)]
  have hWinv_re : 0 < (W⁻¹).re := by rw [hWinv_eq, re_one_add_mul_div_eq_one ht hα]; exact one_pos
  have hW_re : 0 < W.re := by
    rw [← inv_inv W, Complex.inv_re]
    exact div_pos hWinv_re (Complex.normSq_pos.mpr fun h ↦ by rw [h] at hWinv_re; simp at hWinv_re)
  have hW_ne : W ≠ 0 := fun h ↦ by rw [h] at hW_re; simp at hW_re
  have hW_arg : W.arg ≠ Real.pi := fun h ↦ by
    linarith [(abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hW_re))).2, Real.pi_pos]
  have hZ0_real : quotientSaddleZ t n 0 / (2 * (Real.pi : ℂ)) =
      (((t : ℝ) * saddleRadius n / (2 * Real.pi) : ℝ) : ℂ) := by
    dsimp only [quotientSaddleZ]; push_cast; ring
  have htz0_eq : (t : ℂ) * shiftedSaddleZ t α n 0 / (2 * (Real.pi : ℂ)) =
      (((t : ℝ) * saddleRadius n / (2 * Real.pi) : ℝ) : ℂ) * W⁻¹ := by
    rw [hWinv_eq]; dsimp only [shiftedSaddleZ, saddleRadius]
    conv_rhs => rw [hα_eq]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    push_cast; field_simp [hpi0, ht0, hsn0, hs60]; ring
  have hZ0_base_ne :
      ((((t : ℝ) * saddleRadius n / (2 * Real.pi) : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨h, -⟩
    have hρ_pos := saddleRadius_pos hn
    exact (by positivity : (0 : ℝ) < (t : ℝ) * saddleRadius n / (2 * Real.pi)).ne'
      (Complex.ofReal_injective h)
  have hfac23 :
      (((((t : ℂ) * shiftedSaddleZ t α n 0 / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2))⁻¹) ^ t) *
        (((quotientSaddleZ t n 0 / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2)) ^ t) =
      W ^ ((t : ℂ) / 2) := by
    rw [htz0_eq, hZ0_real, TauCeti.ofReal_mul_cpow (by have := saddleRadius_pos hn; positivity),
      mul_inv, mul_pow, Complex.inv_cpow W _ hW_arg, inv_inv, mul_right_comm, ← mul_pow,
      inv_mul_cancel₀ hZ0_base_ne, one_pow, one_mul, cpow_nat_pow_eq hW_ne t]
    congr 1; ring
  have hscalar : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (((Real.sqrt (2 * Real.sqrt (n : ℝ)))⁻¹ : ℝ) : ℂ) *
      ((Real.sqrt (Real.pi / saddleCurvature n) : ℝ) : ℂ) =
      (((2 : ℝ) ^ ((7 : ℝ) / 4) * (3 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) : ℝ) : ℂ)⁻¹ := by
    exact_mod_cast show (1 / (2 * Real.pi)) * (Real.sqrt (2 * Real.sqrt (n : ℝ)))⁻¹ *
        Real.sqrt (Real.pi / saddleCurvature n) =
        ((2 : ℝ) ^ ((7 : ℝ) / 4) * (3 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ))⁻¹ by
      have hcurv : Real.pi / saddleCurvature n =
          Real.pi ^ 2 / ((n : ℝ) * Real.sqrt (6 * (n : ℝ))) := by
        dsimp only [saddleCurvature, saddleRadius]
        have h6n : 0 < 6 * (n : ℝ) := by positivity
        field_simp [Real.pi_pos.ne', h6n.ne', (Real.sqrt_pos.mpr h6n).ne']
        rw [Real.sq_sqrt h6n.le]
      rw [hcurv, Real.sqrt_div (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le,
        show (1 / (2 * Real.pi)) * (Real.sqrt (2 * Real.sqrt (n : ℝ)))⁻¹ *
            (Real.pi / Real.sqrt ((n : ℝ) * Real.sqrt (6 * (n : ℝ)))) =
          (2 * Real.sqrt (2 * Real.sqrt (n : ℝ) * ((n : ℝ) * Real.sqrt (6 * (n : ℝ)))))⁻¹ by
          rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.sqrt (n : ℝ))]
          field_simp [Real.pi_pos.ne']]
      congr 1
      refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)).mp ?_
      have hinside : 2 * Real.sqrt (n : ℝ) * ((n : ℝ) * Real.sqrt (6 * (n : ℝ))) =
          2 * Real.sqrt 6 * (n : ℝ) ^ 2 := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
        calc 2 * Real.sqrt (n : ℝ) * ((n : ℝ) * (Real.sqrt 6 * Real.sqrt (n : ℝ)))
            = 2 * Real.sqrt 6 * (n : ℝ) * (Real.sqrt (n : ℝ) ^ 2) := by ring
          _ = 2 * Real.sqrt 6 * (n : ℝ) * (n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]
          _ = 2 * Real.sqrt 6 * (n : ℝ) ^ 2 := by ring
      rw [hinside, mul_pow, mul_pow, mul_pow, ← Real.rpow_mul_natCast (by norm_num),
        ← Real.rpow_mul_natCast (by norm_num),
        show Real.sqrt (2 * Real.sqrt 6 * (n : ℝ) ^ 2) ^ 4 =
          (Real.sqrt (2 * Real.sqrt 6 * (n : ℝ) ^ 2) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num; ring
  dsimp only [mainIntegrandConst]
  rw [hookDivPolyAsymptoticMain_apply, hfac1,
    mul_assoc (_ * _ ^ ((1 : ℂ) / 2)) (_ ^ t) (_ ^ t), hfac23, ← hscalar]
  push_cast; ring

private noncomputable def majorPerturbation (t : ℕ) (α : ℂ) (n : ℕ) (u : ℝ) : ℂ :=
  (1 + Complex.I * (u : ℂ) / shiftedSaddleZ t α n 0) ^ (-(((t : ℂ) - 1) / 2)) *
    (1 + Complex.I * (u : ℂ) / (saddleRadius n : ℂ)) ^ ((t : ℂ) / 2) *
    Complex.exp (Complex.I * (Real.pi : ℂ) ^ 2 * (u : ℂ) ^ 3 /
        (6 * (saddleRadius n : ℂ) ^ 3 * ((saddleRadius n : ℂ) + Complex.I * (u : ℂ))) -
      shiftedSaddleZ t α n u / 24 + (t : ℂ) * α / (24 * (Real.sqrt (n : ℝ) : ℂ))) *
    ((dualQPoch (shiftedSaddleZ t α n u))⁻¹ *
      (dualQPoch ((t : ℂ) * shiftedSaddleZ t α n u)) ^ t *
      ((dualQPoch (quotientSaddleZ t n u))⁻¹) ^ t)

private lemma saddleIntegrand_eq_mainIntegrandConst_mul {t : ℕ} (ht : 1 ≤ t) {n : ℕ}
    (hn : 1 ≤ n) {α : ℂ} (hα : α.re = 0) {u : ℝ} (hu : |u| ≤ saddleRadius n / 2) :
    saddleIntegrand t α n u =
      mainIntegrandConst t α n * ((Real.exp (-saddleCurvature n * u ^ 2) : ℝ) : ℂ) *
        majorPerturbation t α n u := by
  let ρ := saddleRadius n; let z := shiftedSaddleZ t α n u; let z₀ := shiftedSaddleZ t α n 0
  let Z := quotientSaddleZ t n u; let Z₀ := quotientSaddleZ t n 0
  have hρ_pos : 0 < ρ := saddleRadius_pos hn
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have ht0 : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz_re : 0 < z.re := by rw [re_shiftedSaddleZ]; exact hρ_pos
  have hz0_re : 0 < z₀.re := by rw [re_shiftedSaddleZ]; exact hρ_pos
  have hz0_ne : z₀ ≠ 0 := fun h ↦ by rw [h] at hz0_re; simp at hz0_re
  have htz_re : 0 < ((t : ℂ) * z).re := by
    rw [show (t : ℂ) = ((t : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, re_shiftedSaddleZ]
    positivity
  have hZ_re : 0 < Z.re := by rw [re_quotientSaddleZ]; positivity
  have hq : ‖Complex.exp (-z)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff, Complex.neg_re, re_shiftedSaddleZ]; linarith
  have hxq_eq := exp_alpha_mul_exp_neg_shiftedSaddleZ_pow ht hα n u
  have hxq : ‖Complex.exp (α / (Real.sqrt (n : ℝ) : ℂ)) * (Complex.exp (-z)) ^ t‖ < 1 := by
    rw [hxq_eq, Complex.norm_exp, Real.exp_lt_one_iff, Complex.neg_re, re_quotientSaddleZ]
    exact neg_neg_of_pos (by positivity)
  have hqt_eq : (Complex.exp (-z)) ^ t = Complex.exp (-((t : ℂ) * z)) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  dsimp only [saddleIntegrand]
  rw [hookDivGenFun_eq_qPochhammerInf ht hq hxq, hxq_eq, hqt_eq,
    QSeries.inv_qPochhammerInf_cexp_neg_eq hz_re, qPochhammerInf_cexp_neg_eq htz_re,
    QSeries.inv_qPochhammerInf_cexp_neg_eq hZ_re]
  have hw1_norm : ‖Complex.I * (u : ℂ) / z₀‖ ≤ 1 / 2 := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (div_le_div_of_nonneg_left (abs_nonneg u) hρ_pos
      ((re_shiftedSaddleZ t α n 0).symm.trans_le (Complex.re_le_norm z₀))).trans
      ((div_le_iff₀ hρ_pos).mpr (by dsimp only [ρ]; linarith))
  have hw1_re : 0 < (1 + Complex.I * (u : ℂ) / z₀).re := by
    have := (abs_le.mp ((Complex.abs_re_le_norm _).trans hw1_norm)).1
    rw [Complex.add_re, Complex.one_re]; linarith
  have hw1_ne : 1 + Complex.I * (u : ℂ) / z₀ ≠ 0 := fun h ↦ by rw [h] at hw1_re; simp at hw1_re
  have hw2_re : 0 < (1 + Complex.I * (u : ℂ) / (ρ : ℂ)).re := by
    rw [show Complex.I * (u : ℂ) / (ρ : ℂ) = Complex.I * ((u / ρ : ℝ) : ℂ) by push_cast; ring]
    simp
  have hw2_ne : 1 + Complex.I * (u : ℂ) / (ρ : ℂ) ≠ 0 := fun h ↦ by
    rw [h] at hw2_re; simp at hw2_re
  have hz_shift : z = z₀ * (1 + Complex.I * (u : ℂ) / z₀) := by
    have hadd : z = z₀ + Complex.I * (u : ℂ) := by
      dsimp only [z, z₀, shiftedSaddleZ]; push_cast; ring
    rw [hadd]; field_simp [hz0_ne]
  have hZ_shift : Z = Z₀ * (1 + Complex.I * (u : ℂ) / (ρ : ℂ)) := by
    have hsr : (saddleRadius n : ℂ) ≠ 0 := hρ_ne
    dsimp only [Z, Z₀, ρ, quotientSaddleZ]; push_cast; field_simp [hsr]; ring
  have hz0_div_re : 0 < (z₀ / (2 * (Real.pi : ℂ))).re := by
    rw [show z₀ / (2 * (Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) * z₀ by push_cast; ring,
      Complex.re_ofReal_mul]; positivity
  have htz0_div_re : 0 < ((t : ℂ) * z₀ / (2 * (Real.pi : ℂ))).re := by
    rw [show (t : ℂ) * z₀ / (2 * (Real.pi : ℂ)) =
        (((t : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * z₀ by push_cast; ring,
      Complex.re_ofReal_mul]; positivity
  have hZ0_div_re : 0 < (Z₀ / (2 * (Real.pi : ℂ))).re := by
    rw [show Z₀ / (2 * (Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) * Z₀ by push_cast; ring,
      Complex.re_ofReal_mul, re_quotientSaddleZ]; positivity
  have hp1 : (z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2) =
      (z₀ / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2) *
        (1 + Complex.I * (u : ℂ) / z₀) ^ ((1 : ℂ) / 2) := by
    rw [show z / (2 * (Real.pi : ℂ)) = (z₀ / (2 * (Real.pi : ℂ))) *
      (1 + Complex.I * (u : ℂ) / z₀) by rw [hz_shift]; ring]
    exact TauCeti.mul_cpow_of_re_pos hz0_div_re hw1_re _
  have hp2 : (((((t : ℂ) * z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2))⁻¹) ^ t) =
      (((((t : ℂ) * z₀ / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2))⁻¹) ^ t) *
        (1 + Complex.I * (u : ℂ) / z₀) ^ (-((t : ℂ) / 2)) := by
    rw [show (t : ℂ) * z / (2 * (Real.pi : ℂ)) =
          ((t : ℂ) * z₀ / (2 * (Real.pi : ℂ))) * (1 + Complex.I * (u : ℂ) / z₀) by
        rw [hz_shift]; ring,
      TauCeti.mul_cpow_of_re_pos htz0_div_re hw1_re, mul_inv, mul_pow,
      ← Complex.cpow_neg (1 + Complex.I * (u : ℂ) / z₀), cpow_nat_pow_eq hw1_ne]
    congr 2; ring
  have hp3 : (((Z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2)) ^ t) =
      (((Z₀ / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2)) ^ t) *
        (1 + Complex.I * (u : ℂ) / (ρ : ℂ)) ^ ((t : ℂ) / 2) := by
    rw [show Z / (2 * (Real.pi : ℂ)) =
        (Z₀ / (2 * (Real.pi : ℂ))) * (1 + Complex.I * (u : ℂ) / (ρ : ℂ)) by rw [hZ_shift]; ring,
      TauCeti.mul_cpow_of_re_pos hZ0_div_re hw2_re, mul_pow, cpow_nat_pow_eq hw2_ne]
    congr 2; ring
  have hp12 : (1 + Complex.I * (u : ℂ) / z₀) ^ ((1 : ℂ) / 2) *
      (1 + Complex.I * (u : ℂ) / z₀) ^ (-((t : ℂ) / 2)) =
      (1 + Complex.I * (u : ℂ) / z₀) ^ (-(((t : ℂ) - 1) / 2)) := by
    rw [← Complex.cpow_add _ _ hw1_ne]; congr 1; ring
  have hz_ne : z ≠ 0 := fun h ↦ by rw [h] at hz_re; simp at hz_re
  have hru_ne : (ρ : ℂ) + Complex.I * (u : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp [hρ_pos.ne'] at this
  have hα_eq : α = Complex.I * (α.im : ℂ) := re_eq_of_re_zero hα
  have hexp_eq : Complex.exp ((n : ℂ) * z) * Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * z) - z / 24) *
      (Complex.exp (-((Real.pi : ℂ) ^ 2 / (6 * ((t : ℂ) * z)) - (t : ℂ) * z / 24))) ^ t *
      (Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * Z) - Z / 24)) ^ t =
      Complex.exp ((Real.pi : ℂ) * (Real.sqrt (n : ℝ) : ℂ) *
        ((Real.sqrt (2 / 3 : ℝ) : ℂ) + α / ((Real.pi : ℂ) * (t : ℂ)))) *
      ((Real.exp (-saddleCurvature n * u ^ 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (Real.pi : ℂ) ^ 2 * (u : ℂ) ^ 3 /
          (6 * (ρ : ℂ) ^ 3 * ((ρ : ℂ) + Complex.I * (u : ℂ))) -
        z / 24 + (t : ℂ) * α / (24 * (Real.sqrt (n : ℝ) : ℂ))) := by
    rw [Complex.ofReal_exp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    simp only [← Complex.exp_add]; congr 1
    have hn_eq : (n : ℂ) = (Real.pi : ℂ) ^ 2 / (6 * (ρ : ℂ) ^ 2) := by
      exact_mod_cast (pi_sq_div_six_saddleRadius_sq hn).symm
    have h2nρ : 2 * (n : ℂ) * (ρ : ℂ) =
        (Real.pi : ℂ) * (Real.sqrt (n : ℝ) : ℂ) * (Real.sqrt (2 / 3 : ℝ) : ℂ) := by
      have hreal : 2 * (n : ℝ) * ρ = Real.pi * Real.sqrt (n : ℝ) * Real.sqrt (2 / 3 : ℝ) := by
        dsimp only [ρ, saddleRadius]; have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6),
          Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
          show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hs2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
        have hs3 : (Real.sqrt 3 : ℝ) ≠ 0 := by positivity
        have hsn : Real.sqrt (n : ℝ) ≠ 0 := by positivity
        field_simp [hs2, hs3, hsn]
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hn_pos.le]
      exact_mod_cast hreal
    have hnα : (n : ℂ) * (Complex.I * (α.im : ℂ) / ((t : ℂ) * (Real.sqrt (n : ℝ) : ℂ))) =
        (Real.pi : ℂ) * (Real.sqrt (n : ℝ) : ℂ) * (α / ((Real.pi : ℂ) * (t : ℂ))) := by
      conv_rhs => rw [hα_eq]
      have hsq : (Real.sqrt (n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
        exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n)
      have hsn0 : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
      field_simp [hpi0, ht0, hsn0]; rw [hsq]; ring
    have hz_def : z = (ρ : ℂ) + Complex.I * (α.im : ℂ) / ((t : ℂ) * (Real.sqrt (n : ℝ) : ℂ)) +
        Complex.I * (u : ℂ) := by dsimp only [z, ρ, shiftedSaddleZ]; push_cast; ring
    have htz_sub_Z : (t : ℂ) * z - Z = α / (Real.sqrt (n : ℝ) : ℂ) := by
      rw [hz_def]; conv_rhs => rw [hα_eq]
      dsimp only [Z, ρ, quotientSaddleZ]; field_simp [ht0]; ring
    have hcancel_tz : (Real.pi : ℂ) ^ 2 / (6 * z) -
        (t : ℂ) * ((Real.pi : ℂ) ^ 2 / (6 * ((t : ℂ) * z))) = 0 := by field_simp [hz_ne, ht0]; ring
    have hcancel_Z : (t : ℂ) * ((Real.pi : ℂ) ^ 2 / (6 * Z)) =
        (Real.pi : ℂ) ^ 2 / (6 * ((ρ : ℂ) + Complex.I * (u : ℂ))) := by
      dsimp only [Z, ρ, quotientSaddleZ]; field_simp [ht0, hru_ne]
    have hquad_cub : (n : ℂ) * (Complex.I * (u : ℂ)) +
        (Real.pi : ℂ) ^ 2 / (6 * ((ρ : ℂ) + Complex.I * (u : ℂ))) =
        (n : ℂ) * (ρ : ℂ) + ((-saddleCurvature n * u ^ 2 : ℝ) : ℂ) +
          Complex.I * (Real.pi : ℂ) ^ 2 * (u : ℂ) ^ 3 /
            (6 * (ρ : ℂ) ^ 3 * ((ρ : ℂ) + Complex.I * (u : ℂ))) := by
      have hsc : (saddleCurvature n : ℂ) = (Real.pi : ℂ) ^ 2 / (6 * (ρ : ℂ) ^ 3) := by
        dsimp only [saddleCurvature, ρ]; push_cast; rfl
      push_cast; rw [hsc, hn_eq]; field_simp [hρ_ne, hru_ne]; ring_nf; rw [Complex.I_sq]; ring
    have hnz_split : (n : ℂ) * z = (n : ℂ) * (ρ : ℂ) +
        (n : ℂ) * (Complex.I * (α.im : ℂ) / ((t : ℂ) * (Real.sqrt (n : ℝ) : ℂ))) +
        (n : ℂ) * (Complex.I * (u : ℂ)) := by rw [hz_def]; ring
    have hsplit_lin : (n : ℂ) * z + ((Real.pi : ℂ) ^ 2 / (6 * z) - z / 24) +
        (t : ℂ) * -((Real.pi : ℂ) ^ 2 / (6 * ((t : ℂ) * z)) - (t : ℂ) * z / 24) +
        (t : ℂ) * ((Real.pi : ℂ) ^ 2 / (6 * Z) - Z / 24) =
        ((n : ℂ) * (ρ : ℂ) +
          (n : ℂ) * (Complex.I * (α.im : ℂ) / ((t : ℂ) * (Real.sqrt (n : ℝ) : ℂ))) +
          ((n : ℂ) * (Complex.I * (u : ℂ)) + (t : ℂ) * ((Real.pi : ℂ) ^ 2 / (6 * Z)))) +
          ((Real.pi : ℂ) ^ 2 / (6 * z) - (t : ℂ) * ((Real.pi : ℂ) ^ 2 / (6 * ((t : ℂ) * z)))) +
          (-z / 24 + (t : ℂ) * ((t : ℂ) * z - Z) / 24) := by rw [hnz_split]; ring
    rw [hsplit_lin, hcancel_tz, hcancel_Z, hquad_cub, hnα, htz_sub_Z]
    linear_combination h2nρ
  dsimp only [mainIntegrandConst, majorPerturbation]
  change Complex.exp ((n : ℂ) * z) *
      (((z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2) *
          Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * z) - z / 24) * (dualQPoch z)⁻¹) *
        ((((t : ℂ) * z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2))⁻¹ *
          Complex.exp (-((Real.pi : ℂ) ^ 2 / (6 * ((t : ℂ) * z)) - (t : ℂ) * z / 24)) *
          dualQPoch ((t : ℂ) * z)) ^ t *
        (((Z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2) *
          Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * Z) - Z / 24) * (dualQPoch Z)⁻¹) ^ t)) = _
  rw [mul_pow, mul_pow, mul_pow, mul_pow, hp1, hp2, hp3]
  set P₁ := (z₀ / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2)
  set P₂ := ((((t : ℂ) * z₀ / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2))⁻¹) ^ t
  set P₃ := ((Z₀ / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2)) ^ t
  set Q₁ := (1 + Complex.I * (u : ℂ) / z₀) ^ ((1 : ℂ) / 2)
  set Q₂ := (1 + Complex.I * (u : ℂ) / z₀) ^ (-((t : ℂ) / 2))
  set Q₃ := (1 + Complex.I * (u : ℂ) / (ρ : ℂ)) ^ ((t : ℂ) / 2)
  set E₁ := Complex.exp ((n : ℂ) * z)
  set E₂ := Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * z) - z / 24)
  set E₃ := (Complex.exp (-((Real.pi : ℂ) ^ 2 / (6 * ((t : ℂ) * z)) - (t : ℂ) * z / 24))) ^ t
  set E₄ := (Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * Z) - Z / 24)) ^ t
  calc _ = (P₁ * P₂ * P₃) * (E₁ * E₂ * E₃ * E₄) * (Q₁ * Q₂) * Q₃ *
        ((dualQPoch z)⁻¹ * dualQPoch ((t : ℂ) * z) ^ t * (dualQPoch Z)⁻¹ ^ t) := by ring
    _ = _ := by rw [hexp_eq, hp12]; dsimp only [P₁, P₂, P₃, Q₃, z, Z, ρ]; ring

/-! #### Major-arc perturbation and Gaussian tail bounds -/

/-- Continuity of `saddleIntegrand t α n` on $\mathbb{R}$ for $1 \le t$, $1 \le n$, and
$\mathrm{Re}\,\alpha = 0$. -/
theorem continuous_saddleIntegrand {t : ℕ} (ht : 1 ≤ t) {n : ℕ} (hn : 1 ≤ n)
    {α : ℂ} (hα : α.re = 0) : Continuous (saddleIntegrand t α n) := by
  set x : ℂ := Complex.exp (α / (Real.sqrt (n : ℝ) : ℂ))
  have hx : ‖x‖ = 1 := norm_exp_div_sqrt_eq_one hα n
  have hρ_pos := saddleRadius_pos hn
  have hq : ∀ u : ℝ, ‖Complex.exp (-shiftedSaddleZ t α n u)‖ < 1 := fun u ↦ by
    rw [Complex.norm_exp, Real.exp_lt_one_iff, Complex.neg_re, re_shiftedSaddleZ]; linarith
  have hxq : ∀ u : ℝ, ‖x * (Complex.exp (-shiftedSaddleZ t α n u)) ^ t‖ < 1 := fun u ↦ by
    rw [norm_mul, hx, one_mul, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (hq u) (by omega)
  have hdom : Summable (fun m : ℕ ↦ (Fintype.card m.Partition : ℝ) *
      Real.exp (-saddleRadius n) ^ m) := by
    simpa only [Combinatorics.weightedPartitionCount_const_one] using
      Combinatorics.summable_real_weightedPartitionCount_mul_pow
        Combinatorics.hasPolyWeightGrowth_const_one (q := Real.exp (-saddleRadius n))
        (by rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith)
  have hcont_gf : Continuous (fun u : ℝ ↦
      hookDivGenFun t x (Complex.exp (-shiftedSaddleZ t α n u))) := by
    have heq : (fun u : ℝ ↦ hookDivGenFun t x (Complex.exp (-shiftedSaddleZ t α n u))) =
        fun u : ℝ ↦ ∑' m : ℕ, Polynomial.eval x (Nat.Partition.hookDivPoly ℂ t m) *
          (Complex.exp (-shiftedSaddleZ t α n u)) ^ m := by
      ext u; exact hookDivGenFun_eq_tsum_eval_hookDivPoly ht (hq u) (hxq u)
    rw [heq]
    refine continuous_tsum (fun m ↦ by dsimp only [shiftedSaddleZ]; fun_prop) hdom fun m u ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_exp, Complex.neg_re, re_shiftedSaddleZ]
    exact mul_le_mul_of_nonneg_right (norm_eval_hookDivPoly_le_card hx) (by positivity)
  have hcont_exp : Continuous (fun u : ℝ ↦ Complex.exp ((n : ℂ) * shiftedSaddleZ t α n u)) := by
    dsimp only [shiftedSaddleZ]; fun_prop
  exact hcont_exp.mul hcont_gf

private lemma norm_mul_sub_one_le_of_le_one {a b : ℂ} {ε₁ ε₂ : ℝ} (h₁ : ‖a - 1‖ ≤ ε₁)
    (hε₁ : ε₁ ≤ 1) (h₂ : ‖b - 1‖ ≤ ε₂) : ‖a * b - 1‖ ≤ ε₁ + 2 * ε₂ := by
  have ha : ‖a‖ ≤ 2 :=
    (norm_add_le (a - 1) 1).trans' (by rw [sub_add_cancel]) |>.trans (by rw [norm_one]; linarith)
  calc ‖a * b - 1‖ = ‖(a - 1) + a * (b - 1)‖ := by congr 1; ring
    _ ≤ ‖a - 1‖ + ‖a‖ * ‖b - 1‖ := (norm_add_le _ _).trans_eq (by rw [norm_mul])
    _ ≤ ε₁ + 2 * ε₂ := by nlinarith [norm_nonneg (b - 1)]

private lemma norm_mul3_sub_one_le {a b c : ℂ} {ε : ℝ} (hε : ε ≤ 1 / 4)
    (ha : ‖a - 1‖ ≤ ε) (hb : ‖b - 1‖ ≤ ε) (hc : ‖c - 1‖ ≤ ε) :
    ‖a * b * c - 1‖ ≤ 5 * ε := by
  have hab : ‖a * b - 1‖ ≤ 3 * ε :=
    (norm_mul_sub_one_le_of_le_one ha (by linarith) hb).trans_eq (by ring)
  exact (norm_mul_sub_one_le_of_le_one hab (by linarith) hc).trans_eq (by ring)

private lemma norm_mul4_sub_one_le {a b c d : ℂ} {ε : ℝ} (hε : ε ≤ 1 / 8)
    (ha : ‖a - 1‖ ≤ ε) (hb : ‖b - 1‖ ≤ ε) (hc : ‖c - 1‖ ≤ ε) (hd : ‖d - 1‖ ≤ ε) :
    ‖a * b * c * d - 1‖ ≤ 7 * ε := by
  have habc : ‖a * b * c - 1‖ ≤ 5 * ε := norm_mul3_sub_one_le (by linarith) ha hb hc
  exact (norm_mul_sub_one_le_of_le_one habc (by linarith) hd).trans_eq (by ring)

private lemma norm_pow_sub_one_le_of_mul_le {z : ℂ} {ε : ℝ} (hε : 0 ≤ ε) (hz : ‖z - 1‖ ≤ ε) :
    ∀ m : ℕ, (m : ℝ) * ε ≤ 1 / 2 → ‖z ^ m - 1‖ ≤ 2 * (m : ℝ) * ε
  | 0, _ => by simp
  | m + 1, hm => by
    push_cast at hm ⊢
    rw [pow_succ]
    exact (norm_mul_sub_one_le_of_le_one (norm_pow_sub_one_le_of_mul_le hε hz m (by nlinarith))
      (by nlinarith) hz).trans (by linarith)

private lemma norm_one_add_cpow_sub_one_le {s w : ℂ} (hw : ‖w‖ ≤ 1 / 2)
    (hsw : ‖w‖ * (‖s‖ + 1) ≤ 1 / 2) :
    ‖(1 + w) ^ s - 1‖ ≤ 3 * ‖s‖ * ‖w‖ := by
  have h1w : 1 + w ≠ 0 := fun h ↦ by
    have : ‖w‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
    linarith
  have hprod : ‖Complex.log (1 + w) * s‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (Complex.norm_log_one_add_half_le_self hw)
      (norm_nonneg s)).trans (by nlinarith [norm_nonneg w, norm_nonneg s])
  rw [Complex.cpow_def_of_ne_zero h1w]
  have hexp := Complex.norm_exp_sub_one_le hprod
  rw [norm_mul] at hexp
  exact hexp.trans (by nlinarith [norm_nonneg s, Complex.norm_log_one_add_half_le_self hw])

private lemma norm_qPochhammerInf_self_sub_one_le {q : ℂ} (hq : ‖q‖ ≤ 1 / 12) :
    ‖TauCeti.qPochhammerInf q q - 1‖ ≤ 5 * ‖q‖ ∧
      ‖(TauCeti.qPochhammerInf q q)⁻¹ - 1‖ ≤ 10 * ‖q‖ := by
  have hq1 : ‖q‖ < 1 := by linarith
  have hexp_arg : ‖q‖ * ‖q‖ / (1 - ‖q‖) ≤ ‖q‖ := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg q]
  have hexp2 : Real.exp ‖q‖ - 1 ≤ 2 * ‖q‖ := by
    have h := Complex.norm_exp_sub_one_le (x := (‖q‖ : ℂ))
      (by rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg q)]; linarith)
    rwa [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg q),
      Real.norm_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (norm_nonneg q)))] at h
  have htprod_le : ‖∏' k : ℕ, (1 - q ^ (k + 1) * q) - 1‖ ≤ 2 * ‖q‖ :=
    (TauCeti.norm_tprod_one_sub_pow_mul_sub_one_le hq1 q).trans
      ((sub_le_sub_right (Real.exp_le_exp.mpr hexp_arg) 1).trans hexp2)
  have hp : ‖TauCeti.qPochhammerInf q q - 1‖ ≤ 5 * ‖q‖ := by
    rw [TauCeti.qPochhammerInf_def]
    exact (norm_mul_sub_one_le_of_le_one
      (by rw [show (1 - q) - 1 = -q by ring, norm_neg]) (by linarith) htprod_le).trans_eq
      (by ring)
  have hp_half : 1 / 2 ≤ ‖TauCeti.qPochhammerInf q q‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - TauCeti.qPochhammerInf q q)
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at this; linarith
  have hp_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hp_half)
  refine ⟨hp, ?_⟩
  rw [show (TauCeti.qPochhammerInf q q)⁻¹ - 1 =
      (1 - TauCeti.qPochhammerInf q q) / TauCeti.qPochhammerInf q q by field_simp [hp_ne],
    norm_div, norm_sub_rev]
  exact (div_le_div₀ (by positivity) hp (by norm_num) hp_half).trans_eq (by ring)

/-- Quantitative power-decay bound $\exp(-c x^\delta) \le (M! / c^M) x^{-M\delta}$ for $c > 0$,
$x > 0$, and $M \in \mathbb{N}$. -/
theorem rpow_neg_le_of_exp_bound {c δ : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) (M : ℕ) :
    Real.exp (-c * x ^ δ) ≤ ((M.factorial : ℝ) / c ^ M) * x ^ (-(M : ℝ) * δ) := by
  have hy : 0 ≤ c * x ^ δ := mul_nonneg hc.le (Real.rpow_nonneg hx.le δ)
  have hcxd_pos : 0 < (c * x ^ δ) ^ M := pow_pos (mul_pos hc (Real.rpow_pos_of_pos hx δ)) M
  have hinv : Real.exp (-c * x ^ δ) ≤ (M.factorial : ℝ) / (c * x ^ δ) ^ M := by
    rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _)
      (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos M)) hcxd_pos), inv_div]
    exact Real.pow_div_factorial_le_exp (c * x ^ δ) hy M
  refine hinv.trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hx.le, div_mul_eq_div_div, div_eq_mul_inv,
    ← Real.rpow_neg hx.le]
  congr 2; ring

/-- Exact scaling formula `majorCutoff n / saddleRadius n = (√6 / π) * n ^ (-3/14)` for
$1 \le n$. -/
theorem majorCutoff_div_saddleRadius_eq {n : ℕ} (hn : 1 ≤ n) :
    majorCutoff n / saddleRadius n =
      (Real.sqrt 6 / Real.pi) * (n : ℝ) ^ (-(3 / 14 : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp only [majorCutoff, saddleRadius]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_eq_rpow (n : ℝ),
    div_div_eq_mul_div, mul_comm _ (Real.sqrt 6 * _), mul_assoc, mul_div_assoc,
    ← Real.rpow_add hn0]
  norm_num; ring

/-- Limit `majorCutoff n / saddleRadius n → 0` as `n → ∞`. -/
theorem tendsto_majorCutoff_div_saddleRadius :
    Tendsto (fun n : ℕ ↦ majorCutoff n / saddleRadius n) atTop (𝓝 0) := by
  refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦
    (majorCutoff_div_saddleRadius_eq hn).symm⟩) ?_
  simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 14)).comp
    tendsto_natCast_atTop_atTop).const_mul (Real.sqrt 6 / Real.pi)

private lemma norm_dualQPoch_prod_sub_one_le {t : ℕ} (ht : 1 ≤ t) {α : ℂ} :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, |u| ≤ majorCutoff n →
      ‖(dualQPoch (shiftedSaddleZ t α n u))⁻¹ *
          (dualQPoch ((t : ℂ) * shiftedSaddleZ t α n u)) ^ t *
          ((dualQPoch (quotientSaddleZ t n u))⁻¹) ^ t - 1‖ ≤
        C * (n : ℝ) ^ (-(1 / 7 : ℝ)) := by
  let Δ : ℝ := |α.im| * Real.sqrt 6 / (Real.pi * (t : ℝ)) + 1
  have hΔ_pos : 0 < Δ := by positivity
  have hΔ_ge : 1 ≤ Δ := le_add_of_nonneg_left (by positivity)
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have h1t : (1 : ℝ) ≤ t := by exact_mod_cast ht
  let c₀ : ℝ := 4 * Real.pi * Real.sqrt 6 / ((t : ℝ) ^ 2 * (1 + Δ ^ 2))
  have hc₀_pos : 0 < c₀ := by positivity
  have hlim_exp : Tendsto (fun n : ℕ ↦ Real.exp (-c₀ * (n : ℝ) ^ (1 / 2 : ℝ))) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg (neg_neg_of_pos hc₀_pos))).congr
      fun _ ↦ by simp [neg_mul]
  refine ⟨100 * (t : ℝ) * (1 / c₀), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    tendsto_majorCutoff_div_saddleRadius.eventually (gt_mem_nhds one_pos),
    hlim_exp.eventually (gt_mem_nhds (by positivity : 0 < 1 / (80 * (t : ℝ))))] with
    n hn hu_lt hexp_lt u hu
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hρ_pos := saddleRadius_pos hn
  have hu_le_ρ : |u| ≤ saddleRadius n := hu.trans ((div_lt_one hρ_pos).mp hu_lt).le
  let ε : ℝ := Real.exp (-c₀ * (n : ℝ) ^ (1 / 2 : ℝ))
  have hε_small : ε ≤ 1 / (80 * (t : ℝ)) := hexp_lt.le
  have hre_bound : ∀ w : ℂ, saddleRadius n ≤ w.re → w.re ≤ (t : ℝ) * saddleRadius n →
      |w.im| ≤ (t : ℝ) * Δ * saddleRadius n →
      ‖Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / w)‖ ≤ ε := fun w hw_re1 hw_re2 hw_im ↦ by
    have hw_pos : 0 < w.re := lt_of_lt_of_le hρ_pos hw_re1
    have hw0 : w ≠ 0 := fun h ↦ by rw [h] at hw_pos; simp at hw_pos
    have hns : Complex.normSq w ≤ (t : ℝ) ^ 2 * (1 + Δ ^ 2) * saddleRadius n ^ 2 := by
      rw [Complex.normSq_apply]
      have h1 := pow_le_pow_left₀ hw_pos.le hw_re2 2
      have h2 : w.im ^ 2 ≤ ((t : ℝ) * Δ * saddleRadius n) ^ 2 := sq_le_sq.mpr (by
        rwa [abs_of_nonneg (mul_nonneg (mul_nonneg ht_pos.le hΔ_pos.le) hρ_pos.le)])
      nlinarith
    have hre : (-4 * (Real.pi : ℂ) ^ 2 / w).re =
        -(4 * Real.pi ^ 2 * w.re / Complex.normSq w) := by
      rw [show -4 * (Real.pi : ℂ) ^ 2 / w = -(((4 * Real.pi ^ 2 : ℝ) : ℂ) * w⁻¹) by
        push_cast; ring, Complex.neg_re, Complex.re_ofReal_mul, Complex.inv_re]; ring
    have hge : c₀ * (n : ℝ) ^ (1 / 2 : ℝ) ≤ 4 * Real.pi ^ 2 * w.re / Complex.normSq w := by
      have heq : c₀ * (n : ℝ) ^ (1 / 2 : ℝ) =
          4 * Real.pi ^ 2 * saddleRadius n / ((t : ℝ) ^ 2 * (1 + Δ ^ 2) * saddleRadius n ^ 2) := by
        dsimp only [c₀, saddleRadius]
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), ← Real.sqrt_eq_rpow]
        have hs6 : Real.sqrt 6 ≠ 0 := by positivity
        have hsn : Real.sqrt (n : ℝ) ≠ 0 := by positivity
        have hd2 : 1 + Δ ^ 2 ≠ 0 := by positivity
        field_simp [Real.pi_pos.ne', ht_pos.ne', hs6, hsn, hd2]
      rw [heq]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hw_re1 (by positivity))
        (Complex.normSq_pos.mpr hw0) hns
    rw [Complex.norm_exp, hre]; exact Real.exp_le_exp.mpr (by linarith)
  have hz_im : |(shiftedSaddleZ t α n u).im| ≤ Δ * saddleRadius n := by
    rw [im_shiftedSaddleZ]
    have hγ_eq : |α.im / ((t : ℝ) * Real.sqrt (n : ℝ))| =
        (|α.im| * Real.sqrt 6 / (Real.pi * (t : ℝ))) * saddleRadius n := by
      rw [abs_div, abs_of_pos (mul_pos ht_pos (Real.sqrt_pos.mpr hn_pos))]
      dsimp only [saddleRadius]; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
      have hs6 : Real.sqrt 6 ≠ 0 := by positivity
      have hsn : Real.sqrt (n : ℝ) ≠ 0 := by positivity
      field_simp [Real.pi_pos.ne', ht_pos.ne', hs6, hsn]
    linarith [abs_add_le (α.im / ((t : ℝ) * Real.sqrt (n : ℝ))) u, hγ_eq, hu_le_ρ,
      show (|α.im| * Real.sqrt 6 / (Real.pi * (t : ℝ))) * saddleRadius n + saddleRadius n =
        Δ * saddleRadius n by dsimp only [Δ]; ring]
  have h1_le_tΔ : Δ * saddleRadius n ≤ (t : ℝ) * Δ * saddleRadius n := by
    nlinarith [mul_le_mul_of_nonneg_right h1t (mul_nonneg hΔ_pos.le hρ_pos.le)]
  have htc : (t : ℂ) = ((t : ℝ) : ℂ) := by push_cast; rfl
  have hq1_le := hre_bound (shiftedSaddleZ t α n u) (by rw [re_shiftedSaddleZ])
    (by rw [re_shiftedSaddleZ]; exact le_mul_of_one_le_left hρ_pos.le h1t) (hz_im.trans h1_le_tΔ)
  have hq2_le := hre_bound ((t : ℂ) * shiftedSaddleZ t α n u)
    (by rw [htc, Complex.re_ofReal_mul, re_shiftedSaddleZ]
        exact le_mul_of_one_le_left hρ_pos.le h1t)
    (by rw [htc, Complex.re_ofReal_mul, re_shiftedSaddleZ])
    (by rw [htc, Complex.im_ofReal_mul, abs_mul, abs_of_pos ht_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_left hz_im ht_pos.le)
  have hq3_le := hre_bound (quotientSaddleZ t n u)
    (by rw [re_quotientSaddleZ]; exact le_mul_of_one_le_left hρ_pos.le h1t)
    (by rw [re_quotientSaddleZ])
    (by have him : (quotientSaddleZ t n u).im = (t : ℝ) * u := by
          rw [quotientSaddleZ, htc, Complex.im_ofReal_mul]; simp
        rw [him, abs_mul, abs_of_pos ht_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (hu_le_ρ.trans (le_mul_of_one_le_left hρ_pos.le hΔ_ge)) ht_pos.le)
  have h12 : 1 / (80 * (t : ℝ)) ≤ (1 / 12 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let δ : ℝ := 20 * (t : ℝ) * ε
  have hδ_quarter : δ ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hε_small (show (0 : ℝ) ≤ 20 * (t : ℝ) by positivity)
    have hle : 20 * (t : ℝ) * (1 / (80 * (t : ℝ))) = 1 / 4 := by field_simp [ht_pos.ne']; ring
    dsimp only [δ]; linarith
  have hf1 : ‖(dualQPoch (shiftedSaddleZ t α n u))⁻¹ - 1‖ ≤ δ := by
    have h1 := ((norm_qPochhammerInf_self_sub_one_le (hq1_le.trans (hε_small.trans h12))).2).trans
      (mul_le_mul_of_nonneg_left hq1_le (by norm_num))
    exact h1.trans (by dsimp only [δ]; nlinarith [Real.exp_pos (-c₀ * (n : ℝ) ^ (1 / 2 : ℝ))])
  have hf2 : ‖(dualQPoch ((t : ℂ) * shiftedSaddleZ t α n u)) ^ t - 1‖ ≤ δ := by
    have hq2 := ((norm_qPochhammerInf_self_sub_one_le (hq2_le.trans (hε_small.trans h12))).1).trans
      (mul_le_mul_of_nonneg_left hq2_le (by norm_num))
    have hpow := norm_pow_sub_one_le_of_mul_le (by positivity) hq2 t
      (by dsimp only [δ] at hδ_quarter; linarith [Real.exp_nonneg (-c₀ * (n : ℝ) ^ (1 / 2 : ℝ))])
    exact hpow.trans (by dsimp only [δ]; nlinarith [Real.exp_nonneg (-c₀ * (n : ℝ) ^ (1 / 2 : ℝ))])
  have hf3 : ‖((dualQPoch (quotientSaddleZ t n u))⁻¹) ^ t - 1‖ ≤ δ := by
    have hq3 := ((norm_qPochhammerInf_self_sub_one_le (hq3_le.trans (hε_small.trans h12))).2).trans
      (mul_le_mul_of_nonneg_left hq3_le (by norm_num))
    have hpow := norm_pow_sub_one_le_of_mul_le (by positivity) hq3 t
      (by dsimp only [δ] at hδ_quarter; linarith)
    exact hpow.trans_eq (by dsimp only [δ]; ring)
  have hε_rpow : ε ≤ (1 / c₀) * (n : ℝ) ^ (-(1 / 7 : ℝ)) := by
    have h1 := rpow_neg_le_of_exp_bound (δ := (1 / 2 : ℝ)) hc₀_pos hn_pos 1
    simp only [Nat.factorial_one, Nat.cast_one, pow_one, neg_one_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)) (by positivity))
  have h5 : 5 * δ ≤ 100 * (t : ℝ) * (1 / c₀) * (n : ℝ) ^ (-(1 / 7 : ℝ)) :=
    (show 5 * δ = 100 * (t : ℝ) * ε by dsimp only [δ]; ring).trans_le
      ((mul_le_mul_of_nonneg_left hε_rpow (by positivity : 0 ≤ 100 * (t : ℝ))).trans_eq (by ring))
  exact (norm_mul3_sub_one_le hδ_quarter hf1 hf2 hf3).trans h5

private lemma norm_majorPerturbation_sub_one_le {t : ℕ} (ht : 1 ≤ t) {α : ℂ} :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, |u| ≤ majorCutoff n →
      ‖majorPerturbation t α n u - 1‖ ≤ C * (n : ℝ) ^ (-(1 / 7 : ℝ)) := by
  obtain ⟨C₄, hC₄_pos, hC₄⟩ := norm_dualQPoch_prod_sub_one_le (t := t) ht (α := α)
  let s₁ : ℂ := -(((t : ℂ) - 1) / 2)
  let s₂ : ℂ := (t : ℂ) / 2
  let K₁ : ℝ := 3 * (‖s₁‖ + ‖s₂‖ + 1) * (Real.sqrt 6 / Real.pi)
  let K₂ : ℝ := 2 * (6 / Real.pi ^ 2 + (Real.pi + |α.im| + 1 + (t : ℝ) * ‖α‖) / 24)
  let K : ℝ := K₁ + K₂ + C₄
  have hK₁_nn : 0 ≤ K₁ := by positivity
  have hK₂_nn : 0 ≤ K₂ := by positivity
  have hK_pos : 0 < K := by dsimp only [K, K₁, K₂]; positivity
  have hlim_rpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 7 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 7)).comp tendsto_natCast_atTop_atTop
  refine ⟨7 * K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hC₄,
    tendsto_majorCutoff_div_saddleRadius.eventually
      (gt_mem_nhds (by positivity : 0 < 1 / (2 * (‖s₁‖ + ‖s₂‖ + 1)))),
    hlim_rpow.eventually (gt_mem_nhds (by positivity : 0 < 1 / (8 * K)))] with
    n hn hdual hu_ratio hn_rpow u hu
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hρ_pos := saddleRadius_pos hn
  have hu0_pos := majorCutoff_pos hn
  have h1t : (1 : ℝ) ≤ t := by exact_mod_cast ht
  let r_n : ℝ := (n : ℝ) ^ (-(1 / 7 : ℝ))
  have hr_nn : 0 ≤ r_n := by positivity
  let ε : ℝ := K * r_n
  have hε_eighth : ε ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hn_rpow.le hK_pos.le
    have hle : K * (1 / (8 * K)) = 1 / 8 := by field_simp [hK_pos.ne']
    dsimp only [ε, r_n]; linarith
  have hu_div_le : |u| / saddleRadius n ≤ (Real.sqrt 6 / Real.pi) * r_n :=
    ((div_le_div_of_nonneg_right hu hρ_pos.le).trans_eq (majorCutoff_div_saddleRadius_eq hn)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
        (by positivity))
  have hu_ratio_small : |u| / saddleRadius n ≤ 1 / (2 * (‖s₁‖ + ‖s₂‖ + 1)) :=
    (div_le_div_of_nonneg_right hu hρ_pos.le).trans hu_ratio.le
  have hw1_norm : ‖Complex.I * (u : ℂ) / shiftedSaddleZ t α n 0‖ ≤ |u| / saddleRadius n := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_left (abs_nonneg u) hρ_pos
      ((re_shiftedSaddleZ t α n 0).symm.trans_le (Complex.re_le_norm _))
  have hw2_norm : ‖Complex.I * (u : ℂ) / (saddleRadius n : ℂ)‖ = |u| / saddleRadius n := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hρ_pos.le]
  have h_one_le_denom : 2 ≤ 2 * (‖s₁‖ + ‖s₂‖ + 1) := by linarith [norm_nonneg s₁, norm_nonneg s₂]
  have hK1_le : K₁ ≤ K := by dsimp only [K]; linarith [hC₄_pos]
  have hK2_le : K₂ ≤ K := by dsimp only [K]; linarith [hC₄_pos]
  have hC4_le : C₄ ≤ K := by dsimp only [K]; linarith
  have hcpow_bound : ∀ (w s : ℂ), ‖w‖ ≤ |u| / saddleRadius n → ‖s‖ ≤ ‖s₁‖ + ‖s₂‖ →
      ‖(1 + w) ^ s - 1‖ ≤ ε := fun w s hw hs ↦ by
    have h_half := hw.trans (hu_ratio_small.trans (one_div_le_one_div_of_le two_pos h_one_le_denom))
    have h_sw : ‖w‖ * (‖s‖ + 1) ≤ 1 / 2 := by
      refine (mul_le_mul_of_nonneg_right (hw.trans hu_ratio_small) (by positivity)).trans ?_
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    refine (norm_one_add_cpow_sub_one_le h_half h_sw).trans ?_
    exact ((mul_le_mul (by linarith : 3 * ‖s‖ ≤ 3 * (‖s₁‖ + ‖s₂‖ + 1)) (hw.trans hu_div_le)
      (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [K₁]; ring)).trans
      (mul_le_mul_of_nonneg_right hK1_le hr_nn)
  have hf1 : ‖(1 + Complex.I * (u : ℂ) / shiftedSaddleZ t α n 0) ^ s₁ - 1‖ ≤ ε :=
    hcpow_bound _ s₁ hw1_norm (by linarith [norm_nonneg s₂])
  have hf2 : ‖(1 + Complex.I * (u : ℂ) / (saddleRadius n : ℂ)) ^ s₂ - 1‖ ≤ ε :=
    hcpow_bound _ s₂ hw2_norm.le (by linarith [norm_nonneg s₁])
  have hcub : ‖Complex.I * (Real.pi : ℂ) ^ 2 * (u : ℂ) ^ 3 /
      (6 * (saddleRadius n : ℂ) ^ 3 * ((saddleRadius n : ℂ) + Complex.I * (u : ℂ)))‖ ≤
      (6 / Real.pi ^ 2) * r_n := by
    have h6ρ : ‖(6 : ℂ) * (saddleRadius n : ℂ) ^ 3‖ = 6 * saddleRadius n ^ 3 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]; norm_num
    rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      norm_mul, h6ρ]
    have hden : saddleRadius n ≤ ‖(saddleRadius n : ℂ) + Complex.I * (u : ℂ)‖ := by
      simpa using Complex.re_le_norm ((saddleRadius n : ℂ) + Complex.I * (u : ℂ))
    have h1 : Real.pi ^ 2 * |u| ^ 3 /
        (6 * saddleRadius n ^ 3 * ‖(saddleRadius n : ℂ) + Complex.I * (u : ℂ)‖) ≤
        Real.pi ^ 2 * majorCutoff n ^ 3 / (6 * saddleRadius n ^ 4) := by
      refine div_le_div₀ (mul_nonneg (sq_nonneg _) (pow_nonneg hu0_pos.le 3))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hu 3) (by positivity))
        (by positivity) ?_
      nlinarith [show (0 : ℝ) ≤ 6 * saddleRadius n ^ 3 by positivity]
    refine h1.trans_eq ?_
    have hρ4 : saddleRadius n ^ 4 = Real.pi ^ 4 / (36 * (n : ℝ) ^ 2) := by
      rw [show saddleRadius n ^ 4 = (saddleRadius n ^ 2) ^ 2 by ring, saddleRadius_sq hn]; ring
    dsimp only [majorCutoff, r_n]
    rw [hρ4, ← Real.rpow_mul_natCast hn_pos.le,
      show Real.pi ^ 2 * (n : ℝ) ^ (-(5 / 7 : ℝ) * (3 : ℕ)) /
          (6 * (Real.pi ^ 4 / (36 * (n : ℝ) ^ 2))) =
          (6 / Real.pi ^ 2) * ((n : ℝ) ^ (-(5 / 7 : ℝ) * (3 : ℕ)) * (n : ℝ) ^ 2) by
        field_simp [Real.pi_pos.ne']; ring,
      ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
    norm_num
  have hlin : ‖-shiftedSaddleZ t α n u / 24 + (t : ℂ) * α / (24 * (Real.sqrt (n : ℝ) : ℂ))‖ ≤
      ((Real.pi + |α.im| + 1 + (t : ℝ) * ‖α‖) / 24) * r_n := by
    have hn_half : (Real.sqrt (n : ℝ))⁻¹ ≤ r_n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hn_57 : majorCutoff n ≤ r_n := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hρ_le : saddleRadius n ≤ Real.pi * r_n := by
      dsimp only [saddleRadius]
      have h1 := div_le_div_of_nonneg_left Real.pi_pos.le (Real.sqrt_pos.mpr hn_pos)
        (Real.sqrt_le_sqrt (by linarith : (n : ℝ) ≤ 6 * (n : ℝ)))
      rw [div_eq_mul_inv] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hn_half Real.pi_pos.le)
    have hz_norm : ‖shiftedSaddleZ t α n u‖ ≤ (Real.pi + |α.im| + 1) * r_n := by
      dsimp only [shiftedSaddleZ]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
      have hdiv : |α.im / ((t : ℝ) * Real.sqrt (n : ℝ))| ≤ |α.im| * r_n := by
        rw [abs_div, abs_of_pos (mul_pos ht_pos (Real.sqrt_pos.mpr hn_pos))]
        exact (div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr hn_pos)
          (le_mul_of_one_le_left (Real.sqrt_nonneg _) h1t)).trans
          (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hn_half (abs_nonneg _))
      linarith [abs_add_le (α.im / ((t : ℝ) * Real.sqrt (n : ℝ))) u, hdiv, hu, hn_57, hρ_le]
    have hα_norm : ‖(t : ℂ) * α / (24 * (Real.sqrt (n : ℝ) : ℂ))‖ ≤
        ((t : ℝ) * ‖α‖ / 24) * r_n := by
      have h24 : ‖(24 : ℂ) * (Real.sqrt (n : ℝ) : ℂ)‖ = 24 * Real.sqrt (n : ℝ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; norm_num
      rw [norm_div, norm_mul, Complex.norm_natCast, h24,
        show (t : ℝ) * ‖α‖ / (24 * Real.sqrt (n : ℝ)) =
          ((t : ℝ) * ‖α‖ / 24) * (Real.sqrt (n : ℝ))⁻¹ by ring]
      exact mul_le_mul_of_nonneg_left hn_half (by positivity)
    have h24_z : ‖-shiftedSaddleZ t α n u / 24‖ ≤ ((Real.pi + |α.im| + 1) / 24) * r_n := by
      rw [norm_div, norm_neg, show ‖(24 : ℂ)‖ = 24 by norm_num]; linarith [hz_norm]
    exact (norm_add_le _ _).trans (by linarith [h24_z, hα_norm])
  let E_arg : ℂ := Complex.I * (Real.pi : ℂ) ^ 2 * (u : ℂ) ^ 3 /
      (6 * (saddleRadius n : ℂ) ^ 3 * ((saddleRadius n : ℂ) + Complex.I * (u : ℂ))) -
    shiftedSaddleZ t α n u / 24 + (t : ℂ) * α / (24 * (Real.sqrt (n : ℝ) : ℂ))
  have hf3 : ‖Complex.exp E_arg - 1‖ ≤ ε := by
    have h2E : 2 * ‖E_arg‖ ≤ ε := by
      rw [show E_arg = Complex.I * (Real.pi : ℂ) ^ 2 * (u : ℂ) ^ 3 /
          (6 * (saddleRadius n : ℂ) ^ 3 * ((saddleRadius n : ℂ) + Complex.I * (u : ℂ))) +
        (-shiftedSaddleZ t α n u / 24 + (t : ℂ) * α / (24 * (Real.sqrt (n : ℝ) : ℂ))) by
        dsimp only [E_arg]; ring]
      have hsum := (norm_add_le _ _).trans (add_le_add hcub hlin)
      exact (show 2 * ‖_ + _‖ ≤ K₂ * r_n by dsimp only [K₂]; linarith [hsum]).trans
        (mul_le_mul_of_nonneg_right hK2_le hr_nn)
    exact (Complex.norm_exp_sub_one_le (by linarith [hε_eighth, norm_nonneg E_arg])).trans h2E
  have hf4 : ‖(dualQPoch (shiftedSaddleZ t α n u))⁻¹ *
      (dualQPoch ((t : ℂ) * shiftedSaddleZ t α n u)) ^ t *
      ((dualQPoch (quotientSaddleZ t n u))⁻¹) ^ t - 1‖ ≤ ε :=
    (hdual u hu).trans (mul_le_mul_of_nonneg_right hC4_le hr_nn)
  exact (norm_mul4_sub_one_le hε_eighth hf1 hf2 hf3 hf4).trans_eq (by dsimp only [ε, r_n]; ring)

private lemma gaussian_tail_and_le {B u₀ : ℝ} (hB : 0 < B) (hu₀ : 0 < u₀) :
    (∫ u in -u₀..u₀, Real.exp (-B * u ^ 2)) ≤ Real.sqrt (Real.pi / B) ∧
      ‖((Real.sqrt (Real.pi / B) : ℝ) : ℂ) -
          ∫ u in -u₀..u₀, ((Real.exp (-B * u ^ 2) : ℝ) : ℂ)‖ ≤
        Real.sqrt 2 * Real.sqrt (Real.pi / B) * Real.exp (-(B / 2) * u₀ ^ 2) := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-B * u ^ 2)
  have hint_all : Integrable g volume := integrable_exp_neg_mul_sq hB
  have hint_half : Integrable (fun u : ℝ ↦ Real.exp (-(B / 2) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (half_pos hB)
  let I₁ : ℝ := ∫ u in Set.Ioc 0 u₀, g u
  let I₂ : ℝ := ∫ u in Set.Ioi u₀, g u
  have hsplit_symm : (∫ u in -u₀..u₀, g u) = 2 * I₁ := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint_all.intervalIntegrable (a := -u₀) (b := 0))
      (hint_all.intervalIntegrable (a := 0) (b := u₀))
    have hneg : (∫ u in -u₀..0, g u) = ∫ u in (0 : ℝ)..u₀, g u := by
      have hcomp := (intervalIntegral.integral_comp_neg g (a := 0) (b := u₀)).symm
      rw [neg_zero] at hcomp
      exact hcomp.trans (intervalIntegral.integral_congr fun x _ ↦ by dsimp only [g]; rw [neg_sq])
    rw [← hadj, hneg, intervalIntegral.integral_of_le hu₀.le]; dsimp only [I₁]; ring
  have hfull : Real.sqrt (Real.pi / B) = 2 * I₁ + 2 * I₂ := by
    have hunion : Set.Ioc 0 u₀ ∪ Set.Ioi u₀ = Set.Ioi (0 : ℝ) := by
      ext x; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (lt_trans hu₀),
        fun hx ↦ (le_or_gt x u₀).imp (fun hle ↦ ⟨hx, hle⟩) id⟩
    have hdisj : Disjoint (Set.Ioc 0 u₀) (Set.Ioi u₀) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    have hset := setIntegral_union hdisj measurableSet_Ioi
      (hint_all.integrableOn (s := Set.Ioc 0 u₀))
      (hint_all.integrableOn (s := Set.Ioi u₀))
    rw [hunion, integral_gaussian_Ioi B] at hset; dsimp only [I₁, I₂]; linarith
  have htail_nn : 0 ≤ I₂ := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ Real.exp_nonneg _
  have htail_le : I₂ ≤ (Real.sqrt 2 / 2) * Real.sqrt (Real.pi / B) *
      Real.exp (-(B / 2) * u₀ ^ 2) := by
    have hmono1 : I₂ ≤
        ∫ u in Set.Ioi u₀, Real.exp (-(B / 2) * u₀ ^ 2) * Real.exp (-(B / 2) * u ^ 2) := by
      refine setIntegral_mono_on hint_all.integrableOn
        (hint_half.integrableOn.const_mul _) measurableSet_Ioi fun u hu ↦ ?_
      dsimp only [g]; rw [← Real.exp_add, Real.exp_le_exp]
      have hu_sq : u₀ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hu₀.le (Set.mem_Ioi.mp hu).le 2
      nlinarith
    have hmono2 : ∫ u in Set.Ioi u₀, Real.exp (-(B / 2) * u₀ ^ 2) * Real.exp (-(B / 2) * u ^ 2) ≤
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(B / 2) * u₀ ^ 2) * Real.exp (-(B / 2) * u ^ 2) :=
      setIntegral_mono_set (hint_half.integrableOn.const_mul _)
        (Filter.Eventually.of_forall fun _ ↦ by positivity)
        (Filter.Eventually.of_forall fun _ hx ↦ lt_trans hu₀ hx)
    refine (hmono1.trans hmono2).trans_eq ?_
    rw [MeasureTheory.integral_const_mul, integral_gaussian_Ioi (B / 2),
      show Real.pi / (B / 2) = 2 * (Real.pi / B) by ring, Real.sqrt_mul (by norm_num)]; ring
  change (∫ u in -u₀..u₀, g u) ≤ Real.sqrt (Real.pi / B) ∧
    ‖((Real.sqrt (Real.pi / B) : ℝ) : ℂ) - ∫ u in -u₀..u₀, ((g u : ℝ) : ℂ)‖ ≤ _
  refine ⟨by linarith [hsplit_symm, hfull, htail_nn], ?_⟩
  rw [intervalIntegral.integral_ofReal, ← Complex.ofReal_sub, Complex.norm_real,
    show Real.sqrt (Real.pi / B) - ∫ u in -u₀..u₀, g u = 2 * I₂ by linarith,
    Real.norm_of_nonneg (by positivity)]
  linarith

/-- Major-arc error bound: for $1 \le t$ and $\mathrm{Re}\,\alpha = 0$, the major-arc integral
over $[-n^{-5/7}, n^{-5/7}]$ approximates `hookDivPolyAsymptoticMain t α n` up to
$O_\alpha(n^{-1/7} \lVert \mathrm{hookDivPolyAsymptoticMain}\; t\; \alpha\; n \rVert)$. -/
theorem major_arc_integral_sub_main_bound {t : ℕ} (ht : 1 ≤ t) {α : ℂ} (hα : α.re = 0) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ‖(1 / (2 * (Real.pi : ℂ))) *
          (∫ u in -majorCutoff n..majorCutoff n, saddleIntegrand t α n u) -
          hookDivPolyAsymptoticMain t α n‖ ≤
        C * ‖hookDivPolyAsymptoticMain t α n‖ * (n : ℝ) ^ (-(1 / 7 : ℝ)) := by
  obtain ⟨C_p, hCp_pos, hCp⟩ := norm_majorPerturbation_sub_one_le (t := t) ht (α := α)
  let c_tail : ℝ := Real.sqrt 6 / (2 * Real.pi)
  have hc_tail_pos : 0 < c_tail := by positivity
  let C_tail : ℝ := Real.sqrt 2 * ((2 : ℕ).factorial : ℝ) / c_tail ^ 2
  refine ⟨C_p + C_tail, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hCp,
    tendsto_majorCutoff_div_saddleRadius.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with n hn hpert hu_half
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hρ_pos := saddleRadius_pos hn
  have hB_pos := saddleCurvature_pos hn
  have hu0_pos := majorCutoff_pos hn
  have hu0_le_half : majorCutoff n ≤ saddleRadius n / 2 := by
    have := (div_lt_iff₀ hρ_pos).mp hu_half; linarith
  let g₀ : ℝ → ℂ := fun u ↦
    mainIntegrandConst t α n * ((Real.exp (-saddleCurvature n * u ^ 2) : ℝ) : ℂ)
  have hint_sad : IntervalIntegrable (saddleIntegrand t α n) volume
      (-majorCutoff n) (majorCutoff n) :=
    (continuous_saddleIntegrand ht hn hα).intervalIntegrable _ _
  have hint_g0 : IntervalIntegrable g₀ volume (-majorCutoff n) (majorCutoff n) :=
    (by dsimp only [g₀]; fun_prop : Continuous g₀).intervalIntegrable _ _
  have hnorm_id : (1 / (2 * Real.pi)) * ‖mainIntegrandConst t α n‖ *
      Real.sqrt (Real.pi / saddleCurvature n) = ‖hookDivPolyAsymptoticMain t α n‖ := by
    have h := congrArg (‖·‖) (one_div_two_pi_mul_mainIntegrandConst_mul_gaussian ht hn hα)
    rwa [norm_mul, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  obtain ⟨hgauss_le, hgauss_tail⟩ := gaussian_tail_and_le hB_pos hu0_pos
  have hdiff_int : ‖(∫ u in -majorCutoff n..majorCutoff n, saddleIntegrand t α n u) -
      ∫ u in -majorCutoff n..majorCutoff n, g₀ u‖ ≤
      ‖mainIntegrandConst t α n‖ * C_p * (n : ℝ) ^ (-(1 / 7 : ℝ)) *
        Real.sqrt (Real.pi / saddleCurvature n) := by
    rw [← intervalIntegral.integral_sub hint_sad hint_g0]
    have hpt : ∀ u ∈ Set.Ioc (-majorCutoff n) (majorCutoff n),
        ‖saddleIntegrand t α n u - g₀ u‖ ≤
          (‖mainIntegrandConst t α n‖ * C_p * (n : ℝ) ^ (-(1 / 7 : ℝ))) *
            Real.exp (-saddleCurvature n * u ^ 2) := fun u hu ↦ by
      have hu_abs : |u| ≤ majorCutoff n := abs_le.mpr ⟨hu.1.le, hu.2⟩
      rw [saddleIntegrand_eq_mainIntegrandConst_mul ht hn hα (hu_abs.trans hu0_le_half)]
      dsimp only [g₀]
      rw [show mainIntegrandConst t α n * ((Real.exp (-saddleCurvature n * u ^ 2) : ℝ) : ℂ) *
            majorPerturbation t α n u -
          mainIntegrandConst t α n * ((Real.exp (-saddleCurvature n * u ^ 2) : ℝ) : ℂ) =
          mainIntegrandConst t α n * ((Real.exp (-saddleCurvature n * u ^ 2) : ℝ) : ℂ) *
            (majorPerturbation t α n u - 1) by ring,
        norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (hpert u hu_abs) (by positivity)).trans_eq (by ring)
    have hint_bound := ((integrable_exp_neg_mul_sq hB_pos).const_mul
      (‖mainIntegrandConst t α n‖ * C_p * (n : ℝ) ^ (-(1 / 7 : ℝ)))).intervalIntegrable
      (a := -majorCutoff n) (b := majorCutoff n)
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Filter.Eventually.of_forall hpt) hint_bound).trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hgauss_le (by positivity)
  have hexp_tail : (saddleCurvature n / 2) * majorCutoff n ^ 2 =
      c_tail * (n : ℝ) ^ (1 / 14 : ℝ) := by
    dsimp only [saddleCurvature, saddleRadius, majorCutoff, c_tail]
    rw [div_pow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_eq_rpow (n : ℝ),
      mul_pow, ← Real.rpow_mul_natCast hn_pos.le, ← Real.rpow_mul_natCast hn_pos.le,
      show Real.sqrt 6 ^ 3 = 6 * Real.sqrt 6 by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Real.sq_sqrt (by norm_num)]]
    have hs6 : Real.sqrt 6 ≠ 0 := by positivity
    have hr1 : (n : ℝ) ^ ((1 / 2 : ℝ) * (3 : ℕ)) * (n : ℝ) ^ (-(5 / 7 : ℝ) * (2 : ℕ)) =
        (n : ℝ) ^ (1 / 14 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    rw [show Real.pi ^ 2 /
          (6 * (Real.pi ^ 3 / (6 * Real.sqrt 6 * (n : ℝ) ^ ((1 / 2 : ℝ) * (3 : ℕ))))) /
          2 * (n : ℝ) ^ (-(5 / 7 : ℝ) * (2 : ℕ)) =
        (Real.sqrt 6 / (2 * Real.pi)) *
          ((n : ℝ) ^ ((1 / 2 : ℝ) * (3 : ℕ)) * (n : ℝ) ^ (-(5 / 7 : ℝ) * (2 : ℕ))) by
      field_simp [Real.pi_pos.ne', hs6], hr1]
  have htail_rpow : Real.exp (-(saddleCurvature n / 2) * majorCutoff n ^ 2) ≤
      (((2 : ℕ).factorial : ℝ) / c_tail ^ 2) * (n : ℝ) ^ (-(1 / 7 : ℝ)) := by
    rw [neg_mul, hexp_tail, ← neg_mul]
    exact (rpow_neg_le_of_exp_bound (δ := (1 / 14 : ℝ)) hc_tail_pos hn_pos 2).trans_eq
      (by congr 2; norm_num)
  have hg0_int : (∫ u in -majorCutoff n..majorCutoff n, g₀ u) =
      mainIntegrandConst t α n * ∫ u in -majorCutoff n..majorCutoff n,
        ((Real.exp (-saddleCurvature n * u ^ 2) : ℝ) : ℂ) := by
    dsimp only [g₀]; exact intervalIntegral.integral_const_mul _ _
  have hsplit : (1 / (2 * (Real.pi : ℂ))) *
      (∫ u in -majorCutoff n..majorCutoff n, saddleIntegrand t α n u) -
      hookDivPolyAsymptoticMain t α n =
      (1 / (2 * (Real.pi : ℂ))) * ((∫ u in -majorCutoff n..majorCutoff n,
        saddleIntegrand t α n u) - ∫ u in -majorCutoff n..majorCutoff n, g₀ u) -
      (1 / (2 * (Real.pi : ℂ))) * mainIntegrandConst t α n *
        (((Real.sqrt (Real.pi / saddleCurvature n) : ℝ) : ℂ) -
          ∫ u in -majorCutoff n..majorCutoff n,
            ((Real.exp (-saddleCurvature n * u ^ 2) : ℝ) : ℂ)) := by
    rw [← one_div_two_pi_mul_mainIntegrandConst_mul_gaussian ht hn hα, hg0_int]; ring
  have h2pi_norm : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [hsplit]; refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, h2pi_norm, norm_mul, norm_mul, h2pi_norm]
  have hb1 : (1 / (2 * Real.pi)) * ‖(∫ u in -majorCutoff n..majorCutoff n,
      saddleIntegrand t α n u) - ∫ u in -majorCutoff n..majorCutoff n, g₀ u‖ ≤
      C_p * ‖hookDivPolyAsymptoticMain t α n‖ * (n : ℝ) ^ (-(1 / 7 : ℝ)) :=
    (mul_le_mul_of_nonneg_left hdiff_int (by positivity)).trans_eq (by rw [← hnorm_id]; ring)
  have hb2 : (1 / (2 * Real.pi)) * ‖mainIntegrandConst t α n‖ *
      ‖((Real.sqrt (Real.pi / saddleCurvature n) : ℝ) : ℂ) -
        ∫ u in -majorCutoff n..majorCutoff n,
          ((Real.exp (-saddleCurvature n * u ^ 2) : ℝ) : ℂ)‖ ≤
      C_tail * ‖hookDivPolyAsymptoticMain t α n‖ * (n : ℝ) ^ (-(1 / 7 : ℝ)) :=
    (mul_le_mul_of_nonneg_left (hgauss_tail.trans
      (mul_le_mul_of_nonneg_left htail_rpow (by positivity))) (by positivity)).trans_eq
      (by dsimp only [C_tail]; rw [← hnorm_id]; ring)
  linarith [hb1, hb2]

end Papers.arxiv_2207_06486
