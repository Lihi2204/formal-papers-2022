module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Mukherjee, "Log-convexity and the
   overpartition function", arXiv:2201.07836, https://arxiv.org/abs/2201.07836, DOI:
   https://doi.org/10.1007/s11139-022-00578-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Overpartition.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2201_07836.CircleMethodSaddle
import TauCeti.Analysis.Complex.Sqrt

/-!
# Circle-Method Error Bounds for the Overpartition Function

This module establishes unconditional quantitative relative error bounds in Lean with standard
axioms comparing the overpartition counting function `Nat.Partition.overpartitionCount n` with the
leading Rademacher--Zuckerman main term
$$\overline{T}(n) = \frac{1}{8n}\left(1 - \frac{1}{\pi\sqrt{n}}\right)\exp\bigl(\pi\sqrt{n}\bigr)$$
for Gargi Mukherjee, *Log-convexity and the overpartition function* (`arXiv:2201.07836`).

Combining the Cauchy circle-method integral (`CircleMethodSetup`), exact Dedekind-eta modular
inversion, logarithmic minor-arc decay, and the deformed saddle-point contour evaluation
(`CircleMethodSaddle`), we prove both the exponential error bound
$|\overline{p}(n)/\overline{T}(n) - 1| < \exp(-\pi\sqrt{n}/12)$ used in Lemma 2.3 and the sharper
bound $|\overline{p}(n)/\overline{T}(n) - 1| < 13\exp(-\pi\sqrt{n}/4)$ for all $n \ge 25$ (and in
particular all $n \ge 37$).

## Main declarations

* `Papers.arxiv_2201_07836.overpartition_relError_lt_thirteen_mul_exp_div_four_of_ge_twenty_five`:
  sharper relative error bound $< 13 \exp(-\pi\sqrt{n}/4)$ for $n \ge 25$.
* `Papers.arxiv_2201_07836.overpartition_relError_lt_exp_div_twelve_of_ge_twenty_five`:
  relative error bound $< \exp(-\pi\sqrt{n}/12)$ for $n \ge 25$.
* `Papers.arxiv_2201_07836.overpartition_relError_lt_thirteen_mul_exp_div_four`:
  sharper relative error bound $< 13 \exp(-\pi\sqrt{n}/4)$ for $n \ge 37$.
* `Papers.arxiv_2201_07836.overpartition_relError_lt_exp_div_twelve`:
  relative error bound $< \exp(-\pi\sqrt{n}/12)$ for $n \ge 37$.

## Source correspondence

* `main.tex`:
  - Section 2, Lemma 2.3 (, Eq. ):
    `overpartition_relError_lt_exp_div_twelve`,
    `overpartition_relError_lt_exp_div_twelve_of_ge_twenty_five`.
  - Sharper circle-method refinement reducing finite checks for Corollaries 1.3 and 1.4:
    `overpartition_relError_lt_thirteen_mul_exp_div_four`,
    `overpartition_relError_lt_thirteen_mul_exp_div_four_of_ge_twenty_five`.

## Formalization Notes

See `README.md#formalization-notes` for why Lemma 2.3's relative error bound is proved directly
via the circle method rather than the $N = 3$ Rademacher--Zuckerman truncation.
-/

public section

open MeasureTheory Filter Topology Complex Set
open scoped BigOperators Real

namespace Papers.arxiv_2201_07836

/-! ### Section 5: Quantitative Assembly and Main Relative Error Theorems -/

private lemma cpow_one_half_sq (z : ℂ) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  simp [show ((1 : ℂ) / 2) = (2 : ℂ)⁻¹ by norm_num, Complex.cpow_ofNat_inv_pow]

private lemma sq_cpow_one_half_of_re_pos {u : ℂ} (hu : 0 < u.re) :
    (u ^ 2) ^ ((1 : ℂ) / 2) = u := by
  have hsq : ((u ^ 2) ^ ((1 : ℂ) / 2)) ^ 2 = u ^ 2 := cpow_one_half_sq (u ^ 2)
  have hmul : ((u ^ 2) ^ ((1 : ℂ) / 2) - u) * ((u ^ 2) ^ ((1 : ℂ) / 2) + u) = 0 := by
    linear_combination hsq
  have hre_nn : 0 ≤ ((u ^ 2) ^ ((1 : ℂ) / 2)).re := by
    rw [show (u ^ 2) ^ ((1 : ℂ) / 2) = Complex.sqrt (u ^ 2) by
      rw [Complex.sqrt, show (2⁻¹ : ℂ) = (1 : ℂ) / 2 by norm_num]]
    exact Complex.sqrt_re_nonneg (u ^ 2)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp only [add_re, zero_re] at hre; linarith)

private lemma u2_exp_neg_half_le {μ : ℝ} (hμ : 0 < μ) (u : ℝ) :
    (1 + u ^ 2) * (Real.exp μ * Real.exp (-(μ / 2) * u ^ 2)) ≤
      (1 + 4 / μ) * Real.exp μ * Real.exp (-(μ / 4) * u ^ 2) := by
  have hexp_u : (μ / 4) * u ^ 2 ≤ Real.exp ((μ / 4) * u ^ 2) := by
    linarith [Real.add_one_le_exp ((μ / 4) * u ^ 2)]
  have hu2 : u ^ 2 * Real.exp (-(μ / 2) * u ^ 2) ≤ (4 / μ) * Real.exp (-(μ / 4) * u ^ 2) := by
    rw [show -(μ / 2) * u ^ 2 = -(μ / 4) * u ^ 2 - (μ / 4) * u ^ 2 by ring, Real.exp_sub,
      ← mul_div_assoc, div_le_iff₀ (Real.exp_pos _),
      show u ^ 2 * Real.exp (-(μ / 4) * u ^ 2) =
        (4 / μ) * Real.exp (-(μ / 4) * u ^ 2) * ((μ / 4) * u ^ 2) by field_simp [hμ.ne']]
    exact mul_le_mul_of_nonneg_left hexp_u (by positivity)
  have h1_le : Real.exp (-(μ / 2) * u ^ 2) ≤ Real.exp (-(μ / 4) * u ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
  calc _ = Real.exp μ *
        (Real.exp (-(μ / 2) * u ^ 2) + u ^ 2 * Real.exp (-(μ / 2) * u ^ 2)) := by ring
    _ ≤ Real.exp μ * (Real.exp (-(μ / 4) * u ^ 2) + (4 / μ) * Real.exp (-(μ / 4) * u ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1_le hu2) (Real.exp_nonneg _)
    _ = _ := by ring

private lemma exp_ge_quadratic_half {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at h
  exact h

private lemma exp_ge_cubic_sixth {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  have h3 : (Nat.factorial 3 : ℝ) = 6 := by
    rw [show Nat.factorial 3 = 6 by decide]; norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat, h3] at h
  exact h

private noncomputable abbrev cmMu (n : ℕ) : ℝ := Real.pi * Real.sqrt n

private noncomputable abbrev cmT (n : ℕ) : ℝ := Real.pi / (2 * Real.sqrt n)

private noncomputable abbrev cmMain (n : ℕ) : ℝ :=
  (1 / (8 * (n : ℝ))) * (1 - 1 / cmMu n) * Real.exp (cmMu n)

private noncomputable abbrev cmF (n : ℕ) (θ : ℝ) : ℝ :=
  (Complex.exp (((cmT n : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ)) *
    overpartitionGenFun ((cmT n : ℂ) - Complex.I * (θ : ℂ))).re

private noncomputable abbrev cmMod (n : ℕ) (θ : ℝ) : ℂ :=
  Complex.exp (((cmT n : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ)) *
    ((1 / 2 : ℂ) * (((cmT n : ℂ) - Complex.I * (θ : ℂ)) / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2) *
      Complex.exp ((Real.pi : ℂ) ^ 2 / (4 * ((cmT n : ℂ) - Complex.I * (θ : ℂ)))))

private noncomputable abbrev cmTail (n : ℕ) (θ : ℝ) : ℂ :=
  cmMod n θ * (overpartitionModTail ((cmT n : ℂ) - Complex.I * (θ : ℂ)) - 1)

private lemma cmMu_gt {n : ℕ} (hn : 25 ≤ n) : 157 / 10 < cmMu n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn5 : (5 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn0.le]; exact_mod_cast hn
  have h1 := mul_lt_mul_of_pos_right Real.pi_gt_d4 (by norm_num : (0 : ℝ) < 5)
  have h2 := mul_le_mul_of_nonneg_left hsn5 Real.pi_pos.le
  dsimp only [cmMu]; linarith

private lemma cmOneSubPos {n : ℕ} (hn : 25 ≤ n) : 0 < 1 - 1 / cmMu n := by
  have hμ := cmMu_gt hn
  have h : 1 / cmMu n < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith

private lemma cmOneSubInv_le {n : ℕ} (hn : 25 ≤ n) : (1 - 1 / cmMu n)⁻¹ ≤ 15 / 14 := by
  have hμ := cmMu_gt hn
  have h1 : 1 / cmMu n ≤ 10 / 157 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  rw [inv_le_iff_one_le_mul₀ (cmOneSubPos hn)]; linarith

private lemma cmMain_pos {n : ℕ} (hn : 25 ≤ n) : 0 < cmMain n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 := cmOneSubPos hn
  dsimp only [cmMain]; positivity

private lemma cmNt {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) * cmT n = cmMu n / 2 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  dsimp only [cmT, cmMu]
  calc (n : ℝ) * (Real.pi / (2 * Real.sqrt n))
      = (Real.sqrt n * Real.sqrt n) * (Real.pi / (2 * Real.sqrt n)) := by
        rw [Real.mul_self_sqrt hn0.le]
    _ = Real.pi * Real.sqrt n / 2 := by field_simp [hsn0.ne']

private lemma cmPi4t {n : ℕ} (hn : 1 ≤ n) : Real.pi ^ 2 / (4 * cmT n) = cmMu n / 2 := by
  have hsn0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  dsimp only [cmT, cmMu]; field_simp [Real.pi_ne_zero, hsn0.ne']; ring

private lemma cmPref8n {n : ℕ} (hn : 1 ≤ n) :
    (cmT n * Real.sqrt (cmT n / Real.pi) / (2 * Real.pi)) * (8 * (n : ℝ)) =
      Real.sqrt (2 * cmMu n / Real.pi) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have ht0 : 0 < cmT n := by dsimp only [cmT]; positivity
  have hlhs : 0 ≤ (cmT n * Real.sqrt (cmT n / Real.pi) / (2 * Real.pi)) * (8 * (n : ℝ)) := by
    positivity
  rw [← Real.sqrt_sq hlhs]; congr 1
  have hsq : Real.sqrt (cmT n / Real.pi) ^ 2 = cmT n / Real.pi :=
    Real.sq_sqrt (by positivity : 0 ≤ cmT n / Real.pi)
  have hn2 : (n : ℝ) ^ 2 = (Real.sqrt n) ^ 4 := by
    calc (n : ℝ) ^ 2 = (Real.sqrt n ^ 2) ^ 2 := by rw [Real.sq_sqrt hn0.le]
      _ = (Real.sqrt n) ^ 4 := by ring
  rw [mul_pow, div_pow, mul_pow, mul_pow, mul_pow, hsq, hn2]
  dsimp only [cmT, cmMu]; field_simp [Real.pi_ne_zero, hsn0.ne']; ring

private lemma cmSqrt2pi_le {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * cmMu n / Real.pi) ≤ (4 / 5 : ℝ) * Real.sqrt (cmMu n) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hμ0 : 0 < cmMu n := by dsimp only [cmMu]; positivity
  rw [show 2 * cmMu n / Real.pi = (2 / Real.pi) * cmMu n by ring, Real.sqrt_mul (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_iff]
  exact ⟨by norm_num, by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d4]⟩

private lemma cm_diff_eq {n : ℕ} (hn : 25 ≤ n) :
    let μ := cmMu n
    let t := cmT n
    let δ := (12 / 5 : ℝ) * t
    let a := 3 / Real.sqrt 5
    let b := 2 / Real.sqrt 5
    (Nat.Partition.overpartitionCount n : ℝ) - cmMain n =
      ((2 * Real.pi)⁻¹ * (∫ θ in (-Real.pi)..(-δ), cmF n θ) +
        (2 * Real.pi)⁻¹ * (∫ θ in δ..Real.pi, cmF n θ)) +
      ((2 * Real.pi)⁻¹ * (∫ θ in (-δ)..δ, (cmTail n θ).re)) +
      ((t * Real.sqrt (t / Real.pi) / (2 * Real.pi)) *
        (((∫ s_param in (0 : ℝ)..1,
              wKernel μ ((1 + s_param * (a - 1) : ℝ) + Complex.I * (b : ℂ)) *
                ((a - 1 : ℝ) : ℂ)) -
            (∫ s_param in (0 : ℝ)..1,
              wKernel μ ((1 + s_param * (a - 1) : ℝ) - Complex.I * (b : ℂ)) *
                ((a - 1 : ℝ) : ℂ))) / Complex.I).re) +
      (-(t * Real.sqrt (t / Real.pi) / (2 * Real.pi)) *
        ((∫ u in Iic (-b), wKernel μ (1 + Complex.I * (u : ℂ))).re +
          (∫ u in Ioi b, wKernel μ (1 + Complex.I * (u : ℂ))).re)) +
      (-(1 / (8 * (n : ℝ))) * (1 + 1 / μ) * Real.exp (-μ)) := by
  intro μ t δ a b
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hμ0 : 0 < μ := by dsimp only [μ, cmMu]; positivity
  have ht0 : 0 < t := by dsimp only [t, cmT]; positivity
  have hfInt_cont : Continuous (cmF n) :=
    Complex.continuous_re.comp ((by fun_prop : Continuous fun θ : ℝ ↦
      Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ))).mul
      (continuous_overpartitionGenFun_line ht0))
  have hcirc_split : (Nat.Partition.overpartitionCount n : ℝ) =
      (2 * Real.pi)⁻¹ * (∫ θ in (-Real.pi)..(-δ), cmF n θ) +
      (2 * Real.pi)⁻¹ * (∫ θ in (-δ)..δ, cmF n θ) +
      (2 * Real.pi)⁻¹ * (∫ θ in δ..Real.pi, cmF n θ) := by
    rw [overpartitionCount_eq_circle_integral_re ht0 n]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hfInt_cont.intervalIntegrable (μ := volume) (-Real.pi) (-δ))
      (hfInt_cont.intervalIntegrable (μ := volume) (-δ) Real.pi)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hfInt_cont.intervalIntegrable (μ := volume) (-δ) δ)
      (hfInt_cont.intervalIntegrable (μ := volume) δ Real.pi)
    change _ = (2 * Real.pi)⁻¹ * _ + (2 * Real.pi)⁻¹ * _ + (2 * Real.pi)⁻¹ * _
    rw [← h1, ← h2]; ring
  have hmMod_cont : Continuous (cmMod n) := by
    refine (by fun_prop : Continuous fun θ : ℝ ↦
      Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ))).mul
      ((continuous_const.mul (Continuous.cpow
        ((continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).div_const _)
        continuous_const fun θ ↦ Or.inl ?_)).mul
        (Complex.continuous_exp.comp (continuous_const.div (by fun_prop) fun θ h0 ↦ ?_)))
    · rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      refine mul_pos (inv_pos.mpr Real.pi_pos) ?_
      change 0 < ((t : ℂ) - Complex.I * (θ : ℂ)).re
      simpa using ht0
    · have h0' : (t : ℂ) - Complex.I * (θ : ℂ) = 0 := (mul_eq_zero.mp h0).resolve_left (by norm_num)
      have hre := congrArg Complex.re h0'; simp at hre; linarith
  have hmTail_cont : Continuous (cmTail n) :=
    (((by fun_prop : Continuous fun θ : ℝ ↦
      Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ))).mul
      (continuous_overpartitionGenFun_line ht0)).sub hmMod_cont).congr fun θ ↦ by
        simp only [Pi.sub_apply, Pi.mul_apply, cmMod, cmTail]
        rw [overpartitionGenFun_modular_eq
          (by simpa using ht0 : 0 < ((t : ℂ) - Complex.I * (θ : ℂ)).re)]
        ring
  have hmaj_split : (2 * Real.pi)⁻¹ * (∫ θ in (-δ)..δ, cmF n θ) =
      (2 * Real.pi)⁻¹ * (∫ θ in (-δ)..δ, cmMod n θ).re +
      (2 * Real.pi)⁻¹ * (∫ θ in (-δ)..δ, (cmTail n θ).re) := by
    have hfg : ∀ θ : ℝ, cmF n θ = (cmMod n θ).re + (cmTail n θ).re := fun θ ↦ by
      rw [← add_re]; dsimp only [cmF, cmMod, cmTail]
      rw [overpartitionGenFun_modular_eq
        (by simpa using ht0 : 0 < ((t : ℂ) - Complex.I * (θ : ℂ)).re)]
      congr 1; ring
    have hadd_i := intervalIntegral.integral_add (a := -δ) (b := δ)
      (f := fun θ ↦ (cmMod n θ).re) (g := fun θ ↦ (cmTail n θ).re)
      ((Complex.continuous_re.comp hmMod_cont).intervalIntegrable (μ := volume) (-δ) δ)
      ((Complex.continuous_re.comp hmTail_cont).intervalIntegrable (μ := volume) (-δ) δ)
    rw [intervalIntegral.integral_congr fun θ _ ↦ hfg θ, hadd_i,
      ← RCLike.re_eq_complex_re,
      intervalIntegral.intervalIntegral_re (hmMod_cont.intervalIntegrable (μ := volume) (-δ) δ)]
    ring
  have hmod_eval : (2 * Real.pi)⁻¹ * (∫ θ in (-δ)..δ, cmMod n θ).re =
      cmMain n - (1 / (8 * (n : ℝ))) * (1 + 1 / μ) * Real.exp (-μ) -
      (t * Real.sqrt (t / Real.pi) / (2 * Real.pi)) *
        ((∫ u in Iic (-b), wKernel μ (1 + Complex.I * (u : ℂ))).re +
          (∫ u in Ioi b, wKernel μ (1 + Complex.I * (u : ℂ))).re) +
      (t * Real.sqrt (t / Real.pi) / (2 * Real.pi)) *
        (((∫ s in (0 : ℝ)..1,
              wKernel μ ((1 + s * (a - 1) : ℝ) + Complex.I * (b : ℂ)) * ((a - 1 : ℝ) : ℂ)) -
            (∫ s in (0 : ℝ)..1,
              wKernel μ ((1 + s * (a - 1) : ℝ) - Complex.I * (b : ℂ)) * ((a - 1 : ℝ) : ℂ))) /
          Complex.I).re := by
    have hmMod_eq : (∫ θ in (-δ)..δ, cmMod n θ) =
        ∫ θ in (-((12 / 5 : ℝ) * t))..((12 / 5 : ℝ) * t),
          (1 / 2 : ℂ) * (((t : ℂ) - Complex.I * (θ : ℂ)) / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2) *
            Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ) +
              (Real.pi : ℂ) ^ 2 / (4 * ((t : ℂ) - Complex.I * (θ : ℂ)))) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp only [cmMod]; rw [Complex.exp_add]; ring
    rw [hmMod_eq]
    have hw_def := major_arc_model_eq_w_deformed (by omega : 1 ≤ n)
    dsimp only [t, μ, a, b, cmT, cmMu] at hw_def ⊢
    rw [hw_def]
    let gW : ℝ → ℂ := fun u ↦ wKernel μ (1 + Complex.I * (u : ℂ))
    have hgW_int : Integrable gW := by
      refine ((integrable_exp_neg_mul_sq (by positivity : 0 < μ / 4)).const_mul
        ((1 + 4 / μ) * Real.exp μ)).mono'
        (Continuous.aestronglyMeasurable
          ((Continuous.pow (by fun_prop) 2).mul (Complex.continuous_exp.comp
            (continuous_const.mul ((Continuous.pow (by fun_prop) 2).add
              ((Continuous.pow (by fun_prop) 2).inv₀ fun u ↦ pow_ne_zero 2 fun h0 ↦ by
                have hre := congrArg Complex.re h0; simp at hre))))))
        (Eventually.of_forall fun u ↦ ?_)
      dsimp only [gW]; rw [wKernel_def]
      have hw2 : ‖(1 + Complex.I * (u : ℂ)) ^ 2‖ = 1 + u ^ 2 := by
        rw [norm_pow, Complex.norm_def, Complex.normSq_apply]
        have hnsq : ((1 : ℂ) + Complex.I * (u : ℂ)).re * ((1 : ℂ) + Complex.I * (u : ℂ)).re +
            ((1 : ℂ) + Complex.I * (u : ℂ)).im * ((1 : ℂ) + Complex.I * (u : ℂ)).im =
            1 + u ^ 2 := by
          simp only [add_re, one_re, mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
            Complex.I_im, Complex.ofReal_im, add_im, one_im, mul_im, one_mul]
          ring
        rw [hnsq]; exact Real.sq_sqrt (add_nonneg zero_le_one (sq_nonneg u))
      rw [norm_mul, hw2, Complex.norm_exp, Complex.re_ofReal_mul, wLine_phase_re u]
      have hfrac : (1 - u ^ 2) / (1 + u ^ 2) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith [sq_nonneg u]
      have hexp_le : Real.exp ((μ / 2) * ((1 - u ^ 2) * (1 + 1 / (1 + u ^ 2) ^ 2))) ≤
          Real.exp μ * Real.exp (-(μ / 2) * u ^ 2) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have h1 : (1 - u ^ 2) * (1 + 1 / (1 + u ^ 2) ^ 2) =
            1 - u ^ 2 + (1 - u ^ 2) / (1 + u ^ 2) ^ 2 := by ring
        nlinarith
      exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans (u2_exp_neg_half_le hμ0 u)
    have hb_le : -b ≤ b := by
      dsimp only [b]; linarith [show (0 : ℝ) < 2 / Real.sqrt 5 by positivity]
    have hsplit_R : ∫ u : ℝ, gW u =
        (∫ u in Iic (-b), gW u) + (∫ v in (-b)..b, gW v) + (∫ u in Ioi b, gW u) := by
      have h1 := (integral_add_compl (measurableSet_Iic (a := -b)) hgW_int).symm
      rw [compl_Iic] at h1
      have hunion : Ioi (-b) = Ioc (-b) b ∪ Ioi b := (Ioc_union_Ioi_eq_Ioi hb_le).symm
      have hdisj : Disjoint (Ioc (-b) b) (Ioi b) :=
        Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr hx1.2 hx2
      rw [h1, hunion, setIntegral_union hdisj measurableSet_Ioi
        hgW_int.integrableOn hgW_int.integrableOn,
        ← intervalIntegral.integral_of_le hb_le, add_assoc]
    have hvert_sub : (∫ v in (-b)..b, gW v) =
        (∫ u : ℝ, gW u) - (∫ u in Iic (-b), gW u) - (∫ u in Ioi b, gW u) := by
      linear_combination -hsplit_R
    change (2 * Real.pi)⁻¹ *
      (((t * Real.sqrt (t / Real.pi) : ℝ) : ℂ) * (∫ v in (-b)..b, gW v) + _).re = _
    rw [hvert_sub, show (∫ u : ℝ, gW u) = _ from integral_wKernel_vertical_eq hμ0]
    have hpref_prod : (t * Real.sqrt (t / Real.pi) / (2 * Real.pi)) *
        ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / μ)) = 1 / (8 * (n : ℝ)) := by
      have hsq_mul : Real.sqrt (t / Real.pi) * Real.sqrt (2 * Real.pi / μ) = 1 / Real.sqrt n := by
        rw [← Real.sqrt_mul (by positivity)]
        have h_in : (t / Real.pi) * (2 * Real.pi / μ) = (1 / Real.sqrt n) ^ 2 := by
          dsimp only [t, μ, cmT, cmMu]; field_simp [Real.pi_ne_zero, hsn0.ne']
        rw [h_in, Real.sqrt_sq (by positivity)]
      have ht2pi : t / (2 * Real.pi) = 1 / (4 * Real.sqrt n) := by
        dsimp only [t, cmT]; field_simp [Real.pi_ne_zero, hsn0.ne']; ring
      calc (t * Real.sqrt (t / Real.pi) / (2 * Real.pi)) *
            ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / μ))
          = (t / (2 * Real.pi)) * (1 / 2) *
              (Real.sqrt (t / Real.pi) * Real.sqrt (2 * Real.pi / μ)) := by ring
        _ = (1 / (4 * Real.sqrt n)) * (1 / 2) * (1 / Real.sqrt n) := by rw [ht2pi, hsq_mul]
        _ = 1 / (8 * (Real.sqrt n * Real.sqrt n)) := by ring
        _ = 1 / (8 * (n : ℝ)) := by rw [Real.mul_self_sqrt hn0.le]
    let Hseg : ℂ :=
      (∫ s in (0 : ℝ)..1,
          wKernel μ ((1 + s * (a - 1) : ℝ) + Complex.I * (b : ℂ)) * ((a - 1 : ℝ) : ℂ)) -
        (∫ s in (0 : ℝ)..1,
          wKernel μ ((1 + s * (a - 1) : ℝ) - Complex.I * (b : ℂ)) * ((a - 1 : ℝ) : ℂ))
    have hre_seg : ((((t * Real.sqrt (t / Real.pi) : ℝ) : ℂ) / Complex.I) * Hseg).re =
        (t * Real.sqrt (t / Real.pi)) * (Hseg / Complex.I).re := by
      rw [show (((t * Real.sqrt (t / Real.pi) : ℝ) : ℂ) / Complex.I) * Hseg =
          ((t * Real.sqrt (t / Real.pi) : ℝ) : ℂ) * (Hseg / Complex.I) by ring,
        Complex.re_ofReal_mul]
    rw [add_re, hre_seg, Complex.re_ofReal_mul, sub_re, sub_re, Complex.ofReal_re]
    dsimp only [cmMain, gW, Hseg]
    linear_combination ((1 - 1 / μ) * Real.exp μ - (1 + 1 / μ) * Real.exp (-μ)) * hpref_prod
  rw [hcirc_split, hmaj_split, hmod_eval]; ring

private lemma cmErr_min {n : ℕ} (hn : 25 ≤ n) :
    let μ := cmMu n
    let δ := (12 / 5 : ℝ) * cmT n
    |(2 * Real.pi)⁻¹ * (∫ θ in (-Real.pi)..(-δ), cmF n θ) +
        (2 * Real.pi)⁻¹ * (∫ θ in δ..Real.pi, cmF n θ)| / cmMain n ≤
      (41 / 4 : ℝ) * Real.exp (-μ / 4) := by
  intro μ δ
  let s : ℝ := Real.sqrt μ
  let t : ℝ := cmT n
  let T : ℝ := cmMain n
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hsn5 : (5 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn0.le]; exact_mod_cast hn
  have hpi_lo : 3.1415 < Real.pi := Real.pi_gt_d4
  have hμ_gt : 157 / 10 < μ := cmMu_gt hn
  have hμ0 : 0 < μ := by linarith
  have hs0 : 0 < s := Real.sqrt_pos.mpr hμ0
  have hs_sq : s ^ 2 = μ := Real.sq_sqrt hμ0.le
  have h1_sub_pos : 0 < 1 - 1 / μ := cmOneSubPos hn
  have h1_sub_inv : (1 - 1 / μ)⁻¹ ≤ 15 / 14 := cmOneSubInv_le hn
  have hT_pos : 0 < T := cmMain_pos hn
  have ht0 : 0 < t := by dsimp only [t, cmT]; positivity
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt_pi : δ < Real.pi := by
    dsimp only [δ, t, cmT]
    rw [show (12 / 5 : ℝ) * (Real.pi / (2 * Real.sqrt n)) =
      Real.pi * (6 / (5 * Real.sqrt n)) by ring]
    exact mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one (by positivity)).mpr (by linarith))
  have hnt : (n : ℝ) * t = μ / 2 := cmNt (by omega)
  have hpi4t : Real.pi ^ 2 / (4 * t) = μ / 2 := cmPi4t (by omega)
  let r : ℝ := Real.exp (-t)
  let Mmin : ℝ := Real.exp (t * n) * ‖overpartitionGenFun (t : ℂ)‖ * Real.exp (-μ / 3)
  have hpt_min : ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi → |cmF n θ| ≤ Mmin := fun θ hlo hhi ↦ by
    dsimp only [cmF, Mmin]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_exp]
    have hre : (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ)).re = t * n := by simp [Complex.mul_re]
    rw [hre]
    have h1 : ‖overpartitionGenFun ((t : ℂ) - Complex.I * (θ : ℂ))‖ ≤
        ‖overpartitionGenFun (t : ℂ)‖ *
          Real.exp (-((2 * r * (1 + r) * (1 - Real.cos δ)) /
            ((1 - r) * ((1 - r) ^ 2 + 2 * r * (1 - Real.cos δ))))) :=
      norm_overpartitionGenFun_minor_le ht0 hδ0 hδ_lt_pi.le hlo hhi
    have h2 : μ / 3 ≤ (2 * r * (1 + r) * (1 - Real.cos δ)) /
        ((1 - r) * ((1 - r) ^ 2 + 2 * r * (1 - Real.cos δ))) :=
      minor_arc_exponent_ge_mu_div_three hn
    have hexp_le : Real.exp (-((2 * r * (1 + r) * (1 - Real.cos δ)) /
        ((1 - r) * ((1 - r) ^ 2 + 2 * r * (1 - Real.cos δ))))) ≤ Real.exp (-μ / 3) := by
      rw [Real.exp_le_exp, show -μ / 3 = -(μ / 3) by ring, neg_le_neg_iff]; exact h2
    exact (mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)))
      (Real.exp_nonneg _)).trans_eq (by ring)
  have hL_le : |∫ θ in (-Real.pi)..(-δ), cmF n θ| ≤ Mmin * (Real.pi - δ) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := -δ)
      (C := Mmin) fun θ hθ ↦ by
        rw [uIoc_of_le (by linarith)] at hθ
        have hneg : θ < 0 := lt_of_le_of_lt hθ.2 (by linarith)
        rw [Real.norm_eq_abs]
        exact hpt_min θ (by rw [abs_of_neg hneg]; linarith [hθ.2])
          (by rw [abs_of_neg hneg]; linarith [hθ.1])
    rwa [Real.norm_eq_abs, show |-δ - -Real.pi| = Real.pi - δ by
      rw [abs_of_nonneg (by linarith)]; ring] at h
  have hR_le : |∫ θ in δ..Real.pi, cmF n θ| ≤ Mmin * (Real.pi - δ) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := δ) (b := Real.pi)
      (C := Mmin) fun θ hθ ↦ by
        rw [uIoc_of_le hδ_lt_pi.le] at hθ
        have hpos : 0 < θ := lt_trans hδ0 hθ.1
        rw [Real.norm_eq_abs]
        exact hpt_min θ (by rw [abs_of_pos hpos]; exact hθ.1.le)
          (by rw [abs_of_pos hpos]; exact hθ.2)
    rwa [Real.norm_eq_abs, show |Real.pi - δ| = Real.pi - δ from
      abs_of_nonneg (by linarith)] at h
  have hsum_min : |(2 * Real.pi)⁻¹ * (∫ θ in (-Real.pi)..(-δ), cmF n θ) +
      (2 * Real.pi)⁻¹ * (∫ θ in δ..Real.pi, cmF n θ)| ≤ Mmin := by
    have h2pi_pos : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (by positivity : 0 < 2 * Real.pi)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos h2pi_pos]
    have hadd := add_le_add
      (mul_le_mul_of_nonneg_left hL_le h2pi_pos.le)
      (mul_le_mul_of_nonneg_left hR_le h2pi_pos.le)
    refine hadd.trans ?_
    have hM0 : 0 ≤ Mmin := by dsimp only [Mmin]; positivity
    rw [show (2 * Real.pi)⁻¹ * (Mmin * (Real.pi - δ)) +
        (2 * Real.pi)⁻¹ * (Mmin * (Real.pi - δ)) = Mmin * ((Real.pi - δ) / Real.pi) by
      field_simp [Real.pi_ne_zero]; ring]
    exact mul_le_of_le_one_right hM0 ((div_le_one Real.pi_pos).mpr (by linarith))
  have hGt_le : ‖overpartitionGenFun (t : ℂ)‖ ≤
      (1 / 2 : ℝ) * Real.sqrt (t / Real.pi) * Real.exp (μ / 2) * (1001 / 1000) := by
    rw [overpartitionGenFun_modular_eq (by simp [ht0] : 0 < (t : ℂ).re),
      norm_mul, norm_mul, norm_mul]
    have h1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h2 : ‖((t : ℂ) / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2)‖ = Real.sqrt (t / Real.pi) := by
      have hsq : ((t : ℂ) / (Real.pi : ℂ)) = ((Real.sqrt (t / Real.pi) : ℂ)) ^ 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity : 0 ≤ t / Real.pi)]
        push_cast; rfl
      rw [hsq, sq_cpow_one_half_of_re_pos (by simp [Real.sqrt_pos.mpr (div_pos ht0 Real.pi_pos)]),
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h3 : ‖Complex.exp ((Real.pi : ℂ) ^ 2 / (4 * (t : ℂ)))‖ = Real.exp (μ / 2) := by
      rw [Complex.norm_exp]
      have harg : (Real.pi : ℂ) ^ 2 / (4 * (t : ℂ)) = ((Real.pi ^ 2 / (4 * t) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [harg, Complex.ofReal_re, hpi4t]
    have hw0_eq : ‖Complex.exp (-2 * (Real.pi : ℂ) ^ 2 / (t : ℂ))‖ = Real.exp (-4 * μ) := by
      rw [Complex.norm_exp]
      have harg : -2 * (Real.pi : ℂ) ^ 2 / (t : ℂ) = ((-2 * Real.pi ^ 2 / t : ℝ) : ℂ) := by
        push_cast; rfl
      rw [harg, Complex.ofReal_re]
      congr 1; rw [show -2 * Real.pi ^ 2 / t = -8 * (Real.pi ^ 2 / (4 * t)) by ring, hpi4t]; ring
    have hw0_le : Real.exp (-4 * μ) ≤ 1 / 6000 := by
      rw [show -4 * μ = -(4 * μ) by ring, Real.exp_neg, one_div,
        inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
      have hc := exp_ge_cubic_sixth (by positivity : 0 ≤ 4 * μ)
      have h60 : (60 : ℝ) ≤ 4 * μ := by linarith [hμ_gt]
      have h3600 : (3600 : ℝ) ≤ (4 * μ) ^ 2 :=
        (by norm_num : (3600 : ℝ) = 60 ^ 2).trans_le (pow_le_pow_left₀ (by norm_num) h60 2)
      have h216000 : (216000 : ℝ) ≤ (4 * μ) ^ 3 :=
        (by norm_num : (216000 : ℝ) = 60 ^ 3).trans_le (pow_le_pow_left₀ (by norm_num) h60 3)
      linarith
    have h4 : ‖overpartitionModTail (t : ℂ)‖ ≤ 1001 / 1000 := by
      have hsub := norm_overpartitionModTail_sub_one_le (z := (t : ℂ))
        (hw0_eq.trans_le (hw0_le.trans (by norm_num)))
      rw [hw0_eq] at hsub
      have htri := norm_sub_le (overpartitionModTail (t : ℂ) - 1) (-1)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one] at htri
      have h6 : 6 * Real.exp (-4 * μ) ≤ 1 / 1000 := by linarith
      linarith
    rw [h1, h2, h3]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have hMmin_div : Mmin / T ≤ (11 / 20 : ℝ) * s ^ 3 * Real.exp (-μ / 3) := by
    have hnum_le : Real.exp (t * n) * ‖overpartitionGenFun (t : ℂ)‖ * Real.exp (-μ / 3) ≤
        (1 / 2 : ℝ) * Real.sqrt (t / Real.pi) * Real.exp μ * (1001 / 1000) *
          Real.exp (-μ / 3) := by
      have hexp_μ : Real.exp (t * n) * Real.exp (μ / 2) = Real.exp μ := by
        rw [← Real.exp_add, mul_comm t, hnt, add_halves]
      calc Real.exp (t * n) * ‖overpartitionGenFun (t : ℂ)‖ * Real.exp (-μ / 3)
          ≤ Real.exp (t * n) *
              ((1 / 2 : ℝ) * Real.sqrt (t / Real.pi) * Real.exp (μ / 2) * (1001 / 1000)) *
              Real.exp (-μ / 3) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hGt_le (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ = (1 / 2 : ℝ) * Real.sqrt (t / Real.pi) * (Real.exp (t * n) * Real.exp (μ / 2)) *
              (1001 / 1000) * Real.exp (-μ / 3) := by ring
        _ = _ := by rw [hexp_μ]
    refine (div_le_div_of_nonneg_right hnum_le hT_pos.le).trans ?_
    have halg : ((1 / 2 : ℝ) * Real.sqrt (t / Real.pi) * Real.exp μ * (1001 / 1000) *
          Real.exp (-μ / 3)) / T =
        (((1 / 2 : ℝ) * Real.sqrt (t / Real.pi) * (8 * (n : ℝ))) * (1 - 1 / μ)⁻¹ *
          (1001 / 1000)) * Real.exp (-μ / 3) := by
      change _ / ((1 / (8 * (n : ℝ))) * (1 - 1 / μ) * Real.exp μ) = _
      field_simp [(Real.exp_pos μ).ne', h1_sub_pos.ne', hn0.ne']
    rw [halg]
    have hrad : (1 / 2 : ℝ) * Real.sqrt (t / Real.pi) * (8 * (n : ℝ)) =
        (2 * Real.sqrt 2 / (Real.pi * Real.sqrt Real.pi)) * s ^ 3 := by
      have hlhs : 0 ≤ (1 / 2 : ℝ) * Real.sqrt (t / Real.pi) * (8 * (n : ℝ)) := by positivity
      have hrhs : 0 ≤ (2 * Real.sqrt 2 / (Real.pi * Real.sqrt Real.pi)) * s ^ 3 := by positivity
      rw [← Real.sqrt_sq hlhs, ← Real.sqrt_sq hrhs]; congr 1
      have ht_sq : Real.sqrt (t / Real.pi) ^ 2 = t / Real.pi :=
        Real.sq_sqrt (by positivity : 0 ≤ t / Real.pi)
      have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
      have hs6_sq : (s ^ 3) ^ 2 = μ ^ 3 := by
        rw [show (s ^ 3) ^ 2 = (s ^ 2) ^ 3 by ring, hs_sq]
      have hstep1 : 16 * (t / Real.pi) * (n : ℝ) ^ 2 = 8 * (Real.sqrt n) ^ 3 := by
        have ht_div : t / Real.pi = 1 / (2 * Real.sqrt n) := by
          dsimp only [t, cmT]; field_simp [Real.pi_ne_zero]
        have hn2 : (n : ℝ) ^ 2 = (Real.sqrt n) ^ 4 := by
          calc (n : ℝ) ^ 2 = (Real.sqrt n ^ 2) ^ 2 := by rw [Real.sq_sqrt hn0.le]
            _ = (Real.sqrt n) ^ 4 := by ring
        rw [ht_div, hn2]; field_simp [hsn0.ne']; ring
      calc ((1 / 2 : ℝ) * Real.sqrt (t / Real.pi) * (8 * (n : ℝ))) ^ 2
          = 16 * Real.sqrt (t / Real.pi) ^ 2 * (n : ℝ) ^ 2 := by ring
        _ = 16 * (t / Real.pi) * (n : ℝ) ^ 2 := by rw [ht_sq]
        _ = 8 * (Real.sqrt n) ^ 3 := hstep1
        _ = (4 * 2 / (Real.pi ^ 2 * Real.pi)) * μ ^ 3 := by
            dsimp only [μ, cmMu]; field_simp [Real.pi_ne_zero]; ring
        _ = (4 * Real.sqrt 2 ^ 2 / (Real.pi ^ 2 * Real.sqrt Real.pi ^ 2)) * (s ^ 3) ^ 2 := by
            rw [hs2_sq, hpi_sq, hs6_sq]
        _ = ((2 * Real.sqrt 2 / (Real.pi * Real.sqrt Real.pi)) * s ^ 3) ^ 2 := by ring
    rw [hrad]
    have hs2_ub : Real.sqrt 2 ≤ 283 / 200 := by
      rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩
    have hpi3_lb : 139 / 25 ≤ Real.pi * Real.sqrt Real.pi := by
      have hsp : 177 / 100 ≤ Real.sqrt Real.pi := by
        rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [hpi_lo]
      have hm := mul_le_mul hpi_lo.le hsp (by norm_num) Real.pi_pos.le
      linarith
    have hpref_ub : (2 * Real.sqrt 2 / (Real.pi * Real.sqrt Real.pi)) *
        (1 - 1 / μ)⁻¹ * (1001 / 1000) ≤ 11 / 20 := by
      have hp3_pos : 0 < Real.pi * Real.sqrt Real.pi :=
        mul_pos Real.pi_pos (Real.sqrt_pos.mpr Real.pi_pos)
      have h1 : 2 * Real.sqrt 2 / (Real.pi * Real.sqrt Real.pi) ≤ 283 / 556 := by
        rw [div_le_div_iff₀ hp3_pos (by norm_num)]; linarith
      have h2 : (2 * Real.sqrt 2 / (Real.pi * Real.sqrt Real.pi)) * (1 - 1 / μ)⁻¹ ≤
          (283 / 556 : ℝ) * (15 / 14 : ℝ) :=
        mul_le_mul h1 h1_sub_inv (inv_nonneg.mpr h1_sub_pos.le) (by norm_num)
      have h3 := mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 1001 / 1000)
      exact h3.trans (by norm_num)
    calc (((2 * Real.sqrt 2 / (Real.pi * Real.sqrt Real.pi)) * s ^ 3) * (1 - 1 / μ)⁻¹ *
          (1001 / 1000)) * Real.exp (-μ / 3)
        = ((2 * Real.sqrt 2 / (Real.pi * Real.sqrt Real.pi)) * (1 - 1 / μ)⁻¹ * (1001 / 1000)) *
            s ^ 3 * Real.exp (-μ / 3) := by ring
      _ ≤ (11 / 20 : ℝ) * s ^ 3 * Real.exp (-μ / 3) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpref_ub (by positivity : 0 ≤ s ^ 3))
            (Real.exp_nonneg _)
  have hs_exp_le : s ≤ (53 / 20 : ℝ) * Real.exp (s ^ 2 / 36) := by
    have hquad := exp_ge_quadratic_half (by positivity : 0 ≤ s ^ 2 / 36)
    have hpoly : s ≤ (53 / 20 : ℝ) * (1 + s ^ 2 / 36 + (s ^ 2 / 36) ^ 2 / 2) := by
      have hid : (53 / 20 : ℝ) * (1 + s ^ 2 / 36 + (s ^ 2 / 36) ^ 2 / 2) - s =
          (53 / 51840 : ℝ) * (s ^ 2 - 19) ^ 2 +
            (583 / 5184 : ℝ) * (s - 2592 / 583) ^ 2 + 1751029 / 30222720 := by ring
      have hnn : 0 ≤ (53 / 51840 : ℝ) * (s ^ 2 - 19) ^ 2 +
          (583 / 5184 : ℝ) * (s - 2592 / 583) ^ 2 + 1751029 / 30222720 := by positivity
      linarith
    exact hpoly.trans (mul_le_mul_of_nonneg_left hquad (by norm_num))
  have hs3_le : (11 / 20 : ℝ) * s ^ 3 * Real.exp (-μ / 12) ≤ 41 / 4 := by
    have hcube : s ^ 3 ≤ (53 / 20 : ℝ) ^ 3 * Real.exp (μ / 12) := by
      calc s ^ 3 ≤ ((53 / 20 : ℝ) * Real.exp (s ^ 2 / 36)) ^ 3 :=
            pow_le_pow_left₀ hs0.le hs_exp_le 3
        _ = (53 / 20 : ℝ) ^ 3 * Real.exp (μ / 12) := by
            rw [mul_pow, ← Real.exp_nat_mul, hs_sq]; congr 2; push_cast; ring
    have hcancel : Real.exp (μ / 12) * Real.exp (-μ / 12) = 1 := by
      rw [← Real.exp_add, show μ / 12 + -μ / 12 = 0 by ring, Real.exp_zero]
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcube (by norm_num : (0 : ℝ) ≤ 11 / 20))
      (Real.exp_nonneg (-μ / 12))
    have heq : (11 / 20 : ℝ) * ((53 / 20 : ℝ) ^ 3 * Real.exp (μ / 12)) * Real.exp (-μ / 12) =
        (11 / 20 : ℝ) * (53 / 20 : ℝ) ^ 3 := by
      calc _ = (11 / 20 : ℝ) * (53 / 20 : ℝ) ^ 3 *
              (Real.exp (μ / 12) * Real.exp (-μ / 12)) := by ring
        _ = _ := by rw [hcancel, mul_one]
    rw [heq] at hm
    exact hm.trans (by norm_num)
  refine (div_le_div_of_nonneg_right hsum_min hT_pos.le).trans (hMmin_div.trans ?_)
  have hexp_split : Real.exp (-μ / 3) = Real.exp (-μ / 12) * Real.exp (-μ / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (11 / 20 : ℝ) * s ^ 3 * Real.exp (-μ / 3)
      = ((11 / 20 : ℝ) * s ^ 3 * Real.exp (-μ / 12)) * Real.exp (-μ / 4) := by
        rw [hexp_split]; ring
    _ ≤ (41 / 4 : ℝ) * Real.exp (-μ / 4) :=
        mul_le_mul_of_nonneg_right hs3_le (Real.exp_nonneg _)

private lemma cmErr_modTail {n : ℕ} (hn : 25 ≤ n) :
    let μ := cmMu n
    let δ := (12 / 5 : ℝ) * cmT n
    |(2 * Real.pi)⁻¹ * (∫ θ in (-δ)..δ, (cmTail n θ).re)| / cmMain n ≤
      (7 / 10 : ℝ) * Real.exp (-μ / 4) := by
  intro μ δ
  let s : ℝ := Real.sqrt μ
  let t : ℝ := cmT n
  let T : ℝ := cmMain n
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hμ_gt : 157 / 10 < μ := cmMu_gt hn
  have hμ0 : 0 < μ := by linarith
  have hs0 : 0 < s := Real.sqrt_pos.mpr hμ0
  have hs_sq : s ^ 2 = μ := Real.sq_sqrt hμ0.le
  have hs_ge : 39 / 10 ≤ s := by
    dsimp only [s]; rw [Real.le_sqrt (by norm_num) hμ0.le]; linarith
  have h1_sub_pos : 0 < 1 - 1 / μ := cmOneSubPos hn
  have h1_sub_inv : (1 - 1 / μ)⁻¹ ≤ 15 / 14 := cmOneSubInv_le hn
  have hT_pos : 0 < T := cmMain_pos hn
  have ht0 : 0 < t := by dsimp only [t, cmT]; positivity
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hnt : (n : ℝ) * t = μ / 2 := cmNt (by omega)
  have hpi4t : Real.pi ^ 2 / (4 * t) = μ / 2 := cmPi4t (by omega)
  have hpref8n := cmPref8n (by omega : 1 ≤ n)
  have hsqrt_2pi_le := cmSqrt2pi_le (by omega : 1 ≤ n)
  let Ctail : ℝ := (1 / 2 : ℝ) * (5 / 3 : ℝ) * Real.sqrt (t / Real.pi) * Real.exp μ *
    (6 * Real.exp (-(100 / 169 : ℝ) * μ))
  have hpt_tail : ∀ θ ∈ uIoc (-δ) δ, |(cmTail n θ).re| ≤ Ctail := fun θ hθ ↦ by
    rw [uIoc_of_le (by linarith)] at hθ
    refine (Complex.abs_re_le_norm _).trans ?_
    dsimp only [cmTail, cmMod]
    let z : ℂ := (t : ℂ) - Complex.I * (θ : ℂ)
    have hzr : z.re = t := by
      dsimp only [z]
      simp only [sub_re, mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul]
      ring
    have hzi : z.im = -θ := by
      dsimp only [z]
      simp only [sub_im, mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
      ring
    have hz_nsq : Complex.normSq z = t ^ 2 + θ ^ 2 := by
      rw [Complex.normSq_apply, hzr, hzi]; ring
    have hθ2 : θ ^ 2 ≤ (144 / 25 : ℝ) * t ^ 2 := by
      have h : |θ| ≤ δ := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
      have hsq : θ ^ 2 ≤ δ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hδ0])
      exact hsq.trans_eq (by dsimp only [δ]; ring)
    have hz_nsq_le : Complex.normSq z ≤ (169 / 25 : ℝ) * t ^ 2 := by linarith
    have hz_nsq_pos : 0 < Complex.normSq z := by rw [hz_nsq]; positivity
    have hw_norm : ‖Complex.exp (-2 * (Real.pi : ℂ) ^ 2 / z)‖ ≤
        Real.exp (-(100 / 169 : ℝ) * μ) := by
      rw [Complex.norm_exp, Real.exp_le_exp]
      have hre : (-2 * (Real.pi : ℂ) ^ 2 / z).re = -(2 * Real.pi ^ 2 * t / Complex.normSq z) := by
        rw [div_eq_mul_inv, show -2 * (Real.pi : ℂ) ^ 2 = ((-2 * Real.pi ^ 2 : ℝ) : ℂ) by
          push_cast; ring, Complex.re_ofReal_mul, Complex.inv_re, hzr]
        ring
      rw [hre]
      have hge : (25 / 169 : ℝ) * (2 * Real.pi ^ 2 / t) ≤
          2 * Real.pi ^ 2 * t / Complex.normSq z := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hz_nsq_pos]
        have hm := mul_le_mul_of_nonneg_left hz_nsq_le (by positivity : 0 ≤ 25 * (2 * Real.pi ^ 2))
        linarith
      have hval : (25 / 169 : ℝ) * (2 * Real.pi ^ 2 / t) = (100 / 169 : ℝ) * μ := by
        rw [show 2 * Real.pi ^ 2 / t = 8 * (Real.pi ^ 2 / (4 * t)) by ring, hpi4t]; ring
      linarith
    have hw_18 : ‖Complex.exp (-2 * (Real.pi : ℂ) ^ 2 / z)‖ ≤ 1 / 8 := by
      refine hw_norm.trans ?_
      rw [show -(100 / 169 : ℝ) * μ = -((100 / 169 : ℝ) * μ) by ring, Real.exp_neg, one_div,
        inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp ((100 / 169 : ℝ) * μ), hμ_gt]
    have hmt := (norm_overpartitionModTail_sub_one_le hw_18).trans
      (mul_le_mul_of_nonneg_left hw_norm (by norm_num))
    have hmMod_norm : ‖Complex.exp (z * (n : ℂ)) *
        ((1 / 2 : ℂ) * (z / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2) *
          Complex.exp ((Real.pi : ℂ) ^ 2 / (4 * z)))‖ ≤
        (1 / 2 : ℝ) * (5 / 3 : ℝ) * Real.sqrt (t / Real.pi) * Real.exp μ := by
      rw [norm_mul, norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      have hcpow_norm : ‖(z / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2)‖ ≤
          (5 / 3 : ℝ) * Real.sqrt (t / Real.pi) := by
        have hsq : ‖(z / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2)‖ ^ 2 = ‖z‖ / Real.pi := by
          rw [← norm_pow, cpow_one_half_sq, norm_div, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le]
        have hnorm_z : ‖z‖ ≤ (13 / 5 : ℝ) * t := by
          rw [Complex.norm_def, Real.sqrt_le_iff]
          exact ⟨by positivity, hz_nsq_le.trans_eq (by ring)⟩
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ t / Real.pi)]
        have h1 : ‖z‖ / Real.pi ≤ (13 / 5 : ℝ) * (t / Real.pi) := by
          rw [div_le_iff₀ Real.pi_pos]
          calc ‖z‖ ≤ (13 / 5 : ℝ) * t := hnorm_z
            _ = (13 / 5 : ℝ) * (t / Real.pi) * Real.pi := by field_simp [Real.pi_ne_zero]
        have htp_nn : 0 ≤ t / Real.pi := (div_pos ht0 Real.pi_pos).le
        linarith
      have hexp_norm : ‖Complex.exp (z * (n : ℂ))‖ *
          ‖Complex.exp ((Real.pi : ℂ) ^ 2 / (4 * z))‖ ≤ Real.exp μ := by
        rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
        have hre1 : (z * (n : ℂ)).re = μ / 2 := by
          have h : (z * (n : ℂ)).re = t * n := by
            rw [mul_re, hzr, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
          rw [h, mul_comm, hnt]
        have hre2 : ((Real.pi : ℂ) ^ 2 / (4 * z)).re ≤ μ / 2 := by
          rw [show (Real.pi : ℂ) ^ 2 / (4 * z) = ((Real.pi ^ 2 / 4 : ℝ) : ℂ) * z⁻¹ by
            rw [div_eq_mul_inv, mul_inv]; push_cast; ring,
            Complex.re_ofReal_mul, Complex.inv_re, hzr]
          have ht_le : t / Complex.normSq z ≤ 1 / t := by
            rw [div_le_div_iff₀ hz_nsq_pos ht0, hz_nsq]; linarith [sq_nonneg θ]
          calc (Real.pi ^ 2 / 4) * (t / Complex.normSq z)
              ≤ (Real.pi ^ 2 / 4) * (1 / t) :=
                mul_le_mul_of_nonneg_left ht_le (by positivity)
            _ = μ / 2 := by rw [← hpi4t]; ring
        linarith
      calc ‖Complex.exp (z * (n : ℂ))‖ *
            (1 / 2 * ‖(z / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2)‖ *
              ‖Complex.exp ((Real.pi : ℂ) ^ 2 / (4 * z))‖)
          = (1 / 2) * ‖(z / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2)‖ *
              (‖Complex.exp (z * (n : ℂ))‖ * ‖Complex.exp ((Real.pi : ℂ) ^ 2 / (4 * z))‖) := by
            ring
        _ ≤ (1 / 2) * ((5 / 3) * Real.sqrt (t / Real.pi)) * Real.exp μ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcpow_norm (by norm_num)) hexp_norm
              (by positivity) (by positivity)
        _ = _ := by ring
    change ‖(Complex.exp (z * (n : ℂ)) *
      ((1 / 2 : ℂ) * (z / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2) *
        Complex.exp ((Real.pi : ℂ) ^ 2 / (4 * z)))) * (overpartitionModTail z - 1)‖ ≤ Ctail
    rw [norm_mul]
    exact mul_le_mul hmMod_norm hmt (norm_nonneg _) (by positivity)
  have hint_le : |(2 * Real.pi)⁻¹ * (∫ θ in (-δ)..δ, (cmTail n θ).re)| ≤ (δ / Real.pi) * Ctail := by
    have h2pi_pos : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (by positivity : 0 < 2 * Real.pi)
    rw [abs_mul, abs_of_pos h2pi_pos]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -δ) (b := δ)
      (C := Ctail) fun θ hθ ↦ by rw [Real.norm_eq_abs]; exact hpt_tail θ hθ
    rw [Real.norm_eq_abs, show |δ - -δ| = 2 * δ by rw [abs_of_pos (by linarith)]; ring] at h
    calc (2 * Real.pi)⁻¹ * |∫ θ in (-δ)..δ, (cmTail n θ).re|
        ≤ (2 * Real.pi)⁻¹ * (Ctail * (2 * δ)) :=
          mul_le_mul_of_nonneg_left h h2pi_pos.le
      _ = (δ / Real.pi) * Ctail := by field_simp [Real.pi_ne_zero]
  refine (div_le_div_of_nonneg_right hint_le hT_pos.le).trans ?_
  have hsimp : ((δ / Real.pi) * Ctail) / T =
      24 * ((t * Real.sqrt (t / Real.pi) / (2 * Real.pi)) * (8 * (n : ℝ))) *
        (1 - 1 / μ)⁻¹ * Real.exp (-(100 / 169 : ℝ) * μ) := by
    change ((12 / 5 * t / Real.pi) * Ctail) / ((1 / (8 * (n : ℝ))) * (1 - 1 / μ) * Real.exp μ) = _
    dsimp only [Ctail]
    field_simp [Real.pi_ne_zero, (Real.exp_pos μ).ne', h1_sub_pos.ne', hn0.ne']; ring
  rw [hsimp, hpref8n]
  have hpref2 : 24 * Real.sqrt (2 * μ / Real.pi) * (1 - 1 / μ)⁻¹ ≤ (144 / 7 : ℝ) * s := by
    have hm1 : 24 * Real.sqrt (2 * μ / Real.pi) ≤ (96 / 5 : ℝ) * s := by linarith [hsqrt_2pi_le]
    have hm2 := mul_le_mul hm1 h1_sub_inv (inv_nonneg.mpr h1_sub_pos.le)
      (by positivity : 0 ≤ (96 / 5 : ℝ) * s)
    linarith
  have hexp2 : Real.exp (-(100 / 169 : ℝ) * μ) ≤
      Real.exp (-μ / 3) * Real.exp (-μ / 4) := by
    rw [← Real.exp_add, Real.exp_le_exp]; linarith
  have hs_exp2 : (144 / 7 : ℝ) * s * Real.exp (-μ / 3) ≤ 7 / 10 := by
    rw [show -μ / 3 = -(s ^ 2 / 3) by rw [hs_sq]; ring, Real.exp_neg,
      mul_inv_le_iff₀ (Real.exp_pos _)]
    have hpow3 : (1 + (s ^ 2 / 9) + (s ^ 2 / 9) ^ 2 / 2 + (s ^ 2 / 9) ^ 3 / 6) ^ 3 ≤
        Real.exp (s ^ 2 / 3) := by
      calc _ ≤ (Real.exp (s ^ 2 / 9)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) (exp_ge_cubic_sixth (by positivity)) 3
        _ = Real.exp (s ^ 2 / 3) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow3 (by norm_num : (0 : ℝ) ≤ 7 / 10))
    let u : ℝ := s - 39 / 10
    have hu : 0 ≤ u := by dsimp only [u]; linarith
    rw [show s = 39 / 10 + u by dsimp only [u]; ring]
    suffices hpos : 0 ≤ (7 / 10 : ℝ) *
        (1 + ((39 / 10 + u) ^ 2 / 9) + ((39 / 10 + u) ^ 2 / 9) ^ 2 / 2 +
          ((39 / 10 + u) ^ 2 / 9) ^ 3 / 6) ^ 3 - (144 / 7 : ℝ) * (39 / 10 + u) by linarith
    ring_nf; positivity
  calc 24 * Real.sqrt (2 * μ / Real.pi) * (1 - 1 / μ)⁻¹ * Real.exp (-(100 / 169 : ℝ) * μ)
      ≤ ((144 / 7 : ℝ) * s) * (Real.exp (-μ / 3) * Real.exp (-μ / 4)) :=
        mul_le_mul hpref2 hexp2 (Real.exp_nonneg _) (by positivity)
    _ = ((144 / 7 : ℝ) * s * Real.exp (-μ / 3)) * Real.exp (-μ / 4) := by ring
    _ ≤ (7 / 10 : ℝ) * Real.exp (-μ / 4) :=
        mul_le_mul_of_nonneg_right hs_exp2 (Real.exp_nonneg _)

private lemma cmErr_horiz {n : ℕ} (hn : 25 ≤ n) :
    let μ := cmMu n
    let t := cmT n
    let a := 3 / Real.sqrt 5
    let b := 2 / Real.sqrt 5
    |(t * Real.sqrt (t / Real.pi) / (2 * Real.pi)) *
        (((∫ s_param in (0 : ℝ)..1,
              wKernel μ ((1 + s_param * (a - 1) : ℝ) + Complex.I * (b : ℂ)) *
                ((a - 1 : ℝ) : ℂ)) -
            (∫ s_param in (0 : ℝ)..1,
              wKernel μ ((1 + s_param * (a - 1) : ℝ) - Complex.I * (b : ℂ)) *
                ((a - 1 : ℝ) : ℂ))) / Complex.I).re| / cmMain n ≤
      (7 / 4 : ℝ) * Real.exp (-μ / 4) := by
  intro μ t a b
  let s : ℝ := Real.sqrt μ
  let T : ℝ := cmMain n
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hμ_gt : 157 / 10 < μ := cmMu_gt hn
  have hμ0 : 0 < μ := by linarith
  have hs_sq : s ^ 2 = μ := Real.sq_sqrt hμ0.le
  have hs_ge : 39 / 10 ≤ s := by
    dsimp only [s]; rw [Real.le_sqrt (by norm_num) hμ0.le]; linarith
  have h1_sub_pos : 0 < 1 - 1 / μ := cmOneSubPos hn
  have h1_sub_inv : (1 - 1 / μ)⁻¹ ≤ 15 / 14 := cmOneSubInv_le hn
  have hT_pos : 0 < T := cmMain_pos hn
  have ht0 : 0 < t := by dsimp only [t, cmT]; positivity
  have hpref8n := cmPref8n (by omega : 1 ≤ n)
  have hsqrt_2pi_le := cmSqrt2pi_le (by omega : 1 ≤ n)
  have hs5_lb : (223 / 100 : ℝ) ≤ Real.sqrt 5 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have ha_gt1 : 1 < a := by
    dsimp only [a]; rw [one_lt_div (Real.sqrt_pos.mpr (by norm_num))]
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have ha_sub_le : a - 1 ≤ 7 / 20 := by
    dsimp only [a]
    have h : 3 / Real.sqrt 5 ≤ 3 / (223 / 100) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs5_lb
    linarith
  have hb_sq : b ^ 2 = 4 / 5 := by
    dsimp only [b]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ha_sq : a ^ 2 = 9 / 5 := by
    dsimp only [a]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hseg_bound : ∀ y : ℝ, y ^ 2 = 4 / 5 →
      ‖∫ s_param in (0 : ℝ)..1,
        wKernel μ ((1 + s_param * (a - 1) : ℝ) + Complex.I * (y : ℂ)) * ((a - 1 : ℝ) : ℂ)‖ ≤
        (13 / 5 : ℝ) * (7 / 20 : ℝ) * Real.exp ((53 / 81 : ℝ) * μ) := fun y hy2 ↦ by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun s_param : ℝ ↦
        wKernel μ ((1 + s_param * (a - 1) : ℝ) + Complex.I * (y : ℂ)) * ((a - 1 : ℝ) : ℂ))
      (C := (13 / 5 : ℝ) * (7 / 20 : ℝ) * Real.exp ((53 / 81 : ℝ) * μ)) fun sp hsp ↦ by
        rw [uIoc_of_le zero_le_one] at hsp
        let x : ℝ := 1 + sp * (a - 1)
        have hx_lo : 1 ≤ x := by
          dsimp only [x]; linarith [mul_nonneg hsp.1.le (by linarith : 0 ≤ a - 1)]
        have hx_hi : x ≤ a := by
          dsimp only [x]
          have hm := mul_le_of_le_one_left (by linarith : 0 ≤ a - 1) hsp.2
          linarith
        have hx2_lo : 1 ≤ x ^ 2 := by
          simpa using pow_le_pow_left₀ zero_le_one hx_lo 2
        have hx2_hi : x ^ 2 ≤ 9 / 5 := by
          have hsq : x ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by linarith) hx_hi 2
          linarith
        let w : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
        have hw2_eq : w ^ 2 = ((x ^ 2 - y ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * x * y : ℝ) : ℂ) := by
          dsimp only [w]
          calc ((x : ℂ) + Complex.I * (y : ℂ)) ^ 2
              = (x : ℂ) ^ 2 + Complex.I ^ 2 * (y : ℂ) ^ 2 +
                  Complex.I * (2 * (x : ℂ) * (y : ℂ)) := by ring
            _ = _ := by rw [Complex.I_sq]; push_cast; ring
        have hw2_nsq : Complex.normSq (w ^ 2) = (x ^ 2 + y ^ 2) ^ 2 := by
          rw [hw2_eq, Complex.normSq_apply]
          simp only [add_re, Complex.ofReal_re, mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, zero_mul, sub_zero, add_im, mul_im, one_mul, zero_add]
          ring
        have hw2_norm : ‖w ^ 2‖ ≤ 13 / 5 := by
          rw [Complex.norm_def, hw2_nsq, Real.sqrt_sq (by positivity : 0 ≤ x ^ 2 + y ^ 2)]
          linarith
        have hw_re : (w ^ 2 + (w ^ 2)⁻¹).re ≤ 106 / 81 := by
          have hre_eq : (w ^ 2 + (w ^ 2)⁻¹).re =
              (x ^ 2 - y ^ 2) + (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2 := by
            rw [add_re, Complex.inv_re, hw2_nsq, hw2_eq]
            simp only [add_re, Complex.ofReal_re, mul_re, Complex.I_re, Complex.I_im,
              Complex.ofReal_im, zero_mul]
            ring
          rw [hre_eq]
          have h1 : x ^ 2 - y ^ 2 ≤ 1 := by linarith
          have h3 : (9 / 5 : ℝ) ^ 2 ≤ (x ^ 2 + y ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) (by linarith : 9 / 5 ≤ x ^ 2 + y ^ 2) 2
          have h4 : (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2 ≤ 1 / (9 / 5 : ℝ) ^ 2 :=
            div_le_div₀ (by norm_num) h1 (by norm_num) h3
          linarith
        change ‖wKernel μ w * ((a - 1 : ℝ) : ℂ)‖ ≤ _
        rw [wKernel_def]
        rw [norm_mul, norm_mul, Complex.norm_exp, Complex.re_ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith : 0 ≤ a - 1)]
        have hexp_le : Real.exp ((μ / 2) * (w ^ 2 + (w ^ 2)⁻¹).re) ≤
            Real.exp ((53 / 81 : ℝ) * μ) := by
          rw [Real.exp_le_exp]
          exact (mul_le_mul_of_nonneg_left hw_re (by positivity)).trans_eq (by ring)
        exact (mul_le_mul (mul_le_mul hw2_norm hexp_le (Real.exp_nonneg _) (by norm_num))
          ha_sub_le (by linarith) (by positivity)).trans_eq (by ring)
    simpa using h
  have hb_top := hseg_bound b hb_sq
  have hb_bot : ‖∫ s_param in (0 : ℝ)..1,
      wKernel μ ((1 + s_param * (a - 1) : ℝ) - Complex.I * (b : ℂ)) * ((a - 1 : ℝ) : ℂ)‖ ≤
      (13 / 5 : ℝ) * (7 / 20 : ℝ) * Real.exp ((53 / 81 : ℝ) * μ) := by
    simpa only [Complex.ofReal_neg, mul_neg, ← sub_eq_add_neg] using
      hseg_bound (-b) (by rw [neg_sq, hb_sq])
  have hnum_le : |(t * Real.sqrt (t / Real.pi) / (2 * Real.pi)) *
      (((∫ s_param in (0 : ℝ)..1,
            wKernel μ ((1 + s_param * (a - 1) : ℝ) + Complex.I * (b : ℂ)) *
              ((a - 1 : ℝ) : ℂ)) -
          (∫ s_param in (0 : ℝ)..1,
            wKernel μ ((1 + s_param * (a - 1) : ℝ) - Complex.I * (b : ℂ)) *
              ((a - 1 : ℝ) : ℂ))) / Complex.I).re| ≤
      (t * Real.sqrt (t / Real.pi) / (2 * Real.pi)) *
        ((91 / 50 : ℝ) * Real.exp ((53 / 81 : ℝ) * μ)) := by
    have hp_pos : 0 < t * Real.sqrt (t / Real.pi) / (2 * Real.pi) := by positivity
    rw [abs_mul, abs_of_pos hp_pos]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) hp_pos.le
    rw [norm_div, Complex.norm_I, div_one]
    exact (norm_sub_le _ _).trans (by linarith)
  refine (div_le_div_of_nonneg_right hnum_le hT_pos.le).trans ?_
  have hsimp : ((t * Real.sqrt (t / Real.pi) / (2 * Real.pi)) *
        ((91 / 50 : ℝ) * Real.exp ((53 / 81 : ℝ) * μ))) / T =
      ((t * Real.sqrt (t / Real.pi) / (2 * Real.pi)) * (8 * (n : ℝ))) *
        (91 / 50 : ℝ) * (1 - 1 / μ)⁻¹ * Real.exp (-(28 / 81 : ℝ) * μ) := by
    change _ / ((1 / (8 * (n : ℝ))) * (1 - 1 / μ) * Real.exp μ) = _
    rw [show -(28 / 81 : ℝ) * μ = (53 / 81 : ℝ) * μ - μ by ring, Real.exp_sub]
    field_simp [(Real.exp_pos μ).ne', h1_sub_pos.ne', hn0.ne']
  rw [hsimp, hpref8n]
  have hpref3 : Real.sqrt (2 * μ / Real.pi) * (91 / 50 : ℝ) * (1 - 1 / μ)⁻¹ ≤
      (39 / 25 : ℝ) * s := by
    have hm1 : Real.sqrt (2 * μ / Real.pi) * (91 / 50 : ℝ) ≤ (182 / 125 : ℝ) * s := by
      linarith [hsqrt_2pi_le]
    have hm2 := mul_le_mul hm1 h1_sub_inv (inv_nonneg.mpr h1_sub_pos.le)
      (by positivity : 0 ≤ (182 / 125 : ℝ) * s)
    linarith
  have hexp3 : Real.exp (-(28 / 81 : ℝ) * μ) ≤
      Real.exp (-(9 / 100 : ℝ) * μ) * Real.exp (-μ / 4) := by
    rw [← Real.exp_add, Real.exp_le_exp]; linarith
  have hs_exp3 : (39 / 25 : ℝ) * s * Real.exp (-(9 / 100 : ℝ) * μ) ≤ 7 / 4 := by
    rw [show -(9 / 100 : ℝ) * μ = -((9 / 100 : ℝ) * s ^ 2) by rw [hs_sq]; ring, Real.exp_neg,
      mul_inv_le_iff₀ (Real.exp_pos _)]
    have hpow2 : (1 + (9 / 200 : ℝ) * s ^ 2 + ((9 / 200 : ℝ) * s ^ 2) ^ 2 / 2 +
        ((9 / 200 : ℝ) * s ^ 2) ^ 3 / 6) ^ 2 ≤ Real.exp ((9 / 100 : ℝ) * s ^ 2) := by
      calc _ ≤ (Real.exp ((9 / 200 : ℝ) * s ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (exp_ge_cubic_sixth (by positivity)) 2
        _ = Real.exp ((9 / 100 : ℝ) * s ^ 2) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow2 (by norm_num : (0 : ℝ) ≤ 7 / 4))
    let u : ℝ := s - 39 / 10
    have hu : 0 ≤ u := by dsimp only [u]; linarith
    rw [show s = 39 / 10 + u by dsimp only [u]; ring]
    suffices hpos : 0 ≤ (7 / 4 : ℝ) *
        (1 + (9 / 200 : ℝ) * (39 / 10 + u) ^ 2 +
          ((9 / 200 : ℝ) * (39 / 10 + u) ^ 2) ^ 2 / 2 +
          ((9 / 200 : ℝ) * (39 / 10 + u) ^ 2) ^ 3 / 6) ^ 2 -
        (39 / 25 : ℝ) * (39 / 10 + u) by linarith
    ring_nf; positivity
  calc Real.sqrt (2 * μ / Real.pi) * (91 / 50 : ℝ) * (1 - 1 / μ)⁻¹ *
        Real.exp (-(28 / 81 : ℝ) * μ)
      ≤ ((39 / 25 : ℝ) * s) * (Real.exp (-(9 / 100 : ℝ) * μ) * Real.exp (-μ / 4)) :=
        mul_le_mul hpref3 hexp3 (Real.exp_nonneg _) (by positivity)
    _ = ((39 / 25 : ℝ) * s * Real.exp (-(9 / 100 : ℝ) * μ)) * Real.exp (-μ / 4) := by ring
    _ ≤ (7 / 4 : ℝ) * Real.exp (-μ / 4) :=
        mul_le_mul_of_nonneg_right hs_exp3 (Real.exp_nonneg _)

private lemma cmErr_vertTail {n : ℕ} (hn : 25 ≤ n) :
    let μ := cmMu n
    let t := cmT n
    let b := 2 / Real.sqrt 5
    |-(t * Real.sqrt (t / Real.pi) / (2 * Real.pi)) *
        ((∫ u in Iic (-b), wKernel μ (1 + Complex.I * (u : ℂ))).re +
          (∫ u in Ioi b, wKernel μ (1 + Complex.I * (u : ℂ))).re)| / cmMain n ≤
      (1 / 10 : ℝ) * Real.exp (-μ / 4) := by
  intro μ t b
  let T : ℝ := cmMain n
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hμ_gt : 157 / 10 < μ := cmMu_gt hn
  have hμ0 : 0 < μ := by linarith
  have h1_sub_pos : 0 < 1 - 1 / μ := cmOneSubPos hn
  have h1_sub_inv : (1 - 1 / μ)⁻¹ ≤ 15 / 14 := cmOneSubInv_le hn
  have hT_pos : 0 < T := cmMain_pos hn
  have ht0 : 0 < t := by dsimp only [t, cmT]; positivity
  have hpref8n := cmPref8n (by omega : 1 ≤ n)
  let gDom : ℝ → ℝ := fun u ↦
    (2 : ℝ) * Real.exp ((187 / 810 : ℝ) * μ) * Real.exp (-(μ / 16) * u ^ 2)
  have hgDom_int : Integrable gDom :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < μ / 16)).const_mul _
  have hb_sq : b ^ 2 = 4 / 5 := by
    dsimp only [b]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hpt_v : ∀ u : ℝ, 4 / 5 ≤ u ^ 2 →
      ‖wKernel μ (1 + Complex.I * (u : ℂ))‖ ≤ gDom u := fun u hu2 ↦ by
    rw [wKernel_def]; dsimp only [gDom]
    have hw2 : ‖(1 + Complex.I * (u : ℂ)) ^ 2‖ = 1 + u ^ 2 := by
      rw [norm_pow, Complex.norm_def, Complex.normSq_apply]
      have hnsq : ((1 : ℂ) + Complex.I * (u : ℂ)).re * ((1 : ℂ) + Complex.I * (u : ℂ)).re +
          ((1 : ℂ) + Complex.I * (u : ℂ)).im * ((1 : ℂ) + Complex.I * (u : ℂ)).im =
          1 + u ^ 2 := by
        simp only [add_re, one_re, mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
          Complex.I_im, Complex.ofReal_im, add_im, one_im, mul_im, one_mul]
        ring
      rw [hnsq]; exact Real.sq_sqrt (add_nonneg zero_le_one (sq_nonneg u))
    rw [norm_mul, hw2, Complex.norm_exp, Complex.re_ofReal_mul, wLine_phase_re u]
    have hfrac : (1 - u ^ 2) / (1 + u ^ 2) ^ 2 ≤ 5 / 81 := by
      rcases le_or_gt (u ^ 2) 1 with h1 | h1
      · have hnum : 1 - u ^ 2 ≤ 1 / 5 := by linarith
        have hden : (9 / 5 : ℝ) ^ 2 ≤ (1 + u ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (by linarith : 9 / 5 ≤ 1 + u ^ 2) 2
        exact (div_le_div₀ (by norm_num) hnum (by norm_num) hden).trans_eq (by norm_num)
      · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans (by norm_num)
    have hre_le : (μ / 2) * ((1 - u ^ 2) * (1 + 1 / (1 + u ^ 2) ^ 2)) ≤
        (187 / 810 : ℝ) * μ - (μ / 8) * u ^ 2 := by
      have h1 : (1 - u ^ 2) * (1 + 1 / (1 + u ^ 2) ^ 2) =
          1 - u ^ 2 + (1 - u ^ 2) / (1 + u ^ 2) ^ 2 := by ring
      have hm := mul_le_mul_of_nonneg_left
        (by linarith : (1 - u ^ 2) * (1 + 1 / (1 + u ^ 2) ^ 2) ≤ 86 / 81 - u ^ 2)
        (by positivity : 0 ≤ μ / 2)
      have hmu_u2 : 0 ≤ (3 / 8 : ℝ) * μ * (u ^ 2 - 4 / 5) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have hexp_u : (1 + u ^ 2) * Real.exp (-(μ / 16) * u ^ 2) ≤ 2 := by
      rw [show -(μ / 16) * u ^ 2 = -((μ / 16) * u ^ 2) by ring, Real.exp_neg,
        mul_inv_le_iff₀ (Real.exp_pos _)]
      have h := Real.add_one_le_exp ((μ / 16) * u ^ 2)
      have hm : u ^ 2 ≤ 2 * ((μ / 16) * u ^ 2) := by
        have hmu8 : 1 ≤ 2 * (μ / 16) := by linarith [hμ_gt]
        exact (one_mul (u ^ 2)).symm.trans_le
          ((mul_le_mul_of_nonneg_right hmu8 (sq_nonneg u)).trans_eq (by ring))
      linarith
    calc (1 + u ^ 2) * Real.exp ((μ / 2) * ((1 - u ^ 2) * (1 + 1 / (1 + u ^ 2) ^ 2)))
        ≤ (1 + u ^ 2) * Real.exp ((187 / 810 : ℝ) * μ - (μ / 8) * u ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre_le) (by positivity)
      _ = ((1 + u ^ 2) * Real.exp (-(μ / 16) * u ^ 2)) *
            (Real.exp ((187 / 810 : ℝ) * μ) * Real.exp (-(μ / 16) * u ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
      _ ≤ 2 * (Real.exp ((187 / 810 : ℝ) * μ) * Real.exp (-(μ / 16) * u ^ 2)) :=
          mul_le_mul_of_nonneg_right hexp_u (by positivity)
      _ = _ := by ring
  have hwK_cont : Continuous fun u : ℝ ↦ wKernel μ (1 + Complex.I * (u : ℂ)) := by
    have hc : Continuous fun u : ℝ ↦ (1 : ℂ) + Complex.I * (u : ℂ) := by fun_prop
    simp_rw [wKernel_def]
    exact (hc.pow 2).mul (Complex.continuous_exp.comp (continuous_const.mul
      ((hc.pow 2).add ((hc.pow 2).inv₀ fun u ↦ pow_ne_zero 2 fun h0 ↦ by
        have hre := congrArg Complex.re h0; simp at hre))))
  have hset_le : ∀ S : Set ℝ, MeasurableSet S → (∀ u ∈ S, 4 / 5 ≤ u ^ 2) →
      |(∫ u in S, wKernel μ (1 + Complex.I * (u : ℂ))).re| ≤ ∫ u : ℝ, gDom u :=
    fun S hS hSu ↦ by
      refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
      calc ∫ u in S, ‖wKernel μ (1 + Complex.I * (u : ℂ))‖
          ≤ ∫ u in S, gDom u :=
            setIntegral_mono_on
              ((hgDom_int.integrableOn).mono' hwK_cont.norm.aestronglyMeasurable.restrict
                ((ae_restrict_iff' hS).mpr (Eventually.of_forall fun u hu ↦ by
                  rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_v u (hSu u hu))))
              hgDom_int.integrableOn hS fun u hu ↦ hpt_v u (hSu u hu)
        _ ≤ ∫ u : ℝ, gDom u :=
            setIntegral_le_integral hgDom_int
              (Eventually.of_forall fun u ↦ by dsimp [gDom]; positivity)
  have hIic := hset_le (Iic (-b)) (measurableSet_Iic (a := -b)) fun u hu ↦ by
    rw [mem_Iic] at hu
    have hb0 : 0 < b := by dsimp only [b]; positivity
    have hsq : b ^ 2 ≤ u ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_pos hb0, abs_of_neg (by linarith)]; linarith)
    linarith
  have hIoi := hset_le (Ioi b) (measurableSet_Ioi (a := b)) fun u hu ↦ by
    rw [mem_Ioi] at hu
    have hb0 : 0 < b := by dsimp only [b]; positivity
    have hsq : b ^ 2 ≤ u ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_pos hb0, abs_of_pos (by linarith)]; exact hu.le)
    linarith
  have hgDom_eval : ∫ u : ℝ, gDom u =
      2 * Real.exp ((187 / 810 : ℝ) * μ) * (4 * Real.sqrt (Real.pi / μ)) := by
    dsimp only [gDom]
    rw [integral_const_mul, integral_gaussian (μ / 16),
      show Real.pi / (μ / 16) = 4 ^ 2 * (Real.pi / μ) by field_simp [hμ0.ne']; ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hnum4 : |-(t * Real.sqrt (t / Real.pi) / (2 * Real.pi)) *
      ((∫ u in Iic (-b), wKernel μ (1 + Complex.I * (u : ℂ))).re +
        (∫ u in Ioi b, wKernel μ (1 + Complex.I * (u : ℂ))).re)| ≤
      (t * Real.sqrt (t / Real.pi) / (2 * Real.pi)) *
        (16 * Real.exp ((187 / 810 : ℝ) * μ) * Real.sqrt (Real.pi / μ)) := by
    have hp_pos : 0 < t * Real.sqrt (t / Real.pi) / (2 * Real.pi) := by positivity
    rw [abs_mul, abs_neg, abs_of_pos hp_pos]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hp_pos.le
    linarith [hgDom_eval]
  refine (div_le_div_of_nonneg_right hnum4 hT_pos.le).trans ?_
  have hsimp4 : ((t * Real.sqrt (t / Real.pi) / (2 * Real.pi)) *
        (16 * Real.exp ((187 / 810 : ℝ) * μ) * Real.sqrt (Real.pi / μ))) / T =
      ((t * Real.sqrt (t / Real.pi) / (2 * Real.pi)) * (8 * (n : ℝ)) * Real.sqrt (Real.pi / μ)) *
        16 * (1 - 1 / μ)⁻¹ * Real.exp (-(623 / 810 : ℝ) * μ) := by
    change _ / ((1 / (8 * (n : ℝ))) * (1 - 1 / μ) * Real.exp μ) = _
    rw [show -(623 / 810 : ℝ) * μ = (187 / 810 : ℝ) * μ - μ by ring, Real.exp_sub]
    field_simp [(Real.exp_pos μ).ne', h1_sub_pos.ne', hn0.ne']
  rw [hsimp4, hpref8n]
  have hrad_cancel : Real.sqrt (2 * μ / Real.pi) * Real.sqrt (Real.pi / μ) = Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [Real.pi_ne_zero, hμ0.ne']
  rw [hrad_cancel]
  have hs2_ub : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hexp4 : Real.exp (-(623 / 810 : ℝ) * μ) ≤ (1 / 300 : ℝ) * Real.exp (-μ / 4) := by
    rw [show -(623 / 810 : ℝ) * μ = -((841 / 1620 : ℝ) * μ) + (-μ / 4) by ring, Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
    have h := exp_ge_cubic_sixth (by positivity : 0 ≤ (841 / 3240 : ℝ) * μ)
    have hp2 : (1 + (841 / 3240 : ℝ) * μ + ((841 / 3240 : ℝ) * μ) ^ 2 / 2 +
        ((841 / 3240 : ℝ) * μ) ^ 3 / 6) ^ 2 ≤ Real.exp ((841 / 1620 : ℝ) * μ) := by
      calc _ ≤ (Real.exp ((841 / 3240 : ℝ) * μ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h 2
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hlo4 : (300 : ℝ) ≤ (1 + (841 / 3240 : ℝ) * (157 / 10) +
        ((841 / 3240 : ℝ) * (157 / 10)) ^ 2 / 2 +
        ((841 / 3240 : ℝ) * (157 / 10)) ^ 3 / 6) ^ 2 := by norm_num
    have hm4 : (1 + (841 / 3240 : ℝ) * (157 / 10) +
        ((841 / 3240 : ℝ) * (157 / 10)) ^ 2 / 2 +
        ((841 / 3240 : ℝ) * (157 / 10)) ^ 3 / 6) ^ 2 ≤
        (1 + (841 / 3240 : ℝ) * μ + ((841 / 3240 : ℝ) * μ) ^ 2 / 2 +
          ((841 / 3240 : ℝ) * μ) ^ 3 / 6) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have h1 : (157 / 10 : ℝ) ≤ μ := hμ_gt.le
      have h2 : (157 / 10 : ℝ) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      have h3 : (157 / 10 : ℝ) ^ 3 ≤ μ ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      linarith
    exact (hlo4.trans hm4).trans hp2
  have hconst4 : Real.sqrt 2 * 16 * (1 - 1 / μ)⁻¹ ≤ 30 := by
    have hm := mul_le_mul (by linarith : Real.sqrt 2 * 16 ≤ 24) h1_sub_inv
      (inv_nonneg.mpr h1_sub_pos.le) (by norm_num)
    linarith
  calc Real.sqrt 2 * 16 * (1 - 1 / μ)⁻¹ * Real.exp (-(623 / 810 : ℝ) * μ)
      ≤ 30 * ((1 / 300 : ℝ) * Real.exp (-μ / 4)) :=
        mul_le_mul hconst4 hexp4 (Real.exp_nonneg _) (by norm_num)
    _ = (1 / 10 : ℝ) * Real.exp (-μ / 4) := by ring

private lemma cmErr_bessel {n : ℕ} (hn : 25 ≤ n) :
    let μ := cmMu n
    |-(1 / (8 * (n : ℝ))) * (1 + 1 / μ) * Real.exp (-μ)| / cmMain n <
      (1 / 20 : ℝ) * Real.exp (-μ / 4) := by
  intro μ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hμ_gt : 157 / 10 < μ := cmMu_gt hn
  have hμ0 : 0 < μ := by linarith
  have h1_sub_pos : 0 < 1 - 1 / μ := cmOneSubPos hn
  have h1_sub_inv : (1 - 1 / μ)⁻¹ ≤ 15 / 14 := cmOneSubInv_le hn
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (8 * (n : ℝ))),
    abs_of_pos (by positivity : 0 < 1 + 1 / μ), abs_of_pos (Real.exp_pos _)]
  have hsimp5 : ((1 / (8 * (n : ℝ))) * (1 + 1 / μ) * Real.exp (-μ)) / cmMain n =
      (1 + 1 / μ) * (1 - 1 / μ)⁻¹ * Real.exp (-2 * μ) := by
    change _ / ((1 / (8 * (n : ℝ))) * (1 - 1 / μ) * Real.exp μ) = _
    rw [show -2 * μ = -μ - μ by ring, Real.exp_sub]
    field_simp [(Real.exp_pos μ).ne', h1_sub_pos.ne', hn0.ne']
  rw [hsimp5]
  have h1_add : 1 + 1 / μ ≤ 16 / 15 := by
    have h : 1 / μ ≤ 1 / 15 := by rw [div_le_div_iff₀ hμ0 (by norm_num)]; linarith
    linarith
  have hexp5 : Real.exp (-2 * μ) < (1 / 40 : ℝ) * Real.exp (-μ / 4) := by
    rw [show -2 * μ = -(7 * μ / 4) + (-μ / 4) by ring, Real.exp_add]
    refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]
    have hgt : (25 : ℝ) < 7 * μ / 4 := by linarith [hμ_gt]
    have h2 := exp_ge_quadratic_half (by positivity : 0 ≤ 7 * μ / 4)
    have hsq : (625 : ℝ) ≤ (7 * μ / 4) ^ 2 :=
      (by norm_num : (625 : ℝ) = 25 ^ 2).trans_le (pow_le_pow_left₀ (by norm_num) hgt.le 2)
    linarith
  calc (1 + 1 / μ) * (1 - 1 / μ)⁻¹ * Real.exp (-2 * μ)
      ≤ (16 / 15) * (15 / 14) * Real.exp (-2 * μ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul h1_add h1_sub_inv (inv_nonneg.mpr h1_sub_pos.le) (by norm_num))
          (Real.exp_nonneg _)
    _ < (16 / 15) * (15 / 14) * ((1 / 40 : ℝ) * Real.exp (-μ / 4)) :=
        mul_lt_mul_of_pos_left hexp5 (by norm_num)
    _ ≤ (1 / 20 : ℝ) * Real.exp (-μ / 4) := by
        rw [show (16 / 15 : ℝ) * (15 / 14) * ((1 / 40 : ℝ) * Real.exp (-μ / 4)) =
          (1 / 35 : ℝ) * Real.exp (-μ / 4) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)

/-- Sharper circle-method relative error bound for the overpartition function: for all `n ≥ 25`,
`|(overpartitionCount n : ℝ) / T̄(n) - 1| < 13 * exp (-π √n / 4)`. -/
theorem overpartition_relError_lt_thirteen_mul_exp_div_four_of_ge_twenty_five
    {n : ℕ} (hn : 25 ≤ n) :
    |(Nat.Partition.overpartitionCount n : ℝ) /
        ((1 / (8 * (n : ℝ))) * (1 - 1 / (Real.pi * Real.sqrt n)) *
          Real.exp (Real.pi * Real.sqrt n)) - 1| <
      13 * Real.exp (-(Real.pi * Real.sqrt n) / 4) := by
  change |(Nat.Partition.overpartitionCount n : ℝ) / cmMain n - 1| <
    13 * Real.exp (-cmMu n / 4)
  have hT_pos : 0 < cmMain n := cmMain_pos hn
  rw [show (Nat.Partition.overpartitionCount n : ℝ) / cmMain n - 1 =
      ((Nat.Partition.overpartitionCount n : ℝ) - cmMain n) / cmMain n by
    rw [sub_div, div_self hT_pos.ne'], abs_div, abs_of_pos hT_pos, cm_diff_eq hn]
  have htri : |((2 * Real.pi)⁻¹ * (∫ θ in (-Real.pi)..(-((12 / 5 : ℝ) * cmT n)), cmF n θ) +
          (2 * Real.pi)⁻¹ * (∫ θ in ((12 / 5 : ℝ) * cmT n)..Real.pi, cmF n θ)) +
        ((2 * Real.pi)⁻¹ *
          (∫ θ in (-((12 / 5 : ℝ) * cmT n))..((12 / 5 : ℝ) * cmT n), (cmTail n θ).re)) +
        ((cmT n * Real.sqrt (cmT n / Real.pi) / (2 * Real.pi)) *
          (((∫ s_param in (0 : ℝ)..1,
                wKernel (cmMu n) ((1 + s_param * (3 / Real.sqrt 5 - 1) : ℝ) +
                  Complex.I * ((2 / Real.sqrt 5 : ℝ) : ℂ)) * ((3 / Real.sqrt 5 - 1 : ℝ) : ℂ)) -
              (∫ s_param in (0 : ℝ)..1,
                wKernel (cmMu n) ((1 + s_param * (3 / Real.sqrt 5 - 1) : ℝ) -
                  Complex.I * ((2 / Real.sqrt 5 : ℝ) : ℂ)) * ((3 / Real.sqrt 5 - 1 : ℝ) : ℂ))) /
            Complex.I).re) +
        (-(cmT n * Real.sqrt (cmT n / Real.pi) / (2 * Real.pi)) *
          ((∫ u in Iic (-(2 / Real.sqrt 5)), wKernel (cmMu n) (1 + Complex.I * (u : ℂ))).re +
            (∫ u in Ioi (2 / Real.sqrt 5), wKernel (cmMu n) (1 + Complex.I * (u : ℂ))).re)) +
        (-(1 / (8 * (n : ℝ))) * (1 + 1 / cmMu n) * Real.exp (-cmMu n))| / cmMain n ≤
      |(2 * Real.pi)⁻¹ * (∫ θ in (-Real.pi)..(-((12 / 5 : ℝ) * cmT n)), cmF n θ) +
          (2 * Real.pi)⁻¹ * (∫ θ in ((12 / 5 : ℝ) * cmT n)..Real.pi, cmF n θ)| / cmMain n +
        |(2 * Real.pi)⁻¹ *
          (∫ θ in (-((12 / 5 : ℝ) * cmT n))..((12 / 5 : ℝ) * cmT n), (cmTail n θ).re)| /
          cmMain n +
        |(cmT n * Real.sqrt (cmT n / Real.pi) / (2 * Real.pi)) *
          (((∫ s_param in (0 : ℝ)..1,
                wKernel (cmMu n) ((1 + s_param * (3 / Real.sqrt 5 - 1) : ℝ) +
                  Complex.I * ((2 / Real.sqrt 5 : ℝ) : ℂ)) * ((3 / Real.sqrt 5 - 1 : ℝ) : ℂ)) -
              (∫ s_param in (0 : ℝ)..1,
                wKernel (cmMu n) ((1 + s_param * (3 / Real.sqrt 5 - 1) : ℝ) -
                  Complex.I * ((2 / Real.sqrt 5 : ℝ) : ℂ)) * ((3 / Real.sqrt 5 - 1 : ℝ) : ℂ))) /
            Complex.I).re| / cmMain n +
        |-(cmT n * Real.sqrt (cmT n / Real.pi) / (2 * Real.pi)) *
          ((∫ u in Iic (-(2 / Real.sqrt 5)), wKernel (cmMu n) (1 + Complex.I * (u : ℂ))).re +
            (∫ u in Ioi (2 / Real.sqrt 5), wKernel (cmMu n) (1 + Complex.I * (u : ℂ))).re)| /
          cmMain n +
        |-(1 / (8 * (n : ℝ))) * (1 + 1 / cmMu n) * Real.exp (-cmMu n)| / cmMain n := by
    simp_rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hT_pos.le
    exact (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans
      (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)) _)
  refine htri.trans_lt ?_
  calc _ < (41 / 4 : ℝ) * Real.exp (-cmMu n / 4) + (7 / 10 : ℝ) * Real.exp (-cmMu n / 4) +
          (7 / 4 : ℝ) * Real.exp (-cmMu n / 4) + (1 / 10 : ℝ) * Real.exp (-cmMu n / 4) +
          (1 / 20 : ℝ) * Real.exp (-cmMu n / 4) :=
        add_lt_add_of_le_of_lt
          (add_le_add (add_le_add (add_le_add (cmErr_min hn) (cmErr_modTail hn))
            (cmErr_horiz hn)) (cmErr_vertTail hn))
          (cmErr_bessel hn)
    _ = (257 / 20 : ℝ) * Real.exp (-cmMu n / 4) := by ring
    _ < 13 * Real.exp (-cmMu n / 4) := mul_lt_mul_of_pos_right (by norm_num) (Real.exp_pos _)

/-- Circle-method relative error bound for the overpartition function: for all `n ≥ 25`,
`|(overpartitionCount n : ℝ) / T̄(n) - 1| < exp (-π √n / 12)`. -/
theorem overpartition_relError_lt_exp_div_twelve_of_ge_twenty_five
    {n : ℕ} (hn : 25 ≤ n) :
    |(Nat.Partition.overpartitionCount n : ℝ) /
        ((1 / (8 * (n : ℝ))) * (1 - 1 / (Real.pi * Real.sqrt n)) *
          Real.exp (Real.pi * Real.sqrt n)) - 1| <
      Real.exp (-(Real.pi * Real.sqrt n) / 12) := by
  refine (overpartition_relError_lt_thirteen_mul_exp_div_four_of_ge_twenty_five hn).trans ?_
  let μ : ℝ := Real.pi * Real.sqrt n
  have hsn5 : (5 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]; exact_mod_cast hn
  have hpi_lo : 3.1415 < Real.pi := Real.pi_gt_d4
  have hμ_gt : 157 / 10 < μ := by
    have hm := mul_le_mul hpi_lo.le hsn5 (by norm_num) Real.pi_pos.le
    dsimp only [μ]; linarith
  have h13 : (13 : ℝ) < Real.exp (μ / 6) := by
    have hpow : (1 + (μ / 18) + (μ / 18) ^ 2 / 2 + (μ / 18) ^ 3 / 6) ^ 3 ≤ Real.exp (μ / 6) := by
      calc _ ≤ (Real.exp (μ / 18)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) (exp_ge_cubic_sixth (by positivity)) 3
        _ = Real.exp (μ / 6) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hgt : (13 : ℝ) <
        (1 + (157 / 180 : ℝ) + (157 / 180 : ℝ) ^ 2 / 2 + (157 / 180 : ℝ) ^ 3 / 6) ^ 3 := by
      norm_num
    have hmono : (1 + (157 / 180 : ℝ) + (157 / 180 : ℝ) ^ 2 / 2 + (157 / 180 : ℝ) ^ 3 / 6) ^ 3 ≤
        (1 + (μ / 18) + (μ / 18) ^ 2 / 2 + (μ / 18) ^ 3 / 6) ^ 3 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      have h1 : (157 / 180 : ℝ) ≤ μ / 18 := by linarith
      have h2 : (157 / 180 : ℝ) ^ 2 ≤ (μ / 18) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      have h3 : (157 / 180 : ℝ) ^ 3 ≤ (μ / 18) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      linarith
    exact (hgt.trans_le hmono).trans_le hpow
  calc 13 * Real.exp (-μ / 4)
      < Real.exp (μ / 6) * Real.exp (-μ / 4) := mul_lt_mul_of_pos_right h13 (Real.exp_pos _)
    _ = Real.exp (-μ / 12) := by rw [← Real.exp_add]; congr 1; ring

/-- Sharper circle-method relative error bound for the overpartition function for all `n ≥ 37`:
`|(overpartitionCount n : ℝ) / T̄(n) - 1| < 13 * exp (-π √n / 4)`. -/
theorem overpartition_relError_lt_thirteen_mul_exp_div_four {n : ℕ} (hn : 37 ≤ n) :
    |(Nat.Partition.overpartitionCount n : ℝ) /
        ((1 / (8 * (n : ℝ))) * (1 - 1 / (Real.pi * Real.sqrt n)) *
          Real.exp (Real.pi * Real.sqrt n)) - 1| <
      13 * Real.exp (-(Real.pi * Real.sqrt n) / 4) :=
  overpartition_relError_lt_thirteen_mul_exp_div_four_of_ge_twenty_five (by omega)

/-- Circle-method relative error bound for the overpartition function for all `n ≥ 37`:
`|(overpartitionCount n : ℝ) / T̄(n) - 1| < exp (-π √n / 12)`. -/
theorem overpartition_relError_lt_exp_div_twelve {n : ℕ} (hn : 37 ≤ n) :
    |(Nat.Partition.overpartitionCount n : ℝ) /
        ((1 / (8 * (n : ℝ))) * (1 - 1 / (Real.pi * Real.sqrt n)) *
          Real.exp (Real.pi * Real.sqrt n)) - 1| <
      Real.exp (-(Real.pi * Real.sqrt n) / 12) :=
  overpartition_relError_lt_exp_div_twelve_of_ge_twenty_five (by omega)

end Papers.arxiv_2201_07836
