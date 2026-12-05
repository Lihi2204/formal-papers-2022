module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeynep K, Bobak Nazer, "Detecting
   Correlated Gaussian Databases", arXiv:2206.12011 (v1), https://arxiv.org/abs/2206.12011v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2206_12011.Model
public import Papers.arxiv_2206_12011.SwapBounds

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Overlapping Pairwise Swap Probability Bound for Permutation Recovery

This module proves the three-pair Gaussian Chernoff upper bound
`P_{1|1}(swapEvent ρ i j ∩ swapEvent ρ i k) ≤ (1 - ρ ^ 2) ^ (3 * d / 4)`
for distinct indices `i, j, k : Fin n`, used in the all-pairs second-moment permutation recovery
converse (`Papers.arxiv_2206_12011.RecoveryConverse`).

## Main declarations

* `Papers.arxiv_2206_12011.overlap_swap_prob_le`: for distinct `i, j, k : Fin n` and
  `0 < |ρ| < 1`, `(altMeasure d n ρ 1).real (swapEvent ρ i j ∩ swapEvent ρ i k) ≤
  (1 - ρ ^ 2) ^ (3 * (d : ℝ) / 4)`.

## Source correspondence

* `3-Results.tex`:
  - `thm:recoveryconverse` (`\cite[Theorem 2]{dai2019database}`): overlapping transposition
    Chernoff upper bound in the second-moment permutation recovery converse.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2206_12011

open scoped Papers.arxiv_2206_12011

section OverlapUpperBound

private lemma integrable_exp_neg_mul_sq_add (a b c : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-(a / 2) * x ^ 2 + b * x + c)) (gaussianReal 0 1) ∧
      ∫ x : ℝ, Real.exp (-(a / 2) * x ^ 2 + b * x + c) ∂(gaussianReal 0 1) =
        (1 + a) ^ (-(1 / 2 : ℝ)) * Real.exp (b ^ 2 / (2 * (1 + a)) + c) := by
  have h1a : 0 < 1 + a := by linarith
  set p : ℝ := (1 + a) / 2
  have hp : 0 < p := by dsimp [p]; positivity
  set m : ℝ := b / (1 + a)
  have hcomp (x : ℝ) :
      gaussianPDFReal 0 1 x * Real.exp (-(a / 2) * x ^ 2 + b * x + c) =
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (b ^ 2 / (2 * (1 + a)) + c)) *
          Real.exp (-p * (x - m) ^ 2) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_assoc, ← Real.exp_add,
      mul_assoc ((Real.sqrt (2 * Real.pi))⁻¹), ← Real.exp_add]
    congr 2
    have h1a_ne : 1 + a ≠ 0 := h1a.ne'
    dsimp [p, m]
    field_simp
    ring
  have hint_gauss : Integrable (fun x : ℝ => Real.exp (-p * (x - m) ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hp).comp_sub_right m
  have hint_pdf : Integrable
      (fun x : ℝ => gaussianPDFReal 0 1 x • Real.exp (-(a / 2) * x ^ 2 + b * x + c))
      volume := by
    simpa only [smul_eq_mul, hcomp] using
      hint_gauss.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (b ^ 2 / (2 * (1 + a)) + c))
  refine ⟨(TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    one_ne_zero).mpr hint_pdf, ?_⟩
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, hcomp]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : ℝ => Real.exp (-p * x ^ 2)) m,
    integral_gaussian p]
  have hdiv : Real.pi / p = (2 * Real.pi) / (1 + a) := by dsimp [p]; field_simp
  have hfactor : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / p) =
      (1 + a) ^ (-(1 / 2 : ℝ)) := by
    rw [hdiv, Real.sqrt_div (by positivity), Real.rpow_neg h1a.le, ← Real.sqrt_eq_rpow]
    have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
  calc ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (b ^ 2 / (2 * (1 + a)) + c)) *
          Real.sqrt (Real.pi / p)
      = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / p)) *
          Real.exp (b ^ 2 / (2 * (1 + a)) + c) := by ring
    _ = (1 + a) ^ (-(1 / 2 : ℝ)) * Real.exp (b ^ 2 / (2 * (1 + a)) + c) := by rw [hfactor]

private lemma lintegral_exp_neg_mul_sq_add (a b c : ℝ) (ha : 0 < a) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(a / 2) * x ^ 2 + b * x + c)) ∂(gaussianReal 0 1) =
      ENNReal.ofReal ((1 + a) ^ (-(1 / 2 : ℝ)) * Real.exp (b ^ 2 / (2 * (1 + a)) + c)) := by
  obtain ⟨hint, heq⟩ := integrable_exp_neg_mul_sq_add a b c ha
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ => Real.exp_nonneg _), heq]

private lemma lintegral_exp_linear_gaussianReal (c : ℝ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (c * x)) ∂(gaussianReal 0 1) =
      ENNReal.ofReal (Real.exp (c ^ 2 / 2)) := by
  have hint := integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := 1) c
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ => Real.exp_nonneg _)]
  have hmgf : (∫ x : ℝ, Real.exp (c * x) ∂(gaussianReal 0 1)) = mgf id (gaussianReal 0 1) c := rfl
  rw [hmgf, mgf_id_gaussianReal]
  simp

private lemma lintegral_three_pair_mgf_1D {ρ : ℝ} (hρ_ne : ρ ≠ 0) (hρ : |ρ| < 1) :
    let t : ℝ := |ρ| / (3 * (1 - ρ ^ 2))
    let s : ℝ := Real.sqrt (1 - ρ ^ 2)
    let sg : ℝ := Real.sign ρ
    let μ6 := ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))).prod
      ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)))
    ∫⁻ w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
        ENNReal.ofReal (Real.exp (-t * (sg * (
          (w.1.1 - w.1.2.1) * (ρ * (w.1.1 - w.1.2.1) + s * (w.2.1 - w.2.2.1)) +
          (w.1.1 - w.1.2.2) * (ρ * (w.1.1 - w.1.2.2) + s * (w.2.1 - w.2.2.2)))))) ∂μ6 ≤
      ENNReal.ofReal ((1 - ρ ^ 2) ^ (3 / 4 : ℝ)) := by
  intro t s sg μ6
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have hs2 : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1.le
  have hsg_mul : sg * ρ = |ρ| := by
    dsimp only [sg]
    rcases lt_or_gt_of_ne hρ_ne with hlt | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
  have hsg2 : sg ^ 2 = 1 := by
    dsimp only [sg]
    rcases lt_or_gt_of_ne hρ_ne with hlt | hgt
    · rw [Real.sign_of_neg hlt]; norm_num
    · rw [Real.sign_of_pos hgt]; norm_num
  set b : ℝ := ρ ^ 2 / (9 * (1 - ρ ^ 2))
  have hb_pos : 0 < b := div_pos (sq_pos_of_ne_zero hρ_ne) (by positivity)
  have ht_mul_abs : t * |ρ| = 3 * b := by
    dsimp [t, b]; rw [← sq_abs ρ]; field_simp; ring
  have hts_sq : (t * sg * s) ^ 2 = b := by
    dsimp [t, b]; rw [mul_pow, mul_pow, div_pow, hsg2, hs2, sq_abs]; field_simp; ring
  let g0 := gaussianReal 0 1
  have hf_meas : Measurable (fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      ENNReal.ofReal (Real.exp (-t * (sg * (
        (w.1.1 - w.1.2.1) * (ρ * (w.1.1 - w.1.2.1) + s * (w.2.1 - w.2.2.1)) +
        (w.1.1 - w.1.2.2) * (ρ * (w.1.1 - w.1.2.2) + s * (w.2.1 - w.2.2.2))))))) := by
    fun_prop
  have hv_step : ∀ u : ℝ × ℝ × ℝ,
      (∫⁻ v : ℝ × ℝ × ℝ,
        ENNReal.ofReal (Real.exp (-t * (sg * (
          (u.1 - u.2.1) * (ρ * (u.1 - u.2.1) + s * (v.1 - v.2.1)) +
          (u.1 - u.2.2) * (ρ * (u.1 - u.2.2) + s * (v.1 - v.2.2)))))) ∂(g0.prod (g0.prod g0))) =
      ENNReal.ofReal (Real.exp (-b * (3 * u.1 ^ 2 - 3 * u.1 * u.2.1 - 3 * u.1 * u.2.2 +
        2 * u.2.1 ^ 2 - u.2.1 * u.2.2 + 2 * u.2.2 ^ 2))) := by
    intro u
    let c0 : ℝ := -t * |ρ| * ((u.1 - u.2.1) ^ 2 + (u.1 - u.2.2) ^ 2)
    let c1 : ℝ := -t * sg * s * (2 * u.1 - u.2.1 - u.2.2)
    let c2 : ℝ := t * sg * s * (u.1 - u.2.1)
    let c3 : ℝ := t * sg * s * (u.1 - u.2.2)
    have hsplit : ∀ v : ℝ × ℝ × ℝ,
        ENNReal.ofReal (Real.exp (-t * (sg * (
          (u.1 - u.2.1) * (ρ * (u.1 - u.2.1) + s * (v.1 - v.2.1)) +
          (u.1 - u.2.2) * (ρ * (u.1 - u.2.2) + s * (v.1 - v.2.2)))))) =
        ENNReal.ofReal (Real.exp c0) * (ENNReal.ofReal (Real.exp (c1 * v.1)) *
          (ENNReal.ofReal (Real.exp (c2 * v.2.1)) *
            ENNReal.ofReal (Real.exp (c3 * v.2.2)))) := fun v => by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 2
      dsimp [c0, c1, c2, c3]
      calc -t * (sg * ((u.1 - u.2.1) * (ρ * (u.1 - u.2.1) + s * (v.1 - v.2.1)) +
            (u.1 - u.2.2) * (ρ * (u.1 - u.2.2) + s * (v.1 - v.2.2))))
          = -t * (sg * ρ) * ((u.1 - u.2.1) ^ 2 + (u.1 - u.2.2) ^ 2) +
              (-t * sg * s * (2 * u.1 - u.2.1 - u.2.2) * v.1 +
                (t * sg * s * (u.1 - u.2.1) * v.2.1 + t * sg * s * (u.1 - u.2.2) * v.2.2)) := by
            ring
        _ = c0 + (c1 * v.1 + (c2 * v.2.1 + c3 * v.2.2)) := by rw [hsg_mul]
    simp_rw [hsplit]
    rw [lintegral_const_mul _ (by fun_prop),
      lintegral_prod_mul (f := fun v1 : ℝ => ENNReal.ofReal (Real.exp (c1 * v1)))
        (g := fun v23 : ℝ × ℝ => ENNReal.ofReal (Real.exp (c2 * v23.1)) *
          ENNReal.ofReal (Real.exp (c3 * v23.2))) (by fun_prop) (by fun_prop),
      lintegral_prod_mul (f := fun v2 : ℝ => ENNReal.ofReal (Real.exp (c2 * v2)))
        (g := fun v3 : ℝ => ENNReal.ofReal (Real.exp (c3 * v3))) (by fun_prop) (by fun_prop),
      lintegral_exp_linear_gaussianReal c1, lintegral_exp_linear_gaussianReal c2,
      lintegral_exp_linear_gaussianReal c3, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 2
    dsimp [c0, c1, c2, c3]
    calc -t * |ρ| * ((u.1 - u.2.1) ^ 2 + (u.1 - u.2.2) ^ 2) +
            ((-t * sg * s * (2 * u.1 - u.2.1 - u.2.2)) ^ 2 / 2 +
              ((t * sg * s * (u.1 - u.2.1)) ^ 2 / 2 +
                (t * sg * s * (u.1 - u.2.2)) ^ 2 / 2))
        = -(t * |ρ|) * ((u.1 - u.2.1) ^ 2 + (u.1 - u.2.2) ^ 2) +
            (t * sg * s) ^ 2 * (((2 * u.1 - u.2.1 - u.2.2) ^ 2 + (u.1 - u.2.1) ^ 2 +
              (u.1 - u.2.2) ^ 2) / 2) := by ring
      _ = -(3 * b) * ((u.1 - u.2.1) ^ 2 + (u.1 - u.2.2) ^ 2) +
            b * (((2 * u.1 - u.2.1 - u.2.2) ^ 2 + (u.1 - u.2.1) ^ 2 +
              (u.1 - u.2.2) ^ 2) / 2) := by rw [ht_mul_abs, hts_sq]
      _ = -b * (3 * u.1 ^ 2 - 3 * u.1 * u.2.1 - 3 * u.1 * u.2.2 +
            2 * u.2.1 ^ 2 - u.2.1 * u.2.2 + 2 * u.2.2 ^ 2) := by ring
  change ∫⁻ w, _ ∂((g0.prod (g0.prod g0)).prod (g0.prod (g0.prod g0))) ≤ _
  rw [lintegral_prod _ hf_meas.aemeasurable]
  simp_rw [hv_step]
  have h1u : 0 < 6 * b := by positivity
  have hu1_step : ∀ u2 u3 : ℝ,
      ∫⁻ u1 : ℝ, ENNReal.ofReal (Real.exp (-b * (3 * u1 ^ 2 - 3 * u1 * u2 - 3 * u1 * u3 +
        2 * u2 ^ 2 - u2 * u3 + 2 * u3 ^ 2))) ∂g0 =
      ENNReal.ofReal ((1 + 6 * b) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((15 * b ^ 2 + 4 * b) / (2 * (6 * b + 1))) * u2 ^ 2 +
          ((15 * b ^ 2 + b) / (6 * b + 1)) * u2 * u3 -
          ((15 * b ^ 2 + 4 * b) / (2 * (6 * b + 1))) * u3 ^ 2)) := by
    intro u2 u3
    have heq : ∀ u1 : ℝ,
        -b * (3 * u1 ^ 2 - 3 * u1 * u2 - 3 * u1 * u3 + 2 * u2 ^ 2 - u2 * u3 + 2 * u3 ^ 2) =
          -(6 * b / 2) * u1 ^ 2 + (3 * b * (u2 + u3)) * u1 +
            (-b * (2 * u2 ^ 2 - u2 * u3 + 2 * u3 ^ 2)) := fun u1 => by ring
    simp_rw [heq]
    rw [lintegral_exp_neg_mul_sq_add (6 * b) (3 * b * (u2 + u3))
      (-b * (2 * u2 ^ 2 - u2 * u3 + 2 * u3 ^ 2)) h1u]
    congr 3
    have hden : 6 * b + 1 ≠ 0 := by positivity
    field_simp
    ring
  have h2u : 0 < (15 * b ^ 2 + 4 * b) / (6 * b + 1) := by positivity
  have hu2_step : ∀ u3 : ℝ,
      ∫⁻ u2 : ℝ, ENNReal.ofReal ((1 + 6 * b) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((15 * b ^ 2 + 4 * b) / (2 * (6 * b + 1))) * u2 ^ 2 +
          ((15 * b ^ 2 + b) / (6 * b + 1)) * u2 * u3 -
          ((15 * b ^ 2 + 4 * b) / (2 * (6 * b + 1))) * u3 ^ 2)) ∂g0 =
      ENNReal.ofReal ((1 + 6 * b) ^ (-(1 / 2 : ℝ)) *
        ((1 + (15 * b ^ 2 + 4 * b) / (6 * b + 1)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((15 * b ^ 2 + 2 * b) / (15 * b ^ 2 + 10 * b + 1)) * u3 ^ 2))) := by
    intro u3
    have hc_pos : 0 ≤ (1 + 6 * b) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have hsplit : ∀ u2 : ℝ,
        ENNReal.ofReal ((1 + 6 * b) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((15 * b ^ 2 + 4 * b) / (2 * (6 * b + 1))) * u2 ^ 2 +
            ((15 * b ^ 2 + b) / (6 * b + 1)) * u2 * u3 -
            ((15 * b ^ 2 + 4 * b) / (2 * (6 * b + 1))) * u3 ^ 2)) =
        ENNReal.ofReal ((1 + 6 * b) ^ (-(1 / 2 : ℝ))) *
          ENNReal.ofReal (Real.exp (-((15 * b ^ 2 + 4 * b) / (6 * b + 1) / 2) * u2 ^ 2 +
            ((15 * b ^ 2 + b) / (6 * b + 1) * u3) * u2 +
            (-((15 * b ^ 2 + 4 * b) / (2 * (6 * b + 1))) * u3 ^ 2))) := fun u2 => by
      rw [← ENNReal.ofReal_mul hc_pos]
      congr 3
      have hden : 6 * b + 1 ≠ 0 := by positivity
      field_simp
      ring
    simp_rw [hsplit]
    rw [lintegral_const_mul _ (by fun_prop),
      lintegral_exp_neg_mul_sq_add ((15 * b ^ 2 + 4 * b) / (6 * b + 1))
        ((15 * b ^ 2 + b) / (6 * b + 1) * u3)
        (-((15 * b ^ 2 + 4 * b) / (2 * (6 * b + 1))) * u3 ^ 2) h2u,
      ← ENNReal.ofReal_mul hc_pos]
    congr 4
    have hden1 : 6 * b + 1 ≠ 0 := by positivity
    have hden2 : 15 * b ^ 2 + 10 * b + 1 ≠ 0 := by positivity
    have h1a : 1 + (15 * b ^ 2 + 4 * b) / (6 * b + 1) =
        (15 * b ^ 2 + 10 * b + 1) / (6 * b + 1) := by field_simp; ring
    rw [h1a]
    field_simp
    ring
  have h3u : 0 < (30 * b ^ 2 + 4 * b) / (15 * b ^ 2 + 10 * b + 1) := by positivity
  have hu3_val :
      (∫⁻ u : ℝ × ℝ × ℝ,
        ENNReal.ofReal (Real.exp (-b * (3 * u.1 ^ 2 - 3 * u.1 * u.2.1 - 3 * u.1 * u.2.2 +
          2 * u.2.1 ^ 2 - u.2.1 * u.2.2 + 2 * u.2.2 ^ 2))) ∂(g0.prod (g0.prod g0))) =
      ENNReal.ofReal (((5 * b + 1) * (9 * b + 1)) ^ (-(1 / 2 : ℝ))) := by
    rw [lintegral_prod_symm _ (by fun_prop)]
    have hstep1 : ∀ p : ℝ × ℝ,
        (∫⁻ u1 : ℝ, ENNReal.ofReal (Real.exp (-b * (3 * u1 ^ 2 - 3 * u1 * p.1 - 3 * u1 * p.2 +
          2 * p.1 ^ 2 - p.1 * p.2 + 2 * p.2 ^ 2))) ∂g0) =
        ENNReal.ofReal ((1 + 6 * b) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((15 * b ^ 2 + 4 * b) / (2 * (6 * b + 1))) * p.1 ^ 2 +
            ((15 * b ^ 2 + b) / (6 * b + 1)) * p.1 * p.2 -
            ((15 * b ^ 2 + 4 * b) / (2 * (6 * b + 1))) * p.2 ^ 2)) :=
      fun p => hu1_step p.1 p.2
    simp_rw [hstep1]
    rw [lintegral_prod_symm _ (by fun_prop)]
    simp_rw [hu2_step]
    set C1 : ℝ := (1 + 6 * b) ^ (-(1 / 2 : ℝ)) *
      (1 + (15 * b ^ 2 + 4 * b) / (6 * b + 1)) ^ (-(1 / 2 : ℝ))
    have hC1_nn : 0 ≤ C1 := by dsimp [C1]; positivity
    have hsplit3 : ∀ u3 : ℝ,
        ENNReal.ofReal ((1 + 6 * b) ^ (-(1 / 2 : ℝ)) *
          ((1 + (15 * b ^ 2 + 4 * b) / (6 * b + 1)) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((15 * b ^ 2 + 2 * b) / (15 * b ^ 2 + 10 * b + 1)) * u3 ^ 2))) =
        ENNReal.ofReal C1 *
          ENNReal.ofReal (Real.exp (-(((30 * b ^ 2 + 4 * b) /
            (15 * b ^ 2 + 10 * b + 1)) / 2) * u3 ^ 2 + 0 * u3 + 0)) := fun u3 => by
      rw [← ENNReal.ofReal_mul hC1_nn]
      congr 1
      dsimp [C1]
      rw [mul_assoc]
      congr 3
      ring
    simp_rw [hsplit3]
    rw [lintegral_const_mul _ (by fun_prop),
      lintegral_exp_neg_mul_sq_add ((30 * b ^ 2 + 4 * b) / (15 * b ^ 2 + 10 * b + 1)) 0 0 h3u,
      ← ENNReal.ofReal_mul hC1_nn]
    congr 1
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, Real.exp_zero, mul_one]
    dsimp [C1]
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    have hden1 : 6 * b + 1 ≠ 0 := by positivity
    have hden2 : 15 * b ^ 2 + 10 * b + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [hu3_val]
  refine ENNReal.ofReal_le_ofReal ?_
  have h9b : 9 * b + 1 = (1 - ρ ^ 2)⁻¹ := by
    dsimp [b]
    have h1ne : 1 - ρ ^ 2 ≠ 0 := h1.ne'
    field_simp
    ring
  have h5b : (9 * b + 1) ^ (1 / 2 : ℝ) ≤ 5 * b + 1 := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hprod_ge : (9 * b + 1) ^ (3 / 2 : ℝ) ≤ (5 * b + 1) * (9 * b + 1) := by
    have h32 : (9 * b + 1) ^ (3 / 2 : ℝ) = (9 * b + 1) ^ (1 / 2 : ℝ) * (9 * b + 1) := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add (by positivity), Real.rpow_one]
    rw [h32]
    exact mul_le_mul_of_nonneg_right h5b (by positivity)
  have hle := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by positivity) _) hprod_ge
    (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)
  have hrhs_eq : ((9 * b + 1) ^ (3 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)) = (1 - ρ ^ 2) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_mul (by positivity), h9b, Real.inv_rpow h1.le, ← Real.rpow_neg h1.le]
    congr 1; norm_num
  exact hle.trans_eq hrhs_eq

private lemma map_triple_stdDatabaseMeasure (d n : ℕ) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (stdDatabaseMeasure d n).map (fun X : Database d n => (X i, (X j, X k))) =
      (stdGaussianRow d).prod ((stdGaussianRow d).prod (stdGaussianRow d)) := by
  have hind_all : iIndepFun (fun (a : Fin n) (X : Database d n) => X a)
      (stdDatabaseMeasure d n) := by
    rw [stdDatabaseMeasure_def]
    exact ProbabilityTheory.iIndepFun_pi fun _ => measurable_id.aemeasurable
  have hev : ∀ a : Fin n, (stdDatabaseMeasure d n).map (fun X : Database d n => X a) =
      stdGaussianRow d := fun a => by
    rw [stdDatabaseMeasure_def]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussianRow d) a).map_eq
  have hind_jk : IndepFun (fun X : Database d n => X j) (fun X : Database d n => X k)
      (stdDatabaseMeasure d n) := hind_all.indepFun hjk
  have hmap_jk : (stdDatabaseMeasure d n).map (fun X : Database d n => (X j, X k)) =
      (stdGaussianRow d).prod (stdGaussianRow d) := by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_apply j).aemeasurable (measurable_pi_apply k).aemeasurable).mp hind_jk,
      hev j, hev k]
  have hind_sub := hind_all.indepFun_finset ({i} : Finset (Fin n)) ({j, k} : Finset (Fin n))
    (by
      simp only [Finset.disjoint_iff_ne, Finset.mem_singleton, Finset.mem_insert]
      rintro a rfl b (rfl | rfl) heq
      · exact hij heq
      · exact hik heq)
    (fun a => measurable_pi_apply a)
  let f1 : (↥({i} : Finset (Fin n)) → FeatureVec d) → FeatureVec d :=
    fun g => g ⟨i, by simp⟩
  let f2 : (↥({j, k} : Finset (Fin n)) → FeatureVec d) → FeatureVec d × FeatureVec d :=
    fun g => (g ⟨j, by simp⟩, g ⟨k, by simp⟩)
  have hind_i_jk : IndepFun (fun X : Database d n => X i)
      (fun X : Database d n => (X j, X k)) (stdDatabaseMeasure d n) :=
    hind_sub.comp (by fun_prop : Measurable f1) (by fun_prop : Measurable f2)
  rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable
    ((measurable_pi_apply j).prodMk (measurable_pi_apply k)).aemeasurable).mp hind_i_jk,
    hev i, hmap_jk]

private lemma measurePreserving_transpose6 (d : ℕ) :
    let g0 := gaussianReal 0 1
    let μ6 := (g0.prod (g0.prod g0)).prod (g0.prod (g0.prod g0))
    let μ6d := ((stdGaussianRow d).prod ((stdGaussianRow d).prod (stdGaussianRow d))).prod
      ((stdGaussianRow d).prod ((stdGaussianRow d).prod (stdGaussianRow d)))
    MeasurePreserving
      (fun g : Fin d → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        ((fun c => (g c).1.1, (fun c => (g c).1.2.1, fun c => (g c).1.2.2)),
          (fun c => (g c).2.1, (fun c => (g c).2.2.1, fun c => (g c).2.2.2))))
      (Measure.pi fun _ : Fin d => μ6) μ6d := by
  intro g0 μ6 μ6d
  have h1 := MeasureTheory.measurePreserving_arrowProdEquivProdArrow
    (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) (Fin d)
    (fun _ => g0.prod (g0.prod g0)) (fun _ => g0.prod (g0.prod g0))
  have h2 := MeasureTheory.measurePreserving_arrowProdEquivProdArrow
    ℝ (ℝ × ℝ) (Fin d) (fun _ => g0) (fun _ => g0.prod g0)
  have h3 := MeasureTheory.measurePreserving_arrowProdEquivProdArrow
    ℝ ℝ (Fin d) (fun _ => g0) (fun _ => g0)
  have h23 : MeasurePreserving
      (fun g : Fin d → ℝ × ℝ × ℝ =>
        (fun c => (g c).1, (fun c => (g c).2.1, fun c => (g c).2.2)))
      (Measure.pi fun _ : Fin d => g0.prod (g0.prod g0))
      ((stdGaussianRow d).prod ((stdGaussianRow d).prod (stdGaussianRow d))) := by
    have hc := ((MeasurePreserving.id (Measure.pi fun _ : Fin d => g0)).prod h3).comp h2
    dsimp only [g0] at hc
    rw [stdGaussianRow_def]
    exact hc
  exact (h23.prod h23).comp h1

/-- Three-pair Gaussian Chernoff upper bound for overlapping transposition events:
for distinct `i, j, k : Fin n` and `0 < |ρ| < 1`,
`P_{1|1}(swapEvent ρ i j ∩ swapEvent ρ i k) ≤ (1 - ρ ^ 2) ^ (3 * d / 4)`. -/
theorem overlap_swap_prob_le (d n : ℕ) {ρ : ℝ} (hρ_ne : ρ ≠ 0) (hρ : |ρ| < 1)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (altMeasure d n ρ 1).real (swapEvent ρ i j ∩ swapEvent ρ i k) ≤
      (1 - ρ ^ 2) ^ (3 * (d : ℝ) / 4) := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  let t : ℝ := |ρ| / (3 * (1 - ρ ^ 2))
  have ht_pos : 0 < t := div_pos (abs_pos.mpr hρ_ne) (by positivity)
  let s : ℝ := Real.sqrt (1 - ρ ^ 2)
  let sg : ℝ := Real.sign ρ
  let g0 := gaussianReal 0 1
  let μ6 := (g0.prod (g0.prod g0)).prod (g0.prod (g0.prod g0))
  let μ6d := ((stdGaussianRow d).prod ((stdGaussianRow d).prod (stdGaussianRow d))).prod
    ((stdGaussianRow d).prod ((stdGaussianRow d).prod (stdGaussianRow d)))
  let S : Set (DatabasePair d n) := swapEvent ρ i j ∩ swapEvent ρ i k
  have hS_meas : MeasurableSet S :=
    (measurableSet_swapEvent d n ρ i j).inter (measurableSet_swapEvent d n ρ i k)
  let proj3 : DatabasePair d n →
      (FeatureVec d × FeatureVec d × FeatureVec d) ×
        (FeatureVec d × FeatureVec d × FeatureVec d) :=
    fun p => ((p.1 i, (p.1 j, p.1 k)), (p.2 i, (p.2 j, p.2 k)))
  have hproj3_meas : Measurable proj3 := by dsimp [proj3]; fun_prop
  have hmap_proj3 : (nullMeasure d n).map proj3 = μ6d := by
    have hcomp : proj3 = Prod.map (fun X : Database d n => (X i, (X j, X k)))
        (fun Z : Database d n => (Z i, (Z j, Z k))) := rfl
    rw [nullMeasure_def, hcomp,
      ← Measure.map_prod_map (stdDatabaseMeasure d n) (stdDatabaseMeasure d n)
        (by fun_prop) (by fun_prop),
      map_triple_stdDatabaseMeasure d n hij hik hjk]
  let f1D : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ := fun w =>
    sg * ((w.1.1 - w.1.2.1) * (ρ * (w.1.1 - w.1.2.1) + s * (w.2.1 - w.2.2.1)) +
      (w.1.1 - w.1.2.2) * (ρ * (w.1.1 - w.1.2.2) + s * (w.2.1 - w.2.2.2)))
  let f3 : (FeatureVec d × FeatureVec d × FeatureVec d) ×
      (FeatureVec d × FeatureVec d × FeatureVec d) → ℝ := fun w =>
    ∑ c : Fin d, f1D ((w.1.1 c, (w.1.2.1 c, w.1.2.2 c)), (w.2.1 c, (w.2.2.1 c, w.2.2.2 c)))
  have hf3_meas : Measurable f3 := by dsimp [f3, f1D]; fun_prop
  have hchernoff_pt : ∀ p ∈ corrMap ρ 1 ⁻¹' S,
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-t * f3 (proj3 p))) := by
    intro p hp
    have hp1 : Real.sign ρ * vecInner ((corrMap ρ 1 p).1 i - (corrMap ρ 1 p).1 j)
        ((corrMap ρ 1 p).2 i - (corrMap ρ 1 p).2 j) < 0 :=
      (mem_swapEvent_iff ρ i j _).mp hp.1
    have hp2 : Real.sign ρ * vecInner ((corrMap ρ 1 p).1 i - (corrMap ρ 1 p).1 k)
        ((corrMap ρ 1 p).2 i - (corrMap ρ 1 p).2 k) < 0 :=
      (mem_swapEvent_iff ρ i k _).mp hp.2
    have hsum_eq : f3 (proj3 p) =
        Real.sign ρ * vecInner ((corrMap ρ 1 p).1 i - (corrMap ρ 1 p).1 j)
          ((corrMap ρ 1 p).2 i - (corrMap ρ 1 p).2 j) +
        Real.sign ρ * vecInner ((corrMap ρ 1 p).1 i - (corrMap ρ 1 p).1 k)
          ((corrMap ρ 1 p).2 i - (corrMap ρ 1 p).2 k) := by
      simp only [f3, f1D, proj3, sg, s, vecInner_apply, Pi.sub_apply, corrMap_apply,
        corrStep_apply, inv_one, Equiv.Perm.coe_one, id_eq, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    have hneg : f3 (proj3 p) < 0 := by linarith
    have hexp_ge : 1 ≤ Real.exp (-t * f3 (proj3 p)) := by
      rw [Real.one_le_exp_iff]
      nlinarith
    exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hexp_ge
  have hmeas_le : (altMeasure d n ρ 1) S ≤ ENNReal.ofReal ((1 - ρ ^ 2) ^ (3 * (d : ℝ) / 4)) := by
    rw [altMeasure_def, Measure.map_apply (measurable_corrMap ρ 1) hS_meas,
      ← lintegral_indicator_one (hS_meas.preimage (measurable_corrMap ρ 1))]
    have hstep1 :
        ∫⁻ p, (corrMap ρ 1 ⁻¹' S).indicator (1 : DatabasePair d n → ℝ≥0∞) p ∂(nullMeasure d n) ≤
          ∫⁻ p, ENNReal.ofReal (Real.exp (-t * f3 (proj3 p))) ∂(nullMeasure d n) := by
      refine lintegral_mono fun p => ?_
      by_cases hp : p ∈ corrMap ρ 1 ⁻¹' S
      · simp only [Set.indicator_of_mem hp, Pi.one_apply]
        exact hchernoff_pt p hp
      · simp [hp]
    have hstep2 :
        ∫⁻ p, ENNReal.ofReal (Real.exp (-t * f3 (proj3 p))) ∂(nullMeasure d n) =
          ∫⁻ w, ENNReal.ofReal (Real.exp (-t * f3 w)) ∂μ6d := by
      rw [← hmap_proj3, lintegral_map (by fun_prop) hproj3_meas]
    let tr := fun g : Fin d → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      ((fun c => (g c).1.1, (fun c => (g c).1.2.1, fun c => (g c).1.2.2)),
        (fun c => (g c).2.1, (fun c => (g c).2.2.1, fun c => (g c).2.2.2)))
    have hmp_tr : MeasurePreserving tr (Measure.pi fun _ : Fin d => μ6) μ6d :=
      measurePreserving_transpose6 d
    have hstep3 :
        ∫⁻ w, ENNReal.ofReal (Real.exp (-t * f3 w)) ∂μ6d =
          ∏ _ : Fin d, ∫⁻ w, ENNReal.ofReal (Real.exp (-t * f1D w)) ∂μ6 := by
      rw [← hmp_tr.map_eq, lintegral_map (by fun_prop) hmp_tr.measurable]
      have hfac : ∀ g : Fin d → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
          ENNReal.ofReal (Real.exp (-t * f3 (tr g))) =
            ∏ c : Fin d, ENNReal.ofReal (Real.exp (-t * f1D (g c))) := fun g => by
        rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => Real.exp_nonneg _, ← Real.exp_sum,
          ← Finset.mul_sum]
      simp_rw [hfac]
      exact TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin d => μ6)
        (f := fun _ w => ENNReal.ofReal (Real.exp (-t * f1D w)))
        (fun _ => by dsimp [f1D]; fun_prop)
    have hstep4 :
        ∏ _ : Fin d, ∫⁻ w, ENNReal.ofReal (Real.exp (-t * f1D w)) ∂μ6 ≤
          ENNReal.ofReal ((1 - ρ ^ 2) ^ (3 * (d : ℝ) / 4)) := by
      have h1d : ∫⁻ w, ENNReal.ofReal (Real.exp (-t * f1D w)) ∂μ6 ≤
          ENNReal.ofReal ((1 - ρ ^ 2) ^ (3 / 4 : ℝ)) :=
        lintegral_three_pair_mgf_1D hρ_ne hρ
      calc ∏ _ : Fin d, ∫⁻ w, ENNReal.ofReal (Real.exp (-t * f1D w)) ∂μ6
          ≤ ∏ _ : Fin d, ENNReal.ofReal ((1 - ρ ^ 2) ^ (3 / 4 : ℝ)) :=
            Finset.prod_le_prod fun _ _ => h1d
        _ = ENNReal.ofReal ((1 - ρ ^ 2) ^ (3 / 4 : ℝ)) ^ d := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ENNReal.ofReal (((1 - ρ ^ 2) ^ (3 / 4 : ℝ)) ^ d) := by
            rw [ENNReal.ofReal_pow (Real.rpow_nonneg h1.le _)]
        _ = ENNReal.ofReal ((1 - ρ ^ 2) ^ (3 * (d : ℝ) / 4)) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul h1.le]
            congr 1; ring
    exact hstep1.trans ((hstep2.trans hstep3).le.trans hstep4)
  rw [Measure.real]
  calc ((altMeasure d n ρ 1) S).toReal
      ≤ (ENNReal.ofReal ((1 - ρ ^ 2) ^ (3 * (d : ℝ) / 4))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
    _ = (1 - ρ ^ 2) ^ (3 * (d : ℝ) / 4) :=
        ENNReal.toReal_ofReal (Real.rpow_nonneg h1.le _)

end OverlapUpperBound

end Papers.arxiv_2206_12011

end
