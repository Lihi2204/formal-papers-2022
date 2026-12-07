module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Deepest nodes in marked
   ordered trees", arXiv:2202.05455 (v2), https://arxiv.org/abs/2202.05455. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.DeltaTransfer
public import PaperLib.Combinatorics.Analytic.Pringsheim

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# $\Delta$-Domain Parameterization and Holomorphicity for Marked Ordered Trees

This module develops the complex-analytic parameterization (`sComplex`, `vComplex`, `AComplex`,
`qComplex`, `DComplex`), strict unit-disc bounds on the optimal $\Delta$-domain `Δ_opt`,
holomorphicity of `DComplex` on `Δ_opt`, and the leading singular expansion
`AComplex_delta_expansion` of `AComplex` at `z = 1 / 5` (`arXiv:2202.05455v2`, Section 4).

## Main declarations

* `Papers.arxiv_2202_05455.sComplex`, `Papers.arxiv_2202_05455.vComplex`,
  `Papers.arxiv_2202_05455.AComplex`, `Papers.arxiv_2202_05455.qComplex`,
  `Papers.arxiv_2202_05455.DComplex`.
* `Papers.arxiv_2202_05455.R_delta`, `Papers.arxiv_2202_05455.Δ_opt`,
  `Papers.arxiv_2202_05455.differentiableOn_AComplex`,
  `Papers.arxiv_2202_05455.differentiableOn_DComplex`.
* `Papers.arxiv_2202_05455.c₀_exact`, `Papers.arxiv_2202_05455.c₀_exact_def`,
  `Papers.arxiv_2202_05455.a₀_deepest`, `Papers.arxiv_2202_05455.a₀_deepest_def`,
  `Papers.arxiv_2202_05455.AComplex_delta_expansion`.

## Source correspondence

Section 4 (`\section{Asymptotics}`) of Helmut Prodinger, "Deepest nodes in marked ordered trees",
`arXiv:2202.05455v2`.

## Formalization Notes

None.
-/

public section

open Asymptotics Complex Combinatorics.Analytic Filter MeasureTheory Metric Real
open scoped Topology Asymptotics

namespace Papers.arxiv_2202_05455

/-! ### Part 1: Complex Algebraic Parameterization on $\Delta$-Domains -/

/-- Auxiliary square-root product `(1 - 5z)^(1/2) * (1 - z)^(1/2)` in `ℂ`. -/
@[expose]
noncomputable def sComplex (z : ℂ) : ℂ :=
  (1 - 5 * z) ^ (1 / 2 : ℂ) * (1 - z) ^ (1 / 2 : ℂ)

/-- Unfolding formula for `sComplex`. -/
theorem sComplex_def (z : ℂ) :
    sComplex z = (1 - 5 * z) ^ (1 / 2 : ℂ) * (1 - z) ^ (1 / 2 : ℂ) :=
  rfl

/-- Complex quadratic tree parameterization `v(z) = 2z / (1 - 3z + s(z))`. -/
@[expose]
noncomputable def vComplex (z : ℂ) : ℂ :=
  2 * z / (1 - 3 * z + sComplex z)

/-- Unfolding formula for `vComplex`. -/
theorem vComplex_def (z : ℂ) :
    vComplex z = 2 * z / (1 - 3 * z + sComplex z) :=
  rfl

/-- Complex generating function `A(z) = z (1 + v(z))` of marked ordered trees. -/
@[expose]
noncomputable def AComplex (z : ℂ) : ℂ :=
  z * (1 + vComplex z)

/-- Unfolding formula for `AComplex`. -/
theorem AComplex_def (z : ℂ) :
    AComplex z = z * (1 + vComplex z) :=
  rfl

/-- Complex parameter `q(z) = v(z)(v(z) + 2) / (2v(z) + 1)`. -/
@[expose]
noncomputable def qComplex (z : ℂ) : ℂ :=
  vComplex z * (vComplex z + 2) / (2 * vComplex z + 1)

/-- Unfolding formula for `qComplex`. -/
theorem qComplex_def (z : ℂ) :
    qComplex z = vComplex z * (vComplex z + 2) / (2 * vComplex z + 1) :=
  rfl

/-- Complex generating function `D(z)` counting total deepest nodes in marked ordered trees. -/
@[expose]
noncomputable def DComplex (z : ℂ) : ℂ :=
  z + (1 - vComplex z ^ 2) ^ 2 / ((vComplex z + 2) * (2 * vComplex z + 1)) *
    ∑' k : ℕ, ((k + 1 : ℂ) * vComplex z ^ (2 * k + 1) * qComplex z ^ (k + 1) /
      (1 - qComplex z ^ (k + 1)))

/-- Unfolding formula for `DComplex`. -/
theorem DComplex_def (z : ℂ) :
    DComplex z = z + (1 - vComplex z ^ 2) ^ 2 / ((vComplex z + 2) * (2 * vComplex z + 1)) *
      ∑' k : ℕ, ((k + 1 : ℂ) * vComplex z ^ (2 * k + 1) * qComplex z ^ (k + 1) /
        (1 - qComplex z ^ (k + 1))) :=
  rfl

private lemma cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [← Complex.cpow_nat_mul]
  norm_num

/-- The square of `sComplex z` equals `1 - 6z + 5z^2` everywhere on `ℂ`. -/
theorem sComplex_sq (z : ℂ) : sComplex z ^ 2 = 1 - 6 * z + 5 * z ^ 2 := by
  rw [sComplex_def, mul_pow, cpow_half_sq, cpow_half_sq]
  ring

/-- The denominator `1 - 3z + sComplex z` never vanishes on `ℂ`. -/
theorem one_sub_three_mul_add_sComplex_ne_zero (z : ℂ) :
    1 - 3 * z + sComplex z ≠ 0 := by
  intro h
  rcases eq_or_ne z 0 with rfl | hz
  · simp [sComplex_def] at h
  · have hprod : (1 - 3 * z + sComplex z) * (1 - 3 * z - sComplex z) = 4 * z ^ 2 := by
      calc (1 - 3 * z + sComplex z) * (1 - 3 * z - sComplex z)
          = (1 - 3 * z) ^ 2 - sComplex z ^ 2 := by ring
        _ = (1 - 3 * z) ^ 2 - (1 - 6 * z + 5 * z ^ 2) := by rw [sComplex_sq]
        _ = 4 * z ^ 2 := by ring
    rw [h, zero_mul] at hprod
    exact hz (sq_eq_zero_iff.mp (mul_eq_zero.mp hprod.symm |>.resolve_left (by norm_num)))

/-- Functional equation `v(z) = z (1 + 3v(z) + v(z)^2)` everywhere on `ℂ`. -/
theorem vComplex_eq (z : ℂ) :
    vComplex z = z * (1 + 3 * vComplex z + vComplex z ^ 2) := by
  set D : ℂ := 1 - 3 * z + sComplex z
  have hD : D ≠ 0 := one_sub_three_mul_add_sComplex_ne_zero z
  rw [vComplex_def]
  change 2 * z / D = z * (1 + 3 * (2 * z / D) + (2 * z / D) ^ 2)
  field_simp [hD]
  have hD_sq : D ^ 2 = (1 - 3 * z) ^ 2 + 2 * (1 - 3 * z) * sComplex z + sComplex z ^ 2 := by
    dsimp only [D]; ring
  calc 2 * z * D
      = 2 * z * (1 - 3 * z + sComplex z) := rfl
    _ = z * ((1 - 3 * z) ^ 2 + 2 * (1 - 3 * z) * sComplex z + (1 - 6 * z + 5 * z ^ 2) +
          6 * z * (1 - 3 * z + sComplex z) + 4 * z ^ 2) := by ring
    _ = z * ((1 - 3 * z) ^ 2 + 2 * (1 - 3 * z) * sComplex z + sComplex z ^ 2 +
          6 * z * D + 4 * z ^ 2) := by rw [sComplex_sq]
    _ = z * (D ^ 2 + 6 * z * D + 4 * z ^ 2) := by rw [← hD_sq]
    _ = z * (D * (D + 2 * z * 3) + 2 ^ 2 * z ^ 2) := by ring

/-- Quadratic functional equation `A(z)^2 - (1 - z) A(z) + z (1 - z) = 0` everywhere on `ℂ`. -/
theorem AComplex_sq_eq (z : ℂ) :
    AComplex z ^ 2 - (1 - z) * AComplex z + z * (1 - z) = 0 := by
  have hv := vComplex_eq z
  calc AComplex z ^ 2 - (1 - z) * AComplex z + z * (1 - z)
      = (z * (1 + vComplex z)) ^ 2 - (1 - z) * (z * (1 + vComplex z)) + z * (1 - z) := by
          rw [AComplex_def]
    _ = z * (z * (1 + 3 * vComplex z + vComplex z ^ 2) - vComplex z) := by ring
    _ = 0 := by rw [← hv, sub_self, mul_zero]

/-- Every `z` in `rescaledDeltaDomain (1 / 5) (π / 3) R` satisfies
`1 - 5z ∈ Complex.slitPlane`. -/
theorem one_sub_five_mul_mem_slitPlane {R : ℝ} {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R) :
    1 - 5 * z ∈ Complex.slitPlane := by
  have h := one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (by positivity) hz
  have heq : (1 : ℂ) - z / (1 / 5 : ℂ) = 1 - 5 * z := by ring
  rwa [heq] at h

private lemma norm_lt_two_fifths_of_mem_delta {R : ℝ} (hR : R ∈ Set.Ioo (1 : ℝ) 2) {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R) :
    ‖z‖ < 2 / 5 := by
  rw [mem_rescaledDeltaDomain_iff, mem_deltaDomain_iff] at hz
  have hnorm : ‖z / (1 / 5 : ℂ)‖ < R := hz.1
  have hdiv : z / (1 / 5 : ℂ) = 5 * z := by ring
  rw [hdiv, norm_mul, Complex.norm_ofNat] at hnorm
  linarith [hR.2]

/-- For `R ∈ (1, 2)`, every `z` in the rescaled $\Delta$-domain around `1 / 5` satisfies
`1 - z ∈ Complex.slitPlane`. -/
theorem one_sub_mem_slitPlane_of_mem_delta {R : ℝ} (hR : R ∈ Set.Ioo (1 : ℝ) 2) {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R) :
    1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hz_norm : ‖z‖ < 2 / 5 := norm_lt_two_fifths_of_mem_delta hR hz
  have hz_re : z.re < 2 / 5 := (Complex.re_le_norm z).trans_lt hz_norm
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-- On `rescaledDeltaDomain (1 / 5) (π / 3) R` with `R ∈ (1, 2)`, `2 * vComplex z + 1 ≠ 0`. -/
theorem two_mul_vComplex_add_one_ne_zero {R : ℝ} (hR : R ∈ Set.Ioo (1 : ℝ) 2) {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R) :
    2 * vComplex z + 1 ≠ 0 := by
  intro h0
  have hv : vComplex z = -1 / 2 := by linear_combination (1 / 2 : ℂ) * h0
  have heq := vComplex_eq z
  rw [hv] at heq
  have hz2 : z = 2 := by
    calc z = -4 * (z * (1 + 3 * (-1 / 2 : ℂ) + (-1 / 2 : ℂ) ^ 2)) := by ring
      _ = -4 * (-1 / 2 : ℂ) := by rw [← heq]
      _ = 2 := by ring
  have hz_norm : ‖z‖ < 2 / 5 := norm_lt_two_fifths_of_mem_delta hR hz
  rw [hz2, Complex.norm_ofNat] at hz_norm
  norm_num at hz_norm

/-- On `rescaledDeltaDomain (1 / 5) (π / 3) R` with `R ∈ (1, 2)`, `vComplex z + 2 ≠ 0`. -/
theorem vComplex_add_two_ne_zero {R : ℝ} (hR : R ∈ Set.Ioo (1 : ℝ) 2) {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R) :
    vComplex z + 2 ≠ 0 := by
  intro h0
  have hv : vComplex z = -2 := by linear_combination h0
  have heq := vComplex_eq z
  rw [hv] at heq
  have hz2 : z = 2 := by
    calc z = -(z * (1 + 3 * (-2 : ℂ) + (-2 : ℂ) ^ 2)) := by ring
      _ = -(-2 : ℂ) := by rw [← heq]
      _ = 2 := by ring
  have hz_norm : ‖z‖ < 2 / 5 := norm_lt_two_fifths_of_mem_delta hR hz
  rw [hz2, Complex.norm_ofNat] at hz_norm
  norm_num at hz_norm

/-- Holomorphicity of `sComplex` on `rescaledDeltaDomain (1 / 5) (π / 3) R` for `R ∈ (1, 2)`. -/
theorem differentiableOn_sComplex {R : ℝ} (hR : R ∈ Set.Ioo (1 : ℝ) 2) :
    DifferentiableOn ℂ sComplex (rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R) := by
  have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - 5 * z) ^ (1 / 2 : ℂ))
      (rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R) :=
    ((differentiableOn_const 1).sub ((differentiableOn_const 5).mul differentiableOn_id)).cpow_const
      fun z hz ↦ one_sub_five_mul_mem_slitPlane hz
  have h2 : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z) ^ (1 / 2 : ℂ))
      (rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R) :=
    ((differentiableOn_const 1).sub differentiableOn_id).cpow_const
      fun z hz ↦ one_sub_mem_slitPlane_of_mem_delta hR hz
  exact h1.mul h2

/-- Holomorphicity of `vComplex` on `rescaledDeltaDomain (1 / 5) (π / 3) R` for `R ∈ (1, 2)`. -/
theorem differentiableOn_vComplex {R : ℝ} (hR : R ∈ Set.Ioo (1 : ℝ) 2) :
    DifferentiableOn ℂ vComplex (rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R) := by
  have hden : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - 3 * z + sComplex z)
      (rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R) :=
    ((differentiableOn_const 1).sub ((differentiableOn_const 3).mul differentiableOn_id)).add
      (differentiableOn_sComplex hR)
  exact ((differentiableOn_const 2).mul differentiableOn_id).div hden
    fun z _ ↦ one_sub_three_mul_add_sComplex_ne_zero z

/-- Holomorphicity of `AComplex` on `rescaledDeltaDomain (1 / 5) (π / 3) R` for `R ∈ (1, 2)`. -/
theorem differentiableOn_AComplex {R : ℝ} (hR : R ∈ Set.Ioo (1 : ℝ) 2) :
    DifferentiableOn ℂ AComplex (rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R) :=
  differentiableOn_id.mul ((differentiableOn_const 1).add (differentiableOn_vComplex hR))

/-- Holomorphicity of `qComplex` on `rescaledDeltaDomain (1 / 5) (π / 3) R` for `R ∈ (1, 2)`. -/
theorem differentiableOn_qComplex {R : ℝ} (hR : R ∈ Set.Ioo (1 : ℝ) 2) :
    DifferentiableOn ℂ qComplex (rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R) := by
  have hv := differentiableOn_vComplex hR
  exact (hv.mul (hv.add (differentiableOn_const 2))).div
    (((differentiableOn_const 2).mul hv).add (differentiableOn_const 1))
    fun z hz ↦ two_mul_vComplex_add_one_ne_zero hR hz

/-! ### Part 2: Strict Unit-Disc Bound and Holomorphicity of `DComplex` on `Δ_opt` -/

/-- At `z = 1 / 5`, `vComplex` evaluates to `1`. -/
theorem vComplex_one_fifth : vComplex (1 / 5 : ℂ) = 1 := by
  simp [vComplex_def, sComplex_def]
  norm_num

/-- Modulus of the principal complex square root `w ^ (1 / 2 : ℂ)`. -/
theorem norm_cpow_half (w : ℂ) : ‖w ^ (1 / 2 : ℂ)‖ = ‖w‖ ^ (1 / 2 : ℝ) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp, Complex.mul_re, Complex.log_re,
      show (1 / 2 : ℂ).re = 1 / 2 by norm_num, show (1 / 2 : ℂ).im = 0 by norm_num,
      mul_zero, sub_zero, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]

private lemma cpow_half_re_eq {w : ℂ} (hw : w ≠ 0) :
    (w ^ (1 / 2 : ℂ)).re = ‖w ^ (1 / 2 : ℂ)‖ * Real.cos (Complex.arg w / 2) := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.exp_re, Complex.norm_exp,
    Complex.mul_im, Complex.log_re, Complex.log_im,
    show (1 / 2 : ℂ).re = 1 / 2 by norm_num, show (1 / 2 : ℂ).im = 0 by norm_num]
  ring_nf

private lemma re_pos_and_abs_im_lt_re_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    0 < (w ^ (1 / 2 : ℂ)).re ∧ |(w ^ (1 / 2 : ℂ)).im| < (w ^ (1 / 2 : ℂ)).re := by
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  have harg : |Complex.arg w| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have harg2 : |Complex.arg w / 2| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]
    linarith [Real.pi_pos]
  have hcos : 0 < Real.cos (Complex.arg w / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp harg2).1, (abs_lt.mp harg2).2⟩
  have hnorm_pos : 0 < ‖w ^ (1 / 2 : ℂ)‖ := by
    rw [norm_cpow_half]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hw0) _
  have hre : 0 < (w ^ (1 / 2 : ℂ)).re := by
    rw [cpow_half_re_eq hw0]
    exact mul_pos hnorm_pos hcos
  refine ⟨hre, ?_⟩
  have hsq : ((w ^ (1 / 2 : ℂ)) ^ 2).re = w.re := by rw [cpow_half_sq]
  rw [sq, Complex.mul_re, ← sq, ← sq] at hsq
  have him_sq : |(w ^ (1 / 2 : ℂ)).im| ^ 2 < (w ^ (1 / 2 : ℂ)).re ^ 2 := by
    rw [sq_abs]
    linarith
  nlinarith [abs_nonneg (w ^ (1 / 2 : ℂ)).im]

/-- On the punctured closed disc `closedBall 0 (1 / 5) \ {1 / 5}`, `‖vComplex z‖ < 1`. -/
theorem norm_vComplex_lt_one_on_closedBall {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) (1 / 5) \ {1 / 5}) :
    ‖vComplex z‖ < 1 := by
  have hz_ball : ‖z‖ ≤ 1 / 5 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
  have hz_ne : z ≠ 1 / 5 := hz.2
  have hz_re : z.re < 1 / 5 := by
    rcases lt_or_ge z.re (1 / 5) with hlt | hge
    · exact hlt
    · exfalso
      have hsq : z.re ^ 2 + z.im ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
        have hnsq : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith [norm_nonneg z]
      have him0 : z.im = 0 := by nlinarith
      have hre1 : z.re = 1 / 5 := by nlinarith
      exact hz_ne (Complex.ext (by simp [hre1]) (by simp [him0]))
  have hw1 : 0 < (1 - 5 * z).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero]
    linarith
  have hw2 : 0 < (1 - z).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  obtain ⟨hu1_re, hu1_im⟩ := re_pos_and_abs_im_lt_re_of_re_pos hw1
  obtain ⟨hu2_re, hu2_im⟩ := re_pos_and_abs_im_lt_re_of_re_pos hw2
  have hs_re : 0 < (sComplex z).re := by
    rw [sComplex_def, Complex.mul_re]
    have him_prod : ((1 - 5 * z) ^ (1 / 2 : ℂ)).im * ((1 - z) ^ (1 / 2 : ℂ)).im ≤
        |((1 - 5 * z) ^ (1 / 2 : ℂ)).im| * |((1 - z) ^ (1 / 2 : ℂ)).im| :=
      le_abs_self _ |>.trans_eq (abs_mul _ _)
    have hlt : |((1 - 5 * z) ^ (1 / 2 : ℂ)).im| * |((1 - z) ^ (1 / 2 : ℂ)).im| <
        ((1 - 5 * z) ^ (1 / 2 : ℂ)).re * ((1 - z) ^ (1 / 2 : ℂ)).re :=
      (mul_le_mul_of_nonneg_right hu1_im.le (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hu2_im hu1_re)
    linarith
  have hden_re : 2 / 5 < (1 - 3 * z + sComplex z).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero]
    linarith
  have hden_norm : 2 / 5 < ‖1 - 3 * z + sComplex z‖ :=
    hden_re.trans_le (Complex.re_le_norm _)
  have hnum_norm : ‖2 * z‖ ≤ 2 / 5 := by
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  rw [vComplex_def, norm_div]
  exact (div_lt_one (by linarith)).mpr (hnum_norm.trans_lt hden_norm)

/-- Exact norm-squared difference identity
`‖1 + 2v‖^2 - ‖v(v + 2)‖^2 = (1 - ‖v‖^2)(1 + ‖v‖^2 + 4 Re v)`. -/
theorem sq_norm_one_add_two_mul_sub (v : ℂ) :
    ‖1 + 2 * v‖ ^ 2 - ‖v * (v + 2)‖ ^ 2 = (1 - ‖v‖ ^ 2) * (1 + ‖v‖ ^ 2 + 4 * v.re) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im, zero_add]
  ring

/-- Whenever `0 < ‖v‖ ≤ 1` and `1 + ‖v‖^2 + 4 Re v ≤ 0`, we have `‖v + v⁻¹ + 3‖ ≤ 2`. -/
theorem norm_add_inv_add_three_le_two {v : ℂ} (hv0 : 0 < ‖v‖) (hv1 : ‖v‖ ≤ 1)
    (hre : 1 + ‖v‖ ^ 2 + 4 * v.re ≤ 0) :
    ‖v + v⁻¹ + 3‖ ≤ 2 := by
  set x : ℝ := v.re
  set y : ℝ := v.im
  set r : ℝ := ‖v‖ ^ 2
  have hr_eq : r = x ^ 2 + y ^ 2 := by
    dsimp only [r, x, y]
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  have hr_pos : 0 < r := sq_pos_of_pos hv0
  have hr_le : r ≤ 1 := by nlinarith
  have hv_ne : v ≠ 0 := norm_pos_iff.mp hv0
  have hnormSq_eq : Complex.normSq v = r := Complex.normSq_eq_norm_sq v
  have hsum_re : (v + v⁻¹ + 3).re = (x * (1 + r) + 3 * r) / r := by
    simp only [Complex.add_re, Complex.inv_re, hnormSq_eq, Complex.re_ofNat, x, r]
    field_simp [hr_pos.ne']
    ring
  have hsum_im : (v + v⁻¹ + 3).im = y * (r - 1) / r := by
    simp only [Complex.add_im, Complex.inv_im, hnormSq_eq, Complex.im_ofNat, add_zero, y, r]
    field_simp [hr_pos.ne']
    ring
  have h5_pos : 0 ≤ 5 + 5 * r + 4 * x := by
    have hx_sq : x ^ 2 ≤ r := by rw [hr_eq]; linarith [sq_nonneg y]
    have h1 : (4 * x) ^ 2 ≤ 16 * r := by linarith
    have h2 : 16 * r < (5 + 5 * r) ^ 2 := by nlinarith
    nlinarith
  have hid : 4 * r ^ 2 - ((x * (1 + r) + 3 * r) ^ 2 + (r - x ^ 2) * (r - 1) ^ 2) =
      (r / 4) * ((1 - r) ^ 2 + (-(1 + r + 4 * x)) * (5 + 5 * r + 4 * x)) := by
    ring
  have hrhs_nn : 0 ≤ (r / 4) * ((1 - r) ^ 2 + (-(1 + r + 4 * x)) * (5 + 5 * r + 4 * x)) := by
    refine mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (mul_nonneg ?_ h5_pos))
    linarith [hre]
  have hy_sq : y ^ 2 = r - x ^ 2 := by linarith [hr_eq]
  have hsq_le : ‖v + v⁻¹ + 3‖ ^ 2 ≤ 2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hsum_re, hsum_im, div_pow, div_pow,
      ← add_div, mul_pow, hy_sq, div_le_iff₀ (sq_pos_of_pos hr_pos)]
    linarith
  nlinarith [norm_nonneg (v + v⁻¹ + 3)]

/-- On the punctured closed disc `closedBall 0 (1 / 5) \ {1 / 5}`, `‖qComplex z‖ < 1`. -/
theorem norm_qComplex_lt_one_on_closedBall {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) (1 / 5) \ {1 / 5}) :
    ‖qComplex z‖ < 1 := by
  have hv_lt : ‖vComplex z‖ < 1 := norm_vComplex_lt_one_on_closedBall hz
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [qComplex_def, vComplex_def]
  have hv_ne : vComplex z ≠ 0 := by
    rw [vComplex_def]
    exact div_ne_zero (mul_ne_zero two_ne_zero hz0) (one_sub_three_mul_add_sComplex_ne_zero z)
  have hv_pos : 0 < ‖vComplex z‖ := norm_pos_iff.mpr hv_ne
  have h1mv : 0 < 1 - ‖vComplex z‖ ^ 2 := by nlinarith [norm_nonneg (vComplex z)]
  have hre_pos : 0 < 1 + ‖vComplex z‖ ^ 2 + 4 * (vComplex z).re := by
    by_contra hle
    push Not at hle
    have hbd := norm_add_inv_add_three_le_two hv_pos hv_lt.le hle
    have heq : z * (vComplex z + (vComplex z)⁻¹ + 3) = 1 := by
      have hveq := vComplex_eq z
      field_simp [hv_ne]
      linear_combination -hveq
    have hz_ball : ‖z‖ ≤ 1 / 5 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
    have hnorm1 : (1 : ℝ) = ‖z * (vComplex z + (vComplex z)⁻¹ + 3)‖ := by rw [heq, norm_one]
    rw [norm_mul] at hnorm1
    have hle2 : ‖z‖ * ‖vComplex z + (vComplex z)⁻¹ + 3‖ ≤ (1 / 5 : ℝ) * 2 :=
      mul_le_mul hz_ball hbd (norm_nonneg _) (by norm_num)
    linarith
  have hsq_diff := sq_norm_one_add_two_mul_sub (vComplex z)
  have hsq_pos : 0 < ‖1 + 2 * vComplex z‖ ^ 2 - ‖vComplex z * (vComplex z + 2)‖ ^ 2 := by
    rw [hsq_diff]
    exact mul_pos h1mv hre_pos
  have hden_pos : 0 < ‖2 * vComplex z + 1‖ := by
    rw [add_comm (2 * vComplex z) 1]
    by_contra hle
    push Not at hle
    have h0 : ‖1 + 2 * vComplex z‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0] at hsq_pos
    nlinarith [sq_nonneg ‖vComplex z * (vComplex z + 2)‖]
  have hnum_lt : ‖vComplex z * (vComplex z + 2)‖ < ‖2 * vComplex z + 1‖ := by
    rw [add_comm (2 * vComplex z) 1]
    nlinarith [norm_nonneg (vComplex z * (vComplex z + 2)), norm_nonneg (1 + 2 * vComplex z)]
  rw [qComplex_def, norm_div]
  exact (div_lt_one hden_pos).mpr hnum_lt

/-- Local cofactor `hvFactor` in `1 - vComplex z = hvFactor z * (1 - 5z)^(1/2)`. -/
@[expose]
noncomputable def hvFactor (z : ℂ) : ℂ :=
  ((1 - 5 * z) ^ (1 / 2 : ℂ) + (1 - z) ^ (1 / 2 : ℂ)) / (1 - 3 * z + sComplex z)

/-- Local cofactor `hqFactor` in `1 - qComplex z = hqFactor z * (1 - 5z)^(1/2)`. -/
@[expose]
noncomputable def hqFactor (z : ℂ) : ℂ :=
  ((1 + vComplex z) / (2 * vComplex z + 1)) * hvFactor z

/-- Exact factorization `1 - vComplex z = hvFactor z * (1 - 5z)^(1/2)` everywhere on `ℂ`. -/
theorem one_sub_vComplex_eq (z : ℂ) :
    1 - vComplex z = hvFactor z * (1 - 5 * z) ^ (1 / 2 : ℂ) := by
  have hD : 1 - 3 * z + sComplex z ≠ 0 := one_sub_three_mul_add_sComplex_ne_zero z
  have h15 : 1 - 5 * z = (1 - 5 * z) ^ (1 / 2 : ℂ) * (1 - 5 * z) ^ (1 / 2 : ℂ) := by
    rw [← sq, cpow_half_sq]
  calc 1 - vComplex z
      = (1 - 3 * z + sComplex z - 2 * z) / (1 - 3 * z + sComplex z) := by
          rw [vComplex_def, one_sub_div hD]
    _ = (1 - 5 * z + sComplex z) / (1 - 3 * z + sComplex z) := by ring
    _ = ((1 - 5 * z) ^ (1 / 2 : ℂ) * (1 - 5 * z) ^ (1 / 2 : ℂ) +
          (1 - 5 * z) ^ (1 / 2 : ℂ) * (1 - z) ^ (1 / 2 : ℂ)) / (1 - 3 * z + sComplex z) := by
          rw [← h15, sComplex_def]
    _ = hvFactor z * (1 - 5 * z) ^ (1 / 2 : ℂ) := by rw [hvFactor]; ring

/-- Exact factorization `1 - qComplex z = hqFactor z * (1 - 5z)^(1/2)` whenever `2v(z) + 1 ≠ 0`. -/
theorem one_sub_qComplex_eq {z : ℂ} (h2v : 2 * vComplex z + 1 ≠ 0) :
    1 - qComplex z = hqFactor z * (1 - 5 * z) ^ (1 / 2 : ℂ) := by
  calc 1 - qComplex z
      = (2 * vComplex z + 1 - vComplex z * (vComplex z + 2)) / (2 * vComplex z + 1) := by
          rw [qComplex_def, one_sub_div h2v]
    _ = ((1 + vComplex z) / (2 * vComplex z + 1)) * (1 - vComplex z) := by ring
    _ = hqFactor z * (1 - 5 * z) ^ (1 / 2 : ℂ) := by
          rw [one_sub_vComplex_eq, hqFactor, mul_assoc]

private lemma continuousAt_cpow_half_zero :
    ContinuousAt (fun w : ℂ ↦ w ^ (1 / 2 : ℂ)) 0 :=
  Complex.continuousAt_cpow_const_of_re_pos (Or.inl le_rfl) (by norm_num)

private lemma continuousAt_sComplex_one_fifth : ContinuousAt sComplex (1 / 5 : ℂ) := by
  have h1 : ContinuousAt (fun z : ℂ ↦ (1 - 5 * z) ^ (1 / 2 : ℂ)) (1 / 5 : ℂ) :=
    continuousAt_cpow_half_zero.comp_of_eq (by fun_prop) (by norm_num)
  have h2 : ContinuousAt (fun z : ℂ ↦ (1 - z) ^ (1 / 2 : ℂ)) (1 / 5 : ℂ) :=
    ContinuousAt.cpow (by fun_prop) continuousAt_const
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num)))
  exact h1.mul h2

/-- Continuity of `vComplex` at `z = 1 / 5`. -/
theorem continuousAt_vComplex_one_fifth : ContinuousAt vComplex (1 / 5 : ℂ) :=
  (continuousAt_const.mul continuousAt_id).div
    ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).add
      continuousAt_sComplex_one_fifth)
    (one_sub_three_mul_add_sComplex_ne_zero _)

/-- Continuity of `hvFactor` at `z = 1 / 5`. -/
theorem continuousAt_hvFactor : ContinuousAt hvFactor (1 / 5 : ℂ) := by
  have h1 : ContinuousAt (fun z : ℂ ↦ (1 - 5 * z) ^ (1 / 2 : ℂ)) (1 / 5 : ℂ) :=
    continuousAt_cpow_half_zero.comp_of_eq (by fun_prop) (by norm_num)
  have h2 : ContinuousAt (fun z : ℂ ↦ (1 - z) ^ (1 / 2 : ℂ)) (1 / 5 : ℂ) :=
    ContinuousAt.cpow (by fun_prop) continuousAt_const
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num)))
  have hden : ContinuousAt (fun z : ℂ ↦ 1 - 3 * z + sComplex z) (1 / 5 : ℂ) :=
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).add
      continuousAt_sComplex_one_fifth
  exact (h1.add h2).div hden (one_sub_three_mul_add_sComplex_ne_zero _)

private lemma four_fifths_cpow_half_eq :
    ((4 / 5 : ℂ) ^ (1 / 2 : ℂ)) = ((2 / Real.sqrt 5 : ℝ) : ℂ) := by
  have h45 : (4 / 5 : ℂ) = (((2 / Real.sqrt 5 : ℝ) : ℂ) ^ (2 : ℕ)) := by
    rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [h45, show (1 / 2 : ℂ) = 2⁻¹ by norm_num]
  refine Complex.sq_cpow_two_inv ?_
  simp only [Complex.ofReal_re]
  positivity

/-- Value of `hvFactor` at `z = 1 / 5`: `hvFactor (1 / 5) = √5`. -/
theorem hvFactor_one_fifth : hvFactor (1 / 5 : ℂ) = (Real.sqrt 5 : ℂ) := by
  have h5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  simp only [hvFactor, sComplex_def]
  have h1 : (1 - 5 * (1 / 5 : ℂ)) = 0 := by norm_num
  have h2 : (1 - (1 / 5 : ℂ)) = 4 / 5 := by norm_num
  have h3 : (1 - 3 * (1 / 5 : ℂ)) = 2 / 5 := by norm_num
  rw [h1, h2, h3, Complex.zero_cpow (by norm_num), zero_mul, add_zero, zero_add,
    four_fifths_cpow_half_eq]
  rw [show (2 / 5 : ℂ) = ((2 / 5 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div, Complex.ofReal_inj]
  field_simp [h5]
  rw [Real.sq_sqrt (by norm_num)]

/-- Continuity of `hqFactor` at `z = 1 / 5`. -/
theorem continuousAt_hqFactor : ContinuousAt hqFactor (1 / 5 : ℂ) := by
  have h2v : (2 * vComplex (1 / 5 : ℂ) + 1 : ℂ) ≠ 0 := by
    rw [vComplex_one_fifth]; norm_num
  exact ((continuousAt_const.add continuousAt_vComplex_one_fifth).div
    ((continuousAt_const.mul continuousAt_vComplex_one_fifth).add continuousAt_const)
    h2v).mul continuousAt_hvFactor

/-- Value of `hqFactor` at `z = 1 / 5`: `hqFactor (1 / 5) = 2 √5 / 3`. -/
theorem hqFactor_one_fifth : hqFactor (1 / 5 : ℂ) = (2 * Real.sqrt 5 / 3 : ℂ) := by
  rw [hqFactor, vComplex_one_fifth, hvFactor_one_fifth]
  ring

private lemma arg_pos_of_im_pos {w : ℂ} (hi : 0 < w.im) : 0 < Complex.arg w := by
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · linarith [Complex.arg_neg_iff.mp hlt]
  · exact hi.ne' (Complex.arg_eq_zero_iff.mp heq).2

/-- On `rescaledDeltaDomain (1 / 5) (π / 3) R`, `|arg (1 - 5z)| < 2π / 3`. -/
theorem abs_arg_one_sub_five_mul_lt {R : ℝ} {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R) :
    |Complex.arg (1 - 5 * z)| < 2 * Real.pi / 3 := by
  rw [mem_rescaledDeltaDomain_iff, mem_deltaDomain_iff] at hz
  have hdiv : z / (1 / 5 : ℂ) = 5 * z := by ring
  rw [hdiv] at hz
  set w : ℂ := 5 * z - 1
  have hw_arg : Real.pi / 3 < |Complex.arg w| := hz.2.2
  have h15 : 1 - 5 * z = -w := by dsimp only [w]; ring
  rw [h15]
  rcases lt_trichotomy w.im 0 with him_neg | him_zero | him_pos
  · have harg_neg : Complex.arg w < 0 := Complex.arg_neg_iff.mpr him_neg
    rw [abs_of_neg harg_neg] at hw_arg
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg him_neg]
    have hle : Complex.arg w + Real.pi ≥ 0 := by linarith [Complex.neg_pi_lt_arg w]
    rw [abs_of_nonneg hle]
    linarith
  · have harg_ne : Complex.arg w ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hw_arg
      linarith [Real.pi_pos]
    have hre_neg : w.re < 0 := by
      by_contra hge
      push Not at hge
      exact harg_ne (Complex.arg_eq_zero_iff.mpr ⟨hge, him_zero⟩)
    have hneg_re : 0 < (-w).re := by simp [hre_neg]
    have hneg_im : (-w).im = 0 := by simp [him_zero]
    rw [Complex.arg_eq_zero_iff.mpr ⟨hneg_re.le, hneg_im⟩, abs_zero]
    positivity
  · have harg_pos : 0 < Complex.arg w := arg_pos_of_im_pos him_pos
    rw [abs_of_pos harg_pos] at hw_arg
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos him_pos]
    have hle : Complex.arg w - Real.pi ≤ 0 := by linarith [Complex.arg_le_pi w]
    rw [abs_of_nonpos hle]
    linarith

/-- On `rescaledDeltaDomain (1 / 5) (π / 3) R`,
`Re ((1 - 5z)^(1/2)) > (1 / 2) * ‖1 - 5z‖^(1/2)`. -/
theorem re_one_sub_five_mul_cpow_half_gt {R : ℝ} {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R) :
    (1 / 2 : ℝ) * ‖1 - 5 * z‖ ^ (1 / 2 : ℝ) < ((1 - 5 * z) ^ (1 / 2 : ℂ)).re := by
  have hslit := one_sub_five_mul_mem_slitPlane hz
  have hne : 1 - 5 * z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have harg := abs_arg_one_sub_five_mul_lt hz
  have harg2 : |Complex.arg (1 - 5 * z) / 2| < Real.pi / 3 := by
    rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]
    linarith
  have hmem1 : Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hmem2 : |Complex.arg (1 - 5 * z) / 2| ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
  have hcos : 1 / 2 < Real.cos (Complex.arg (1 - 5 * z) / 2) := by
    calc (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
      _ < Real.cos |Complex.arg (1 - 5 * z) / 2| :=
          Real.strictAntiOn_cos hmem2 hmem1 harg2
      _ = Real.cos (Complex.arg (1 - 5 * z) / 2) := Real.cos_abs _
  have hnorm_pos : 0 < ‖(1 - 5 * z) ^ (1 / 2 : ℂ)‖ := by
    rw [norm_cpow_half]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _
  rw [cpow_half_re_eq hne, ← norm_cpow_half, mul_comm (1 / 2 : ℝ)]
  exact mul_lt_mul_of_pos_left hcos hnorm_pos

private lemma norm_lt_one_near_one_fifth_of_factor {f h : ℂ → ℂ} {R : ℝ}
    (hh_cont : ContinuousAt h (1 / 5 : ℂ))
    {c : ℝ} (hc : 0 < c) (hh_val : h (1 / 5 : ℂ) = (c : ℂ))
    (hf_eq : ∀ z ∈ rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R,
      1 - f z = h z * (1 - 5 * z) ^ (1 / 2 : ℂ)) :
    ∃ δ > 0, ∀ z ∈ rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R ∩
      Metric.ball (1 / 5 : ℂ) δ, ‖f z‖ < 1 := by
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hh_cont (c / 4) (by positivity)
  let δ₂ : ℝ := (c / (4 * (5 * c / 4) ^ 2)) ^ 2 / 5
  have hδ₂ : 0 < δ₂ := by positivity
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz ↦ ?_⟩
  have hz_delta : z ∈ rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R := hz.1
  have hz_ball : z ∈ Metric.ball (1 / 5 : ℂ) (min δ₁ δ₂) := hz.2
  have hdist₁ : dist z (1 / 5 : ℂ) < δ₁ := (Metric.mem_ball.mp hz_ball).trans_le (min_le_left _ _)
  have hdist₂ : dist z (1 / 5 : ℂ) < δ₂ := (Metric.mem_ball.mp hz_ball).trans_le (min_le_right _ _)
  have hh_diff : ‖h z - (c : ℂ)‖ < c / 4 := by
    have hlt := hball₁ hdist₁
    rwa [hh_val, dist_eq_norm] at hlt
  have hh_norm : ‖h z‖ ≤ 5 * c / 4 := by
    have h1 := norm_sub_norm_le (h z) (c : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hc.le] at h1
    linarith
  set ζ : ℂ := (1 - 5 * z) ^ (1 / 2 : ℂ)
  have hζ_norm : ‖ζ‖ = ‖1 - 5 * z‖ ^ (1 / 2 : ℝ) := norm_cpow_half _
  have h15_ne : 1 - 5 * z ≠ 0 :=
    Complex.slitPlane_ne_zero (one_sub_five_mul_mem_slitPlane hz_delta)
  have hζ_pos : 0 < ‖ζ‖ := by
    rw [hζ_norm]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr h15_ne) _
  have hζ_re : (1 / 2 : ℝ) * ‖ζ‖ < ζ.re := by
    rw [hζ_norm]
    exact re_one_sub_five_mul_cpow_half_gt hz_delta
  set w : ℂ := 1 - f z
  have hw_eq : w = (c : ℂ) * ζ + (h z - (c : ℂ)) * ζ := by
    dsimp only [w]
    rw [hf_eq z hz_delta]
    ring
  have hw_re : (c / 4) * ‖ζ‖ ≤ w.re := by
    rw [hw_eq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    have hrem : -((h z - (c : ℂ)) * ζ).re ≤ ‖h z - (c : ℂ)‖ * ‖ζ‖ := by
      have h1 := Complex.re_le_norm (-((h z - (c : ℂ)) * ζ))
      rw [Complex.neg_re, norm_neg, norm_mul] at h1
      exact h1
    have hrem2 : ‖h z - (c : ℂ)‖ * ‖ζ‖ ≤ (c / 4) * ‖ζ‖ :=
      mul_le_mul_of_nonneg_right hh_diff.le hζ_pos.le
    nlinarith
  have hw_norm : ‖w‖ ≤ (5 * c / 4) * ‖ζ‖ := by
    dsimp only [w]
    rw [hf_eq z hz_delta, norm_mul]
    exact mul_le_mul_of_nonneg_right hh_norm hζ_pos.le
  have h15_lt : ‖1 - 5 * z‖ < (c / (4 * (5 * c / 4) ^ 2)) ^ 2 := by
    have h5z : ‖1 - 5 * z‖ = 5 * dist z (1 / 5 : ℂ) := by
      rw [dist_eq_norm, show (1 - 5 * z : ℂ) = (-5 : ℂ) * (z - 1 / 5) by ring, norm_mul]
      simp
    have h5δ : 5 * δ₂ = (c / (4 * (5 * c / 4) ^ 2)) ^ 2 := by dsimp only [δ₂]; ring
    linarith
  have hζ_lt : ‖ζ‖ < c / (4 * (5 * c / 4) ^ 2) := by
    rw [hζ_norm]
    have hsqrt : ‖1 - 5 * z‖ ^ (1 / 2 : ℝ) = Real.sqrt ‖1 - 5 * z‖ := Real.sqrt_eq_rpow _ |>.symm
    rw [hsqrt]
    exact Real.sqrt_lt' (by positivity) |>.mpr h15_lt
  have hf_sq : ‖f z‖ ^ 2 = 1 - 2 * w.re + ‖w‖ ^ 2 := by
    have hfw : f z = 1 - w := by dsimp only [w]; ring
    rw [hfw, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    ring
  have hw_sq_lt : ‖w‖ ^ 2 < 2 * w.re := by
    calc ‖w‖ ^ 2 ≤ ((5 * c / 4) * ‖ζ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
      _ = ((5 * c / 4) ^ 2 * ‖ζ‖) * ‖ζ‖ := by ring
      _ < ((5 * c / 4) ^ 2 * (c / (4 * (5 * c / 4) ^ 2))) * ‖ζ‖ := by
          gcongr
      _ = (c / 4) * ‖ζ‖ := by field_simp
      _ < 2 * ((c / 4) * ‖ζ‖) := by nlinarith
      _ ≤ 2 * w.re := by linarith
  have hf_sq_lt : ‖f z‖ ^ 2 < 1 := by linarith
  nlinarith [norm_nonneg (f z)]

/-- Near `z = 1 / 5` inside `rescaledDeltaDomain (1 / 5) (π / 3) R`,
`Re(1 - q(z)) ≥ c ‖1 - 5z‖^(1/2) > 0`, `‖q(z)‖ < 1`, and `‖v(z)^2 q(z)‖ < 1`. -/
theorem local_delta_norm_bounds {R : ℝ} (hR : R ∈ Set.Ioo (1 : ℝ) 2) :
    ∃ δ > 0, ∃ c > 0, ∀ z ∈ rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R ∩
      Metric.ball (1 / 5 : ℂ) δ,
      c * ‖1 - 5 * z‖ ^ (1 / 2 : ℝ) ≤ (1 - qComplex z).re ∧
      0 < (1 - qComplex z).re ∧
      ‖qComplex z‖ < 1 ∧
      ‖vComplex z ^ 2 * qComplex z‖ < 1 := by
  let cq : ℝ := 2 * Real.sqrt 5 / 3
  have hcq : 0 < cq := by positivity
  have hcq_val : hqFactor (1 / 5 : ℂ) = (cq : ℂ) := by
    dsimp only [cq]
    push_cast
    exact hqFactor_one_fifth
  obtain ⟨δq, hδq, hq_ball⟩ := norm_lt_one_near_one_fifth_of_factor continuousAt_hqFactor hcq
    hcq_val fun z hz ↦ one_sub_qComplex_eq (two_mul_vComplex_add_one_ne_zero hR hz)
  let hvq : ℂ → ℂ := fun z ↦ (1 + vComplex z) * hvFactor z + vComplex z ^ 2 * hqFactor z
  have hhvq_cont : ContinuousAt hvq (1 / 5 : ℂ) :=
    ((continuousAt_const.add continuousAt_vComplex_one_fifth).mul continuousAt_hvFactor).add
      ((continuousAt_vComplex_one_fifth.pow 2).mul continuousAt_hqFactor)
  let cvq : ℝ := 8 * Real.sqrt 5 / 3
  have hcvq : 0 < cvq := by positivity
  have hhvq_val : hvq (1 / 5 : ℂ) = (cvq : ℂ) := by
    simp only [hvq, vComplex_one_fifth, hvFactor_one_fifth, hqFactor_one_fifth, cvq]
    push_cast
    ring
  have hvq_eq : ∀ z ∈ rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R,
      1 - vComplex z ^ 2 * qComplex z = hvq z * (1 - 5 * z) ^ (1 / 2 : ℂ) := by
    intro z hz
    calc 1 - vComplex z ^ 2 * qComplex z
        = (1 + vComplex z) * (1 - vComplex z) + vComplex z ^ 2 * (1 - qComplex z) := by ring
      _ = (1 + vComplex z) * (hvFactor z * (1 - 5 * z) ^ (1 / 2 : ℂ)) +
            vComplex z ^ 2 * (hqFactor z * (1 - 5 * z) ^ (1 / 2 : ℂ)) := by
          rw [one_sub_qComplex_eq (two_mul_vComplex_add_one_ne_zero hR hz), one_sub_vComplex_eq]
      _ = hvq z * (1 - 5 * z) ^ (1 / 2 : ℂ) := by dsimp only [hvq]; ring
  obtain ⟨δvq, hδvq, hvq_ball⟩ :=
    norm_lt_one_near_one_fifth_of_factor hhvq_cont hcvq hhvq_val hvq_eq
  obtain ⟨δre, hδre, hre_ball⟩ :=
    Metric.continuousAt_iff.mp continuousAt_hqFactor (cq / 4) (by positivity)
  let δ : ℝ := min δq (min δvq δre)
  have hδ : 0 < δ := lt_min hδq (lt_min hδvq hδre)
  refine ⟨δ, hδ, cq / 4, by positivity, fun z hz ↦ ?_⟩
  have hz_delta : z ∈ rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R := hz.1
  have hz_ball : z ∈ Metric.ball (1 / 5 : ℂ) δ := hz.2
  have hzq : z ∈ rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R ∩ Metric.ball (1 / 5 : ℂ) δq :=
    ⟨hz_delta, (Metric.mem_ball.mp hz_ball).trans_le (min_le_left _ _)⟩
  have hzvq :
      z ∈ rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R ∩ Metric.ball (1 / 5 : ℂ) δvq :=
    ⟨hz_delta, (Metric.mem_ball.mp hz_ball).trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hzre : dist z (1 / 5 : ℂ) < δre :=
    (Metric.mem_ball.mp hz_ball).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hh_diff : ‖hqFactor z - (cq : ℂ)‖ < cq / 4 := by
    have hlt := hre_ball hzre
    rwa [hcq_val, dist_eq_norm] at hlt
  set ζ : ℂ := (1 - 5 * z) ^ (1 / 2 : ℂ)
  have hζ_norm : ‖ζ‖ = ‖1 - 5 * z‖ ^ (1 / 2 : ℝ) := norm_cpow_half _
  have h15_ne : 1 - 5 * z ≠ 0 :=
    Complex.slitPlane_ne_zero (one_sub_five_mul_mem_slitPlane hz_delta)
  have hζ_pos : 0 < ‖ζ‖ := by
    rw [hζ_norm]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr h15_ne) _
  have hζ_re : (1 / 2 : ℝ) * ‖ζ‖ < ζ.re := by
    rw [hζ_norm]
    exact re_one_sub_five_mul_cpow_half_gt hz_delta
  have h1q_re : (cq / 4) * ‖1 - 5 * z‖ ^ (1 / 2 : ℝ) ≤ (1 - qComplex z).re := by
    rw [← hζ_norm, one_sub_qComplex_eq (two_mul_vComplex_add_one_ne_zero hR hz_delta),
      show hqFactor z * ζ = (cq : ℂ) * ζ + (hqFactor z - (cq : ℂ)) * ζ by ring,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hrem : -((hqFactor z - (cq : ℂ)) * ζ).re ≤ ‖hqFactor z - (cq : ℂ)‖ * ‖ζ‖ := by
      have h1 := Complex.re_le_norm (-((hqFactor z - (cq : ℂ)) * ζ))
      rw [Complex.neg_re, norm_neg, norm_mul] at h1
      exact h1
    have hrem2 : ‖hqFactor z - (cq : ℂ)‖ * ‖ζ‖ ≤ (cq / 4) * ‖ζ‖ :=
      mul_le_mul_of_nonneg_right hh_diff.le hζ_pos.le
    nlinarith
  have h1q_pos : 0 < (1 - qComplex z).re :=
    lt_of_lt_of_le (mul_pos (by positivity) (by rw [← hζ_norm]; exact hζ_pos)) h1q_re
  exact ⟨h1q_re, h1q_pos, hq_ball z hzq, hvq_ball z hzvq⟩

/-- Existence of an optimal radius `R_delta ∈ (1, 2)` such that `‖q(z)‖ < 1` and
`‖v(z)^2 q(z)‖ < 1` everywhere on `rescaledDeltaDomain (1 / 5) (π / 3) R_delta`. -/
theorem exists_R_delta_norm_lt_one :
    ∃ R ∈ Set.Ioo (1 : ℝ) 2,
      ∀ z ∈ rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R,
        ‖qComplex z‖ < 1 ∧ ‖vComplex z ^ 2 * qComplex z‖ < 1 := by
  have h32 : (3 / 2 : ℝ) ∈ Set.Ioo (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  let Δ₃₂ : Set ℂ := rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) (3 / 2)
  have hΔ₃₂_open : IsOpen Δ₃₂ :=
    isOpen_rescaledDeltaDomain (by positivity) (by linarith [Real.pi_pos])
  obtain ⟨δ₀, hδ₀_pos, _, _, hlocal⟩ := local_delta_norm_bounds h32
  let δ : ℝ := min δ₀ (1 / 5)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by norm_num)
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  let K₀ : Set ℂ := Metric.closedBall (0 : ℂ) (1 / 5) \ Metric.ball (1 / 5 : ℂ) δ'
  have hK₀_compact : IsCompact K₀ :=
    (isCompact_closedBall (0 : ℂ) (1 / 5)).diff Metric.isOpen_ball
  have hK₀_sub_cball : K₀ ⊆ Metric.closedBall (0 : ℂ) (1 / 5) \ {1 / 5} := by
    intro z hz
    refine ⟨hz.1, fun h15 ↦ hz.2 ?_⟩
    rw [Set.mem_singleton_iff.mp h15]
    exact Metric.mem_ball_self hδ'_pos
  have hK₀_sub_Δ : K₀ ⊆ Δ₃₂ := by
    intro z hz
    have hz_cball := hK₀_sub_cball hz
    have h5z : 5 * z ∈ Metric.closedBall (0 : ℂ) 1 \ {1} := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_ofNat]
        have hz1 : ‖z‖ ≤ 1 / 5 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hz_cball.1
        linarith
      · intro h1
        apply hz_cball.2
        rw [Set.mem_singleton_iff]
        calc z = (1 / 5 : ℂ) * (5 * z) := by ring
          _ = (1 / 5 : ℂ) * 1 := by rw [Set.mem_singleton_iff.mp h1]
          _ = 1 / 5 := by ring
    have hmem := closedBall_sdiff_one_subset_deltaDomain
      (by linarith [Real.pi_pos] : Real.pi / 3 < Real.pi / 2)
      (by norm_num : (1 : ℝ) < 3 / 2) h5z
    rw [mem_rescaledDeltaDomain_iff, show z / (1 / 5 : ℂ) = 5 * z by ring]
    exact hmem
  let Φ : ℂ → ℝ := fun z ↦ max ‖qComplex z‖ ‖vComplex z ^ 2 * qComplex z‖
  have hΦ_cont : ContinuousOn Φ Δ₃₂ :=
    (differentiableOn_qComplex h32).continuousOn.norm.sup
      (((differentiableOn_vComplex h32).pow 2).mul
        (differentiableOn_qComplex h32)).continuousOn.norm
  have hΦ_lt : ∀ z ∈ K₀, Φ z < 1 := by
    intro z hz
    have hz_cball := hK₀_sub_cball hz
    have hq := norm_qComplex_lt_one_on_closedBall hz_cball
    have hv := norm_vComplex_lt_one_on_closedBall hz_cball
    have hvq : ‖vComplex z ^ 2 * qComplex z‖ < 1 := by
      rw [norm_mul, norm_pow]
      have h1 : ‖vComplex z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hv.le
      nlinarith [norm_nonneg (qComplex z)]
    exact max_lt hq hvq
  have hball_exists : ∀ z₀ : K₀, ∃ r : ℝ, 0 < r ∧
      Metric.ball z₀.1 r ⊆ Δ₃₂ ∧ ∀ w ∈ Metric.ball z₀.1 r, Φ w < 1 := by
    intro z₀
    have hΔ_nhds : Δ₃₂ ∈ 𝓝 z₀.1 := hΔ₃₂_open.mem_nhds (hK₀_sub_Δ z₀.2)
    have hΦ_at : ContinuousAt Φ z₀.1 := hΦ_cont.continuousAt hΔ_nhds
    have hlt_nhds : {w : ℂ | Φ w < 1} ∈ 𝓝 z₀.1 := hΦ_at.eventually (gt_mem_nhds (hΦ_lt z₀.1 z₀.2))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hΔ_nhds hlt_nhds)
    exact ⟨r, hr_pos, fun w hw ↦ (hr_sub hw).1, fun w hw ↦ (hr_sub hw).2⟩
  choose r_fn hr_pos hr_sub hr_lt using hball_exists
  obtain ⟨S, hS_cov⟩ := hK₀_compact.elim_finite_subcover
    (fun z₀ : K₀ ↦ Metric.ball z₀.1 (r_fn z₀ / 2)) (fun _ ↦ Metric.isOpen_ball)
    fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨z, hz⟩))⟩
  have h0_K₀ : (0 : ℂ) ∈ K₀ := by
    refine ⟨Metric.mem_closedBall_self (by norm_num), ?_⟩
    rw [Metric.mem_ball, dist_zero_left, Complex.norm_div, norm_one, Complex.norm_ofNat]
    have hδ'_le : δ' ≤ 1 / 10 := by dsimp only [δ', δ]; linarith [min_le_right δ₀ (1 / 5)]
    linarith
  have hS_ne : S.Nonempty := by
    obtain ⟨z₀, hz₀, _⟩ := Set.mem_iUnion₂.mp (hS_cov h0_K₀)
    exact ⟨z₀, hz₀⟩
  let r_min : ℝ := min (δ / 2) (S.inf' hS_ne fun z₀ ↦ r_fn z₀ / 2)
  have hr_min_pos : 0 < r_min := by
    refine lt_min (half_pos hδ_pos) ?_
    rw [Finset.lt_inf'_iff]
    intro z₀ _
    exact half_pos (hr_pos z₀)
  let R : ℝ := min (3 / 2) (1 + 5 * r_min)
  have hR_mem : R ∈ Set.Ioo (1 : ℝ) 2 := ⟨lt_min (by norm_num) (by linarith),
    (min_le_left _ _).trans_lt (by norm_num)⟩
  refine ⟨R, hR_mem, fun z hz ↦ ?_⟩
  have hz_Δ₃₂ : z ∈ Δ₃₂ := rescaledDeltaDomain_mono le_rfl (min_le_left _ _) hz
  by_cases hball : z ∈ Metric.ball (1 / 5 : ℂ) δ
  · have hz_loc := hlocal z ⟨hz_Δ₃₂, (Metric.mem_ball.mp hball).trans_le (min_le_left _ _)⟩
    exact ⟨hz_loc.2.2.1, hz_loc.2.2.2⟩
  · rw [Metric.mem_ball, not_lt] at hball
    have hz_norm_lt : ‖z‖ < R / 5 := by
      rw [mem_rescaledDeltaDomain_iff, mem_deltaDomain_iff] at hz
      have hdiv : z / (1 / 5 : ℂ) = 5 * z := by ring
      rw [hdiv, norm_mul, Complex.norm_ofNat] at hz
      linarith
    have hz_norm_ub : ‖z‖ < 1 / 5 + r_min :=
      hz_norm_lt.trans_le (by have := min_le_right (3 / 2 : ℝ) (1 + 5 * r_min); linarith)
    let z₀ : ℂ := if ‖z‖ ≤ 1 / 5 then z else ((1 / (5 * ‖z‖) : ℝ) : ℂ) * z
    have hz₀_cball : ‖z₀‖ ≤ 1 / 5 := by
      dsimp only [z₀]
      split_ifs with hle
      · exact hle
      · have hz_pos : 0 < ‖z‖ := by linarith
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        field_simp [hz_pos.ne']
        rfl
    have hzz₀_dist : ‖z - z₀‖ < r_min := by
      dsimp only [z₀]
      split_ifs with hle
      · simpa using hr_min_pos
      · push Not at hle
        have hz_pos : 0 < ‖z‖ := by linarith
        have hsub : z - ((1 / (5 * ‖z‖) : ℝ) : ℂ) * z =
            (((1 - 1 / (5 * ‖z‖)) : ℝ) : ℂ) * z := by
          push_cast; ring
        have h1m_nn : 0 ≤ 1 - 1 / (5 * ‖z‖) := by
          rw [sub_nonneg, div_le_one (by positivity)]
          linarith
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1m_nn]
        have hmul : (1 - 1 / (5 * ‖z‖)) * ‖z‖ = ‖z‖ - 1 / 5 := by
          field_simp [hz_pos.ne']
        linarith
    have hz₀_K₀ : z₀ ∈ K₀ := by
      refine ⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hz₀_cball), ?_⟩
      rw [Metric.mem_ball, not_lt, dist_eq_norm]
      have htri : ‖z - 1 / 5‖ ≤ ‖z - z₀‖ + ‖z₀ - 1 / 5‖ :=
        norm_sub_le_norm_sub_add_norm_sub z z₀ (1 / 5)
      have hzz₀_δ : ‖z - z₀‖ < δ / 2 := hzz₀_dist.trans_le (min_le_left _ _)
      rw [dist_eq_norm] at hball
      dsimp only [δ']
      linarith
    obtain ⟨z₁, hz₁_S, hz₀_ball⟩ := Set.mem_iUnion₂.mp (hS_cov hz₀_K₀)
    have hzz₁_ball : z ∈ Metric.ball z₁.1 (r_fn z₁) := by
      rw [Metric.mem_ball, dist_eq_norm] at hz₀_ball ⊢
      have hzz₀_r : ‖z - z₀‖ < r_fn z₁ / 2 :=
        hzz₀_dist.trans_le ((min_le_right _ _).trans (Finset.inf'_le _ hz₁_S))
      calc ‖z - z₁.1‖ ≤ ‖z - z₀‖ + ‖z₀ - z₁.1‖ := norm_sub_le_norm_sub_add_norm_sub z z₀ z₁.1
        _ < r_fn z₁ / 2 + r_fn z₁ / 2 := add_lt_add hzz₀_r hz₀_ball
        _ = r_fn z₁ := add_halves _
    have hΦz : Φ z < 1 := hr_lt z₁ z hzz₁_ball
    exact ⟨(le_max_left _ _).trans_lt hΦz, (le_max_right _ _).trans_lt hΦz⟩

/-- Chosen outer $\Delta$-domain radius `R_delta ∈ (1, 2)` on which `‖q(z)‖ < 1` and
`‖v(z)^2 q(z)‖ < 1`. -/
@[expose]
noncomputable def R_delta : ℝ :=
  Classical.choose exists_R_delta_norm_lt_one

/-- `R_delta` lies in `(1, 2)`. -/
theorem R_delta_mem_Ioo : R_delta ∈ Set.Ioo (1 : ℝ) 2 :=
  (Classical.choose_spec exists_R_delta_norm_lt_one).1

/-- Optimal rescaled $\Delta$-domain `Δ_opt = rescaledDeltaDomain (1 / 5) (π / 3) R_delta`. -/
@[expose]
noncomputable def Δ_opt : Set ℂ :=
  rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R_delta

/-- Unfolding formula for `Δ_opt`. -/
theorem Δ_opt_def :
    Δ_opt = rescaledDeltaDomain (1 / 5 : ℂ) (Real.pi / 3) R_delta :=
  rfl

/-- Strict unit-disc bounds `‖qComplex z‖ < 1` and `‖vComplex z ^ 2 * qComplex z‖ < 1` on
`Δ_opt`. -/
theorem norm_qComplex_lt_one_on_deltaOpt {z : ℂ} (hz : z ∈ Δ_opt) :
    ‖qComplex z‖ < 1 ∧ ‖vComplex z ^ 2 * qComplex z‖ < 1 :=
  (Classical.choose_spec exists_R_delta_norm_lt_one).2 z hz

/-- Every point `z ∈ Δ_opt` admits an open ball `ball z r ⊆ Δ_opt` on which both `‖qComplex‖` and
`‖vComplex ^ 2 * qComplex‖` are uniformly bounded by a constant `M < 1`. -/
theorem exists_ball_subset_deltaOpt_norm_lt {z : ℂ} (hz : z ∈ Δ_opt) :
    ∃ r > 0, ∃ M < (1 : ℝ), Metric.ball z r ⊆ Δ_opt ∧
      ∀ w ∈ Metric.ball z r, ‖qComplex w‖ ≤ M ∧ ‖vComplex w ^ 2 * qComplex w‖ ≤ M := by
  have hopen : IsOpen Δ_opt :=
    isOpen_rescaledDeltaDomain (by positivity) (by linarith [Real.pi_pos])
  let Φ : ℂ → ℝ := fun w ↦ max ‖qComplex w‖ ‖vComplex w ^ 2 * qComplex w‖
  have hΦ_cont : ContinuousAt Φ z := by
    have hcont_on : ContinuousOn Φ Δ_opt :=
      (differentiableOn_qComplex R_delta_mem_Ioo).continuousOn.norm.sup
        (((differentiableOn_vComplex R_delta_mem_Ioo).pow 2).mul
          (differentiableOn_qComplex R_delta_mem_Ioo)).continuousOn.norm
    exact hcont_on.continuousAt (hopen.mem_nhds hz)
  have hΦz : Φ z < 1 :=
    max_lt (norm_qComplex_lt_one_on_deltaOpt hz).1 (norm_qComplex_lt_one_on_deltaOpt hz).2
  let M : ℝ := (1 + Φ z) / 2
  have hM_lt : M < 1 := by dsimp only [M]; linarith
  have hΦ_lt_M : Φ z < M := by dsimp only [M]; linarith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hopen.mem_nhds hz) (hΦ_cont.eventually (gt_mem_nhds hΦ_lt_M)))
  refine ⟨r, hr, M, hM_lt, fun w hw ↦ (hball hw).1, fun w hw ↦ ?_⟩
  have hΦw : Φ w ≤ M := (hball hw).2.le
  exact ⟨(le_max_left _ _).trans hΦw, (le_max_right _ _).trans hΦw⟩

/-- `DComplex` is holomorphic on `Δ_opt`. -/
theorem differentiableOn_DComplex : DifferentiableOn ℂ DComplex Δ_opt := by
  have hopen : IsOpen Δ_opt :=
    isOpen_rescaledDeltaDomain (by positivity) (by linarith [Real.pi_pos])
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨r₁, hr₁, M₀, hM₀_lt, hball₁, hbd⟩ := exists_ball_subset_deltaOpt_norm_lt hz
  let M : ℝ := max (1 / 2) M₀
  have hM_pos : 0 < M := by positivity
  have hM_lt : M < 1 := max_lt (by norm_num) hM₀_lt
  have hv_cont : ContinuousAt vComplex z :=
    (differentiableOn_vComplex R_delta_mem_Ioo).continuousOn.continuousAt (hopen.mem_nhds hz)
  obtain ⟨r₂, hr₂, hv_ball⟩ := Metric.continuousAt_iff.mp hv_cont 1 zero_lt_one
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hball_sub : Metric.ball z r ⊆ Δ_opt :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
  let F : ℕ → ℂ → ℂ := fun k w ↦
    (k + 1 : ℂ) * vComplex w ^ (2 * k + 1) * qComplex w ^ (k + 1) / (1 - qComplex w ^ (k + 1))
  have hF_diff : ∀ k : ℕ, DifferentiableOn ℂ (F k) (Metric.ball z r) := by
    intro k
    have hv_b : DifferentiableOn ℂ vComplex (Metric.ball z r) :=
      (differentiableOn_vComplex R_delta_mem_Ioo).mono hball_sub
    have hq_b : DifferentiableOn ℂ qComplex (Metric.ball z r) :=
      (differentiableOn_qComplex R_delta_mem_Ioo).mono hball_sub
    refine (((differentiableOn_const (k + 1 : ℂ)).mul (hv_b.pow _)).mul (hq_b.pow _)).div
      ((differentiableOn_const 1).sub (hq_b.pow _)) fun w hw ↦ ?_
    have hqw_lt : ‖qComplex w‖ < 1 :=
      (norm_qComplex_lt_one_on_deltaOpt (hball_sub hw)).1
    intro h0
    have hpow1 : ‖qComplex w ^ (k + 1)‖ = 1 := by
      rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_pow] at hpow1
    have hpow_lt : ‖qComplex w‖ ^ (k + 1) < 1 :=
      pow_lt_one₀ (norm_nonneg _) hqw_lt (Nat.succ_ne_zero k)
    linarith
  let Cv : ℝ := ‖vComplex z‖ + 1
  have hCv_nn : 0 ≤ Cv := by positivity
  let u : ℕ → ℝ := fun k ↦ (Cv / (1 - M)) * ((k + 1 : ℝ) * M ^ k)
  have hu_sum : Summable u := by
    have h1 : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) * M ^ k)) := by
      have hs := (hasSum_coe_mul_geometric_of_norm_lt_one (r := M)
        (by rwa [Real.norm_of_nonneg hM_pos.le])).summable
      have hs_shift := ((summable_nat_add_iff 1).mpr hs).mul_left M⁻¹
      refine hs_shift.congr fun k ↦ ?_
      rw [pow_succ']
      push_cast
      field_simp [hM_pos.ne']
    exact h1.mul_left (Cv / (1 - M))
  have hF_le : ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball z r → ‖F k w‖ ≤ u k := by
    intro k w hw
    have hw₁ : w ∈ Metric.ball z r₁ := Metric.ball_subset_ball (min_le_left _ _) hw
    have hw₂ : w ∈ Metric.ball z r₂ := Metric.ball_subset_ball (min_le_right _ _) hw
    have hvw_le : ‖vComplex w‖ ≤ Cv := by
      have h1 := norm_sub_norm_le (vComplex w) (vComplex z)
      have h2 := (hv_ball hw₂).le
      rw [dist_eq_norm] at h2
      linarith
    have hqw_le : ‖qComplex w‖ ≤ M := (hbd w hw₁).1.trans (le_max_right _ _)
    have hvqw_le : ‖vComplex w ^ 2 * qComplex w‖ ≤ M := (hbd w hw₁).2.trans (le_max_right _ _)
    have hden_ge : 1 - M ≤ ‖1 - qComplex w ^ (k + 1)‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (qComplex w ^ (k + 1))
      rw [norm_one, norm_pow] at h1
      have hpow : ‖qComplex w‖ ^ (k + 1) ≤ M :=
        (pow_le_pow_left₀ (norm_nonneg _) hqw_le (k + 1)).trans
          (pow_le_of_le_one hM_pos.le hM_lt.le (Nat.succ_ne_zero k))
      linarith
    have hnum_le : ‖(k + 1 : ℂ) * vComplex w ^ (2 * k + 1) * qComplex w ^ (k + 1)‖ ≤
        Cv * ((k + 1 : ℝ) * M ^ k) := by
      have hpow_eq : vComplex w ^ (2 * k + 1) * qComplex w ^ (k + 1) =
          vComplex w * (vComplex w ^ 2 * qComplex w) ^ k * qComplex w := by
        ring
      rw [mul_assoc, hpow_eq, norm_mul, norm_mul, norm_mul, norm_pow]
      have hk_norm : ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) := by
        have hk_eq : ((k + 1 : ℝ) : ℂ) = (k + 1 : ℂ) := by push_cast; ring
        rw [← hk_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hk_norm]
      have hprod1 : ‖vComplex w‖ * (‖vComplex w ^ 2 * qComplex w‖ ^ k * ‖qComplex w‖) ≤
          Cv * (M ^ k * 1) := by
        refine mul_le_mul hvw_le (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hvqw_le k)
          (hqw_le.trans hM_lt.le) (norm_nonneg _) (by positivity)) (by positivity) hCv_nn
      calc (k + 1 : ℝ) * (‖vComplex w‖ * ‖vComplex w ^ 2 * qComplex w‖ ^ k * ‖qComplex w‖)
          = (k + 1 : ℝ) * (‖vComplex w‖ * (‖vComplex w ^ 2 * qComplex w‖ ^ k * ‖qComplex w‖)) := by
              ring
        _ ≤ (k + 1 : ℝ) * (Cv * (M ^ k * 1)) := mul_le_mul_of_nonneg_left hprod1 (by positivity)
        _ = Cv * ((k + 1 : ℝ) * M ^ k) := by ring
    dsimp only [F, u]
    rw [norm_div, div_mul_eq_mul_div]
    calc ‖(k + 1 : ℂ) * vComplex w ^ (2 * k + 1) * qComplex w ^ (k + 1)‖ /
          ‖1 - qComplex w ^ (k + 1)‖
        ≤ (Cv * ((k + 1 : ℝ) * M ^ k)) / ‖1 - qComplex w ^ (k + 1)‖ :=
          div_le_div_of_nonneg_right hnum_le (norm_nonneg _)
      _ ≤ (Cv * ((k + 1 : ℝ) * M ^ k)) / (1 - M) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hden_ge
  have hsum_diff : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' k : ℕ, F k w) (Metric.ball z r) :=
    Complex.differentiableOn_tsum_of_summable_norm hu_sum hF_diff Metric.isOpen_ball hF_le
  have hpre_diff : DifferentiableOn ℂ
      (fun w : ℂ ↦ (1 - vComplex w ^ 2) ^ 2 / ((vComplex w + 2) * (2 * vComplex w + 1)))
      (Metric.ball z r) := by
    have hv_b : DifferentiableOn ℂ vComplex (Metric.ball z r) :=
      (differentiableOn_vComplex R_delta_mem_Ioo).mono hball_sub
    refine (((differentiableOn_const 1).sub (hv_b.pow 2)).pow 2).div
      ((hv_b.add (differentiableOn_const 2)).mul
        (((differentiableOn_const 2).mul hv_b).add (differentiableOn_const 1))) fun w hw ↦ ?_
    exact mul_ne_zero (vComplex_add_two_ne_zero R_delta_mem_Ioo (hball_sub hw))
      (two_mul_vComplex_add_one_ne_zero R_delta_mem_Ioo (hball_sub hw))
  exact (differentiableOn_id.add (hpre_diff.mul hsum_diff)).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))

/-! ### Part 3: Singular Expansions at `z = 1 / 5` on `Δ_opt` and Section 4 Limit -/

/-- Exact constant `π^2 / 6 - 49 / 36` arising from `∑_{k ≥ 1} k q^{4k} / (1 - q^k)` as `q → 1`. -/
@[expose]
noncomputable def c₀_exact : ℝ :=
  Real.pi ^ 2 / 6 - 49 / 36

/-- Unfolding formula for `c₀_exact`. -/
theorem c₀_exact_def : c₀_exact = Real.pi ^ 2 / 6 - 49 / 36 :=
  rfl

/-- Exact constant term `1 / 5 + c₀_exact = π^2 / 6 - 209 / 180` in the singular expansion of
`DComplex z` at `z = 1 / 5`. -/
@[expose]
noncomputable def a₀_deepest : ℝ :=
  1 / 5 + c₀_exact

/-- Unfolding formula for `a₀_deepest`. -/
theorem a₀_deepest_def : a₀_deepest = 1 / 5 + c₀_exact :=
  rfl

/-- Singular expansion of `AComplex z` at `z = 1 / 5` along `Δ_opt`:
`A(z) = 2 / 5 - (1 / √5)(1 - 5z)^(1/2) + o(‖1 - 5z‖^(1/2))`. -/
theorem AComplex_delta_expansion :
    (fun z : ℂ ↦ AComplex z - (2 / 5 : ℂ) -
      (-1 / Real.sqrt 5 : ℂ) * (1 - 5 * z) ^ (1 / 2 : ℂ)) =o[𝓝[Δ_opt] (1 / 5 : ℂ)]
      (fun z : ℂ ↦ ‖1 - 5 * z‖ ^ (1 / 2 : ℝ)) := by
  refine IsLittleO.mono ?_ nhdsWithin_le_nhds
  have h15_eq : ∀ z : ℂ, AComplex z - (2 / 5 : ℂ) -
      (-1 / Real.sqrt 5 : ℂ) * (1 - 5 * z) ^ (1 / 2 : ℂ) =
      -(2 / 5 : ℂ) * (1 - 5 * z) -
        (z * hvFactor z - (1 / Real.sqrt 5 : ℂ)) * (1 - 5 * z) ^ (1 / 2 : ℂ) := by
    intro z
    have hv : vComplex z = 1 - hvFactor z * (1 - 5 * z) ^ (1 / 2 : ℂ) := by
      linear_combination -one_sub_vComplex_eq z
    rw [AComplex_def, hv]
    ring
  simp_rw [h15_eq]
  have hcont_rpow : Continuous (fun z : ℂ ↦ ‖1 - 5 * z‖ ^ (1 / 2 : ℝ)) :=
    Continuous.rpow_const (by fun_prop) (fun _ ↦ Or.inr (by norm_num))
  have htend1 : Tendsto (fun z : ℂ ↦ ‖1 - 5 * z‖ ^ (1 / 2 : ℝ)) (𝓝 (1 / 5 : ℂ)) (𝓝 0) := by
    have h0 : ‖1 - 5 * (1 / 5 : ℂ)‖ ^ (1 / 2 : ℝ) = 0 := by norm_num
    exact h0 ▸ hcont_rpow.continuousAt.tendsto
  have ho1 : (fun z : ℂ ↦ -(2 / 5 : ℂ) * (1 - 5 * z)) =o[𝓝 (1 / 5 : ℂ)]
      (fun z : ℂ ↦ ‖1 - 5 * z‖ ^ (1 / 2 : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [htend1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c * (5 / 2)))]
      with z hz
    rw [norm_mul, norm_neg, Complex.norm_div, Complex.norm_ofNat, Complex.norm_ofNat,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hsq : ‖1 - 5 * z‖ = ‖1 - 5 * z‖ ^ (1 / 2 : ℝ) * ‖1 - 5 * z‖ ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]
      norm_num
    conv_lhs => rw [hsq]
    nlinarith [Real.rpow_nonneg (norm_nonneg (1 - 5 * z)) (1 / 2 : ℝ)]
  have ho2 : (fun z : ℂ ↦ (z * hvFactor z - (1 / Real.sqrt 5 : ℂ)) * (1 - 5 * z) ^ (1 / 2 : ℂ))
      =o[𝓝 (1 / 5 : ℂ)] (fun z : ℂ ↦ ‖1 - 5 * z‖ ^ (1 / 2 : ℝ)) := by
    have h5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hval2 : (1 / 5 : ℂ) * hvFactor (1 / 5 : ℂ) - (1 / Real.sqrt 5 : ℂ) = 0 := by
      rw [hvFactor_one_fifth]
      rw [show (1 / 5 : ℂ) * (Real.sqrt 5 : ℂ) - (1 / Real.sqrt 5 : ℂ) =
        (((1 / 5 : ℝ) * Real.sqrt 5 - 1 / Real.sqrt 5 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_eq_zero]
      field_simp [h5]
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    have hcont2 : ContinuousAt (fun z : ℂ ↦ z * hvFactor z - (1 / Real.sqrt 5 : ℂ)) (1 / 5 : ℂ) :=
      (continuousAt_id.mul continuousAt_hvFactor).sub continuousAt_const
    have htend2 : Tendsto (fun z : ℂ ↦ ‖z * hvFactor z - (1 / Real.sqrt 5 : ℂ)‖)
        (𝓝 (1 / 5 : ℂ)) (𝓝 0) := by
      have ht := hcont2.norm.tendsto
      rwa [hval2, norm_zero] at ht
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [htend2.eventually (gt_mem_nhds hc)] with z hz
    rw [norm_mul, norm_cpow_half, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right hz.le (Real.rpow_nonneg (norm_nonneg _) _)
  exact ho1.sub ho2


end Papers.arxiv_2202_05455
