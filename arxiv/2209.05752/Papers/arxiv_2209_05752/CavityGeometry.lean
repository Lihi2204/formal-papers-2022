module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luobin Lin, Fuquan Chen, Xianhai Huang, "On
   solution of conformal mapping for a lower half plane containing a symmetrical noncircular
   cavity", arXiv:2209.05752, https://arxiv.org/abs/2209.05752v1. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2209_05752.ConformalMapping
public import TauCeti.Analysis.Complex.Conformal.Biholomorph

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verruijt Circular Cavity Conformal Equivalence and Elliptical Benchmark Geometry

Formalizes the Verruijt exact circular-cavity conformal mapping (including its explicit Möbius
inverse, pointwise conformality, and biholomorphic equivalence between
`Complex.openAnnulusAt 0 (verruijtAlpha D H) 1` and the lower half-plane outside the circular
cavity) alongside the elliptical cavity benchmark geometry from Lin, Chen, and Huang
(`arXiv:2209.05752`).

## Main declarations

* `verruijtAlpha`, `verruijtC0`, `verruijtAlpha_mem_Ioo`, `verruijtC0_neg`, `verruijt_circle_eq`,
  `verruijt_circle_complex_eq`, `verruijt_cavity_norm_gt_iff`, `verruijt_pole_zero`,
  `verruijt_pole_pi`, `verruijt_diameter_eq`, `verruijt_midDepth_eq`: Verruijt exact circular
  cavity parameters and boundary geometry on `x^2 + (y + H)^2 = (D / 2)^2`.
* `verruijtInv`, `verruijt_lowerHalf`, `verruijt_injOn`, `verruijt_conformalAt`,
  `verruijt_bijOn_lowerHalf`, `verruijt_bijOn_annulus_cavity`, `verruijtAnnulusHomeomorph`,
  `verruijt_isBiholomorphicOn_lowerHalf`, `verruijt_isBiholomorphicOn_annulus_cavity`,
  `verruijt_isBiholomorphicEquiv_annulus_cavity`, `verruijtPartialBiholomorphism`:
  Conformality, explicit Möbius inverse, holomorphic bijection, homeomorphism, and packaged
  biholomorphism from `Complex.openAnnulusAt 0 (verruijtAlpha D H) 1` onto
  `{z : ℂ | z.im < 0 ∧ D / 2 < ‖z + Complex.I * (H : ℂ)‖}`.
* `onEllipse`, `ellipseSampleAngle`, `ellipseSampleX`, `ellipseSampleY`, `benchA`, `benchB`,
  `benchH`, `benchN`, `benchM`, `benchOmega`: Elliptical cavity membership, right-half boundary
  sample points, and benchmark parameter definitions (`A = 3, B = 2, H = 5, n = 10, m = 90,
  Ω = 10^10`).
* `ellipseSample_onEllipse`, `ellipseSampleX_nonneg`, `ellipseSampleY_mem_Icc`,
  `ellipseSampleY_neg`, `ellipseSample_benchmark_onEllipse`, `ellipseSample_benchmark_right_nonneg`,
  `ellipseSample_benchmark_lowerHalf`, `ellipseSampleX_zero_pos`, `ellipseSampleX_zero_ne_zero`:
  Elliptical cavity geometric invariants and endpoint analysis for the literal sampling law.
* `symEllipseSampleAngle`, `symEllipseSampleX`, `symEllipseSampleY`, `symEllipseSample_onEllipse`,
  `symEllipseSampleX_nonneg`, `symEllipseSampleY_mem_Icc`, `symEllipseSampleY_neg`,
  `symEllipseSampleX_endpoints`, `symEllipseSampleY_endpoints`,
  `symEllipseSample_benchmark_onEllipse`, `symEllipseSample_benchmark_right_nonneg`,
  `symEllipseSample_benchmark_lowerHalf`: Symmetric elliptical sampling placing both endpoints on
  the symmetry axis `x = 0` at `(0, -B - H)` and `(0, B - H)`, with benchmark invariants.

## Source correspondence

* Section 1 & Section 2, `\label{eq.9}`: `verruijtAlpha`, `verruijtC0`, `verruijtInv`,
  `verruijt_circle_eq`, `verruijt_circle_complex_eq`, `verruijt_cavity_norm_gt_iff`,
  `verruijt_pole_zero`, `verruijt_pole_pi`, `verruijt_diameter_eq`, `verruijt_midDepth_eq`,
  `verruijt_lowerHalf`, `verruijt_conformalAt`, `verruijt_bijOn_lowerHalf`,
  `verruijt_bijOn_annulus_cavity`, `verruijtAnnulusHomeomorph`,
  `verruijt_isBiholomorphicOn_annulus_cavity`, `verruijt_isBiholomorphicEquiv_annulus_cavity`,
  `verruijtPartialBiholomorphism`.
* Section 3, `\label{eq.12}`–`\label{eq.13}`: `onEllipse`, `ellipseSampleAngle`,
  `ellipseSampleX`, `ellipseSampleY`, `benchA`, `benchB`, `benchH`, `benchN`, `benchM`,
  `benchOmega`, `ellipseSample_onEllipse`, `ellipseSampleX_nonneg`, `ellipseSampleY_mem_Icc`,
  `ellipseSample_benchmark_onEllipse`, `ellipseSample_benchmark_lowerHalf`,
  `ellipseSampleX_zero_pos`, `symEllipseSampleAngle`, `symEllipseSampleX`, `symEllipseSampleY`,
  `symEllipseSample_onEllipse`, `symEllipseSampleX_nonneg`, `symEllipseSampleY_mem_Icc`,
  `symEllipseSampleY_neg`, `symEllipseSampleX_endpoints`, `symEllipseSampleY_endpoints`,
  `symEllipseSample_benchmark_onEllipse`, `symEllipseSample_benchmark_right_nonneg`,
  `symEllipseSample_benchmark_lowerHalf`.

## Source formalization notes

* In `arXiv:2209.05752v1` (`manu.tex:215`), the literal elliptical boundary angle
  formula `φ_i = π i / m - π / 2` for `i = 1, ..., m` places the first sample point strictly in
  the right half-plane (`x_1^0 > 0`, formalized in `ellipseSampleX_zero_pos` and
  `ellipseSampleX_zero_ne_zero`), whereas the vertical symmetry condition at the invert
  (`manu.tex:110`, `manu.tex:778–779`) uses `x = 0`. Both the literal indexing and the
  endpoint-aligned symmetric indexing `φ_i = π (i - 1) / (m - 1) - π / 2`
  (`symEllipseSampleAngle`, `symEllipseSampleX`, `symEllipseSampleY`) are formalized; the
  symmetric indexing preserves ellipse membership and places the endpoints at `(0, -B - H)` and
  `(0, B - H)` (`symEllipseSampleX_endpoints`, `symEllipseSampleY_endpoints`, and
  `symEllipseSample_benchmark_*`).
-/

@[expose] public section

namespace Papers.arxiv_2209_05752

/-! ### 1. Verruijt Circular Cavity Configuration and Conformal Equivalence -/

section Verruijt

/-- Verruijt initial inner radius `α` for a circular cavity of net height `D` and center depth
`H`. -/
noncomputable def verruijtAlpha (D H : ℝ) : ℝ :=
  (D / 2) / (H + √(H ^ 2 - (D / 2) ^ 2))

lemma verruijtAlpha_def (D H : ℝ) :
    verruijtAlpha D H = (D / 2) / (H + √(H ^ 2 - (D / 2) ^ 2)) :=
  rfl

/-- Verruijt initial leading coefficient `c₀` for a circular cavity of net height `D` and center
depth `H`. -/
noncomputable def verruijtC0 (D H : ℝ) : ℝ :=
  -H * (1 - (verruijtAlpha D H) ^ 2) / (1 + (verruijtAlpha D H) ^ 2)

lemma verruijtC0_def (D H : ℝ) :
    verruijtC0 D H = -H * (1 - (verruijtAlpha D H) ^ 2) / (1 + (verruijtAlpha D H) ^ 2) :=
  rfl

private lemma verruijt_sqrt_pos {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    0 < √(H ^ 2 - (D / 2) ^ 2) := by
  apply Real.sqrt_pos.mpr
  nlinarith

private lemma verruijt_sqrt_sq {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    (√(H ^ 2 - (D / 2) ^ 2)) ^ 2 = H ^ 2 - (D / 2) ^ 2 := by
  apply Real.sq_sqrt
  nlinarith

/-- For `0 < D / 2 < H`, the Verruijt inner radius `verruijtAlpha D H` lies in `(0, 1)`. -/
theorem verruijtAlpha_mem_Ioo {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    verruijtAlpha D H ∈ Set.Ioo 0 1 := by
  have hs : 0 < √(H ^ 2 - (D / 2) ^ 2) := verruijt_sqrt_pos hD hH
  have hden : 0 < H + √(H ^ 2 - (D / 2) ^ 2) := by linarith
  refine ⟨div_pos hD hden, ?_⟩
  rw [verruijtAlpha_def, div_lt_one hden]
  linarith

private lemma verruijt_one_sub_alpha_sq {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    1 - (verruijtAlpha D H) ^ 2 =
      2 * √(H ^ 2 - (D / 2) ^ 2) / (H + √(H ^ 2 - (D / 2) ^ 2)) := by
  have hspos : 0 < √(H ^ 2 - (D / 2) ^ 2) := verruijt_sqrt_pos hD hH
  have hssq : (√(H ^ 2 - (D / 2) ^ 2)) ^ 2 = H ^ 2 - (D / 2) ^ 2 := verruijt_sqrt_sq hD hH
  rw [verruijtAlpha_def]
  generalize √(H ^ 2 - (D / 2) ^ 2) = s at hspos hssq ⊢
  have hden : H + s ≠ 0 := by linarith
  have hDsq : D ^ 2 = 4 * (H ^ 2 - s ^ 2) := by linarith
  field_simp
  rw [hDsq]
  ring

private lemma verruijt_one_add_alpha_sq {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    1 + (verruijtAlpha D H) ^ 2 = 2 * H / (H + √(H ^ 2 - (D / 2) ^ 2)) := by
  have hspos : 0 < √(H ^ 2 - (D / 2) ^ 2) := verruijt_sqrt_pos hD hH
  have hssq : (√(H ^ 2 - (D / 2) ^ 2)) ^ 2 = H ^ 2 - (D / 2) ^ 2 := verruijt_sqrt_sq hD hH
  rw [verruijtAlpha_def]
  generalize √(H ^ 2 - (D / 2) ^ 2) = s at hspos hssq ⊢
  have hden : H + s ≠ 0 := by linarith
  have hDsq : D ^ 2 = 4 * (H ^ 2 - s ^ 2) := by linarith
  field_simp
  rw [hDsq]
  ring

private lemma verruijtC0_eq_neg_sqrt {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    verruijtC0 D H = -√(H ^ 2 - (D / 2) ^ 2) := by
  rw [verruijtC0_def, verruijt_one_sub_alpha_sq hD hH, verruijt_one_add_alpha_sq hD hH]
  have hspos : 0 < √(H ^ 2 - (D / 2) ^ 2) := verruijt_sqrt_pos hD hH
  generalize √(H ^ 2 - (D / 2) ^ 2) = s at hspos ⊢
  have hHpos : 0 < H := by linarith
  have hden : H + s ≠ 0 := by linarith
  field_simp

private lemma verruijt_H_eq {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    H = √(H ^ 2 - (D / 2) ^ 2) * (1 + (verruijtAlpha D H) ^ 2) /
      (1 - (verruijtAlpha D H) ^ 2) := by
  have hspos : 0 < √(H ^ 2 - (D / 2) ^ 2) := verruijt_sqrt_pos hD hH
  rw [verruijt_one_sub_alpha_sq hD hH, verruijt_one_add_alpha_sq hD hH]
  generalize √(H ^ 2 - (D / 2) ^ 2) = s at hspos ⊢
  have hden : H + s ≠ 0 := by linarith
  field_simp

private lemma verruijt_halfD_eq {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    D / 2 = 2 * √(H ^ 2 - (D / 2) ^ 2) * verruijtAlpha D H /
      (1 - (verruijtAlpha D H) ^ 2) := by
  obtain ⟨ha0, ha1⟩ := verruijtAlpha_mem_Ioo hD hH
  have ha_sq : 1 - (verruijtAlpha D H) ^ 2 ≠ 0 := by nlinarith
  refine eq_div_of_mul_eq ha_sq ?_
  rw [verruijt_one_sub_alpha_sq hD hH, verruijtAlpha_def]
  ring

private lemma verruijt_circle_algebra (α s θ : ℝ)
    (h1 : 1 - α ^ 2 ≠ 0) (hden : 1 + α ^ 2 - 2 * α * Real.cos θ ≠ 0) :
    (-(-s) * (2 * α * Real.sin θ / (1 + α ^ 2 - 2 * α * Real.cos θ))) ^ 2 +
      ((-s) * ((1 - α ^ 2) / (1 + α ^ 2 - 2 * α * Real.cos θ)) +
        s * (1 + α ^ 2) / (1 - α ^ 2)) ^ 2 =
      (2 * s * α / (1 - α ^ 2)) ^ 2 := by
  field_simp
  rw [Real.sin_sq]
  ring

private lemma verruijt_pole_zero_algebra (α s : ℝ) (h1a : 1 - α ≠ 0) (h1pa : 1 + α ≠ 0) :
    (-s) * ((1 + α) / (1 - α)) =
      -(s * (1 + α ^ 2) / (1 - α ^ 2)) - 2 * s * α / (1 - α ^ 2) := by
  have ha_sq : 1 - α ^ 2 ≠ 0 := by
    have hfac : 1 - α ^ 2 = (1 - α) * (1 + α) := by ring
    rw [hfac]
    exact mul_ne_zero h1a h1pa
  field_simp
  ring

private lemma verruijt_pole_pi_algebra (α s : ℝ) (h1a : 1 - α ≠ 0) (h1pa : 1 + α ≠ 0) :
    (-s) * ((1 - α) / (1 + α)) =
      2 * s * α / (1 - α ^ 2) - s * (1 + α ^ 2) / (1 - α ^ 2) := by
  have ha_sq : 1 - α ^ 2 ≠ 0 := by
    have hfac : 1 - α ^ 2 = (1 - α) * (1 + α) := by ring
    rw [hfac]
    exact mul_ne_zero h1a h1pa
  field_simp
  ring

/-- For `0 < D / 2 < H`, the Verruijt coefficient `verruijtC0 D H` is strictly negative. -/
theorem verruijtC0_neg {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    verruijtC0 D H < 0 := by
  rw [verruijtC0_eq_neg_sqrt hD hH]
  exact neg_neg_of_pos (verruijt_sqrt_pos hD hH)

/-- Exact Verruijt circular cavity identity: with `c = 0`, `α = verruijtAlpha D H`, and
`c₀ = verruijtC0 D H`, every boundary point `(x(α, θ), y(α, θ))` lies on the circle
`x^2 + (y + H)^2 = (D / 2)^2`. -/
theorem verruijt_circle_eq {n : ℕ} {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) (θ : ℝ) :
    innerX (verruijtC0 D H) (0 : Fin n → ℝ) (verruijtAlpha D H) θ ^ 2 +
      (innerY (verruijtC0 D H) (0 : Fin n → ℝ) (verruijtAlpha D H) θ + H) ^ 2 =
      (D / 2) ^ 2 := by
  obtain ⟨ha0, ha1⟩ := verruijtAlpha_mem_Ioo hD hH
  have ha_sq : 1 - (verruijtAlpha D H) ^ 2 ≠ 0 := by nlinarith
  have hden : 1 + (verruijtAlpha D H) ^ 2 - 2 * verruijtAlpha D H * Real.cos θ ≠ 0 :=
    annulus_denom_ne_zero ha0 ha1 θ
  have h := verruijt_circle_algebra (verruijtAlpha D H) √(H ^ 2 - (D / 2) ^ 2) θ ha_sq hden
  rw [← verruijtC0_eq_neg_sqrt hD hH, ← verruijt_H_eq hD hH, ← verruijt_halfD_eq hD hH] at h
  simpa only [innerX_eq, innerY_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero,
    add_zero] using h

/-- Bottom pole `P₀` of the Verruijt circular cavity at `θ = 0`: `(0, -H - D / 2)`. -/
theorem verruijt_pole_zero {n : ℕ} {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    innerX (verruijtC0 D H) (0 : Fin n → ℝ) (verruijtAlpha D H) 0 = 0 ∧
      innerY (verruijtC0 D H) (0 : Fin n → ℝ) (verruijtAlpha D H) 0 = -H - D / 2 := by
  refine ⟨innerX_zero _ _ _, ?_⟩
  obtain ⟨ha0, ha1⟩ := verruijtAlpha_mem_Ioo hD hH
  have h1a : 1 - verruijtAlpha D H ≠ 0 := sub_ne_zero.mpr ha1.ne'
  have h1pa : 1 + verruijtAlpha D H ≠ 0 := by linarith
  have h := verruijt_pole_zero_algebra (verruijtAlpha D H) √(H ^ 2 - (D / 2) ^ 2) h1a h1pa
  rw [← verruijtC0_eq_neg_sqrt hD hH, ← verruijt_H_eq hD hH, ← verruijt_halfD_eq hD hH] at h
  simpa only [innerY_zero _ _ ha1.ne, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    using h

/-- Top crown pole `P_π` of the Verruijt circular cavity at `θ = π`: `(0, D / 2 - H)`. -/
theorem verruijt_pole_pi {n : ℕ} {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    innerX (verruijtC0 D H) (0 : Fin n → ℝ) (verruijtAlpha D H) Real.pi = 0 ∧
      innerY (verruijtC0 D H) (0 : Fin n → ℝ) (verruijtAlpha D H) Real.pi = D / 2 - H := by
  refine ⟨innerX_pi _ _ _, ?_⟩
  obtain ⟨ha0, ha1⟩ := verruijtAlpha_mem_Ioo hD hH
  have h1a : 1 - verruijtAlpha D H ≠ 0 := sub_ne_zero.mpr ha1.ne'
  have h1pa : 1 + verruijtAlpha D H ≠ 0 := by linarith
  have h := verruijt_pole_pi_algebra (verruijtAlpha D H) √(H ^ 2 - (D / 2) ^ 2) h1a h1pa
  rw [← verruijtC0_eq_neg_sqrt hD hH, ← verruijt_H_eq hD hH, ← verruijt_halfD_eq hD hH] at h
  have hm1 : verruijtAlpha D H ≠ -1 := by linarith
  simpa only [innerY_pi _ _ hm1, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] using h

/-- The vertical span between crown (`θ = π`) and invert (`θ = 0`) of the Verruijt circular
cavity equals the cavity height `D`. -/
theorem verruijt_diameter_eq {n : ℕ} {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    innerY (verruijtC0 D H) (0 : Fin n → ℝ) (verruijtAlpha D H) Real.pi -
      innerY (verruijtC0 D H) (0 : Fin n → ℝ) (verruijtAlpha D H) 0 = D := by
  rw [(verruijt_pole_pi hD hH).2, (verruijt_pole_zero hD hH).2]
  ring

/-- The midpoint depth `|y(α, 0) + y(α, π)| / 2` of the Verruijt circular cavity equals `H`. -/
theorem verruijt_midDepth_eq {n : ℕ} {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    |innerY (verruijtC0 D H) (0 : Fin n → ℝ) (verruijtAlpha D H) 0 +
      innerY (verruijtC0 D H) (0 : Fin n → ℝ) (verruijtAlpha D H) Real.pi| / 2 = H := by
  rw [(verruijt_pole_zero hD hH).2, (verruijt_pole_pi hD hH).2]
  have hsum : (-H - D / 2) + (D / 2 - H) = -(2 * H) := by ring
  have hHpos : 0 < 2 * H := by linarith
  rw [hsum, abs_neg, abs_of_pos hHpos]
  ring

/-- The Verruijt Möbius map sends the entire open unit disk `{ζ : ℂ | ‖ζ‖ < 1}` into the open
lower half-plane `{z : ℂ | z.im < 0}`. -/
theorem verruijt_lowerHalf {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H)
    {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    (conformalMap (verruijtC0 D H) (0 : Fin 0 → ℝ) ζ).im < 0 := by
  have hne : 1 - ζ ≠ 0 := by
    intro h
    have h1 : ζ = 1 := (sub_eq_zero.mp h).symm
    rw [h1, norm_one] at hζ
    exact lt_irrefl 1 hζ
  have hnsq_pos : 0 < Complex.normSq (1 - ζ) := Complex.normSq_pos.mpr hne
  have hζ_nsq : Complex.normSq ζ < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg ζ]
  have hre_pos : 0 < ((1 + ζ) / (1 - ζ)).re := by
    rw [Complex.div_re, ← add_div]
    refine div_pos ?_ hnsq_pos
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
      Complex.sub_im, zero_add, zero_sub]
    have hnsq : Complex.normSq ζ = ζ.re * ζ.re + ζ.im * ζ.im := Complex.normSq_apply ζ
    nlinarith
  have hc0 : verruijtC0 D H < 0 := verruijtC0_neg hD hH
  simpa [conformalMap_def] using mul_neg_of_neg_of_pos hc0 hre_pos

/-- The Verruijt Möbius map is injective on `ℂ \ {1}`. -/
theorem verruijt_injOn {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    Set.InjOn (conformalMap (verruijtC0 D H) (0 : Fin 0 → ℝ)) {ζ : ℂ | ζ ≠ 1} := by
  intro ζ₁ hζ₁ ζ₂ hζ₂ heq
  simp only [conformalMap_def, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero] at heq
  have hc0 : (verruijtC0 D H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (verruijtC0_neg hD hH).ne
  have hIc0 : Complex.I * (verruijtC0 D H : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hc0
  have hdiv : (1 + ζ₁) / (1 - ζ₁) = (1 + ζ₂) / (1 - ζ₂) := mul_left_cancel₀ hIc0 heq
  have h1 : 1 - ζ₁ ≠ 0 := sub_ne_zero.mpr hζ₁.symm
  have h2 : 1 - ζ₂ ≠ 0 := sub_ne_zero.mpr hζ₂.symm
  rw [div_eq_div_iff h1 h2] at hdiv
  have h2z : (2 : ℂ) * ζ₁ = (2 : ℂ) * ζ₂ := by
    linear_combination hdiv
  exact mul_left_cancel₀ two_ne_zero h2z

/-- Nonvanishing complex derivative of the Verruijt mapping away from `ζ = 1`. -/
theorem conformalMapDeriv_verruijt_ne_zero {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H)
    {ζ : ℂ} (hζ1 : ζ ≠ 1) :
    conformalMapDeriv (verruijtC0 D H) (0 : Fin 0 → ℝ) ζ ≠ 0 := by
  simp only [conformalMapDeriv_def, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
  have hc0 : (verruijtC0 D H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (verruijtC0_neg hD hH).ne
  have hnum : 2 * Complex.I * (verruijtC0 D H : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hc0
  have hden : (1 - ζ) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hζ1.symm)
  exact div_ne_zero hnum hden

/-- Pointwise conformality of the Verruijt Möbius mapping on `ℂ \ {0, 1}`. -/
theorem verruijt_conformalAt {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H)
    {ζ : ℂ} (hζ0 : ζ ≠ 0) (hζ1 : ζ ≠ 1) :
    ConformalAt (conformalMap (verruijtC0 D H) (0 : Fin 0 → ℝ)) ζ :=
  conformalAt_conformalMap (verruijtC0 D H) 0 hζ0 hζ1 (conformalMapDeriv_verruijt_ne_zero hD hH hζ1)

/-- Explicit Möbius inverse `(z - i c₀) / (z + i c₀)` of the Verruijt conformal mapping. -/
noncomputable def verruijtInv (D H : ℝ) (z : ℂ) : ℂ :=
  (z - Complex.I * (verruijtC0 D H : ℂ)) / (z + Complex.I * (verruijtC0 D H : ℂ))

lemma verruijtInv_def (D H : ℝ) (z : ℂ) :
    verruijtInv D H z =
      (z - Complex.I * (verruijtC0 D H : ℂ)) / (z + Complex.I * (verruijtC0 D H : ℂ)) :=
  rfl

private lemma verruijtInv_den_ne_zero {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H)
    {z : ℂ} (hz : z.im < 0) :
    z + Complex.I * (verruijtC0 D H : ℂ) ≠ 0 := by
  have hc0 : verruijtC0 D H < 0 := verruijtC0_neg hD hH
  have him : (z + Complex.I * (verruijtC0 D H : ℂ)).im < 0 := by
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
    linarith
  intro h0
  rw [h0, Complex.zero_im] at him
  exact lt_irrefl 0 him

/-- Left inverse identity `verruijtInv D H (conformalMap (verruijtC0 D H) 0 ζ) = ζ` away from
`ζ = 1`. -/
theorem verruijtInv_comp {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H)
    {ζ : ℂ} (hζ1 : ζ ≠ 1) :
    verruijtInv D H (conformalMap (verruijtC0 D H) (0 : Fin 0 → ℝ) ζ) = ζ := by
  simp only [verruijtInv_def, conformalMap_def, Finset.univ_eq_empty, Finset.sum_empty,
    mul_zero, add_zero]
  have hc0 : (verruijtC0 D H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (verruijtC0_neg hD hH).ne
  have hIc0 : Complex.I * (verruijtC0 D H : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hc0
  have h1z : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ1.symm
  have hden : Complex.I * (verruijtC0 D H : ℂ) * ((1 + ζ) / (1 - ζ)) +
      Complex.I * (verruijtC0 D H : ℂ) ≠ 0 := by
    have hfac : Complex.I * (verruijtC0 D H : ℂ) * ((1 + ζ) / (1 - ζ)) +
        Complex.I * (verruijtC0 D H : ℂ) =
        Complex.I * (verruijtC0 D H : ℂ) * (2 / (1 - ζ)) := by
      field_simp
      ring
    rw [hfac]
    exact mul_ne_zero hIc0 (div_ne_zero two_ne_zero h1z)
  field_simp [hIc0, h1z, hden]
  ring

/-- Right inverse identity `conformalMap (verruijtC0 D H) 0 (verruijtInv D H z) = z` whenever
`z + i c₀ ≠ 0`. -/
theorem comp_verruijtInv {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H)
    {z : ℂ} (hz : z + Complex.I * (verruijtC0 D H : ℂ) ≠ 0) :
    conformalMap (verruijtC0 D H) (0 : Fin 0 → ℝ) (verruijtInv D H z) = z := by
  simp only [verruijtInv_def, conformalMap_def, Finset.univ_eq_empty, Finset.sum_empty,
    mul_zero, add_zero]
  have hc0 : (verruijtC0 D H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (verruijtC0_neg hD hH).ne
  have hIc0 : Complex.I * (verruijtC0 D H : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hc0
  have h1w : 1 - (z - Complex.I * (verruijtC0 D H : ℂ)) /
      (z + Complex.I * (verruijtC0 D H : ℂ)) ≠ 0 := by
    have hfac : 1 - (z - Complex.I * (verruijtC0 D H : ℂ)) /
        (z + Complex.I * (verruijtC0 D H : ℂ)) =
        (2 * (Complex.I * (verruijtC0 D H : ℂ))) / (z + Complex.I * (verruijtC0 D H : ℂ)) := by
      field_simp
      ring
    rw [hfac]
    exact div_ne_zero (mul_ne_zero two_ne_zero hIc0) hz
  field_simp [hIc0, hz, h1w]
  ring

private lemma verruijtInv_mem_ball_of_lowerHalf {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H)
    {z : ℂ} (hz : z.im < 0) :
    verruijtInv D H z ∈ Metric.ball (0 : ℂ) 1 := by
  have hden : z + Complex.I * (verruijtC0 D H : ℂ) ≠ 0 := verruijtInv_den_ne_zero hD hH hz
  rw [Metric.mem_ball, dist_zero_right, verruijtInv_def, norm_div]
  rw [div_lt_one (norm_pos_iff.mpr hden)]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, verruijtC0_eq_neg_sqrt hD hH]
  set s : ℝ := √(H ^ 2 - (D / 2) ^ 2)
  have hs : 0 < s := verruijt_sqrt_pos hD hH
  have hdiff : Complex.normSq (z - Complex.I * ((-s : ℝ) : ℂ)) -
      Complex.normSq (z + Complex.I * ((-s : ℝ) : ℂ)) = 4 * s * z.im := by
    rw [Complex.normSq_apply, Complex.normSq_apply]
    simp [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]
    ring
  nlinarith

/-- The Verruijt conformal map is a bijection from the open unit disk `Metric.ball 0 1` onto the
open lower half-plane `{z : ℂ | z.im < 0}`. -/
theorem verruijt_bijOn_lowerHalf {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    Set.BijOn (conformalMap (verruijtC0 D H) (0 : Fin 0 → ℝ))
      (Metric.ball (0 : ℂ) 1) {z : ℂ | z.im < 0} := by
  refine ⟨fun ζ hζ ↦ verruijt_lowerHalf hD hH (by simpa using hζ), ?_, ?_⟩
  · refine (verruijt_injOn hD hH).mono fun ζ hζ ↦ ?_
    simp only [Metric.mem_ball, dist_zero_right] at hζ
    intro h1
    rw [h1, norm_one] at hζ
    exact lt_irrefl 1 hζ
  · intro z hz
    exact ⟨verruijtInv D H z, verruijtInv_mem_ball_of_lowerHalf hD hH hz,
      comp_verruijtInv hD hH (verruijtInv_den_ne_zero hD hH hz)⟩

private lemma verruijt_cavity_norm_identity {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H)
    {ζ : ℂ} (hζ1 : ζ ≠ 1) :
    ‖conformalMap (verruijtC0 D H) (0 : Fin 0 → ℝ) ζ + Complex.I * (H : ℂ)‖ ^ 2 - (D / 2) ^ 2 =
      (4 * (H ^ 2 - (D / 2) ^ 2) /
        ((1 - (verruijtAlpha D H) ^ 2) * ‖1 - ζ‖ ^ 2)) *
        (‖ζ‖ ^ 2 - (verruijtAlpha D H) ^ 2) := by
  set α : ℝ := verruijtAlpha D H
  set s : ℝ := √(H ^ 2 - (D / 2) ^ 2)
  obtain ⟨ha0, ha1⟩ := verruijtAlpha_mem_Ioo hD hH
  have ha_sq : 1 - α ^ 2 ≠ 0 := by nlinarith
  have h1z : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ1.symm
  have hssq : s ^ 2 = H ^ 2 - (D / 2) ^ 2 := verruijt_sqrt_sq hD hH
  have hfact : conformalMap (verruijtC0 D H) (0 : Fin 0 → ℝ) ζ + Complex.I * (H : ℂ) =
      (2 * Complex.I * (s : ℂ) * (((α : ℂ) ^ 2 - ζ) / ((1 - ζ) * ((1 - α ^ 2 : ℝ) : ℂ)))) := by
    have hc0 : (verruijtC0 D H : ℂ) = (-s : ℂ) := by
      exact_mod_cast verruijtC0_eq_neg_sqrt hD hH
    have hHc : (H : ℂ) = (s : ℂ) * (1 + (α : ℂ) ^ 2) / (1 - (α : ℂ) ^ 2) := by
      exact_mod_cast verruijt_H_eq hD hH
    simp only [conformalMap_def, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero,
      hc0, hHc]
    have ha_sqc : (1 - α ^ 2 : ℂ) ≠ 0 := by exact_mod_cast ha_sq
    field_simp [h1z, ha_sqc]
    push_cast
    ring
  have hhalfD : D / 2 = 2 * s * α / (1 - α ^ 2) := verruijt_halfD_eq hD hH
  rw [hfact, norm_mul, norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_one]
  have hnsq_diff : ‖(α : ℂ) ^ 2 - ζ‖ ^ 2 - α ^ 2 * ‖1 - ζ‖ ^ 2 =
      (1 - α ^ 2) * (‖ζ‖ ^ 2 - α ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
      ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have habs_s : |s| ^ 2 = s ^ 2 := sq_abs s
  have habs_a : |1 - α ^ 2| ^ 2 = (1 - α ^ 2) ^ 2 := sq_abs (1 - α ^ 2)
  have hnorm_div : (2 * |s| * (‖(α : ℂ) ^ 2 - ζ‖ / (‖1 - ζ‖ * |1 - α ^ 2|))) ^ 2 =
      4 * s ^ 2 * ‖(α : ℂ) ^ 2 - ζ‖ ^ 2 / (‖1 - ζ‖ ^ 2 * (1 - α ^ 2) ^ 2) := by
    rw [mul_pow, mul_pow, div_pow, mul_pow, habs_s, habs_a]
    ring
  rw [← hssq, hnorm_div, hhalfD, div_pow, mul_pow, mul_pow]
  have h1z_norm : ‖1 - ζ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h1z)
  field_simp [ha_sq, h1z_norm]
  linear_combination 4 * s ^ 2 * hnsq_diff

/-- For `0 < D / 2 < H` and `ζ ≠ 1`, `D / 2 < ‖ω(ζ) + i H‖` holds if and only if
`verruijtAlpha D H < ‖ζ‖`. -/
theorem verruijt_cavity_norm_gt_iff {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H)
    {ζ : ℂ} (hζ1 : ζ ≠ 1) :
    D / 2 < ‖conformalMap (verruijtC0 D H) (0 : Fin 0 → ℝ) ζ + Complex.I * (H : ℂ)‖ ↔
      verruijtAlpha D H < ‖ζ‖ := by
  obtain ⟨ha0, ha1⟩ := verruijtAlpha_mem_Ioo hD hH
  have hfac_pos : 0 < 4 * (H ^ 2 - (D / 2) ^ 2) /
      ((1 - (verruijtAlpha D H) ^ 2) * ‖1 - ζ‖ ^ 2) := by
    have h1a : 0 < 1 - (verruijtAlpha D H) ^ 2 := by nlinarith
    have hnorm : 0 < ‖1 - ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hζ1.symm))
    have hnum : 0 < 4 * (H ^ 2 - (D / 2) ^ 2) := by nlinarith
    exact div_pos hnum (mul_pos h1a hnorm)
  have hid := verruijt_cavity_norm_identity hD hH hζ1
  rw [← sq_lt_sq₀ hD.le (norm_nonneg _), ← sub_pos, hid, mul_pos_iff_of_pos_left hfac_pos,
    sub_pos, sq_lt_sq₀ ha0.le (norm_nonneg _)]

/-- On the inner boundary circle `‖ζ‖ = verruijtAlpha D H`, the Verruijt conformal map takes values
on the circle `‖z + i H‖ = D / 2` in `ℂ`. -/
theorem verruijt_circle_complex_eq {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H)
    {ζ : ℂ} (hζ : ‖ζ‖ = verruijtAlpha D H) :
    ‖conformalMap (verruijtC0 D H) (0 : Fin 0 → ℝ) ζ + Complex.I * (H : ℂ)‖ = D / 2 := by
  have ha1 : verruijtAlpha D H < 1 := (verruijtAlpha_mem_Ioo hD hH).2
  have hζ1 : ζ ≠ 1 := fun h1 ↦ by
    rw [h1, norm_one] at hζ
    linarith
  have hid := verruijt_cavity_norm_identity hD hH hζ1
  have hsq : ‖conformalMap (verruijtC0 D H) (0 : Fin 0 → ℝ) ζ + Complex.I * (H : ℂ)‖ ^ 2 =
      (D / 2) ^ 2 := by
    rw [← sub_eq_zero, hid, hζ, sub_self, mul_zero]
  exact (sq_eq_sq₀ (norm_nonneg _) hD.le).mp hsq

/-- **Verruijt conformal mapping equivalence**: for `0 < D / 2 < H`, the Verruijt Möbius map maps
`Complex.openAnnulusAt 0 (verruijtAlpha D H) 1` bijectively onto the open lower half-plane exterior
to the closed circular cavity `{z : ℂ | z.im < 0 ∧ D / 2 < ‖z + Complex.I * (H : ℂ)‖}`. -/
theorem verruijt_bijOn_annulus_cavity {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    Set.BijOn (conformalMap (verruijtC0 D H) (0 : Fin 0 → ℝ))
      (Complex.openAnnulusAt 0 (verruijtAlpha D H) 1)
      {z : ℂ | z.im < 0 ∧ D / 2 < ‖z + Complex.I * (H : ℂ)‖} := by
  have hdisk := verruijt_bijOn_lowerHalf hD hH
  refine ⟨fun ζ hζ ↦ ?_, ?_, ?_⟩
  · rw [Complex.mem_openAnnulusAt, sub_zero] at hζ
    have hζ1 : ζ ≠ 1 := fun h1 ↦ by rw [h1, norm_one] at hζ; exact lt_irrefl 1 hζ.2
    exact ⟨hdisk.mapsTo (by simpa using hζ.2), (verruijt_cavity_norm_gt_iff hD hH hζ1).mpr hζ.1⟩
  · refine hdisk.injOn.mono fun ζ hζ ↦ ?_
    rw [Complex.mem_openAnnulusAt, sub_zero] at hζ
    simpa using hζ.2
  · rintro z ⟨hz_im, hz_cav⟩
    obtain ⟨ζ, hζ_ball, hfz⟩ := hdisk.surjOn hz_im
    have hζ_norm : ‖ζ‖ < 1 := by simpa using hζ_ball
    have hζ1 : ζ ≠ 1 := fun h1 ↦ by rw [h1, norm_one] at hζ_norm; exact lt_irrefl 1 hζ_norm
    have hα_lt : verruijtAlpha D H < ‖ζ‖ :=
      (verruijt_cavity_norm_gt_iff hD hH hζ1).mp (hfz.symm ▸ hz_cav)
    exact ⟨ζ, Complex.mem_openAnnulusAt.mpr (by simpa using ⟨hα_lt, hζ_norm⟩), hfz⟩

/-- Packaged topological homeomorphism from `Complex.openAnnulusAt 0 (verruijtAlpha D H) 1` onto
`{z : ℂ | z.im < 0 ∧ D / 2 < ‖z + Complex.I * (H : ℂ)‖}` realized by the Verruijt holomorphic
bijection. -/
noncomputable def verruijtAnnulusHomeomorph {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    Complex.openAnnulusAt 0 (verruijtAlpha D H) 1 ≃ₜ
      {z : ℂ | z.im < 0 ∧ D / 2 < ‖z + Complex.I * (H : ℂ)‖} :=
  DifferentiableOn.toHomeomorphOfBijOn
    (differentiableOn_conformalMap_openAnnulusAt (verruijtC0 D H) 0
      (verruijtAlpha_mem_Ioo hD hH).1.le)
    (Complex.isOpen_openAnnulusAt 0 (verruijtAlpha D H) 1)
    (verruijt_bijOn_annulus_cavity hD hH)

/-- The open lower half-plane `{z : ℂ | z.im < 0}` is open in `ℂ`. -/
theorem isOpen_lowerHalf : IsOpen {z : ℂ | z.im < 0} :=
  isOpen_lt Complex.continuous_im continuous_const

/-- The lower half-plane exterior to the closed circular cavity of radius `D / 2` centered at
`(0, -H)` is open in `ℂ`. -/
theorem isOpen_lowerHalf_sub_closedDisk (D H : ℝ) :
    IsOpen {z : ℂ | z.im < 0 ∧ D / 2 < ‖z + Complex.I * (H : ℂ)‖} :=
  isOpen_lowerHalf.inter
    (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.add continuous_const)))

/-- The Verruijt Möbius map `conformalMap c₀ (0 : Fin 0 → ℝ)` is holomorphic on all of
`ℂ \ {1}` (including `ζ = 0`). -/
theorem differentiableOn_verruijt_ne_one (c₀ : ℝ) :
    DifferentiableOn ℂ (conformalMap c₀ (0 : Fin 0 → ℝ)) {ζ : ℂ | ζ ≠ 1} := by
  have hfn : conformalMap c₀ (0 : Fin 0 → ℝ) =
      fun ζ : ℂ ↦ Complex.I * (c₀ : ℂ) * ((1 + ζ) / (1 - ζ)) := by
    ext ζ
    simp [conformalMap_def]
  rw [hfn]
  have hnum : DifferentiableOn ℂ (fun ζ : ℂ ↦ (1 : ℂ) + ζ) {ζ : ℂ | ζ ≠ 1} :=
    (differentiableOn_const 1).add differentiableOn_id
  have hden : DifferentiableOn ℂ (fun ζ : ℂ ↦ (1 : ℂ) - ζ) {ζ : ℂ | ζ ≠ 1} :=
    (differentiableOn_const 1).sub differentiableOn_id
  have hdiv : DifferentiableOn ℂ (fun ζ : ℂ ↦ (1 + ζ) / (1 - ζ)) {ζ : ℂ | ζ ≠ 1} :=
    hnum.div hden fun ζ hζ ↦ sub_ne_zero.mpr hζ.symm
  exact (differentiableOn_const (Complex.I * (c₀ : ℂ))).mul hdiv

/-- The Möbius inverse `verruijtInv D H` is holomorphic on the open lower half-plane
`{z : ℂ | z.im < 0}` for `0 < D / 2 < H`. -/
theorem differentiableOn_verruijtInv_lowerHalf {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    DifferentiableOn ℂ (verruijtInv D H) {z : ℂ | z.im < 0} := by
  have hnum : DifferentiableOn ℂ (fun z : ℂ ↦ z - Complex.I * (verruijtC0 D H : ℂ))
      {z : ℂ | z.im < 0} :=
    differentiableOn_id.sub (differentiableOn_const _)
  have hden : DifferentiableOn ℂ (fun z : ℂ ↦ z + Complex.I * (verruijtC0 D H : ℂ))
      {z : ℂ | z.im < 0} :=
    differentiableOn_id.add (differentiableOn_const _)
  have hfn : verruijtInv D H =
      fun z : ℂ ↦ (z - Complex.I * (verruijtC0 D H : ℂ)) / (z + Complex.I * (verruijtC0 D H : ℂ)) :=
    rfl
  rw [hfn]
  exact hnum.div hden fun z hz ↦ verruijtInv_den_ne_zero hD hH hz

private lemma ball_subset_ne_one : Metric.ball (0 : ℂ) 1 ⊆ {ζ : ℂ | ζ ≠ 1} :=
  fun _ hζ h1 ↦ by
    simp only [Metric.mem_ball, dist_zero_right, h1, norm_one] at hζ
    exact lt_irrefl 1 hζ

private lemma openAnnulus_subset_ne_one {α : ℝ} :
    Complex.openAnnulusAt 0 α 1 ⊆ {ζ : ℂ | ζ ≠ 1} := fun _ hζ ↦
  ball_subset_ne_one (by
    rw [Complex.mem_openAnnulusAt, sub_zero] at hζ
    simpa only [Metric.mem_ball, dist_zero_right] using hζ.2)

private lemma verruijtInv_mapsTo_annulus_cavity {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    Set.MapsTo (verruijtInv D H)
      {z : ℂ | z.im < 0 ∧ D / 2 < ‖z + Complex.I * (H : ℂ)‖}
      (Complex.openAnnulusAt 0 (verruijtAlpha D H) 1) := by
  rintro z ⟨hz_im, hz_cav⟩
  have hball : verruijtInv D H z ∈ Metric.ball (0 : ℂ) 1 :=
    verruijtInv_mem_ball_of_lowerHalf hD hH hz_im
  have hnorm : ‖verruijtInv D H z‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hball
  have hright : conformalMap (verruijtC0 D H) (0 : Fin 0 → ℝ) (verruijtInv D H z) = z :=
    comp_verruijtInv hD hH (verruijtInv_den_ne_zero hD hH hz_im)
  have hα : verruijtAlpha D H < ‖verruijtInv D H z‖ :=
    (verruijt_cavity_norm_gt_iff hD hH (ball_subset_ne_one hball)).mp (hright.symm ▸ hz_cav)
  exact Complex.mem_openAnnulusAt.mpr (by simpa only [sub_zero] using ⟨hα, hnorm⟩)

/-- The Verruijt Möbius map is biholomorphic from `Metric.ball 0 1` onto `{z : ℂ | z.im < 0}`. -/
theorem verruijt_isBiholomorphicOn_lowerHalf {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    Complex.IsBiholomorphicOn (conformalMap (verruijtC0 D H) (0 : Fin 0 → ℝ))
      (Metric.ball (0 : ℂ) 1) {z : ℂ | z.im < 0} :=
  Complex.IsBiholomorphicOn.of_inv
    ((differentiableOn_verruijt_ne_one (verruijtC0 D H)).mono ball_subset_ne_one)
    (differentiableOn_verruijtInv_lowerHalf hD hH)
    (verruijt_bijOn_lowerHalf hD hH).mapsTo
    (fun _ hz ↦ verruijtInv_mem_ball_of_lowerHalf hD hH hz)
    (fun _ hζ ↦ verruijtInv_comp hD hH (ball_subset_ne_one hζ))
    (fun _ hz ↦ comp_verruijtInv hD hH (verruijtInv_den_ne_zero hD hH hz))

/-- `Metric.ball 0 1` is biholomorphically equivalent to `{z : ℂ | z.im < 0}` via the Verruijt
Möbius map. -/
theorem verruijt_isBiholomorphicEquiv_lowerHalf :
    Complex.IsBiholomorphicEquiv (Metric.ball (0 : ℂ) 1) {z : ℂ | z.im < 0} :=
  (verruijt_isBiholomorphicOn_lowerHalf (D := 2) (H := 2) (by norm_num)
    (by norm_num)).isBiholomorphicEquiv

end Verruijt

end Papers.arxiv_2209_05752

end

public section

namespace Papers.arxiv_2209_05752

section VerruijtBiholomorphism

/-- Packaged `Complex.PartialBiholomorphism ℂ ℂ` mapping
`Complex.openAnnulusAt 0 (verruijtAlpha D H) 1` biholomorphically onto
`{z : ℂ | z.im < 0 ∧ D / 2 < ‖z + Complex.I * (H : ℂ)‖}`. -/
noncomputable def verruijtPartialBiholomorphism {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    Complex.PartialBiholomorphism ℂ ℂ :=
  Complex.PartialBiholomorphism.mkOfOpen
    (conformalMap (verruijtC0 D H) (0 : Fin 0 → ℝ))
    (verruijtInv D H)
    (Complex.openAnnulusAt 0 (verruijtAlpha D H) 1)
    {z : ℂ | z.im < 0 ∧ D / 2 < ‖z + Complex.I * (H : ℂ)‖}
    (Complex.isOpen_openAnnulusAt 0 (verruijtAlpha D H) 1)
    (isOpen_lowerHalf_sub_closedDisk D H)
    (verruijt_bijOn_annulus_cavity hD hH).mapsTo
    (verruijtInv_mapsTo_annulus_cavity hD hH)
    (fun _ hζ ↦ verruijtInv_comp hD hH (openAnnulus_subset_ne_one hζ))
    (fun _ hz ↦ comp_verruijtInv hD hH (verruijtInv_den_ne_zero hD hH hz.1))
    (differentiableOn_conformalMap_openAnnulusAt (verruijtC0 D H) 0
      (verruijtAlpha_mem_Ioo hD hH).1.le)
    ((differentiableOn_verruijtInv_lowerHalf hD hH).mono fun _ hz ↦ hz.1)

@[simp] theorem verruijtPartialBiholomorphism_apply {D H : ℝ} (hD : 0 < D / 2)
    (hH : D / 2 < H) (ζ : ℂ) :
    verruijtPartialBiholomorphism hD hH ζ = conformalMap (verruijtC0 D H) (0 : Fin 0 → ℝ) ζ :=
  Complex.PartialBiholomorphism.mkOfOpen_apply ..

@[simp] theorem verruijtPartialBiholomorphism_symm_apply {D H : ℝ} (hD : 0 < D / 2)
    (hH : D / 2 < H) (z : ℂ) :
    (verruijtPartialBiholomorphism hD hH).symm z = verruijtInv D H z :=
  Complex.PartialBiholomorphism.mkOfOpen_symm_apply ..

@[simp] theorem verruijtPartialBiholomorphism_source {D H : ℝ} (hD : 0 < D / 2)
    (hH : D / 2 < H) :
    (verruijtPartialBiholomorphism hD hH).source =
      Complex.openAnnulusAt 0 (verruijtAlpha D H) 1 :=
  Complex.PartialBiholomorphism.mkOfOpen_source ..

@[simp] theorem verruijtPartialBiholomorphism_target {D H : ℝ} (hD : 0 < D / 2)
    (hH : D / 2 < H) :
    (verruijtPartialBiholomorphism hD hH).target =
      {z : ℂ | z.im < 0 ∧ D / 2 < ‖z + Complex.I * (H : ℂ)‖} :=
  Complex.PartialBiholomorphism.mkOfOpen_target ..

/-- The Verruijt Möbius map is biholomorphic from
`Complex.openAnnulusAt 0 (verruijtAlpha D H) 1` onto the lower half-plane exterior to the closed
circular cavity `{z : ℂ | z.im < 0 ∧ D / 2 < ‖z + Complex.I * (H : ℂ)‖}`. -/
theorem verruijt_isBiholomorphicOn_annulus_cavity {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    Complex.IsBiholomorphicOn (conformalMap (verruijtC0 D H) (0 : Fin 0 → ℝ))
      (Complex.openAnnulusAt 0 (verruijtAlpha D H) 1)
      {z : ℂ | z.im < 0 ∧ D / 2 < ‖z + Complex.I * (H : ℂ)‖} := by
  have h := (verruijtPartialBiholomorphism hD hH).toIsBiholomorphicOn
  have hfn : (verruijtPartialBiholomorphism hD hH : ℂ → ℂ) =
      conformalMap (verruijtC0 D H) (0 : Fin 0 → ℝ) :=
    funext (verruijtPartialBiholomorphism_apply hD hH)
  rwa [hfn, verruijtPartialBiholomorphism_source, verruijtPartialBiholomorphism_target] at h

/-- **Verruijt biholomorphic equivalence**: for `0 < D / 2 < H`,
`Complex.openAnnulusAt 0 (verruijtAlpha D H) 1` is biholomorphically equivalent to the lower
half-plane outside the closed circular cavity. -/
theorem verruijt_isBiholomorphicEquiv_annulus_cavity {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    Complex.IsBiholomorphicEquiv (Complex.openAnnulusAt 0 (verruijtAlpha D H) 1)
      {z : ℂ | z.im < 0 ∧ D / 2 < ‖z + Complex.I * (H : ℂ)‖} :=
  (verruijt_isBiholomorphicOn_annulus_cavity hD hH).isBiholomorphicEquiv

end VerruijtBiholomorphism

end Papers.arxiv_2209_05752

end

@[expose] public section

namespace Papers.arxiv_2209_05752

/-! ### 2. Elliptical Cavity Geometry and Benchmark Sample Points -/

section Ellipse

/-- Membership predicate `(x / A)^2 + ((y + H) / B)^2 = 1` for an elliptical cavity centered at
`(0, -H)` with horizontal semi-axis `A` and vertical semi-axis `B`. -/
def onEllipse (A B H x y : ℝ) : Prop :=
  (x / A) ^ 2 + ((y + H) / B) ^ 2 = 1

lemma onEllipse_def (A B H x y : ℝ) :
    onEllipse A B H x y = ((x / A) ^ 2 + ((y + H) / B) ^ 2 = 1) :=
  rfl

@[simp, grind =]
theorem onEllipse_iff (A B H x y : ℝ) :
    onEllipse A B H x y ↔ (x / A) ^ 2 + ((y + H) / B) ^ 2 = 1 :=
  Iff.rfl

/-- Physical polar angle `φ_i = π * (i + 1) / m - π / 2` (for `0`-based index `i : Fin m`,
corresponding to `1`-based index `i + 1 ∈ {1, ..., m}`) along the right half of the ellipse. -/
noncomputable def ellipseSampleAngle (m : ℕ) (i : Fin m) : ℝ :=
  Real.pi * ((i : ℕ) + 1 : ℝ) / (m : ℝ) - Real.pi / 2

lemma ellipseSampleAngle_def (m : ℕ) (i : Fin m) :
    ellipseSampleAngle m i = Real.pi * ((i : ℕ) + 1 : ℝ) / (m : ℝ) - Real.pi / 2 :=
  rfl

/-- Horizontal coordinate `x_i^0 = A cos φ_i` of the `i`-th elliptical sample point. -/
noncomputable def ellipseSampleX (A : ℝ) (m : ℕ) (i : Fin m) : ℝ :=
  A * Real.cos (ellipseSampleAngle m i)

lemma ellipseSampleX_def (A : ℝ) (m : ℕ) (i : Fin m) :
    ellipseSampleX A m i = A * Real.cos (ellipseSampleAngle m i) :=
  rfl

/-- Vertical coordinate `y_i^0 = B sin φ_i - H` of the `i`-th elliptical sample point. -/
noncomputable def ellipseSampleY (B H : ℝ) (m : ℕ) (i : Fin m) : ℝ :=
  B * Real.sin (ellipseSampleAngle m i) - H

lemma ellipseSampleY_def (B H : ℝ) (m : ℕ) (i : Fin m) :
    ellipseSampleY B H m i = B * Real.sin (ellipseSampleAngle m i) - H :=
  rfl

/-- Benchmark elliptical cavity horizontal semi-axis `A = 3`. -/
def benchA : ℝ := 3

lemma benchA_def : benchA = 3 := rfl

/-- Benchmark elliptical cavity vertical semi-axis `B = 2`. -/
def benchB : ℝ := 2

lemma benchB_def : benchB = 2 := rfl

/-- Benchmark elliptical cavity center depth `H = 5`. -/
def benchH : ℝ := 5

lemma benchH_def : benchH = 5 := rfl

/-- Benchmark Laurent truncation order `n = 10`. -/
def benchN : ℕ := 10

lemma benchN_def : benchN = 10 := rfl

/-- Benchmark number of boundary sample points `m = 90`. -/
def benchM : ℕ := 90

lemma benchM_def : benchM = 90 := rfl

/-- Benchmark penalty factor `Ω = 10^10`. -/
def benchOmega : ℝ := (10 : ℝ) ^ 10

lemma benchOmega_def : benchOmega = (10 : ℝ) ^ 10 := rfl

/-- Every sample point `(x_i^0, y_i^0)` lies on the ellipse `(x / A)^2 + ((y + H) / B)^2 = 1`
whenever `A ≠ 0` and `B ≠ 0`. -/
theorem ellipseSample_onEllipse {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (H : ℝ)
    (m : ℕ) (i : Fin m) :
    onEllipse A B H (ellipseSampleX A m i) (ellipseSampleY B H m i) := by
  rw [onEllipse_iff, ellipseSampleX_def, ellipseSampleY_def]
  have hx : A * Real.cos (ellipseSampleAngle m i) / A = Real.cos (ellipseSampleAngle m i) :=
    mul_div_cancel_left₀ _ hA
  have hy1 : B * Real.sin (ellipseSampleAngle m i) - H + H =
      B * Real.sin (ellipseSampleAngle m i) := by
    ring
  have hy : (B * Real.sin (ellipseSampleAngle m i) - H + H) / B =
      Real.sin (ellipseSampleAngle m i) := by
    rw [hy1]
    exact mul_div_cancel_left₀ _ hB
  rw [hx, hy]
  exact Real.cos_sq_add_sin_sq (ellipseSampleAngle m i)

/-- Every sample point lies in the right half-plane `x_i^0 ≥ 0` when `A ≥ 0`. -/
theorem ellipseSampleX_nonneg {A : ℝ} (hA : 0 ≤ A) (m : ℕ) (i : Fin m) :
    0 ≤ ellipseSampleX A m i := by
  rw [ellipseSampleX_def]
  refine mul_nonneg hA (Real.cos_nonneg_of_mem_Icc ?_)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have hi_le : ((i : ℕ) + 1 : ℝ) ≤ m := by exact_mod_cast i.isLt
  have h1 : (0 : ℝ) ≤ Real.pi * ((i : ℕ) + 1 : ℝ) / (m : ℝ) := by positivity
  have h2 : Real.pi * ((i : ℕ) + 1 : ℝ) / (m : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hm_pos]
    exact mul_le_mul_of_nonneg_left hi_le Real.pi_pos.le
  rw [ellipseSampleAngle_def]
  exact ⟨by linarith, by linarith⟩

/-- Every sample point's vertical coordinate lies in `[-B - H, B - H]` when `B ≥ 0`. -/
theorem ellipseSampleY_mem_Icc {B : ℝ} (hB : 0 ≤ B) (H : ℝ) (m : ℕ) (i : Fin m) :
    ellipseSampleY B H m i ∈ Set.Icc (-B - H) (B - H) := by
  rw [ellipseSampleY_def]
  obtain ⟨hsin1, hsin2⟩ := Real.sin_mem_Icc (ellipseSampleAngle m i)
  have h1 : -B ≤ B * Real.sin (ellipseSampleAngle m i) := by nlinarith
  have h2 : B * Real.sin (ellipseSampleAngle m i) ≤ B := by nlinarith
  exact ⟨by linarith, by linarith⟩

/-- Every sample point's vertical coordinate is strictly negative when `0 ≤ B` and `B < H`. -/
theorem ellipseSampleY_neg {B H : ℝ} (hB : 0 ≤ B) (hBH : B < H) (m : ℕ) (i : Fin m) :
    ellipseSampleY B H m i < 0 := by
  have hle : ellipseSampleY B H m i ≤ B - H :=
    (ellipseSampleY_mem_Icc hB H m i).2
  linarith

/-- All `90` benchmark sample points for `A = 3, B = 2, H = 5` lie on the benchmark ellipse. -/
theorem ellipseSample_benchmark_onEllipse (i : Fin benchM) :
    onEllipse benchA benchB benchH (ellipseSampleX benchA benchM i)
      (ellipseSampleY benchB benchH benchM i) :=
  ellipseSample_onEllipse (by rw [benchA_def]; norm_num) (by rw [benchB_def]; norm_num)
    benchH benchM i

/-- All `90` benchmark sample points for `A = 3` lie in the right half-plane `x_i^0 ≥ 0`. -/
theorem ellipseSample_benchmark_right_nonneg (i : Fin benchM) :
    0 ≤ ellipseSampleX benchA benchM i :=
  ellipseSampleX_nonneg (by rw [benchA_def]; norm_num) benchM i

/-- All `90` benchmark sample points for `A = 3, B = 2, H = 5` lie strictly in the lower
half-plane `y_i^0 < 0`. -/
theorem ellipseSample_benchmark_lowerHalf (i : Fin benchM) :
    ellipseSampleY benchB benchH benchM i < 0 :=
  ellipseSampleY_neg (by rw [benchB_def]; norm_num)
    (by rw [benchB_def, benchH_def]; norm_num) benchM i

/-- Counterexample showing that the literal angle law `φ_i = π * i / m - π / 2` places the first
benchmark sample point strictly in the right half-plane (`x_1^0 > 0`) rather than on the vertical
symmetry axis `x = 0`. -/
theorem ellipseSampleX_zero_pos :
    0 < ellipseSampleX benchA benchM ⟨0, by decide⟩ := by
  rw [ellipseSampleX_def, ellipseSampleAngle_def, benchA_def]
  change 0 < (3 : ℝ) * Real.cos (Real.pi * ((0 : ℕ) + 1 : ℝ) / (benchM : ℝ) - Real.pi / 2)
  rw [benchM_def]
  refine mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ?_)
  constructor <;> linarith [Real.pi_pos]

/-- The first literal benchmark sample point does not lie on the symmetry axis `x = 0`. -/
theorem ellipseSampleX_zero_ne_zero :
    ellipseSampleX benchA benchM ⟨0, by decide⟩ ≠ 0 :=
  ellipseSampleX_zero_pos.ne'

/-- Repaired symmetric polar angle `φ_i = π * i / (m - 1) - π / 2` (for `0`-based index
`i : Fin m`, corresponding to `1`-based `π * (i - 1) / (m - 1) - π / 2`) spanning
`[-π / 2, π / 2]` inclusively. -/
noncomputable def symEllipseSampleAngle (m : ℕ) (i : Fin m) : ℝ :=
  Real.pi * (i : ℝ) / ((m : ℝ) - 1) - Real.pi / 2

lemma symEllipseSampleAngle_def (m : ℕ) (i : Fin m) :
    symEllipseSampleAngle m i = Real.pi * (i : ℝ) / ((m : ℝ) - 1) - Real.pi / 2 :=
  rfl

/-- Horizontal coordinate `x_i^0 = A cos φ_i` under the repaired symmetric elliptical sampling. -/
noncomputable def symEllipseSampleX (A : ℝ) (m : ℕ) (i : Fin m) : ℝ :=
  A * Real.cos (symEllipseSampleAngle m i)

lemma symEllipseSampleX_def (A : ℝ) (m : ℕ) (i : Fin m) :
    symEllipseSampleX A m i = A * Real.cos (symEllipseSampleAngle m i) :=
  rfl

/-- Vertical coordinate `y_i^0 = B sin φ_i - H` under the repaired symmetric elliptical
sampling. -/
noncomputable def symEllipseSampleY (B H : ℝ) (m : ℕ) (i : Fin m) : ℝ :=
  B * Real.sin (symEllipseSampleAngle m i) - H

lemma symEllipseSampleY_def (B H : ℝ) (m : ℕ) (i : Fin m) :
    symEllipseSampleY B H m i = B * Real.sin (symEllipseSampleAngle m i) - H :=
  rfl

/-- Every repaired symmetric sample point lies on the ellipse
`(x / A)^2 + ((y + H) / B)^2 = 1` whenever `A ≠ 0` and `B ≠ 0`. -/
theorem symEllipseSample_onEllipse {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (H : ℝ)
    (m : ℕ) (i : Fin m) :
    onEllipse A B H (symEllipseSampleX A m i) (symEllipseSampleY B H m i) := by
  rw [onEllipse_iff, symEllipseSampleX_def, symEllipseSampleY_def]
  have hx : A * Real.cos (symEllipseSampleAngle m i) / A = Real.cos (symEllipseSampleAngle m i) :=
    mul_div_cancel_left₀ _ hA
  have hy1 : B * Real.sin (symEllipseSampleAngle m i) - H + H =
      B * Real.sin (symEllipseSampleAngle m i) := by
    ring
  have hy : (B * Real.sin (symEllipseSampleAngle m i) - H + H) / B =
      Real.sin (symEllipseSampleAngle m i) := by
    rw [hy1]
    exact mul_div_cancel_left₀ _ hB
  rw [hx, hy]
  exact Real.cos_sq_add_sin_sq (symEllipseSampleAngle m i)

/-- Every repaired symmetric sample point lies in the right half-plane `x_i^0 ≥ 0` when `A ≥ 0`
and `m ≥ 2`. -/
theorem symEllipseSampleX_nonneg {A : ℝ} (hA : 0 ≤ A) {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    0 ≤ symEllipseSampleX A m i := by
  rw [symEllipseSampleX_def]
  refine mul_nonneg hA (Real.cos_nonneg_of_mem_Icc ?_)
  have hm_sub : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hi_le : (i : ℝ) ≤ (m : ℝ) - 1 := by
    have hi_nat : (i : ℕ) + 1 ≤ m := i.isLt
    have hi_real : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hi_nat
    linarith
  have h1 : (0 : ℝ) ≤ Real.pi * (i : ℝ) / ((m : ℝ) - 1) := by positivity
  have h2 : Real.pi * (i : ℝ) / ((m : ℝ) - 1) ≤ Real.pi := by
    rw [div_le_iff₀ hm_sub]
    exact mul_le_mul_of_nonneg_left hi_le Real.pi_pos.le
  rw [symEllipseSampleAngle_def]
  exact ⟨by linarith, by linarith⟩

/-- Every repaired symmetric sample point's vertical coordinate lies in `[-B - H, B - H]` when
`B ≥ 0`. -/
theorem symEllipseSampleY_mem_Icc {B : ℝ} (hB : 0 ≤ B) (H : ℝ) (m : ℕ) (i : Fin m) :
    symEllipseSampleY B H m i ∈ Set.Icc (-B - H) (B - H) := by
  rw [symEllipseSampleY_def]
  obtain ⟨hsin1, hsin2⟩ := Real.sin_mem_Icc (symEllipseSampleAngle m i)
  have h1 : -B ≤ B * Real.sin (symEllipseSampleAngle m i) := by nlinarith
  have h2 : B * Real.sin (symEllipseSampleAngle m i) ≤ B := by nlinarith
  exact ⟨by linarith, by linarith⟩

/-- Every repaired symmetric sample point's vertical coordinate is strictly negative when `0 ≤ B`
and `B < H`. -/
theorem symEllipseSampleY_neg {B H : ℝ} (hB : 0 ≤ B) (hBH : B < H) (m : ℕ) (i : Fin m) :
    symEllipseSampleY B H m i < 0 := by
  have hle : symEllipseSampleY B H m i ≤ B - H :=
    (symEllipseSampleY_mem_Icc hB H m i).2
  linarith

private lemma symEllipseSampleAngle_zero {m : ℕ} (hm : 2 ≤ m) :
    symEllipseSampleAngle m ⟨0, by omega⟩ = -(Real.pi / 2) := by
  simp [symEllipseSampleAngle_def]

private lemma symEllipseSampleAngle_last {m : ℕ} (hm : 2 ≤ m) :
    symEllipseSampleAngle m ⟨m - 1, by omega⟩ = Real.pi / 2 := by
  rw [symEllipseSampleAngle_def]
  have hm1 : 1 ≤ m := by omega
  have hm_ne : (m : ℝ) - 1 ≠ 0 := by
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hcast : (((⟨m - 1, by omega⟩ : Fin m) : ℕ) : ℝ) = (m : ℝ) - 1 := by
    simp [Nat.cast_sub hm1]
  rw [hcast, mul_div_cancel_right₀ _ hm_ne]
  ring

/-- Both endpoints of the repaired symmetric elliptical sampling lie on the vertical symmetry axis
`x = 0` for `m ≥ 2`. -/
theorem symEllipseSampleX_endpoints (A : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    symEllipseSampleX A m ⟨0, by omega⟩ = 0 ∧
      symEllipseSampleX A m ⟨m - 1, by omega⟩ = 0 := by
  simp [symEllipseSampleX_def, symEllipseSampleAngle_zero hm, symEllipseSampleAngle_last hm]

/-- The endpoints of the repaired symmetric elliptical sampling attain the exact invert and crown
vertical coordinates `-B - H` and `B - H` for `m ≥ 2`. -/
theorem symEllipseSampleY_endpoints (B H : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    symEllipseSampleY B H m ⟨0, by omega⟩ = -B - H ∧
      symEllipseSampleY B H m ⟨m - 1, by omega⟩ = B - H := by
  simp only [symEllipseSampleY_def, symEllipseSampleAngle_zero hm, symEllipseSampleAngle_last hm,
    Real.sin_neg, Real.sin_pi_div_two]
  constructor <;> ring

/-- All `90` repaired symmetric benchmark sample points for `A = 3, B = 2, H = 5` lie on the
benchmark ellipse. -/
theorem symEllipseSample_benchmark_onEllipse (i : Fin benchM) :
    onEllipse benchA benchB benchH (symEllipseSampleX benchA benchM i)
      (symEllipseSampleY benchB benchH benchM i) :=
  symEllipseSample_onEllipse (by rw [benchA_def]; norm_num) (by rw [benchB_def]; norm_num)
    benchH benchM i

/-- All `90` repaired symmetric benchmark sample points for `A = 3` lie in the right half-plane
`x_i^0 ≥ 0`. -/
theorem symEllipseSample_benchmark_right_nonneg (i : Fin benchM) :
    0 ≤ symEllipseSampleX benchA benchM i :=
  symEllipseSampleX_nonneg (by rw [benchA_def]; norm_num) (by rw [benchM_def]; decide) i

/-- All `90` repaired symmetric benchmark sample points for `A = 3, B = 2, H = 5` lie strictly in
the lower half-plane `y_i^0 < 0`. -/
theorem symEllipseSample_benchmark_lowerHalf (i : Fin benchM) :
    symEllipseSampleY benchB benchH benchM i < 0 :=
  symEllipseSampleY_neg (by rw [benchB_def]; norm_num)
    (by rw [benchB_def, benchH_def]; norm_num) benchM i

end Ellipse

end Papers.arxiv_2209_05752
