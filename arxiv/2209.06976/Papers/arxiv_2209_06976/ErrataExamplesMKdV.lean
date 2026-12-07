module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Nonlocal
   Superposed Solutions II: Coupled Nonlinear Equations", arXiv:2209.06976 (v1),
   https://arxiv.org/abs/2209.06976. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06976.Defs
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.QuarterPeriod
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ImaginaryTransformExt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Papers.arxiv_2209_06976.HyperbolicCalculus
import Papers.arxiv_2209_06976.EllipticCalculus
import Papers.arxiv_2209_06976.CoupledMKdV
import Papers.arxiv_2209_06976.AppendixMKdVPeriodic
import Papers.arxiv_2209_06976.AppendixMKdVSuperposed
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Nonlocal mKdV Source Discrepancies (`arXiv:2209.06976v1`)

This module provides explicit, compiling counterexamples on the genuine PDE and special-function
carriers demonstrating every nonlocal mKdV mathematical discrepancy documented in
`README.md#formalization-notes` for `arXiv:2209.06976v1`.

## Main declarations

* `Papers.arxiv_2209_06976.erratum_mkdv_sol_III_speed_counterexample` through
  `Papers.arxiv_2209_06976.erratum_mkdv_sol_VIII_superposition_counterexample`:
  refutations of Section 3.1 Eqs. `(5.10)`, `(5.14)`, `(5.21)`, `(5.27)`, and
  `(5.28)`–`(5.29)`.
* `Papers.arxiv_2209_06976.erratum_appB_sol_X_phase_counterexample` through
  `Papers.arxiv_2209_06976.erratum_appB_sol_XXI_beta_counterexample`:
  refutations of Appendix B Eqs. `(4.24)`, `(4.31)`, `(4.33)`, `(4.34)`–`(4.35)`, `(4.38)`,
  `(4.41)`, `(4.50)`, and `(4.52)`.

## Source correspondence

* `main.tex` (v1), Section 3 (Eqs. `(4.1)`–`(5.29)`) and
  Appendix B (Eqs. `(4.3)`–`(4.53)`), 1-to-1 with `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2209_06976

open Real TauCeti.Real Filter Set Topology

/-! ### Shared traveling-wave and `arctan`-product comparison helpers -/

private lemma deriv_traveling_t0 {F : ℝ → ℝ} (hF : Differentiable ℝ F) (β c x : ℝ) :
    deriv (fun τ ↦ F (β * (x - c * τ))) 0 = -(β * c) * deriv F (β * x) := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ β * (x - c * τ)) (β * (0 - c * 1)) 0 :=
    ((hasDerivAt_const (0 : ℝ) x).sub ((hasDerivAt_id (0 : ℝ)).const_mul c)).const_mul β
  have hd := ((hF (β * (x - c * 0))).hasDerivAt.comp 0 h1).deriv
  simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using hd

private lemma deriv_traveling_x0 (c : ℝ) {F : ℝ → ℝ} (hF : Differentiable ℝ F) (β x : ℝ) :
    deriv (fun ξ ↦ F (β * (ξ - c * (0 : ℝ)))) x = β * deriv F (β * x) := by
  have h1 : HasDerivAt (fun ξ : ℝ ↦ β * (ξ - c * (0 : ℝ))) (β * 1) x :=
    ((hasDerivAt_id x).sub_const _).const_mul β
  have hd := ((hF (β * (x - c * (0 : ℝ)))).hasDerivAt.comp x h1).deriv
  simpa [Function.comp_def, mul_comm] using hd

private lemma cmkdv_traveling_eq1_diff {β c c' g₁₁ g₁₂ g₂₁ g₂₂ g₁₁' g₁₂' g₂₁' g₂₂' : ℝ}
    {F H : ℝ → ℝ} (hF : Differentiable ℝ F)
    (h_bad : IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ F (β * (x - c * t))) (fun x t ↦ H (β * (x - c * t))))
    (h_good : IsCoupledNonlocalMKdV g₁₁' g₁₂' g₂₁' g₂₂'
      (fun x t ↦ F (β * (x - c' * t))) (fun x t ↦ H (β * (x - c' * t)))) (x : ℝ) :
    -(β * (c - c')) * deriv F (β * x) +
      6 * ((g₁₁ - g₁₁') * F (β * x) * F (-(β * x)) +
        (g₁₂ - g₁₂') * H (β * x) * H (-(β * x))) * (β * deriv F (β * x)) = 0 := by
  have h1 := (h_bad.pde x 0).1
  have h2 := (h_good.pde x 0).1
  have hxx : (fun ξ ↦ F (β * (ξ - c * (0 : ℝ)))) = fun ξ ↦ F (β * (ξ - c' * (0 : ℝ))) := by
    ext ξ; simp
  rw [deriv_traveling_t0 hF β c x, deriv_traveling_x0 c hF β x, hxx] at h1
  rw [deriv_traveling_t0 hF β c' x, deriv_traveling_x0 c' hF β x] at h2
  simp only [mul_zero, sub_zero, neg_zero, mul_neg] at h1 h2
  linarith

private lemma cmkdv_traveling_eq2_diff {β c c' g₁₁ g₁₂ g₂₁ g₂₂ g₁₁' g₁₂' g₂₁' g₂₂' : ℝ}
    {F H : ℝ → ℝ} (hH : Differentiable ℝ H)
    (h_bad : IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ F (β * (x - c * t))) (fun x t ↦ H (β * (x - c * t))))
    (h_good : IsCoupledNonlocalMKdV g₁₁' g₁₂' g₂₁' g₂₂'
      (fun x t ↦ F (β * (x - c' * t))) (fun x t ↦ H (β * (x - c' * t)))) (x : ℝ) :
    -(β * (c - c')) * deriv H (β * x) +
      6 * ((g₂₁ - g₂₁') * F (β * x) * F (-(β * x)) +
        (g₂₂ - g₂₂') * H (β * x) * H (-(β * x))) * (β * deriv H (β * x)) = 0 := by
  have h1 := (h_bad.pde x 0).2
  have h2 := (h_good.pde x 0).2
  have hxx : (fun ξ ↦ H (β * (ξ - c * (0 : ℝ)))) = fun ξ ↦ H (β * (ξ - c' * (0 : ℝ))) := by
    ext ξ; simp
  rw [deriv_traveling_t0 hH β c x, deriv_traveling_x0 c hH β x, hxx] at h1
  rw [deriv_traveling_t0 hH β c' x, deriv_traveling_x0 c' hH β x] at h2
  simp only [mul_zero, sub_zero, neg_zero, mul_neg] at h1 h2
  linarith

private lemma umkdv_const_g_diff {g g' : ℝ} {u : ℝ → ℝ → ℝ}
    (h_bad : IsUncoupledNonlocalMKdV g u) (h_good : IsUncoupledNonlocalMKdV g' u) (x t : ℝ) :
    6 * (g - g') * u x t * u (-x) (-t) * deriv (fun ξ ↦ u ξ t) x = 0 := by
  linarith [h_bad.pde x t, h_good.pde x t]

/-! ### Section 3.1 Counterexamples (`(5.10)` through `(5.29)`) -/

/-- Counterexample to Eq. `(5.10)` (Coupled mKdV Solution III): at `k = 1/2, β = 1, A = 1, B = 1,
g₁₁ = 1, g₁₂ = 0, g₂₁ = 1/2, g₂₂ = 1/2`, printed `c = -1/2` fails at `(K(1/2)/2, 0)`. -/
theorem erratum_mkdv_sol_III_speed_counterexample :
    ¬ IsCoupledNonlocalMKdV 1 0 (1 / 2) (1 / 2)
        (fun x t ↦ 1 * jacobiDn (1 / 2) (1 * (x - (-1 / 2) * t)))
        (fun x t ↦ 1 * (1 / 2) * jacobiCn (1 / 2) (1 * (x - (-1 / 2) * t))) := by
  intro hbad
  have hgood := mkdvSolutionIII_isCoupledNonlocalMKdV (k := 1 / 2) (β := 1) (c := 7 / 4)
    (g₁₁ := 1) (g₁₂ := 0) (g₂₁ := 1 / 2) (g₂₂ := 1 / 2) (A := 1) (B := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hk : (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  have hd := cmkdv_traveling_eq1_diff (F := fun ξ ↦ 1 * jacobiDn (1 / 2) ξ)
    (H := fun ξ ↦ 1 * (1 / 2) * jacobiCn (1 / 2) ξ)
    ((differentiable_jacobiDn hk).const_mul 1) hbad hgood (legendreK (1 / 2) / 2)
  have hdn' : deriv (fun ξ ↦ 1 * jacobiDn (1 / 2) ξ) (1 * (legendreK (1 / 2) / 2)) =
      -(1 / 2) ^ 2 * jacobiSn (1 / 2) (legendreK (1 / 2) / 2) *
        jacobiCn (1 / 2) (legendreK (1 / 2) / 2) := by
    convert ((hasDerivAt_jacobiDn hk (1 * (legendreK (1 / 2) / 2))).const_mul 1).deriv using 1
    simp only [one_mul]
  rw [hdn'] at hd
  have hsn : 0 < jacobiSn (1 / 2) (legendreK (1 / 2) / 2) := by
    rw [Real.jacobiSn_legendreK_div_two hk]; positivity
  have hcn : 0 < jacobiCn (1 / 2) (legendreK (1 / 2) / 2) := by
    rw [Real.jacobiCn_legendreK_div_two hk]; positivity
  simp only [one_mul] at hd
  have hne : jacobiSn (1 / 2) (legendreK (1 / 2) / 2) *
      jacobiCn (1 / 2) (legendreK (1 / 2) / 2) ≠ 0 := by positivity
  have hz : (9 / 16 : ℝ) * (jacobiSn (1 / 2) (legendreK (1 / 2) / 2) *
      jacobiCn (1 / 2) (legendreK (1 / 2) / 2)) = 0 := by linear_combination -hd
  rcases mul_eq_zero.mp hz with h0 | h0 <;> [norm_num at h0; exact hne h0]

/-- Counterexample to Eq. `(5.14)` (Coupled mKdV Solution IV): at `k = 1/2, β = 1, A = 1, B = 1,
g₁₁ = 3/4, g₁₂ = 0, g₂₁ = 9/8, g₂₂ = 3/8, c = 7/4`, printed `2(g₂₂ - g₁₂)B² = (1 - m)β²` fails
at `(K(1/2)/2, 0)`. -/
theorem erratum_mkdv_sol_IV_coupling_counterexample :
    ¬ IsCoupledNonlocalMKdV (3 / 4) 0 (9 / 8) (3 / 8)
        (fun x t ↦ 1 / jacobiDn (1 / 2) (1 * (x - (7 / 4) * t)))
        (fun x t ↦ 1 * (1 / 2) * jacobiSn (1 / 2) (1 * (x - (7 / 4) * t)) /
          jacobiDn (1 / 2) (1 * (x - (7 / 4) * t))) := by
  intro hbad
  have hgood := mkdvSolutionIV_isCoupledNonlocalMKdV (k := 1 / 2) (β := 1) (c := 7 / 4)
    (g₁₁ := 3 / 4) (g₁₂ := 0) (g₂₁ := 3 / 8) (g₂₂ := -3 / 8) (A := 1) (B := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hk : (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  have hH : Differentiable ℝ (fun ξ ↦ 1 * (1 / 2) * jacobiSn (1 / 2) ξ / jacobiDn (1 / 2) ξ) :=
    ((differentiable_const (1 * (1 / 2 : ℝ))).mul (differentiable_jacobiSn hk)).div
      (differentiable_jacobiDn hk) fun y ↦ (jacobiDn_pos hk y).ne'
  have hd := cmkdv_traveling_eq2_diff (F := fun ξ ↦ 1 / jacobiDn (1 / 2) ξ)
    (H := fun ξ ↦ 1 * (1 / 2) * jacobiSn (1 / 2) ξ / jacobiDn (1 / 2) ξ)
    hH hbad hgood (legendreK (1 / 2) / 2)
  set Δ := legendreK (1 / 2) / 2
  have hdn : jacobiDn (1 / 2) Δ ≠ 0 := (jacobiDn_pos hk Δ).ne'
  have hcn : 0 < jacobiCn (1 / 2) Δ := by
    dsimp [Δ]; rw [Real.jacobiCn_legendreK_div_two hk]; positivity
  have hdH : deriv (fun ξ ↦ 1 * (1 / 2) * jacobiSn (1 / 2) ξ / jacobiDn (1 / 2) ξ) (1 * Δ) =
      (1 / 2) * jacobiCn (1 / 2) Δ / jacobiDn (1 / 2) Δ ^ 2 := by
    have hq := ((hasDerivAt_jacobiSn hk (1 * Δ)).div (hasDerivAt_jacobiDn hk (1 * Δ))
      (jacobiDn_pos hk _).ne').const_mul (1 / 2 : ℝ)
    have heq_f : (fun ξ ↦ 1 * (1 / 2) * jacobiSn (1 / 2) ξ / jacobiDn (1 / 2) ξ) =
        fun ξ ↦ 1 / 2 * (jacobiSn (1 / 2) / jacobiDn (1 / 2)) ξ := by
      ext ξ; simp [Pi.div_apply]; ring
    rw [heq_f, hq.deriv, one_mul]
    field_simp [hdn]; rw [jacobiDn_sq hk.le Δ]; ring
  rw [hdH] at hd
  simp only [one_mul, jacobiDn_neg, jacobiSn_neg, mul_neg, neg_div, sub_self] at hd
  have hsq : jacobiDn (1 / 2) Δ ^ 2 = 1 - (1 / 2 : ℝ) ^ 2 * jacobiSn (1 / 2) Δ ^ 2 :=
    jacobiDn_sq hk.le Δ
  have hid : (1 / jacobiDn (1 / 2) Δ) ^ 2 -
      (1 / 2 * jacobiSn (1 / 2) Δ / jacobiDn (1 / 2) Δ) ^ 2 = 1 := by
    field_simp [hdn]; linarith [hsq]
  have hres : (9 / 4 : ℝ) * jacobiCn (1 / 2) Δ / jacobiDn (1 / 2) Δ ^ 2 = 0 := by
    have hcalc : (9 / 4 : ℝ) * jacobiCn (1 / 2) Δ / jacobiDn (1 / 2) Δ ^ 2 =
        6 * (3 / 4 * ((1 / jacobiDn (1 / 2) Δ) ^ 2 -
          (1 / 2 * jacobiSn (1 / 2) Δ / jacobiDn (1 / 2) Δ) ^ 2)) *
        (1 / 2 * jacobiCn (1 / 2) Δ / jacobiDn (1 / 2) Δ ^ 2) := by
      rw [hid]; ring
    rw [hcalc]
    linear_combination hd
  have hpos : 0 < (9 / 4 : ℝ) * jacobiCn (1 / 2) Δ / jacobiDn (1 / 2) Δ ^ 2 := by positivity
  linarith

/-- Counterexample to Eq. `(5.21)` (Coupled mKdV Solution VI): at `k = 1/2, β = 1, A = 1, B = 1,
g₁₁ = -3/4, g₁₂ = 0, g₂₁ = -45/56, g₂₂ = 1/14, c = -1/2`, printed `2(g₁₁ - g₂₁)A² - 2(g₁₂ - g₂₂)B²
= m β²` fails at `(K(1/2)/2, 0)`. -/
theorem erratum_mkdv_sol_VI_coupling_counterexample :
    ¬ IsCoupledNonlocalMKdV (-3 / 4) 0 (-45 / 56) (1 / 14)
        (fun x t ↦ 1 * (1 / 2) * jacobiSn (1 / 2) (1 * (x - (-1 / 2) * t)) /
          jacobiDn (1 / 2) (1 * (x - (-1 / 2) * t)))
        (fun x t ↦ 1 * (1 / 2) * jacobiCn (1 / 2) (1 * (x - (-1 / 2) * t)) /
          jacobiDn (1 / 2) (1 * (x - (-1 / 2) * t))) := by
  intro hbad
  have hgood := mkdvSolutionVI_isCoupledNonlocalMKdV (k := 1 / 2) (β := 1) (c := -1 / 2)
    (g₁₁ := -3 / 4) (g₁₂ := 0) (g₂₁ := -3 / 8) (g₂₂ := -1 / 2) (A := 1) (B := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hk : (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  have hH : Differentiable ℝ (fun ξ ↦ 1 * (1 / 2) * jacobiCn (1 / 2) ξ / jacobiDn (1 / 2) ξ) :=
    ((differentiable_const (1 * (1 / 2 : ℝ))).mul (differentiable_jacobiCn hk)).div
      (differentiable_jacobiDn hk) fun y ↦ (jacobiDn_pos hk y).ne'
  have hd := cmkdv_traveling_eq2_diff
    (F := fun ξ ↦ 1 * (1 / 2) * jacobiSn (1 / 2) ξ / jacobiDn (1 / 2) ξ)
    (H := fun ξ ↦ 1 * (1 / 2) * jacobiCn (1 / 2) ξ / jacobiDn (1 / 2) ξ)
    hH hbad hgood (legendreK (1 / 2) / 2)
  set Δ := legendreK (1 / 2) / 2
  have hdn : jacobiDn (1 / 2) Δ ≠ 0 := (jacobiDn_pos hk Δ).ne'
  have hsn : 0 < jacobiSn (1 / 2) Δ := by
    dsimp [Δ]; rw [Real.jacobiSn_legendreK_div_two hk]; positivity
  have hcn : 0 < jacobiCn (1 / 2) Δ := by
    dsimp [Δ]; rw [Real.jacobiCn_legendreK_div_two hk]; positivity
  have hdH : deriv (fun ξ ↦ 1 * (1 / 2) * jacobiCn (1 / 2) ξ / jacobiDn (1 / 2) ξ) (1 * Δ) =
      -(3 / 8) * jacobiSn (1 / 2) Δ / jacobiDn (1 / 2) Δ ^ 2 := by
    have hq := ((hasDerivAt_jacobiCn hk (1 * Δ)).div (hasDerivAt_jacobiDn hk (1 * Δ))
      (jacobiDn_pos hk _).ne').const_mul (1 / 2 : ℝ)
    have heq_f : (fun ξ ↦ 1 * (1 / 2) * jacobiCn (1 / 2) ξ / jacobiDn (1 / 2) ξ) =
        fun ξ ↦ 1 / 2 * (jacobiCn (1 / 2) / jacobiDn (1 / 2)) ξ := by
      ext ξ; simp [Pi.div_apply]; ring
    rw [heq_f, hq.deriv, one_mul]
    field_simp [hdn]
    have hsq := jacobiSn_sq_add_jacobiCn_sq (1 / 2) Δ
    rw [jacobiDn_sq hk.le Δ,
      show jacobiCn (1 / 2) Δ ^ 2 = 1 - jacobiSn (1 / 2) Δ ^ 2 by linear_combination hsq]
    ring
  rw [hdH] at hd
  simp only [one_mul, jacobiSn_neg, jacobiCn_neg, jacobiDn_neg, mul_neg, neg_div, sub_self] at hd
  have hprod_ne : -(3 / 8 : ℝ) * jacobiSn (1 / 2) Δ / jacobiDn (1 / 2) Δ ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hsn.ne') (pow_ne_zero 2 hdn)
  have hcomb : (6 * ((3 / 7 : ℝ) * (1 / 2 * jacobiSn (1 / 2) Δ / jacobiDn (1 / 2) Δ) ^ 2 +
      (4 / 7 : ℝ) * (1 / 2 * jacobiCn (1 / 2) Δ / jacobiDn (1 / 2) Δ) ^ 2)) *
      (-(3 / 8) * jacobiSn (1 / 2) Δ / jacobiDn (1 / 2) Δ ^ 2) = 0 := by
    linear_combination hd
  have hpos1 : 0 < 6 * ((3 / 7 : ℝ) * (1 / 2 * jacobiSn (1 / 2) Δ / jacobiDn (1 / 2) Δ) ^ 2 +
      (4 / 7 : ℝ) * (1 / 2 * jacobiCn (1 / 2) Δ / jacobiDn (1 / 2) Δ) ^ 2) := by positivity
  rcases mul_eq_zero.mp hcomb with h1 | h2
  · linarith
  · exact hprod_ne h2

/-- Counterexample to Eq. `(5.27)` (Coupled mKdV Solution VIII): at `B = 1, β = 1, A = 2,
b = 1, α = 1`, printed `(5.27)` is algebraically inconsistent; and at `B = 1, β = 1, A = 2,
b = 1, α = (-2 + √43) / 3` (`3 α² + 4 α - 13 = 0`), there exist `(c, g₁₁, g₁₂, g₂₁, g₂₂)`
satisfying all printed equations of `(5.27)` that fail `IsCoupledNonlocalMKdV` at `(1, 0)`. -/
theorem erratum_mkdv_sol_VIII_coupling_counterexample :
    (¬ ∃ (c g₁₁ g₁₂ g₂₁ g₂₂ : ℝ),
        c - 4 = g₁₂ + 1 ^ 2 * g₂₂ ∧ c - 4 = g₁₁ + 1 ^ 2 * g₁₂ ∧
        2 * (g₁₁ - g₁₂ * 1 * 1) = -3 ∧ 2 * (g₂₁ - g₂₂ * 1 * 1) = -3 ∧
        (g₁₁ + 1 ^ 2 * g₁₂) * 2 ^ 2 = -8 ∧ g₂₁ + 1 ^ 2 * g₂₂ = -8) ∧
      (∃ (α c g₁₁ g₁₂ g₂₁ g₂₂ : ℝ),
        c - 4 = g₁₂ + g₂₂ ∧ c - 4 = g₁₁ + g₁₂ ∧
        2 * (g₁₁ - g₁₂ * α) = -3 ∧ 2 * (g₂₁ - g₂₂ * α) = -3 ∧
        (g₁₁ + α ^ 2 * g₁₂) * 2 ^ 2 = -8 ∧ g₂₁ + α ^ 2 * g₂₂ = -8 ∧
        ¬ IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
          (fun x t ↦ 1 - 2 / (1 + cosh (1 * (x - c * t)) ^ 2))
          (fun x t ↦ -1 - α * 2 / (1 + cosh (1 * (x - c * t)) ^ 2))) := by
  refine ⟨fun ⟨c, g₁₁, g₁₂, g₂₁, g₂₂, hc1, hc2, hl1, hl2, hq1, hq2⟩ ↦ by linarith, ?_⟩
  let α : ℝ := (-2 + √43) / 3
  have h43 : √43 ^ 2 = 43 := sq_sqrt (by norm_num)
  have hα_pos : 0 < α := by
    have : 2 < √43 := by rw [lt_sqrt (by norm_num)]; norm_num
    dsimp [α]; linarith
  have hα_quad : 3 * α ^ 2 + 4 * α - 13 = 0 := by dsimp [α]; linear_combination h43 / 3
  have hden_ne : α * (α + 1) ≠ 0 := by positivity
  let g₁₂ : ℝ := -1 / (2 * α * (α + 1))
  let g₂₂ : ℝ := -13 / (2 * α * (α + 1))
  let g₁₁ : ℝ := -2 - α ^ 2 * g₁₂
  let g₂₁ : ℝ := -8 - α ^ 2 * g₂₂
  let c : ℝ := 4 + (g₁₁ + g₁₂)
  have hg12_eq : 2 * α * (α + 1) * g₁₂ = -1 := by dsimp [g₁₂]; field_simp [hden_ne]
  have hg22_eq : 2 * α * (α + 1) * g₂₂ = -13 := by dsimp [g₂₂]; field_simp [hden_ne]
  have hsum : g₁₂ + g₂₂ = g₁₁ + g₁₂ := by
    apply mul_left_cancel₀ (by positivity : 2 * α * (α + 1) ≠ 0)
    dsimp [g₁₁]
    linear_combination hg22_eq + α ^ 2 * hg12_eq + hα_quad
  refine ⟨α, c, g₁₁, g₁₂, g₂₁, g₂₂, by linarith [hsum], by dsimp [c]; ring, ?_, ?_, ?_, ?_,
    fun hbad ↦ ?_⟩
  · dsimp [g₁₁]; linear_combination -hg12_eq
  · dsimp [g₂₁]; linear_combination -hg22_eq
  · dsimp [g₁₁]; ring
  · dsimp [g₂₁]; ring
  · let c₀ : ℝ := 4 + 6 * (g₁₁ + g₁₂)
    have hgood := mkdvSolutionVIII_isCoupledNonlocalMKdV (β := 1) (c := c₀)
      (g₁₁ := g₁₁) (g₁₂ := g₁₂) (g₂₁ := g₁₁) (g₂₂ := g₁₂) (A := 2) (B := 1) (b := 1) (α := α)
      one_pos (by dsimp [c₀]; ring) (by dsimp [c₀]; ring)
      (by dsimp [g₁₁]; linear_combination -hg12_eq) (by dsimp [g₁₁]; linear_combination -hg12_eq)
      (by dsimp [g₁₁]; ring) (by dsimp [g₁₁]; ring)
    have hF : Differentiable ℝ (fun ξ ↦ 1 - 2 / (1 + cosh ξ ^ 2)) :=
      (differentiable_const 1).sub ((differentiable_const 2).div
        ((differentiable_const 1).add (differentiable_cosh.pow 2))
        fun ξ ↦ add_cosh_sq_ne_zero one_pos ξ)
    have hd := cmkdv_traveling_eq1_diff (F := fun ξ ↦ 1 - 2 / (1 + cosh ξ ^ 2))
      (H := fun ξ ↦ -1 - α * 2 / (1 + cosh ξ ^ 2)) hF hbad hgood 1
    have hdF : deriv (fun ξ ↦ 1 - 2 / (1 + cosh ξ ^ 2)) 1 =
        4 * cosh 1 * sinh 1 / (1 + cosh 1 ^ 2) ^ 2 := by
      have heq : (fun ξ ↦ 1 - 2 / (1 + cosh ξ ^ 2)) = fun ξ ↦ 1 - 2 * hypInvProfile 1 1 ξ := by
        ext ξ; simp [hypInvProfile_apply, div_eq_mul_inv]
      rw [heq, deriv_const_sub, deriv_const_mul 2 (differentiable_hypInvProfile one_pos 1 1),
        deriv_hypInvProfile one_pos 1 1]
      simp only [one_mul]; ring
    rw [show (1 : ℝ) * 1 = 1 by ring, hdF] at hd
    have hsh : 0 < sinh 1 := sinh_pos_iff.mpr one_pos
    have hch : 0 < cosh 1 := cosh_pos 1
    have hderiv_pos : 0 < 4 * cosh 1 * sinh 1 / (1 + cosh 1 ^ 2) ^ 2 := by positivity
    have hdiff_c : c - c₀ = -5 * (g₁₁ + g₁₂) := by dsimp [c, c₀]; ring
    have hg_sum : 2 * (g₁₁ + g₁₂) = -4 + (α - 1) / α := by
      dsimp [g₁₁]; field_simp [hα_pos.ne']
      linear_combination (1 - α) * hg12_eq
    have hg_neg : g₁₁ + g₁₂ < 0 := by
      have hmul : 2 * α * (g₁₁ + g₁₂) = -3 * α - 1 := by
        rw [show 2 * α * (g₁₁ + g₁₂) = α * (2 * (g₁₁ + g₁₂)) by ring, hg_sum]
        field_simp [hα_pos.ne']; ring
      nlinarith
    have hc_pos : 0 < c - c₀ := by linarith
    have hprod_neg : -(1 * (c - c₀)) * (4 * cosh 1 * sinh 1 / (1 + cosh 1 ^ 2) ^ 2) < 0 := by
      nlinarith
    linarith

/-- Counterexample to Eqs. `(5.28)`–`(5.29)` (Coupled mKdV Solution VIII superposition):
for the valid Solution VIII at `B = 1, β = 1, A = 8/3, b = 1, α = -1, g₁₁ = -1, g₁₂ = -1/8,
g₂₁ = 0, g₂₂ = -9/8, c = -11/4, Δ = arsinh 1`, printed `√|g₁₁ + α² g₂₂|` disagrees with `1 - A/2`
at `(0, 0)`. -/
theorem erratum_mkdv_sol_VIII_superposition_counterexample :
    ∃ (β c g₁₁ g₁₂ g₂₁ g₂₂ A B b α Δ : ℝ),
      0 < β ∧ 0 < A ∧ 0 < B ∧ 0 < b ∧ 0 < Δ ∧ B = sinh Δ ^ 2 ∧
      g₁₁ + α ^ 2 * g₂₂ ≠ 0 ∧
      c - 4 * β ^ 2 = 6 * (g₁₁ + b ^ 2 * g₁₂) ∧
      c - 4 * β ^ 2 = 6 * (g₂₁ + b ^ 2 * g₂₂) ∧
      A * (g₁₁ - g₁₂ * α * b) = -(2 * B + 1) * β ^ 2 ∧
      A * (g₂₁ - g₂₂ * α * b) = -(2 * B + 1) * β ^ 2 ∧
      (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = -4 * B * (B + 1) * β ^ 2 ∧
      (g₂₁ + α ^ 2 * g₂₂) * A ^ 2 = -4 * B * (B + 1) * β ^ 2 ∧
      1 - A / (B + cosh (β * (0 - c * 0)) ^ 2) ≠
        1 - (β / √|g₁₁ + α ^ 2 * g₂₂|) * (tanh (0 + Δ) - tanh (0 - Δ)) := by
  let Δ := Real.arsinh 1
  have hsh : sinh Δ = 1 := Real.sinh_arsinh 1
  have hΔ_pos : 0 < Δ := by
    by_contra hle; push Not at hle
    have : sinh Δ ≤ 0 := by simpa using Real.sinh_le_sinh.mpr hle
    linarith
  refine ⟨1, -11 / 4, -1, -1 / 8, 0, -9 / 8, 8 / 3, 1, 1, -1, Δ,
    one_pos, by norm_num, one_pos, one_pos, hΔ_pos, by rw [hsh, one_pow],
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hch : cosh Δ = √2 := by
    rw [← sqrt_sq (cosh_pos Δ).le]; congr 1
    linarith [cosh_sq_sub_sinh_sq Δ, show sinh Δ ^ 2 = 1 by rw [hsh, one_pow]]
  rw [tanh_add_sub_tanh_sub 0 Δ, sinh_two_mul, hsh, hch]
  norm_num
  intro heq
  have hpos : 0 < √(17 / 8 : ℝ) := sqrt_pos.mpr (by norm_num)
  field_simp [hpos.ne'] at heq
  have hsq : √8 * √2 = 4 := by
    rw [← sqrt_mul (by norm_num), show (8 * 2 : ℝ) = 4 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have h17_eq : 4 * √17 = 12 := by rw [hsq] at heq; linarith
  have hsq17 := congrArg (· ^ 2) h17_eq
  rw [mul_pow, sq_sqrt (by norm_num)] at hsq17
  norm_num at hsq17

/-! ### Appendix B Counterexamples (`(4.24)` through `(4.52)`) -/

/-- Counterexample to Eq. `(4.24)` (Appendix B, Solution X): multiplying the real mKdV profile
with Eq. `(4.25)` wave speed `c = (2 - m + 6 √(1 - m)) β²` by `e^{i ω t}` (`ω = 1`, `k = 1/2`,
`g = 1`, `A = B = β = 1`) violates the complexified nonlocal mKdV PDE `(4.4)` at `(0, 0)` and fails
to be real-valued at `(0, π/2)`. -/
theorem erratum_appB_sol_X_phase_counterexample :
    let u₀ : ℝ → ℝ := fun ξ ↦
      1 * jacobiDn (1 / 2) ξ + 1 * √(1 - (1 / 2 : ℝ) ^ 2) / jacobiDn (1 / 2) ξ
    let c : ℝ := (2 - (1 / 2 : ℝ) ^ 2 + 6 * √(1 - (1 / 2 : ℝ) ^ 2)) * 1 ^ 2
    let u : ℝ → ℝ → ℂ := fun x t ↦
      Complex.exp (Complex.I * (1 : ℂ) * (t : ℂ)) * ((u₀ (1 * (x - c * t)) : ℝ) : ℂ)
    (¬ ∀ x t : ℝ,
      deriv (fun τ ↦ u x τ) t + deriv (deriv (deriv (fun ξ ↦ u ξ t))) x +
        6 * (1 : ℂ) * u x t * u (-x) (-t) * deriv (fun ξ ↦ u ξ t) x = 0) ∧
      (u 0 (Real.pi / 2)).im ≠ 0 := by
  intro u₀ c u
  have hk : (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  have hu0_at0 : u₀ 0 = 1 + √(1 - (1 / 2 : ℝ) ^ 2) := by simp [u₀, jacobiDn_zero]
  have hpos : 0 < u₀ 0 := by have hr := sqrt_nonneg (1 - (1 / 2 : ℝ) ^ 2); linarith
  have hu0_even : ∀ ξ : ℝ, u₀ (-ξ) = u₀ ξ := fun ξ ↦ by simp [u₀, jacobiDn_neg]
  have hu0_eq : u₀ = fun ξ ↦ jacobiDn (1 / 2) ξ +
      √(1 - (1 / 2 : ℝ) ^ 2) * (1 / jacobiDn (1 / 2) ξ) := by ext ξ; simp only [u₀]; ring
  have h0_1 := differentiable_jacobiDn hk; have h1_1 := differentiable_deriv_jacobiDn hk
  have h2_1 := differentiable_deriv2_jacobiDn hk; have h0_2 := differentiable_inv_jacobiDn hk
  have h1_2 := differentiable_deriv_inv_jacobiDn hk
  have h2_2 := differentiable_deriv2_inv_jacobiDn hk
  have hu0_diff : Differentiable ℝ u₀ := by
    rw [hu0_eq]; exact fun ξ ↦ (h0_1 ξ).add ((h0_2 ξ).const_mul _)
  have hu1_eq : deriv u₀ = fun ξ ↦ deriv (jacobiDn (1 / 2)) ξ +
      √(1 - (1 / 2 : ℝ) ^ 2) * deriv (fun y ↦ 1 / jacobiDn (1 / 2) y) ξ := by
    ext ξ; rw [hu0_eq, deriv_fun_add (h0_1 ξ) ((h0_2 ξ).const_mul _), deriv_const_mul _ (h0_2 ξ)]
  have hu1_diff : Differentiable ℝ (deriv u₀) := by
    rw [hu1_eq]; exact fun ξ ↦ (h1_1 ξ).add ((h1_2 ξ).const_mul _)
  have hu2_eq : deriv (deriv u₀) = fun ξ ↦ deriv (deriv (jacobiDn (1 / 2))) ξ +
      √(1 - (1 / 2 : ℝ) ^ 2) * deriv (deriv (fun y ↦ 1 / jacobiDn (1 / 2) y)) ξ := by
    ext ξ; rw [hu1_eq, deriv_fun_add (h1_1 ξ) ((h1_2 ξ).const_mul _), deriv_const_mul _ (h1_2 ξ)]
  have hu2_diff : Differentiable ℝ (deriv (deriv u₀)) := by
    rw [hu2_eq]; exact fun ξ ↦ (h2_1 ξ).add ((h2_2 ξ).const_mul _)
  have hu1_odd : ∀ ξ : ℝ, deriv u₀ (-ξ) = -deriv u₀ ξ := fun ξ ↦ by
    have h1 := (hu0_diff (-ξ)).hasDerivAt.comp ξ (hasDerivAt_neg ξ)
    have heq : (u₀ ∘ Neg.neg) = u₀ := funext hu0_even
    rw [heq] at h1; linarith [h1.deriv]
  have hu1_0 : deriv u₀ 0 = 0 := by have h := hu1_odd 0; rw [neg_zero] at h; linarith
  have hu3_0 : deriv (deriv (deriv u₀)) 0 = 0 := by
    have hu2_even : ∀ ξ : ℝ, deriv (deriv u₀) (-ξ) = deriv (deriv u₀) ξ := fun ξ ↦ by
      have h1 := (hu1_diff (-ξ)).hasDerivAt.comp ξ (hasDerivAt_neg ξ)
      have heq : (deriv u₀ ∘ Neg.neg) = fun y ↦ -deriv u₀ y := funext hu1_odd
      rw [heq] at h1; linarith [h1.unique (hu1_diff ξ).hasDerivAt.neg]
    have h1 := (hu2_diff (-(0 : ℝ))).hasDerivAt.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have heq : (deriv (deriv u₀) ∘ Neg.neg) = deriv (deriv u₀) := funext hu2_even
    rw [heq, neg_zero] at h1; linarith [h1.deriv]
  refine ⟨fun hpde ↦ ?_, ?_⟩
  · have h0 := hpde 0 0
    have hux_fn : (fun ξ : ℝ ↦ u ξ 0) = fun ξ ↦ ((u₀ ξ : ℝ) : ℂ) := by ext ξ; simp [u]
    have hx1 : deriv (fun ξ ↦ u ξ 0) 0 = 0 := by
      rw [hux_fn, ((hu0_diff 0).hasDerivAt.ofReal_comp).deriv, hu1_0, Complex.ofReal_zero]
    have hx3 : deriv (deriv (deriv (fun ξ ↦ u ξ 0))) 0 = 0 := by
      have hd1 : deriv (fun ξ ↦ u ξ 0) = fun ξ ↦ ((deriv u₀ ξ : ℝ) : ℂ) := by
        rw [hux_fn]; ext ξ; exact ((hu0_diff ξ).hasDerivAt.ofReal_comp).deriv
      have hd2 : deriv (deriv (fun ξ ↦ u ξ 0)) = fun ξ ↦ ((deriv (deriv u₀) ξ : ℝ) : ℂ) := by
        rw [hd1]; ext ξ; exact ((hu1_diff ξ).hasDerivAt.ofReal_comp).deriv
      rw [hd2, ((hu2_diff 0).hasDerivAt.ofReal_comp).deriv, hu3_0, Complex.ofReal_zero]
    have ht0 : deriv (fun τ ↦ u 0 τ) 0 = Complex.I * ((u₀ 0 : ℝ) : ℂ) := by
      have hexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * (1 : ℂ) * (τ : ℂ)))
          Complex.I 0 := by
        have hlin : HasDerivAt (fun τ : ℝ ↦ Complex.I * (1 : ℂ) * (τ : ℂ)) (Complex.I * 1) 0 := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (Complex.I * 1)
        simpa using hlin.cexp
      have harg : HasDerivAt (fun τ : ℝ ↦ 1 * (0 - c * τ)) (-c) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul c).const_sub (0 : ℝ)).const_mul (1 : ℝ)
      have hr0 : HasDerivAt (fun τ ↦ u₀ (1 * (0 - c * τ))) 0 0 := by
        have hc0 := (hu0_diff (1 * (0 - c * 0))).hasDerivAt.comp (0 : ℝ) harg
        rw [show (1 : ℝ) * (0 - c * 0) = 0 by ring, hu1_0, zero_mul] at hc0; exact hc0
      have hmul := hexp.fun_mul hr0.ofReal_comp
      simpa [u] using hmul.deriv
    rw [ht0, hx1, hx3, mul_zero, add_zero, add_zero] at h0
    have him := congrArg Complex.im h0
    simp [Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at him; linarith
  · dsimp only [u]
    have heven_c : u₀ (1 * (0 - c * (Real.pi / 2))) = u₀ (c * (Real.pi / 2)) := by
      rw [show 1 * (0 - c * (Real.pi / 2)) = -(c * (Real.pi / 2)) by ring, hu0_even]
    have hu_pos : 0 < u₀ (c * (Real.pi / 2)) := by
      dsimp only [u₀]; have hdn : 0 < jacobiDn (1 / 2) (c * (Real.pi / 2)) := jacobiDn_pos hk _
      positivity
    rw [heven_c, show Complex.I * (1 : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [hu_pos.ne']

/-- Counterexample to Eq. `(4.31)` (Appendix B, rational mKdV solution): at `g = 1, c = 2`,
printed denominator `4 c (x - 6 c² t)² + 1` fails `IsUncoupledNonlocalMKdV 1` at `(1, 0)`. -/
theorem erratum_appB_rational_counterexample :
    ¬ IsUncoupledNonlocalMKdV 1
        (fun x t : ℝ ↦ (2 : ℝ) - 8 / (8 * (x - 24 * t) ^ 2 + 1)) := by
  intro hpde
  have h0 := hpde.pde 1 0
  have ht : deriv (fun τ : ℝ ↦ (2 : ℝ) - 8 / (8 * (1 - 24 * τ) ^ 2 + 1)) 0 = -3072 / 81 := by
    have ht_fn : deriv (fun τ : ℝ ↦ (2 : ℝ) - 8 / (8 * (1 - 24 * τ) ^ 2 + 1)) =
        fun τ : ℝ ↦ -3072 * (1 - 24 * τ) / (8 * (1 - 24 * τ) ^ 2 + 1) ^ 2 := by
      ext τ
      have hden_ne : 8 * (1 - 24 * τ) ^ 2 + 1 ≠ 0 := by positivity
      have hl : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - 24 * s) (0 - 24 * 1) τ :=
        (((hasDerivAt_id τ).const_mul 24).const_sub (1 : ℝ)).congr_deriv (by ring)
      have hinner : HasDerivAt (fun s : ℝ ↦ 8 * (1 - 24 * s) ^ 2 + 1)
          (8 * (2 * (1 - 24 * τ) ^ 1 * (0 - 24 * 1))) τ :=
        ((hl.pow 2).const_mul 8).add_const 1
      convert (((hasDerivAt_const τ (8 : ℝ)).div hinner hden_ne).const_sub (2 : ℝ)).deriv using 1
      field_simp [hden_ne]; ring
    rw [ht_fn]; norm_num
  have hx1_fn : deriv (fun ξ : ℝ ↦ (2 : ℝ) - 8 / (8 * (ξ - 24 * (0 : ℝ)) ^ 2 + 1)) =
      fun ξ : ℝ ↦ 128 * ξ / (8 * ξ ^ 2 + 1) ^ 2 := by
    ext ξ
    have hden_ne : 8 * (ξ - 24 * (0 : ℝ)) ^ 2 + 1 ≠ 0 := by positivity
    have hinner : HasDerivAt (fun y : ℝ ↦ 8 * (y - 24 * (0 : ℝ)) ^ 2 + 1)
        (8 * (2 * (ξ - 24 * 0) ^ 1 * 1)) ξ :=
      (((hasDerivAt_id ξ).sub_const _).pow 2 |>.const_mul 8).add_const 1
    convert (((hasDerivAt_const ξ (8 : ℝ)).div hinner hden_ne).const_sub (2 : ℝ)).deriv using 1
    have hden_ne' : 8 * ξ ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hden_ne']; ring
  have hx1 : deriv (fun ξ : ℝ ↦ (2 : ℝ) - 8 / (8 * (ξ - 24 * (0 : ℝ)) ^ 2 + 1)) 1 = 128 / 81 := by
    rw [hx1_fn]; norm_num
  have hx2_fn : deriv (deriv (fun ξ : ℝ ↦ (2 : ℝ) - 8 / (8 * (ξ - 24 * (0 : ℝ)) ^ 2 + 1))) =
      fun ξ : ℝ ↦ (128 - 3072 * ξ ^ 2) / (8 * ξ ^ 2 + 1) ^ 3 := by
    rw [hx1_fn]; ext ξ
    have hden_ne : (8 * ξ ^ 2 + 1) ^ 2 ≠ 0 := by positivity
    have hnum : HasDerivAt (fun y : ℝ ↦ 128 * y) (128 * 1) ξ := (hasDerivAt_id ξ).const_mul 128
    have hden : HasDerivAt (fun y : ℝ ↦ (8 * y ^ 2 + 1) ^ 2)
        (2 * (8 * ξ ^ 2 + 1) ^ 1 * (8 * (2 * ξ ^ 1 * 1))) ξ :=
      ((((hasDerivAt_id ξ).pow 2).const_mul 8).add_const 1).pow 2
    convert (hnum.div hden hden_ne).deriv using 1
    field_simp [show 8 * ξ ^ 2 + 1 ≠ 0 by positivity]; ring
  have hx3 : deriv (deriv (deriv (fun ξ : ℝ ↦ (2 : ℝ) - 8 / (8 * (ξ - 24 * (0 : ℝ)) ^ 2 + 1)))) 1 =
      86016 / 6561 := by
    rw [hx2_fn]
    have hx3_fn : deriv (fun ξ : ℝ ↦ (128 - 3072 * ξ ^ 2) / (8 * ξ ^ 2 + 1) ^ 3) =
        fun ξ : ℝ ↦ (-6144 * ξ * (8 * ξ ^ 2 + 1) - 48 * ξ * (128 - 3072 * ξ ^ 2)) /
          (8 * ξ ^ 2 + 1) ^ 4 := by
      ext ξ
      have hden_ne : (8 * ξ ^ 2 + 1) ^ 3 ≠ 0 := by positivity
      have hnum : HasDerivAt (fun y : ℝ ↦ (128 : ℝ) - 3072 * y ^ 2)
          (0 - 3072 * (2 * ξ ^ 1 * 1)) ξ :=
        ((((hasDerivAt_id ξ).pow 2).const_mul 3072).const_sub (128 : ℝ)).congr_deriv (by simp)
      have hden : HasDerivAt (fun y : ℝ ↦ (8 * y ^ 2 + 1) ^ 3)
          (3 * (8 * ξ ^ 2 + 1) ^ 2 * (8 * (2 * ξ ^ 1 * 1))) ξ :=
        ((((hasDerivAt_id ξ).pow 2).const_mul 8).add_const 1).pow 3
      convert (hnum.div hden hden_ne).deriv using 1
      field_simp [show 8 * ξ ^ 2 + 1 ≠ 0 by positivity]; ring
    exact (congrFun hx3_fn 1).trans (by norm_num)
  rw [ht, hx3, hx1] at h0
  norm_num at h0

/-! ### `arctan`-Product Residual Antiderivative Helper for `(4.33)`, `(4.35)`, `(4.38)` -/

private lemma arctan_prod_t0_deriv_R {S : ℝ → Prop}
    (hS_open : ∀ ξ : ℝ, S ξ → ∀ᶠ y in 𝓝 ξ, S y) (hS_neg : ∀ ξ : ℝ, S ξ → S (-ξ))
    {f f' f'' f''' h h' h'' h''' : ℝ → ℝ}
    {P₀ P₂ P₄ Q₀ Q₂ Q₄ σ₁ σ₂ α a b c d g σ_r : ℝ}
    (hf1 : ∀ ξ : ℝ, S ξ → HasDerivAt f (f' ξ) ξ)
    (hf2 : ∀ ξ : ℝ, S ξ → HasDerivAt f' (f'' ξ) ξ)
    (hf3 : ∀ ξ : ℝ, S ξ → HasDerivAt f'' (f''' ξ) ξ)
    (hh1 : ∀ η : ℝ, HasDerivAt h (h' η) η) (hh2 : ∀ η : ℝ, HasDerivAt h' (h'' η) η)
    (hh3 : ∀ η : ℝ, HasDerivAt h'' (h''' η) η)
    (hf_sq : ∀ ξ : ℝ, S ξ → f' ξ ^ 2 = P₀ + P₂ * f ξ ^ 2 + P₄ * f ξ ^ 4)
    (hf_d2 : ∀ ξ : ℝ, S ξ → f'' ξ = P₂ * f ξ + 2 * P₄ * f ξ ^ 3)
    (hf_d3 : ∀ ξ : ℝ, S ξ → f''' ξ = f' ξ * (P₂ + 6 * P₄ * f ξ ^ 2))
    (hh_sq : ∀ η : ℝ, h' η ^ 2 = Q₀ + Q₂ * h η ^ 2 + Q₄ * h η ^ 4)
    (hh_d2 : ∀ η : ℝ, h'' η = Q₂ * h η + 2 * Q₄ * h η ^ 3)
    (hh_d3 : ∀ η : ℝ, h''' η = h' η * (Q₂ + 6 * Q₄ * h η ^ 2))
    (hf_par : ∀ ξ : ℝ, f (-ξ) = σ₁ * f ξ) (hh_par : ∀ η : ℝ, h (-η) = σ₂ * h η)
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) (hσg : g * (-(σ₁ * σ₂)) = σ_r)
    (hb : b = -a * (a ^ 2 * P₂ + 3 * c ^ 2 * Q₂))
    (hd : d = -c * (3 * a ^ 2 * P₂ + c ^ 2 * Q₂))
    {lo hi : ℝ} (hS_iv : ∀ x ∈ Ioo lo hi, S (a * x))
    (hpde : ∀ x ∈ Ioo lo hi,
      let u := fun y τ ↦ -2 * deriv (fun z ↦ Real.arctan (α * f (a * z + b * τ) *
        h (c * z + d * τ))) y
      deriv (fun τ ↦ u x τ) 0 + deriv (deriv (deriv (fun z ↦ u z 0))) x +
        6 * g * u x 0 * u (-x) (-0) * deriv (fun z ↦ u z 0) x = 0) :
    ∀ x ∈ Ioo lo hi,
      let W : ℝ → ℝ := fun y ↦ α * f (a * y) * h (c * y)
      let Wx : ℝ → ℝ := fun y ↦ α * (a * f' (a * y) * h (c * y) + c * f (a * y) * h' (c * y))
      let Wt0 : ℝ → ℝ := fun y ↦ α * (b * f' (a * y) * h (c * y) + d * f (a * y) * h' (c * y))
      let Wxx : ℝ → ℝ := fun y ↦ α * (a ^ 2 * f'' (a * y) * h (c * y) +
        2 * a * c * f' (a * y) * h' (c * y) + c ^ 2 * f (a * y) * h'' (c * y))
      let Wxxx : ℝ → ℝ := fun y ↦ α * (a ^ 3 * f''' (a * y) * h (c * y) +
        3 * a ^ 2 * c * f'' (a * y) * h' (c * y) + 3 * a * c ^ 2 * f' (a * y) * h'' (c * y) +
        c ^ 3 * f (a * y) * h''' (c * y))
      let Φ₁ : ℝ → ℝ := fun y ↦ Wx y / (1 + W y ^ 2)
      let Φ₃ : ℝ → ℝ := fun y ↦ (Wxxx y * (1 + W y ^ 2) ^ 2 -
        6 * W y * Wx y * Wxx y * (1 + W y ^ 2) - 2 * Wx y ^ 3 * (1 - 3 * W y ^ 2)) /
        (1 + W y ^ 2) ^ 3
      let R : ℝ → ℝ := fun y ↦ Wt0 y / (1 + W y ^ 2) + Φ₃ y + 8 * σ_r * Φ₁ y ^ 3
      let R_alg : ℝ → ℝ := fun y ↦
        (6 * α * (a * f' (a * y) * h (c * y) ^ 3 + c * f (a * y) * h' (c * y) * h (c * y) ^ 2) *
          (α ^ 2 * a ^ 2 * P₀ + c ^ 2 * Q₄) +
         6 * α * (c * f (a * y) ^ 3 * h' (c * y) + a * f' (a * y) * h (c * y) * f (a * y) ^ 2) *
          (α ^ 2 * c ^ 2 * Q₀ + a ^ 2 * P₄)) / (1 + W y ^ 2) ^ 2
      HasDerivAt R 0 x ∧ R x = R_alg x + 8 * (σ_r - 1) * Φ₁ x ^ 3 := by
  intro x hx
  have hS : S (a * x) := hS_iv x hx
  set W : ℝ → ℝ → ℝ := fun y τ ↦ α * f (a * y + b * τ) * h (c * y + d * τ)
  set Wx : ℝ → ℝ → ℝ := fun y τ ↦
    α * (a * f' (a * y + b * τ) * h (c * y + d * τ) +
      c * f (a * y + b * τ) * h' (c * y + d * τ))
  set Wt : ℝ → ℝ → ℝ := fun y τ ↦
    α * (b * f' (a * y + b * τ) * h (c * y + d * τ) +
      d * f (a * y + b * τ) * h' (c * y + d * τ))
  set Wxx : ℝ → ℝ → ℝ := fun y τ ↦
    α * (a ^ 2 * f'' (a * y + b * τ) * h (c * y + d * τ) +
      2 * a * c * f' (a * y + b * τ) * h' (c * y + d * τ) +
      c ^ 2 * f (a * y + b * τ) * h'' (c * y + d * τ))
  set Wxt : ℝ → ℝ → ℝ := fun y τ ↦
    α * (a * b * f'' (a * y + b * τ) * h (c * y + d * τ) +
      (a * d + b * c) * f' (a * y + b * τ) * h' (c * y + d * τ) +
      c * d * f (a * y + b * τ) * h'' (c * y + d * τ))
  set Wxxx : ℝ → ℝ → ℝ := fun y τ ↦
    α * (a ^ 3 * f''' (a * y + b * τ) * h (c * y + d * τ) +
      3 * a ^ 2 * c * f'' (a * y + b * τ) * h' (c * y + d * τ) +
      3 * a * c ^ 2 * f' (a * y + b * τ) * h'' (c * y + d * τ) +
      c ^ 3 * f (a * y + b * τ) * h''' (c * y + d * τ))
  have hxl1 : ∀ y τ, HasDerivAt (fun z ↦ a * z + b * τ) a y := fun y τ ↦ by
    simpa using ((hasDerivAt_id' y).const_mul a).add_const (b * τ)
  have hxl2 : ∀ y τ, HasDerivAt (fun z ↦ c * z + d * τ) c y := fun y τ ↦ by
    simpa using ((hasDerivAt_id' y).const_mul c).add_const (d * τ)
  have htl1 : ∀ y τ, HasDerivAt (fun s ↦ a * y + b * s) b τ := fun y τ ↦ by
    simpa using ((hasDerivAt_id' τ).const_mul b).const_add (a * y)
  have htl2 : ∀ y τ, HasDerivAt (fun s ↦ c * y + d * s) d τ := fun y τ ↦ by
    simpa using ((hasDerivAt_id' τ).const_mul d).const_add (c * y)
  have hWx_at : ∀ y τ, S (a * y + b * τ) → HasDerivAt (fun z ↦ W z τ) (Wx y τ) y :=
    fun y τ hyτ ↦ by
      convert (((hf1 _ hyτ).comp y (hxl1 y τ)).const_mul α).fun_mul
        ((hh1 _).comp y (hxl2 y τ)) using 1
      exacts [rfl, by dsimp only [Function.comp_def, Wx]; ring]
  have hWt_at : ∀ y τ, S (a * y + b * τ) → HasDerivAt (fun s ↦ W y s) (Wt y τ) τ :=
    fun y τ hyτ ↦ by
      convert (((hf1 _ hyτ).comp τ (htl1 y τ)).const_mul α).fun_mul
        ((hh1 _).comp τ (htl2 y τ)) using 1
      exacts [rfl, by dsimp only [Function.comp_def, Wt]; ring]
  have hWxx_at : ∀ y τ, S (a * y + b * τ) → HasDerivAt (fun z ↦ Wx z τ) (Wxx y τ) y :=
    fun y τ hyτ ↦ by
      convert ((((hf2 _ hyτ).comp y (hxl1 y τ)).const_mul a).fun_mul
        ((hh1 _).comp y (hxl2 y τ)) |>.fun_add
        ((((hf1 _ hyτ).comp y (hxl1 y τ)).const_mul c).fun_mul
        ((hh2 _).comp y (hxl2 y τ)))).const_mul α using 1
      exacts [rfl, by dsimp only [Function.comp_def, Wxx]; ring]
  have hWxt_t : HasDerivAt (fun s ↦ Wx x s) (Wxt x 0) 0 := by
    have hS0 : S (a * x + b * 0) := by simpa using hS
    convert ((((hf2 _ hS0).comp 0 (htl1 x 0)).const_mul a).fun_mul
      ((hh1 _).comp 0 (htl2 x 0)) |>.fun_add
      ((((hf1 _ hS0).comp 0 (htl1 x 0)).const_mul c).fun_mul
      ((hh2 _).comp 0 (htl2 x 0)))).const_mul α using 1
    exacts [rfl, by dsimp only [Function.comp_def, Wxt]; ring]
  have hWxt_x : HasDerivAt (fun y ↦ Wt y 0) (Wxt x 0) x := by
    have hS0 : S (a * x + b * 0) := by simpa using hS
    convert ((((hf2 _ hS0).comp x (hxl1 x 0)).const_mul b).fun_mul
      ((hh1 _).comp x (hxl2 x 0)) |>.fun_add
      ((((hf1 _ hS0).comp x (hxl1 x 0)).const_mul d).fun_mul
      ((hh2 _).comp x (hxl2 x 0)))).const_mul α using 1
    exacts [rfl, by dsimp only [Function.comp_def, Wxt]; ring]
  have hWxxx_at : ∀ y τ, S (a * y + b * τ) → HasDerivAt (fun z ↦ Wxx z τ) (Wxxx y τ) y :=
    fun y τ hyτ ↦ by
      convert (((((hf3 _ hyτ).comp y (hxl1 y τ)).const_mul (a ^ 2)).fun_mul
        ((hh1 _).comp y (hxl2 y τ)) |>.fun_add
        ((((hf2 _ hyτ).comp y (hxl1 y τ)).const_mul (2 * a * c)).fun_mul
        ((hh2 _).comp y (hxl2 y τ)))).fun_add
        ((((hf1 _ hyτ).comp y (hxl1 y τ)).const_mul (c ^ 2)).fun_mul
        ((hh3 _).comp y (hxl2 y τ)))).const_mul α using 1
      exacts [rfl, by dsimp only [Function.comp_def, Wxxx]; ring]
  have hatan_x : ∀ y τ, S (a * y + b * τ) →
      HasDerivAt (fun z ↦ Real.arctan (α * f (a * z + b * τ) * h (c * z + d * τ)))
        (Wx y τ / (1 + W y τ ^ 2)) y := fun y τ hyτ ↦ by
    convert (hWx_at y τ hyτ).arctan using 1; dsimp only [W]; ring
  set Φ₁ : ℝ → ℝ := fun y ↦ Wx y 0 / (1 + W y 0 ^ 2)
  set Φ₂ : ℝ → ℝ := fun y ↦
    (Wxx y 0 * (1 + W y 0 ^ 2) - 2 * W y 0 * Wx y 0 ^ 2) / (1 + W y 0 ^ 2) ^ 2
  set Φ₃ : ℝ → ℝ := fun y ↦
    (Wxxx y 0 * (1 + W y 0 ^ 2) ^ 2 - 6 * W y 0 * Wx y 0 * Wxx y 0 * (1 + W y 0 ^ 2) -
      2 * Wx y 0 ^ 3 * (1 - 3 * W y 0 ^ 2)) / (1 + W y 0 ^ 2) ^ 3
  have hD_ne : ∀ y τ, 1 + W y τ ^ 2 ≠ 0 := fun y τ ↦ by positivity
  have hΦ₁_at : ∀ y, S (a * y) → HasDerivAt Φ₁ (Φ₂ y) y := fun y hy ↦ by
    have hy0 : S (a * y + b * 0) := by simpa using hy
    have hden : HasDerivAt (fun z ↦ 1 + W z 0 ^ 2) (2 * W y 0 * Wx y 0) y := by
      convert (((hWx_at y 0 hy0).pow 2).const_add 1) using 1; ring
    convert (hWxx_at y 0 hy0).div hden (hD_ne y 0) using 1; dsimp only [Φ₂]; field_simp [hD_ne y 0]
  have hΦ₂_at : ∀ y, S (a * y) → HasDerivAt Φ₂ (Φ₃ y) y := fun y hy ↦ by
    have hy0 : S (a * y + b * 0) := by simpa using hy
    have hW1 := hWx_at y 0 hy0
    have hD1 : HasDerivAt (fun z ↦ 1 + W z 0 ^ 2) (2 * W y 0 * Wx y 0) y := by
      convert ((hW1.pow 2).const_add 1) using 1; ring
    have hnum : HasDerivAt (fun z ↦ Wxx z 0 * (1 + W z 0 ^ 2) - 2 * W z 0 * Wx z 0 ^ 2)
        (Wxxx y 0 * (1 + W y 0 ^ 2) + Wxx y 0 * (2 * W y 0 * Wx y 0) -
          (2 * Wx y 0 * Wx y 0 ^ 2 + 2 * W y 0 * (2 * Wx y 0 * Wxx y 0))) y := by
      convert ((hWxxx_at y 0 hy0).mul hD1).sub ((hW1.const_mul 2).mul ((hWxx_at y 0 hy0).pow 2))
        using 1
      simp only [Pi.pow_apply]; ring
    convert hnum.div (hD1.pow 2) (pow_ne_zero 2 (hD_ne y 0)) using 1
    dsimp only [Φ₃]; simp only [Pi.pow_apply]; field_simp [hD_ne y 0]; ring
  have hSx_ev : ∀ z, S (a * z) → ∀ᶠ y in 𝓝 z, S (a * y) := fun z hz ↦
    (continuous_const.mul continuous_id).continuousAt.eventually (hS_open _ hz)
  have hSt_ev : ∀ᶠ s in 𝓝 (0 : ℝ), S (a * x + b * s) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually
      (hS_open _ (by simpa using hS))
  let u := fun y τ ↦ -2 * deriv (fun z ↦ Real.arctan (α * f (a * z + b * τ) *
    h (c * z + d * τ))) y
  have hu_t : deriv (fun τ ↦ u x τ) 0 =
      -2 * ((Wxt x 0 * (1 + W x 0 ^ 2) - 2 * W x 0 * Wx x 0 * Wt x 0) / (1 + W x 0 ^ 2) ^ 2) := by
    have hev : (fun τ ↦ u x τ) =ᶠ[𝓝 (0 : ℝ)] fun τ ↦ -2 * (Wx x τ / (1 + W x τ ^ 2)) := by
      filter_upwards [hSt_ev] with τ hτ; dsimp only [u]; rw [(hatan_x x τ hτ).deriv]
    rw [hev.deriv_eq]
    have hD1 : HasDerivAt (fun s ↦ 1 + W x s ^ 2) (2 * W x 0 * Wt x 0) 0 := by
      convert (((hWt_at x 0 (by simpa using hS)).pow 2).const_add 1) using 1; ring
    convert ((hWxt_t.div hD1 (hD_ne x 0)).const_mul (-2)).deriv using 1; field_simp [hD_ne x 0]
  have hu_x : deriv (fun z ↦ u z 0) x = -2 * Φ₂ x := by
    have hev : (fun z ↦ u z 0) =ᶠ[𝓝 x] fun z ↦ -2 * Φ₁ z := by
      filter_upwards [hSx_ev x hS] with z hz
      dsimp only [u, Φ₁]; rw [(hatan_x z 0 (by simpa using hz)).deriv]
    rw [hev.deriv_eq, ((hΦ₁_at x hS).const_mul (-2)).deriv]
  have hΦ₃_diff : DifferentiableAt ℝ Φ₃ x := by
    have hS0 : S (a * x + b * 0) := by simpa using hS
    have hW1 := (hWx_at x 0 hS0).differentiableAt
    have hW2 := (hWxx_at x 0 hS0).differentiableAt
    have hW3 := (hWxxx_at x 0 hS0).differentiableAt
    have hl1 : DifferentiableAt ℝ (fun y ↦ a * y) x := differentiableAt_id.const_mul a
    have hl2 : DifferentiableAt ℝ (fun y ↦ c * y) x := differentiableAt_id.const_mul c
    have hf0 := (hf1 _ hS).differentiableAt.comp x hl1
    have hf1_d := (hf2 _ hS).differentiableAt.comp x hl1
    have hh0 := (hh1 _).differentiableAt.comp x hl2
    have hh1_d := (hh2 _).differentiableAt.comp x hl2
    have hh2_d := (hh3 _).differentiableAt.comp x hl2
    have hh3_d : DifferentiableAt ℝ (fun y ↦ h''' (c * y)) x :=
      (hh1_d.fun_mul ((differentiableAt_const Q₂).fun_add
        ((hh0.fun_pow 2).const_mul (6 * Q₄)))).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ hh_d3 _)
    have hf3_d : DifferentiableAt ℝ (fun y ↦ f''' (a * y)) x :=
      (hf1_d.fun_mul ((differentiableAt_const P₂).fun_add
        ((hf0.fun_pow 2).const_mul (6 * P₄)))).congr_of_eventuallyEq
        (by filter_upwards [hSx_ev x hS] with y hy; exact hf_d3 _ hy)
    have hf2_d : DifferentiableAt ℝ (fun y ↦ f'' (a * y)) x :=
      ((hf0.const_mul P₂).fun_add ((hf0.fun_pow 3).const_mul (2 * P₄))).congr_of_eventuallyEq
        (by filter_upwards [hSx_ev x hS] with y hy; exact hf_d2 _ hy)
    have hW4_eq : (fun y ↦ Wxxx y 0) = fun y ↦
        α * (a ^ 3 * f''' (a * y) * h (c * y) +
          3 * a ^ 2 * c * f'' (a * y) * h' (c * y) +
          3 * a * c ^ 2 * f' (a * y) * h'' (c * y) +
          c ^ 3 * f (a * y) * h''' (c * y)) := by ext y; simp [Wxxx]
    have hW4 : DifferentiableAt ℝ (fun y ↦ Wxxx y 0) x := by
      rw [hW4_eq]
      exact (((((hf3_d.const_mul (a ^ 3)).fun_mul hh0).fun_add
        ((hf2_d.const_mul (3 * a ^ 2 * c)).fun_mul hh1_d)).fun_add
        ((hf1_d.const_mul (3 * a * c ^ 2)).fun_mul hh2_d)).fun_add
        ((hf0.const_mul (c ^ 3)).fun_mul hh3_d)).const_mul α
    have hden_d : DifferentiableAt ℝ (fun y ↦ 1 + W y 0 ^ 2) x :=
      (differentiableAt_const (1 : ℝ)).fun_add (hW1.fun_pow 2)
    exact (((hW4.fun_mul (hden_d.fun_pow 2)).fun_sub
        (((((differentiableAt_const (6 : ℝ)).fun_mul hW1).fun_mul hW2).fun_mul hW3).fun_mul
          hden_d)).fun_sub
        (((differentiableAt_const (2 : ℝ)).fun_mul (hW2.fun_pow 3)).fun_mul
          ((differentiableAt_const (1 : ℝ)).fun_sub ((hW1.fun_pow 2).const_mul 3)))).div
      (hden_d.fun_pow 3) (pow_ne_zero 3 (hD_ne x 0))
  have hu_xxx : deriv (deriv (deriv (fun z ↦ u z 0))) x = -2 * deriv Φ₃ x := by
    have hev1 : deriv (fun z ↦ u z 0) =ᶠ[𝓝 x] fun z ↦ -2 * Φ₂ z := by
      filter_upwards [hSx_ev x hS] with z hz
      have hev0 : (fun y ↦ u y 0) =ᶠ[𝓝 z] fun y ↦ -2 * Φ₁ y := by
        filter_upwards [hSx_ev z hz] with y hy
        dsimp only [u, Φ₁]; rw [(hatan_x y 0 (by simpa using hy)).deriv]
      rw [hev0.deriv_eq, ((hΦ₁_at z hz).const_mul (-2)).deriv]
    have hev2 : deriv (deriv (fun z ↦ u z 0)) =ᶠ[𝓝 x] fun z ↦ -2 * Φ₃ z := by
      filter_upwards [hSx_ev x hS, hev1.eventuallyEq_nhds] with z hz h1z
      rw [h1z.deriv_eq, ((hΦ₂_at z hz).const_mul (-2)).deriv]
    rw [hev2.deriv_eq, deriv_const_mul (-2) hΦ₃_diff]
  have hu_here : u x 0 = -2 * Φ₁ x := by
    dsimp only [u, Φ₁]; rw [(hatan_x x 0 (by simpa using hS)).deriv]
  have hu_neg : u (-x) (-0) = -(σ₁ * σ₂) * u x 0 := by
    have hSneg : S (a * -x + b * -0) := by
      rw [show a * -x + b * -0 = -(a * x) by ring]; exact hS_neg _ hS
    have hu_there : u (-x) (-0) = -2 * (Wx (-x) (-0) / (1 + W (-x) (-0) ^ 2)) := by
      dsimp only [u]; rw [(hatan_x (-x) (-0) hSneg).deriv]
    have hf'_neg : f' (-(a * x)) = -σ₁ * f' (a * x) := by
      have hd_lhs : HasDerivAt (fun ξ ↦ f (-ξ)) (-f' (-(a * x))) (a * x) :=
        ((hf1 _ (hS_neg _ hS)).comp (a * x) (hasDerivAt_neg _)).congr_deriv (by ring)
      rw [show (fun ξ ↦ f (-ξ)) = fun ξ ↦ σ₁ * f ξ from funext hf_par] at hd_lhs
      linarith [hd_lhs.unique ((hf1 _ hS).const_mul σ₁)]
    have hh'_neg : h' (-(c * x)) = -σ₂ * h' (c * x) := by
      have hd_lhs : HasDerivAt (fun η ↦ h (-η)) (-h' (-(c * x))) (c * x) :=
        ((hh1 _).comp (c * x) (hasDerivAt_neg _)).congr_deriv (by ring)
      rw [show (fun η ↦ h (-η)) = fun η ↦ σ₂ * h η from funext hh_par] at hd_lhs
      linarith [hd_lhs.unique ((hh1 _).const_mul σ₂)]
    have hW_neg : W (-x) (-0) = (σ₁ * σ₂) * W x 0 := by
      dsimp only [W]; simp only [neg_zero, mul_zero, add_zero]
      rw [show a * -x = -(a * x) by ring, show c * -x = -(c * x) by ring, hf_par, hh_par]; ring
    have hWx_neg : Wx (-x) (-0) = -(σ₁ * σ₂) * Wx x 0 := by
      dsimp only [Wx]; simp only [neg_zero, mul_zero, add_zero]
      rw [show a * -x = -(a * x) by ring, show c * -x = -(c * x) by ring, hf_par, hh_par,
        hf'_neg, hh'_neg]; ring
    have hsq : ((σ₁ * σ₂) * W x 0) ^ 2 = W x 0 ^ 2 := by rw [mul_pow, mul_pow, hσ₁, hσ₂]; ring
    rw [hu_here, hu_there, hW_neg, hWx_neg, hsq]; ring
  have hD1 : HasDerivAt (fun y ↦ 1 + W y 0 ^ 2) (2 * W x 0 * Wx x 0) x := by
    convert (((hWx_at x 0 (by simpa using hS)).pow 2).const_add 1) using 1; ring
  have ht_term : HasDerivAt (fun y ↦ Wt y 0 / (1 + W y 0 ^ 2))
      ((Wxt x 0 * (1 + W x 0 ^ 2) - 2 * W x 0 * Wx x 0 * Wt x 0) / (1 + W x 0 ^ 2) ^ 2) x := by
    convert hWxt_x.div hD1 (hD_ne x 0) using 1; field_simp [hD_ne x 0]
  have hc_term : HasDerivAt (fun y ↦ 8 * σ_r * Φ₁ y ^ 3) (24 * σ_r * Φ₁ x ^ 2 * Φ₂ x) x := by
    convert (((hΦ₁_at x hS).pow 3).const_mul (8 * σ_r)) using 1; ring
  have hderiv_R : HasDerivAt (fun y ↦ Wt y 0 / (1 + W y 0 ^ 2) + Φ₃ y + 8 * σ_r * Φ₁ y ^ 3)
      ((Wxt x 0 * (1 + W x 0 ^ 2) - 2 * W x 0 * Wx x 0 * Wt x 0) / (1 + W x 0 ^ 2) ^ 2 +
        deriv Φ₃ x + 24 * σ_r * Φ₁ x ^ 2 * Φ₂ x) x :=
    (ht_term.add hΦ₃_diff.hasDerivAt).add hc_term
  have hres0 := hpde x hx
  change deriv (fun τ ↦ u x τ) 0 + deriv (deriv (deriv (fun z ↦ u z 0))) x +
    6 * g * u x 0 * u (-x) (-0) * deriv (fun z ↦ u z 0) x = 0 at hres0
  rw [hu_t, hu_xxx, hu_x, hu_neg, hu_here] at hres0
  have hzero : (Wxt x 0 * (1 + W x 0 ^ 2) - 2 * W x 0 * Wx x 0 * Wt x 0) /
      (1 + W x 0 ^ 2) ^ 2 + deriv Φ₃ x + 24 * σ_r * Φ₁ x ^ 2 * Φ₂ x = 0 := by
    have hcalc : -2 * ((Wxt x 0 * (1 + W x 0 ^ 2) - 2 * W x 0 * Wx x 0 * Wt x 0) /
        (1 + W x 0 ^ 2) ^ 2 + deriv Φ₃ x + 24 * σ_r * Φ₁ x ^ 2 * Φ₂ x) = 0 := by
      rw [← hσg]; linear_combination hres0
    linarith
  rw [hzero] at hderiv_R
  refine ⟨by simpa [W, Wx, Wt, Wxx, Wxxx, Φ₁, Φ₃] using hderiv_R, ?_⟩
  dsimp only
  have hD_pos : 1 + (α * f (a * x) * h (c * x)) ^ 2 ≠ 0 := by positivity
  have hfsq3 : f' (a * x) ^ 3 = f' (a * x) * (P₀ + P₂ * f (a * x) ^ 2 + P₄ * f (a * x) ^ 4) := by
    rw [show f' (a * x) ^ 3 = f' (a * x) * f' (a * x) ^ 2 by ring, hf_sq (a * x) hS]
  have hhsq3 : h' (c * x) ^ 3 = h' (c * x) * (Q₀ + Q₂ * h (c * x) ^ 2 + Q₄ * h (c * x) ^ 4) := by
    rw [show h' (c * x) ^ 3 = h' (c * x) * h' (c * x) ^ 2 by ring, hh_sq (c * x)]
  rw [hf_d2 (a * x) hS, hf_d3 (a * x) hS, hh_d2 (c * x), hh_d3 (c * x), hb, hd]
  field_simp [hD_pos]
  ring_nf
  simp only [hf_sq (a * x) hS, hh_sq (c * x), hfsq3, hhsq3]
  ring

private lemma solXIV_poly_pos {h sc : ℝ} (hh_lo : 1 / 4 ≤ h) (hh_hi : h ≤ 1)
    (hsc_lo : -1 / 2 ≤ sc) (hsc_hi : sc ≤ 1 / 2) :
    0 < 6 * (101 * h ^ 3 + (-2) * 10 * (-(15 / 16) * sc) * h ^ 2) * (2 * 1 ^ 2 * 1 + 4 * (-1)) +
      6 * ((-2) * 10 ^ 3 * (-(15 / 16) * sc) + 1 * 101 * h * 10 ^ 2) *
        (2 * 4 * -(1 - 15 / 16) + 1) := by
  have hh2_le : h ^ 2 ≤ 1 := by nlinarith
  have hh3_le : h ^ 3 ≤ 1 := by nlinarith
  nlinarith

/-- Counterexample to Eq. `(4.33)` (Appendix B, Solution XIV): (1) for `a = 1, c = 1`, no real `α`
satisfies printed `α² = -c / a`; (2) for `a = 1, c = -2, k₁ = 0, k₂ = √15/4, g = 1, α = √2,
b = -59/4, d = 41/2`, the printed solution fails the pointwise nonlocal mKdV equation on
`(-π/2, π/2)` at `t = 0`. -/
theorem erratum_appB_sol_XIV_coupling_counterexample :
    (¬ ∃ α : ℝ, α ^ 2 = -(1 : ℝ) / 1) ∧
      ¬ (∀ x ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
        let u := fun y τ ↦ -2 * deriv (fun z ↦ Real.arctan (√2 *
          (jacobiSn 0 (1 * z + (-59 / 4) * τ) / jacobiCn 0 (1 * z + (-59 / 4) * τ)) *
          jacobiDn (√15 / 4) (-2 * z + (41 / 2) * τ))) y
        deriv (fun τ ↦ u x τ) 0 + deriv (deriv (deriv (fun z ↦ u z 0))) x +
          6 * 1 * u x 0 * u (-x) (-0) * deriv (fun z ↦ u z 0) x = 0) := by
  refine ⟨fun ⟨α, hα⟩ ↦ by nlinarith [sq_nonneg α], fun hpde ↦ ?_⟩
  let k₂ : ℝ := √15 / 4
  have hk₂ : k₂ ^ 2 < 1 := by dsimp [k₂]; rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  have hk₁ : (0 : ℝ) ^ 2 < 1 := by norm_num
  have hS_iv : ∀ x ∈ Ioo (-Real.pi / 2) (Real.pi / 2), jacobiCn 0 (1 * x) ≠ 0 := fun x hx ↦ by
    rw [one_mul, jacobiCn_zero_modulus]
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩).ne'
  have hSn_zero : ∀ ξ : ℝ, jacobiSn 0 ξ / jacobiCn 0 ξ = Real.tan ξ := fun ξ ↦ by
    rw [jacobiSn_zero_modulus, jacobiCn_zero_modulus, Real.tan_eq_sin_div_cos]
  have hf1 : ∀ ξ : ℝ, jacobiCn 0 ξ ≠ 0 →
      HasDerivAt (fun y ↦ jacobiSn 0 y / jacobiCn 0 y) (jacobiDn 0 ξ / jacobiCn 0 ξ ^ 2) ξ :=
    fun ξ hξ ↦ by
      convert (hasDerivAt_jacobiSn hk₁ ξ).div (hasDerivAt_jacobiCn hk₁ ξ) hξ using 1
      simp only [jacobiDn_zero_modulus, Pi.one_apply]
      field_simp [hξ]
      linear_combination -(jacobiSn_sq_add_jacobiCn_sq 0 ξ)
  have hf2 : ∀ ξ : ℝ, jacobiCn 0 ξ ≠ 0 →
      HasDerivAt (fun y ↦ jacobiDn 0 y / jacobiCn 0 y ^ 2)
        (2 * (jacobiSn 0 ξ / jacobiCn 0 ξ) + 2 * 1 * (jacobiSn 0 ξ / jacobiCn 0 ξ) ^ 3) ξ :=
    fun ξ hξ ↦ by
      have hden : HasDerivAt (fun y ↦ jacobiCn 0 y ^ 2)
          (-2 * jacobiSn 0 ξ * jacobiCn 0 ξ * jacobiDn 0 ξ) ξ := by
        convert (hasDerivAt_jacobiCn hk₁ ξ).pow 2 using 1; ring
      convert (hasDerivAt_jacobiDn hk₁ ξ).div hden (pow_ne_zero 2 hξ) using 1
      field_simp [hξ]
      have hs := jacobiSn_sq_add_jacobiCn_sq 0 ξ
      simp only [jacobiDn_zero_modulus, Pi.one_apply] at *
      linear_combination (2 * jacobiSn 0 ξ) * hs
  have hf3 : ∀ ξ : ℝ, jacobiCn 0 ξ ≠ 0 →
      HasDerivAt (fun y ↦ 2 * (jacobiSn 0 y / jacobiCn 0 y) +
          2 * 1 * (jacobiSn 0 y / jacobiCn 0 y) ^ 3)
        ((jacobiDn 0 ξ / jacobiCn 0 ξ ^ 2) *
          (2 + 6 * 1 * (jacobiSn 0 ξ / jacobiCn 0 ξ) ^ 2)) ξ :=
    fun ξ hξ ↦ by
      convert ((hf1 ξ hξ).const_mul 2).add (((hf1 ξ hξ).pow 3).const_mul (2 * 1)) using 1; ring
  have hh1 := hasDerivAt_jacobiDn hk₂
  have hh2 : ∀ η : ℝ, HasDerivAt (fun y ↦ -k₂ ^ 2 * jacobiSn k₂ y * jacobiCn k₂ y)
      ((2 - k₂ ^ 2) * jacobiDn k₂ η - 2 * jacobiDn k₂ η ^ 3) η := fun η ↦ by
    convert (((hasDerivAt_jacobiSn hk₂ η).const_mul (-k₂ ^ 2)).mul (hasDerivAt_jacobiCn hk₂ η))
      using 1
    ring_nf; rw [show jacobiDn k₂ η ^ 3 = jacobiDn k₂ η * jacobiDn k₂ η ^ 2 by ring,
      jacobiDn_sq hk₂.le η, show jacobiSn k₂ η ^ 2 = 1 - jacobiCn k₂ η ^ 2 by
        linear_combination jacobiSn_sq_add_jacobiCn_sq k₂ η]; ring
  have hh3 : ∀ η : ℝ, HasDerivAt (fun y ↦ (2 - k₂ ^ 2) * jacobiDn k₂ y - 2 * jacobiDn k₂ y ^ 3)
      (-k₂ ^ 2 * jacobiSn k₂ η * jacobiCn k₂ η * ((2 - k₂ ^ 2) - 6 * jacobiDn k₂ η ^ 2)) η :=
    fun η ↦ by
      convert ((hasDerivAt_jacobiDn hk₂ η).const_mul (2 - k₂ ^ 2)).sub
        (((hasDerivAt_jacobiDn hk₂ η).pow 3).const_mul 2) using 1; ring
  have hh_sq : ∀ η : ℝ, (-k₂ ^ 2 * jacobiSn k₂ η * jacobiCn k₂ η) ^ 2 =
      -(1 - k₂ ^ 2) + (2 - k₂ ^ 2) * jacobiDn k₂ η ^ 2 - jacobiDn k₂ η ^ 4 := fun η ↦ by
    have hd := jacobiDn_sq hk₂.le η
    have hs := jacobiSn_sq_add_jacobiCn_sq k₂ η
    rw [mul_pow, mul_pow, show jacobiDn k₂ η ^ 4 = (jacobiDn k₂ η ^ 2) ^ 2 by ring, hd,
      show jacobiCn k₂ η ^ 2 = 1 - jacobiSn k₂ η ^ 2 by linear_combination hs]; ring
  have hmain := arctan_prod_t0_deriv_R
    (S := fun ξ ↦ jacobiCn 0 ξ ≠ 0)
    (fun ξ hξ ↦ (isOpen_ne.preimage (differentiable_jacobiCn hk₁).continuous).mem_nhds hξ)
    (fun ξ hξ ↦ by rwa [jacobiCn_neg])
    (P₀ := 1) (P₂ := 2) (P₄ := 1) (Q₀ := -(1 - k₂ ^ 2)) (Q₂ := 2 - k₂ ^ 2) (Q₄ := -1)
    (σ₁ := -1) (σ₂ := 1) (α := √2) (a := 1) (b := -59 / 4) (c := -2) (d := 41 / 2)
    (g := 1) (σ_r := 1) hf1 hf2 hf3 hh1 hh2 hh3
    (fun ξ hξ ↦ by
      field_simp [hξ]
      have hs := jacobiSn_sq_add_jacobiCn_sq 0 ξ
      simp only [jacobiDn_zero_modulus, Pi.one_apply]
      have hcn2 : jacobiCn 0 ξ ^ 2 = 1 - jacobiSn 0 ξ ^ 2 := by linear_combination hs
      rw [hcn2]; ring)
    (fun _ _ ↦ by ring) (fun _ _ ↦ by ring)
    (fun η ↦ by rw [hh_sq η]; ring) (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun ξ ↦ by simp [jacobiSn_neg, jacobiCn_neg, neg_div]) (fun η ↦ by simp [jacobiDn_neg])
    (by norm_num) (by norm_num) (by norm_num)
    (by dsimp [k₂]; rw [div_pow, sq_sqrt (by norm_num)]; norm_num)
    (by dsimp [k₂]; rw [div_pow, sq_sqrt (by norm_num)]; norm_num)
    hS_iv hpde
  have hy0 : (0 : ℝ) ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hy1 : Real.arctan 10 ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan 10], by linarith [Real.arctan_lt_pi_div_two 10]⟩
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun z hz ↦ (hmain z hz).1.differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hmain z hz).1.deriv) hy0 hy1
  have h0_eq := (hmain 0 hy0).2
  have h1_eq := (hmain (Real.arctan 10) hy1).2
  dsimp only at hconst h0_eq h1_eq
  rw [h0_eq, h1_eq] at hconst
  conv_lhs at hconst =>
    simp only [mul_zero, jacobiSn_zero, jacobiCn_zero, jacobiDn_zero,
      sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  conv_rhs at hconst =>
    rw [show (8 : ℝ) * (1 - 1) = 0 by norm_num, zero_mul, add_zero]
  have h_num1 : 0 < (6 * √2 * (1 * (jacobiDn 0 (1 * Real.arctan 10) /
      jacobiCn 0 (1 * Real.arctan 10) ^ 2) * jacobiDn k₂ (-2 * Real.arctan 10) ^ 3 +
      (-2) * (jacobiSn 0 (1 * Real.arctan 10) / jacobiCn 0 (1 * Real.arctan 10)) *
      (-k₂ ^ 2 * jacobiSn k₂ (-2 * Real.arctan 10) * jacobiCn k₂ (-2 * Real.arctan 10)) *
      jacobiDn k₂ (-2 * Real.arctan 10) ^ 2) * (√2 ^ 2 * 1 ^ 2 * 1 + (-2) ^ 2 * (-1)) +
      6 * √2 * ((-2) * (jacobiSn 0 (1 * Real.arctan 10) / jacobiCn 0 (1 * Real.arctan 10)) ^ 3 *
      (-k₂ ^ 2 * jacobiSn k₂ (-2 * Real.arctan 10) * jacobiCn k₂ (-2 * Real.arctan 10)) +
      1 * (jacobiDn 0 (1 * Real.arctan 10) / jacobiCn 0 (1 * Real.arctan 10) ^ 2) *
      jacobiDn k₂ (-2 * Real.arctan 10) *
      (jacobiSn 0 (1 * Real.arctan 10) / jacobiCn 0 (1 * Real.arctan 10)) ^ 2) *
      (√2 ^ 2 * (-2) ^ 2 * -(1 - k₂ ^ 2) + 1 ^ 2 * 1)) := by
    have hf_val : jacobiSn 0 (1 * Real.arctan 10) / jacobiCn 0 (1 * Real.arctan 10) = 10 := by
      rw [one_mul, hSn_zero, Real.tan_arctan]
    have hfp_val : jacobiDn 0 (1 * Real.arctan 10) / jacobiCn 0 (1 * Real.arctan 10) ^ 2 = 101 := by
      rw [one_mul, jacobiDn_zero_modulus, Pi.one_apply, jacobiCn_zero_modulus,
        Real.cos_arctan, div_pow, one_pow, one_div_div, sq_sqrt (by norm_num)]
      norm_num
    set h := jacobiDn k₂ (-2 * Real.arctan 10)
    set s := jacobiSn k₂ (-2 * Real.arctan 10)
    set c := jacobiCn k₂ (-2 * Real.arctan 10)
    have hk2_eq : k₂ ^ 2 = 15 / 16 := by dsimp [k₂]; rw [div_pow, sq_sqrt (by norm_num)]; norm_num
    have hh_lo : (1 / 4 : ℝ) ≤ h := by
      have hd := jacobiDn_sq hk₂.le (-2 * Real.arctan 10)
      have hs1 : s ^ 2 ≤ 1 := by
        have := jacobiSn_sq_add_jacobiCn_sq k₂ (-2 * Real.arctan 10); linarith [sq_nonneg c]
      have hsq : (1 / 4 : ℝ) ^ 2 ≤ h ^ 2 := by
        dsimp [h]; rw [hd, hk2_eq]; dsimp [s] at hs1; linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (jacobiDn_nonneg _ _) hsq
    have hh_hi : h ≤ 1 := jacobiDn_le_one _ _
    have hsc : -1 / 2 ≤ s * c ∧ s * c ≤ 1 / 2 := by
      have hs := jacobiSn_sq_add_jacobiCn_sq k₂ (-2 * Real.arctan 10)
      exact ⟨by nlinarith [sq_nonneg (s + c)], by nlinarith [sq_nonneg (s - c)]⟩
    have hs2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    have hs2_pos : 0 < √2 := sqrt_pos.mpr (by norm_num)
    rw [hf_val, hfp_val, hs2, hk2_eq]
    convert mul_pos (solXIV_poly_pos hh_lo hh_hi hsc.1 hsc.2) hs2_pos using 1
    ring
  have hneg : (-12 : ℝ) * √2 < 0 := by have : 0 < √2 := sqrt_pos.mpr (by norm_num); linarith
  have hden_pos : 0 < (1 + (√2 * (jacobiSn 0 (1 * Real.arctan 10) /
      jacobiCn 0 (1 * Real.arctan 10)) *
      jacobiDn k₂ (-2 * Real.arctan 10)) ^ 2) ^ 2 := by positivity
  have hR1_pos' := div_pos h_num1 hden_pos
  linarith

/-- Counterexample to Eqs. `(4.34)`–`(4.35)` (Appendix B, Solution XV): at `k₁ = k₂ = 1/2,
a = c = 1, g = 1, α = 1/2, b = d = 5`, printed `(4.34)` with `tan⁻¹` (`Real.arctan`) fails
`IsUncoupledNonlocalMKdV 1` at `(K(1/2), 0)` (whereas replacing `tan⁻¹` with `tanh⁻¹` =
`Real.artanh` satisfies `(4.4)` globally under `(4.35)` verbatim). -/
theorem erratum_appB_sol_XV_counterexample :
    ¬ IsUncoupledNonlocalMKdV 1
        (fun x t ↦ -(2 / √1) *
          deriv (fun y ↦ Real.arctan ((1 / 2) * jacobiSn (1 / 2) (1 * y + 5 * t) *
            jacobiSn (1 / 2) (1 * y + 5 * t))) x) := by
  intro hpde
  have hk : (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  have h1 : ∀ ξ : ℝ, HasDerivAt (jacobiSn (1 / 2))
      (jacobiCn (1 / 2) ξ * jacobiDn (1 / 2) ξ) ξ := hasDerivAt_jacobiSn hk
  have h2 : ∀ ξ : ℝ, HasDerivAt (fun y ↦ jacobiCn (1 / 2) y * jacobiDn (1 / 2) y)
      (-(1 + (1 / 2 : ℝ) ^ 2) * jacobiSn (1 / 2) ξ +
        2 * (1 / 2 : ℝ) ^ 2 * jacobiSn (1 / 2) ξ ^ 3) ξ := fun ξ ↦ by
    convert (hasDerivAt_jacobiCn hk ξ).mul (hasDerivAt_jacobiDn hk ξ) using 1
    ring_nf; rw [jacobiDn_sq hk.le ξ,
      show jacobiSn (1 / 2) ξ ^ 3 = jacobiSn (1 / 2) ξ * jacobiSn (1 / 2) ξ ^ 2 by ring,
      show jacobiSn (1 / 2) ξ ^ 2 = 1 - jacobiCn (1 / 2) ξ ^ 2 by
        linear_combination jacobiSn_sq_add_jacobiCn_sq (1 / 2) ξ]
    ring
  have h3 : ∀ ξ : ℝ, HasDerivAt
      (fun y ↦ -(1 + (1 / 2 : ℝ) ^ 2) * jacobiSn (1 / 2) y +
        2 * (1 / 2 : ℝ) ^ 2 * jacobiSn (1 / 2) y ^ 3)
      (jacobiCn (1 / 2) ξ * jacobiDn (1 / 2) ξ *
        (-(1 + (1 / 2 : ℝ) ^ 2) + 6 * (1 / 2 : ℝ) ^ 2 * jacobiSn (1 / 2) ξ ^ 2)) ξ :=
    fun ξ ↦ by
      convert ((h1 ξ).const_mul (-(1 + (1 / 2 : ℝ) ^ 2))).add
        (((h1 ξ).pow 3).const_mul (2 * (1 / 2 : ℝ) ^ 2)) using 1; ring
  have hsq : ∀ ξ : ℝ, (jacobiCn (1 / 2) ξ * jacobiDn (1 / 2) ξ) ^ 2 =
      1 - (1 + (1 / 2 : ℝ) ^ 2) * jacobiSn (1 / 2) ξ ^ 2 +
        (1 / 2 : ℝ) ^ 2 * jacobiSn (1 / 2) ξ ^ 4 := fun ξ ↦ by
    rw [mul_pow, show jacobiSn (1 / 2) ξ ^ 4 = (jacobiSn (1 / 2) ξ ^ 2) ^ 2 by ring,
      jacobiDn_sq hk.le ξ, show jacobiSn (1 / 2) ξ ^ 2 = 1 - jacobiCn (1 / 2) ξ ^ 2 by
        linear_combination jacobiSn_sq_add_jacobiCn_sq (1 / 2) ξ]; ring
  have h_iv : ∀ x ∈ Ioo (0 : ℝ) (legendreK (1 / 2) + 1),
      let u := fun y τ ↦ -2 * deriv (fun z ↦ Real.arctan ((1 / 2) *
        jacobiSn (1 / 2) (1 * z + 5 * τ) * jacobiSn (1 / 2) (1 * z + 5 * τ))) y
      deriv (fun τ ↦ u x τ) 0 + deriv (deriv (deriv (fun z ↦ u z 0))) x +
        6 * 1 * u x 0 * u (-x) (-0) * deriv (fun z ↦ u z 0) x = 0 := by
    intro x _; simpa using hpde.pde x 0
  have hmain := arctan_prod_t0_deriv_R (S := fun _ ↦ True)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ trivial) (fun _ _ ↦ trivial)
    (P₀ := 1) (P₂ := -(1 + (1 / 2 : ℝ) ^ 2)) (P₄ := (1 / 2 : ℝ) ^ 2)
    (Q₀ := 1) (Q₂ := -(1 + (1 / 2 : ℝ) ^ 2)) (Q₄ := (1 / 2 : ℝ) ^ 2)
    (σ₁ := -1) (σ₂ := -1) (α := 1 / 2) (a := 1) (b := 5) (c := 1) (d := 5)
    (g := 1) (σ_r := -1)
    (fun ξ _ ↦ h1 ξ) (fun ξ _ ↦ h2 ξ) (fun ξ _ ↦ h3 ξ) h1 h2 h3
    (fun ξ _ ↦ by rw [hsq ξ]; ring) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun η ↦ by rw [hsq η]; ring) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun ξ ↦ by simp [jacobiSn_neg]) (fun ξ ↦ by simp [jacobiSn_neg])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ ↦ trivial) h_iv
  have hK_pos : 0 < legendreK (1 / 2) := by
    have hsn := jacobiSn_legendreK hk
    by_contra hle; push Not at hle
    have : jacobiAm (1 / 2) (legendreK (1 / 2)) ≤ 0 := by
      calc jacobiAm (1 / 2) (legendreK (1 / 2)) ≤ jacobiAm (1 / 2) 0 :=
            (strictMono_jacobiAm (1 / 2)).monotone hle
        _ = 0 := jacobiAm_zero (1 / 2)
    have ham := jacobiAm_legendreK hk
    linarith [Real.pi_pos]
  have hK_mem : legendreK (1 / 2) ∈ Ioo (0 : ℝ) (legendreK (1 / 2) + 1) :=
    ⟨hK_pos, by linarith⟩
  have h0_alg : HasDerivAt
      (fun y ↦ 96 * jacobiSn (1 / 2) y ^ 3 * (jacobiCn (1 / 2) y * jacobiDn (1 / 2) y) /
        (jacobiSn (1 / 2) y ^ 4 + 4) ^ 2 -
        16 * (((1 / 2 : ℝ) * (1 * (jacobiCn (1 / 2) (1 * y) * jacobiDn (1 / 2) (1 * y)) *
          jacobiSn (1 / 2) (1 * y) + 1 * jacobiSn (1 / 2) (1 * y) *
          (jacobiCn (1 / 2) (1 * y) * jacobiDn (1 / 2) (1 * y))) /
          (1 + ((1 / 2 : ℝ) * jacobiSn (1 / 2) (1 * y) *
            jacobiSn (1 / 2) (1 * y)) ^ 2)) ^ 3))
      0 (legendreK (1 / 2)) := by
    refine (hmain (legendreK (1 / 2)) hK_mem).1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hK_mem] with y hy
    have hmy := (hmain y hy).2
    dsimp only at hmy ⊢
    rw [hmy]
    simp only [one_mul]
    have h4 : jacobiSn (1 / 2) y ^ 4 + 4 ≠ 0 := by positivity
    have h1' : 1 + ((1 / 2 : ℝ) * jacobiSn (1 / 2) y * jacobiSn (1 / 2) y) ^ 2 ≠ 0 := by
      positivity
    field_simp [h4, h1']
    ring
  set K := legendreK (1 / 2)
  have hsnK : jacobiSn (1 / 2) K = 1 := jacobiSn_legendreK hk
  have hcnK : jacobiCn (1 / 2) K = 0 := jacobiCn_legendreK hk
  have hdnK : jacobiDn (1 / 2) K = √(3 / 4 : ℝ) := by
    rw [jacobiDn_legendreK hk]; norm_num
  have hd_snK : HasDerivAt (jacobiSn (1 / 2)) 0 K := by
    convert h1 K using 1; rw [hcnK, zero_mul]
  have hd_sn'K : HasDerivAt (fun y ↦ jacobiCn (1 / 2) y * jacobiDn (1 / 2) y) (-3 / 4) K := by
    convert h2 K using 1; rw [hsnK]; norm_num
  have hd_term1 : HasDerivAt (fun y ↦ 96 * jacobiSn (1 / 2) y ^ 3 *
      (jacobiCn (1 / 2) y * jacobiDn (1 / 2) y) / (jacobiSn (1 / 2) y ^ 4 + 4) ^ 2)
      (-72 / 25) K := by
    have hnum : HasDerivAt (fun y ↦ 96 * jacobiSn (1 / 2) y ^ 3 *
        (jacobiCn (1 / 2) y * jacobiDn (1 / 2) y)) (96 * 1 * (-3 / 4)) K := by
      have h3' : HasDerivAt (fun y ↦ 96 * jacobiSn (1 / 2) y ^ 3) 0 K := by
        convert ((hd_snK.pow 3).const_mul 96) using 1; simp
      convert h3'.mul hd_sn'K using 1
      · rw [show jacobiSn (1 / 2) K = 1 from hsnK, one_pow]; ring
    have hden : HasDerivAt (fun y ↦ (jacobiSn (1 / 2) y ^ 4 + 4) ^ 2) 0 K := by
      have h4 : HasDerivAt (fun y ↦ jacobiSn (1 / 2) y ^ 4 + 4) 0 K := by
        convert ((hd_snK.pow 4).add_const 4) using 1; simp
      convert h4.pow 2 using 1; simp
    convert hnum.div hden (by rw [hsnK]; norm_num) using 1
    rw [hsnK, hcnK]; norm_num
  have hd_term2 : HasDerivAt (fun y ↦ 16 *
      (((1 / 2 : ℝ) * (1 * (jacobiCn (1 / 2) (1 * y) * jacobiDn (1 / 2) (1 * y)) *
        jacobiSn (1 / 2) (1 * y) + 1 * jacobiSn (1 / 2) (1 * y) *
        (jacobiCn (1 / 2) (1 * y) * jacobiDn (1 / 2) (1 * y))) /
        (1 + ((1 / 2 : ℝ) * jacobiSn (1 / 2) (1 * y) * jacobiSn (1 / 2) (1 * y)) ^ 2)) ^ 3))
      0 K := by
    have h0_eq' : (1 / 2 : ℝ) * (1 * (jacobiCn (1 / 2) (1 * K) *
        jacobiDn (1 / 2) (1 * K)) * jacobiSn (1 / 2) (1 * K) + 1 * jacobiSn (1 / 2) (1 * K) *
        (jacobiCn (1 / 2) (1 * K) * jacobiDn (1 / 2) (1 * K))) /
        (1 + ((1 / 2 : ℝ) * jacobiSn (1 / 2) (1 * K) * jacobiSn (1 / 2) (1 * K)) ^ 2) = 0 := by
      simp only [one_mul]; rw [hcnK]; norm_num
    have hΦ1_diff : DifferentiableAt ℝ (fun y ↦ ((1 / 2 : ℝ) * (1 * (jacobiCn (1 / 2) (1 * y) *
        jacobiDn (1 / 2) (1 * y)) * jacobiSn (1 / 2) (1 * y) + 1 * jacobiSn (1 / 2) (1 * y) *
        (jacobiCn (1 / 2) (1 * y) * jacobiDn (1 / 2) (1 * y))) /
        (1 + ((1 / 2 : ℝ) * jacobiSn (1 / 2) (1 * y) * jacobiSn (1 / 2) (1 * y)) ^ 2))) K := by
      simp only [one_mul]
      exact (((((differentiable_jacobiCn hk K).fun_mul
        (differentiable_jacobiDn hk K)).fun_mul (differentiable_jacobiSn hk K)).fun_add
        ((differentiable_jacobiSn hk K).fun_mul ((differentiable_jacobiCn hk K).fun_mul
        (differentiable_jacobiDn hk K)))).const_mul (1 / 2)).fun_div
        ((differentiableAt_const 1).fun_add ((((differentiable_jacobiSn hk K).const_mul
        (1 / 2)).fun_mul (differentiable_jacobiSn hk K)).fun_pow 2)) (by positivity)
    have hp := (hΦ1_diff.hasDerivAt.fun_pow 3).const_mul 16
    convert hp using 1
    rw [h0_eq']
    norm_num
  have hdiff := (hd_term1.sub hd_term2).unique h0_alg
  norm_num at hdiff

/-- Counterexample to Eq. `(4.38)` (Appendix B, Solution XVI): at `k₁ = k₂ = 1/2, a = c = 1,
g = -1, α = 1/3, b = d = 2`, printed `(4.38)` fails `IsUncoupledNonlocalMKdV (-1)`. -/
theorem erratum_appB_sol_XVI_counterexample :
    ¬ IsUncoupledNonlocalMKdV (-1)
        (fun x t ↦ -(2 / √|(-1 : ℝ)|) *
          deriv (fun y ↦ Real.arctan ((1 / 3) * jacobiCn (1 / 2) (1 * y + 2 * t) *
            jacobiCn (1 / 2) (1 * y + 2 * t))) x) := by
  intro hpde
  have hk : (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  have h1 : ∀ ξ : ℝ, HasDerivAt (jacobiCn (1 / 2))
      (-jacobiSn (1 / 2) ξ * jacobiDn (1 / 2) ξ) ξ := hasDerivAt_jacobiCn hk
  have h2 : ∀ ξ : ℝ, HasDerivAt (fun y ↦ -jacobiSn (1 / 2) y * jacobiDn (1 / 2) y)
      ((2 * (1 / 2 : ℝ) ^ 2 - 1) * jacobiCn (1 / 2) ξ -
        2 * (1 / 2 : ℝ) ^ 2 * jacobiCn (1 / 2) ξ ^ 3) ξ := fun ξ ↦ by
    convert ((hasDerivAt_jacobiSn hk ξ).neg).mul (hasDerivAt_jacobiDn hk ξ) using 1
    simp only [Pi.neg_apply]; ring_nf; rw [jacobiDn_sq hk.le ξ,
      show jacobiSn (1 / 2) ξ ^ 2 = 1 - jacobiCn (1 / 2) ξ ^ 2 by
        linear_combination jacobiSn_sq_add_jacobiCn_sq (1 / 2) ξ]; ring
  have h3 : ∀ ξ : ℝ, HasDerivAt
      (fun y ↦ (2 * (1 / 2 : ℝ) ^ 2 - 1) * jacobiCn (1 / 2) y -
        2 * (1 / 2 : ℝ) ^ 2 * jacobiCn (1 / 2) y ^ 3)
      (-jacobiSn (1 / 2) ξ * jacobiDn (1 / 2) ξ *
        ((2 * (1 / 2 : ℝ) ^ 2 - 1) - 6 * (1 / 2 : ℝ) ^ 2 * jacobiCn (1 / 2) ξ ^ 2)) ξ :=
    fun ξ ↦ by
      convert ((h1 ξ).const_mul (2 * (1 / 2 : ℝ) ^ 2 - 1)).sub
        (((h1 ξ).pow 3).const_mul (2 * (1 / 2 : ℝ) ^ 2)) using 1; ring
  have hsq : ∀ ξ : ℝ, (-jacobiSn (1 / 2) ξ * jacobiDn (1 / 2) ξ) ^ 2 =
      (1 - (1 / 2 : ℝ) ^ 2) + (2 * (1 / 2 : ℝ) ^ 2 - 1) * jacobiCn (1 / 2) ξ ^ 2 -
        (1 / 2 : ℝ) ^ 2 * jacobiCn (1 / 2) ξ ^ 4 := fun ξ ↦ by
    rw [mul_pow, neg_sq, jacobiDn_sq hk.le ξ,
      show jacobiSn (1 / 2) ξ ^ 2 = 1 - jacobiCn (1 / 2) ξ ^ 2 by
        linear_combination jacobiSn_sq_add_jacobiCn_sq (1 / 2) ξ]; ring
  have h_iv : ∀ x ∈ Ioo (-1 : ℝ) (legendreK (1 / 2) + 1),
      let u := fun y τ ↦ -2 * deriv (fun z ↦ Real.arctan ((1 / 3) *
        jacobiCn (1 / 2) (1 * z + 2 * τ) * jacobiCn (1 / 2) (1 * z + 2 * τ))) y
      deriv (fun τ ↦ u x τ) 0 + deriv (deriv (deriv (fun z ↦ u z 0))) x +
        6 * (-1) * u x 0 * u (-x) (-0) * deriv (fun z ↦ u z 0) x = 0 := by
    intro x _
    simpa [abs_neg, abs_one, sqrt_one, div_one] using hpde.pde x 0
  have hmain := arctan_prod_t0_deriv_R (S := fun _ ↦ True)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ trivial) (fun _ _ ↦ trivial)
    (P₀ := 1 - (1 / 2 : ℝ) ^ 2) (P₂ := 2 * (1 / 2 : ℝ) ^ 2 - 1) (P₄ := -(1 / 2 : ℝ) ^ 2)
    (Q₀ := 1 - (1 / 2 : ℝ) ^ 2) (Q₂ := 2 * (1 / 2 : ℝ) ^ 2 - 1) (Q₄ := -(1 / 2 : ℝ) ^ 2)
    (σ₁ := 1) (σ₂ := 1) (α := 1 / 3) (a := 1) (b := 2) (c := 1) (d := 2) (g := -1) (σ_r := 1)
    (fun ξ _ ↦ h1 ξ) (fun ξ _ ↦ h2 ξ) (fun ξ _ ↦ h3 ξ) h1 h2 h3
    (fun ξ _ ↦ by rw [hsq ξ]; ring) (fun _ _ ↦ by ring) (fun _ _ ↦ by ring)
    (fun η ↦ by rw [hsq η]; ring) (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun ξ ↦ by simp [jacobiCn_neg]) (fun ξ ↦ by simp [jacobiCn_neg])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ ↦ trivial) h_iv
  have hK_pos : 0 < legendreK (1 / 2) := by
    by_contra hle; push Not at hle
    have : jacobiAm (1 / 2) (legendreK (1 / 2)) ≤ 0 := by
      calc jacobiAm (1 / 2) (legendreK (1 / 2)) ≤ jacobiAm (1 / 2) 0 :=
            (strictMono_jacobiAm (1 / 2)).monotone hle
        _ = 0 := jacobiAm_zero (1 / 2)
    linarith [jacobiAm_legendreK hk, Real.pi_pos]
  have hK2 : legendreK (1 / 2) / 2 ∈ Ioo (-1 : ℝ) (legendreK (1 / 2) + 1) :=
    ⟨by linarith, by linarith⟩
  have h0_mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) (legendreK (1 / 2) + 1) :=
    ⟨by norm_num, by linarith⟩
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun z hz ↦ (hmain z hz).1.differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hmain z hz).1.deriv) h0_mem hK2
  have h0_eq := (hmain 0 h0_mem).2
  have h1_eq := (hmain (legendreK (1 / 2) / 2) hK2).2
  dsimp only at hconst h0_eq h1_eq
  rw [h0_eq, h1_eq] at hconst
  conv_lhs at hconst =>
    simp only [mul_zero, neg_zero, jacobiSn_zero, jacobiCn_zero, jacobiDn_zero]
    ring_nf
  conv_rhs at hconst =>
    rw [show (8 : ℝ) * (1 - 1) = 0 by norm_num, zero_mul, add_zero]
  have hsn : 0 < jacobiSn (1 / 2) (legendreK (1 / 2) / 2) := by
    rw [Real.jacobiSn_legendreK_div_two hk]; positivity
  have hcn : 0 < jacobiCn (1 / 2) (legendreK (1 / 2) / 2) := by
    rw [Real.jacobiCn_legendreK_div_two hk]; positivity
  have hdn : 0 < jacobiDn (1 / 2) (legendreK (1 / 2) / 2) := jacobiDn_pos hk _
  have hid : (6 * (1 / 3 : ℝ) * (1 * (-jacobiSn (1 / 2) (1 * (legendreK (1 / 2) / 2)) *
      jacobiDn (1 / 2) (1 * (legendreK (1 / 2) / 2))) *
      jacobiCn (1 / 2) (1 * (legendreK (1 / 2) / 2)) ^ 3 + 1 *
      jacobiCn (1 / 2) (1 * (legendreK (1 / 2) / 2)) *
      (-jacobiSn (1 / 2) (1 * (legendreK (1 / 2) / 2)) *
      jacobiDn (1 / 2) (1 * (legendreK (1 / 2) / 2))) *
      jacobiCn (1 / 2) (1 * (legendreK (1 / 2) / 2)) ^ 2) *
      ((1 / 3) ^ 2 * 1 ^ 2 * (1 - (1 / 2) ^ 2) + 1 ^ 2 * -(1 / 2) ^ 2) +
      6 * (1 / 3) * (1 * jacobiCn (1 / 2) (1 * (legendreK (1 / 2) / 2)) ^ 3 *
      (-jacobiSn (1 / 2) (1 * (legendreK (1 / 2) / 2)) *
      jacobiDn (1 / 2) (1 * (legendreK (1 / 2) / 2))) + 1 *
      (-jacobiSn (1 / 2) (1 * (legendreK (1 / 2) / 2)) *
      jacobiDn (1 / 2) (1 * (legendreK (1 / 2) / 2))) *
      jacobiCn (1 / 2) (1 * (legendreK (1 / 2) / 2)) *
      jacobiCn (1 / 2) (1 * (legendreK (1 / 2) / 2)) ^ 2) *
      ((1 / 3) ^ 2 * 1 ^ 2 * (1 - (1 / 2) ^ 2) + 1 ^ 2 * -(1 / 2) ^ 2)) =
      (4 / 3 : ℝ) * jacobiSn (1 / 2) (legendreK (1 / 2) / 2) *
        jacobiDn (1 / 2) (legendreK (1 / 2) / 2) *
        jacobiCn (1 / 2) (legendreK (1 / 2) / 2) ^ 3 := by
    simp only [one_mul]; ring
  have hnum_pos : 0 < (4 / 3 : ℝ) * jacobiSn (1 / 2) (legendreK (1 / 2) / 2) *
      jacobiDn (1 / 2) (legendreK (1 / 2) / 2) *
      jacobiCn (1 / 2) (legendreK (1 / 2) / 2) ^ 3 := by positivity
  have hden_pos : 0 < (1 + (1 / 3 * jacobiCn (1 / 2) (1 * (legendreK (1 / 2) / 2)) *
      jacobiCn (1 / 2) (1 * (legendreK (1 / 2) / 2))) ^ 2) ^ 2 := by positivity
  rw [hid] at hconst
  have hR1_pos := div_pos hnum_pos hden_pos
  linarith

/-- Counterexample to Eq. `(4.41)` (Appendix B, Solution XVII superposition): evaluating
`JacobiElliptic.complexSn` at `Δ = K(k) + i K'(k) / 2`, `B = k / (1 - k)`, and `ξ = 0`, the
printed prefactor `√(2 m / |g|) β` in `(4.41)` disagrees in square with the exact PDE profile
under `(4.40)`, and no real shift `Δ₀` satisfies `jacobiShiftParam k Δ₀ = k / (1 - k)` for
`0 < k < 1`. -/
theorem erratum_appB_sol_XVII_superposition_counterexample
    {k g A β : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hg : g < 0) (hβ : β ≠ 0)
    (hgA : |g| * A ^ 2 = 4 * k * β ^ 2 / (1 - k) ^ 2) :
    let B : ℝ := k / (1 - k)
    let Δ : ℂ := (legendreK k : ℂ) + (legendreK √(1 - k ^ 2) / 2 : ℂ) * Complex.I
    (((A * jacobiDn k 0 * jacobiCn k 0 / (1 + B * jacobiCn k 0 ^ 2) : ℝ) : ℂ) ^ 2 ≠
        (((√(2 * k ^ 2 / |g|) * β : ℝ) : ℂ) *
          (JacobiElliptic.complexSn k ((0 : ℂ) + Δ) -
            JacobiElliptic.complexSn k ((0 : ℂ) - Δ))) ^ 2) ∧
      (∀ Δ₀ : ℝ, jacobiShiftParam k Δ₀ ≠ k / (1 - k)) := by
  intro B Δ
  have hk_sq : k ^ 2 < 1 := by nlinarith
  have h1k : 0 < 1 - k := sub_pos.mpr hk1
  have hg_abs : 0 < |g| := abs_pos.mpr hg.ne
  have hpos : 0 < k * β ^ 2 / |g| :=
    div_pos (mul_pos hk0 (sq_pos_iff.mpr hβ)) hg_abs
  have hsk2 : √k ^ 2 = k := sq_sqrt hk0.le
  refine ⟨fun heq ↦ ?_, fun Δ₀ hΔ ↦ ?_⟩
  · have hdiff := complexSn_add_sub_sub_quarterHalfShift hk0 hk1 0
    rw [show ((0 : ℝ) : ℂ) = 0 from Complex.ofReal_zero] at hdiff
    rw [hdiff] at heq
    have hlhs : ((A * jacobiDn k 0 * jacobiCn k 0 / (1 + B * jacobiCn k 0 ^ 2) : ℝ) : ℂ) ^ 2 =
        ((4 * k * β ^ 2 / |g| : ℝ) : ℂ) := by
      exact_mod_cast (by
        simp only [B, jacobiDn_zero, jacobiCn_zero, mul_one, one_pow]
        have hden : 1 + k / (1 - k) = 1 / (1 - k) := by field_simp [h1k.ne']; ring
        rw [hden]
        calc
          (A / (1 / (1 - k))) ^ 2 = (|g| * A ^ 2) * ((1 - k) ^ 2 / |g|) := by
              field_simp [h1k.ne', hg_abs.ne']
          _ = 4 * k * β ^ 2 / |g| := by rw [hgA]; field_simp [h1k.ne', hg_abs.ne'] :
        (A * jacobiDn k 0 * jacobiCn k 0 / (1 + B * jacobiCn k 0 ^ 2)) ^ 2 = 4 * k * β ^ 2 / |g|)
    have hrhs :
        ((((√(2 * k ^ 2 / |g|) * β : ℝ) : ℂ) *
          ((2 / (√k * (1 - k)) * (jacobiDn k 0 * jacobiCn k 0 /
            (1 + k / (1 - k) * jacobiCn k 0 ^ 2)) : ℝ) : ℂ))) ^ 2 =
          ((8 * k * β ^ 2 / |g| : ℝ) : ℂ) := by
      have hs1 : (√(2 * k ^ 2 / |g|) * β) ^ 2 = 2 * k ^ 2 / |g| * β ^ 2 := by
        rw [mul_pow, sq_sqrt (by positivity)]
      have hs2 : (2 / (√k * (1 - k)) * (jacobiDn k 0 * jacobiCn k 0 /
          (1 + k / (1 - k) * jacobiCn k 0 ^ 2))) ^ 2 = 4 / k := by
        simp only [jacobiDn_zero, jacobiCn_zero, mul_one, one_pow]
        have hden : 1 + k / (1 - k) = 1 / (1 - k) := by field_simp [h1k.ne']; ring
        rw [hden, mul_pow, div_pow, mul_pow, hsk2]
        field_simp [hk0.ne', h1k.ne']; ring
      exact_mod_cast (by rw [mul_pow, hs1, hs2]; field_simp [hk0.ne', hg_abs.ne']; ring :
        ((√(2 * k ^ 2 / |g|) * β) * (2 / (√k * (1 - k)) *
          (jacobiDn k 0 * jacobiCn k 0 / (1 + k / (1 - k) * jacobiCn k 0 ^ 2)))) ^ 2 =
          8 * k * β ^ 2 / |g|)
    have hre := Complex.ofReal_inj.mp (hlhs.symm.trans (heq.trans hrhs))
    have hre' : 4 * (k * β ^ 2 / |g|) = 8 * (k * β ^ 2 / |g|) := by linear_combination hre
    linarith
  · rw [jacobiShiftParam_def] at hΔ
    have hsn_le : jacobiSn k Δ₀ ^ 2 ≤ 1 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq k Δ₀, sq_nonneg (jacobiCn k Δ₀)]
    have hdn_sq : jacobiDn k Δ₀ ^ 2 = 1 - k ^ 2 * jacobiSn k Δ₀ ^ 2 := jacobiDn_sq hk_sq.le Δ₀
    have hdn_pos : 0 < jacobiDn k Δ₀ ^ 2 := by rw [hdn_sq]; nlinarith [sq_nonneg (jacobiSn k Δ₀)]
    rw [div_eq_div_iff hdn_pos.ne' h1k.ne', hdn_sq] at hΔ
    nlinarith [sq_nonneg (jacobiSn k Δ₀)]

/-- Counterexample to Eq. `(4.50)` (Appendix B, Solution XX superposition): at `k = 1/2, β = 1`,
(1) the time-independent profile `dn(x + K/2) + dn(x - K/2)` fails `IsUncoupledNonlocalMKdV 1`,
and (2) even with `ξ = β (x - c t)`, omitting `1 / √g` fails `IsUncoupledNonlocalMKdV 4`. -/
theorem erratum_appB_sol_XX_superposition_counterexample :
    let k : ℝ := 1 / 2
    let c : ℝ := (2 - k ^ 2 + 6 * √(1 - k ^ 2)) * 1 ^ 2
    ¬ IsUncoupledNonlocalMKdV 1 (fun x _ : ℝ ↦
        1 * (jacobiDn k (1 * x + legendreK k / 2) + jacobiDn k (1 * x - legendreK k / 2))) ∧
      ¬ IsUncoupledNonlocalMKdV 4 (fun x t : ℝ ↦
        1 * (jacobiDn k (1 * (x - c * t) + legendreK k / 2) +
          jacobiDn k (1 * (x - c * t) - legendreK k / 2))) := by
  intro k c
  have hk : k ^ 2 < 1 := by norm_num [k]
  have hr_pos : 0 < √(1 - k ^ 2) := sqrt_pos.mpr (sub_pos.mpr hk)
  have hrr : √(1 - k ^ 2) = √(3 / 4 : ℝ) := by norm_num [k]
  let B : ℝ := (1 - √(1 - k ^ 2)) / √(1 - k ^ 2)
  let A : ℝ := √(4 / √(1 - k ^ 2))
  have hA2 : A ^ 2 = 4 / √(1 - k ^ 2) := sq_sqrt (by positivity)
  have hB_pos : 0 < B := by
    have hlt : √(1 - k ^ 2) < 1 :=
      (sqrt_lt_sqrt (by norm_num [k]) (by norm_num [k])).trans_eq sqrt_one
    dsimp [B]; exact div_pos (by linarith) hr_pos
  have hB_shift : B = jacobiShiftParam k (legendreK k / 2) :=
    (jacobiShiftParam_legendreK_div_two hk).symm
  have hdn : jacobiDn k (legendreK k / 2) ≠ 0 := (jacobiDn_pos hk _).ne'
  have hF_eq : ∀ ξ : ℝ,
      1 * (jacobiDn k (1 * ξ + legendreK k / 2) + jacobiDn k (1 * ξ - legendreK k / 2)) =
        A * jacobiDn k (1 * ξ) / (1 + B * jacobiCn k (1 * ξ) ^ 2) := by
    intro ξ
    have hadd := Real.jacobiDn_add_jacobiDn_sub hk (1 * ξ) (legendreK k / 2)
    have hdn2 : jacobiDn k (legendreK k / 2) ^ 2 = √(1 - k ^ 2) := by
      rw [Real.jacobiDn_legendreK_div_two hk, sq_sqrt hr_pos.le]
    have hA_nonneg : 0 ≤ A := sqrt_nonneg _
    have hdn_pos : 0 < jacobiDn k (legendreK k / 2) := jacobiDn_pos hk _
    have hA_dn : A * jacobiDn k (legendreK k / 2) / 2 = 1 := by
      refine (sq_eq_sq₀ (by positivity) zero_le_one).mp ?_
      rw [one_pow, div_pow, mul_pow, hA2, hdn2]; field_simp [hr_pos.ne']; norm_num
    rw [← hB_shift] at hadd
    simp only [one_mul] at hadd ⊢; rw [hadd]
    have hden_ne : 1 + B * jacobiCn k ξ ^ 2 ≠ 0 := by
      have := sq_nonneg (jacobiCn k ξ); positivity
    field_simp [hdn, hden_ne]
    have hA_dn2 : A * jacobiDn k (legendreK k / 2) = 2 := by linarith
    rw [show jacobiDn k ξ * jacobiDn k (legendreK k / 2) * A =
        jacobiDn k ξ * (A * jacobiDn k (legendreK k / 2)) by ring, hA_dn2]; ring
  have hgood1 : IsUncoupledNonlocalMKdV 1 (fun x t ↦
      A * jacobiDn k (1 * (x - c * t)) / (1 + B * jacobiCn k (1 * (x - c * t)) ^ 2)) :=
    appendixBSolutionXX_isUncoupledNonlocalMKdV hk rfl rfl (by rw [one_mul, hA2]; ring)
  have hF0_ne : A * jacobiDn k 0 / (1 + B * jacobiCn k 0 ^ 2) ≠
      A * jacobiDn k (legendreK k / 2) / (1 + B * jacobiCn k (legendreK k / 2) ^ 2) := by
    have hdn0 : jacobiDn k 0 = 1 := jacobiDn_zero k
    have hcn0 : jacobiCn k 0 = 1 := jacobiCn_zero k
    have hcn2 : jacobiCn k (legendreK k / 2) ^ 2 = √(1 - k ^ 2) / (1 + √(1 - k ^ 2)) :=
      Real.jacobiCn_legendreK_div_two_sq hk
    have hdn2 : jacobiDn k (legendreK k / 2) = √(√(1 - k ^ 2)) :=
      Real.jacobiDn_legendreK_div_two hk
    set r := √(1 - k ^ 2)
    have hr_lt : r < 1 := (sqrt_lt_sqrt (by norm_num [k]) (by norm_num [k])).trans_eq sqrt_one
    have hs_lt : √r < 1 := by rw [← sqrt_one]; exact sqrt_lt_sqrt hr_pos.le hr_lt
    have hval0 : A * jacobiDn k 0 / (1 + B * jacobiCn k 0 ^ 2) = A * r := by
      rw [hdn0, hcn0]; dsimp [B]; field_simp [hr_pos.ne']; ring
    have hval1 : A * jacobiDn k (legendreK k / 2) / (1 + B * jacobiCn k (legendreK k / 2) ^ 2) =
        A * √r * (1 + r) / 2 := by
      rw [hdn2, hcn2]; dsimp [B, r]
      have h1r : 1 + √(1 - k ^ 2) ≠ 0 := by positivity
      field_simp [hr_pos.ne', h1r]; ring
    rw [hval0, hval1]; intro heq
    have hA_pos : 0 < A := by positivity
    have hrt : 2 * r = √r * (1 + r) := by apply mul_left_cancel₀ hA_pos.ne'; linarith
    have hsq : √r ^ 2 = r := sq_sqrt hr_pos.le
    nlinarith [sq_pos_of_pos (by linarith : 0 < 1 - √r)]
  have hF_diff : Differentiable ℝ (fun z ↦ A * jacobiDn k (1 * z) /
      (1 + B * jacobiCn k (1 * z) ^ 2)) := fun z ↦ by
    simp only [one_mul]
    exact ((differentiable_jacobiDn hk z).const_mul A).div
      ((differentiableAt_const 1).add (((differentiable_jacobiCn hk z).pow 2).const_mul B))
      (by have := sq_nonneg (jacobiCn k z); positivity)
  refine ⟨fun hbad ↦ ?_, fun hbad ↦ ?_⟩
  · have h_stat : ∀ x : ℝ,
        deriv (fun z ↦ A * jacobiDn k (1 * z) / (1 + B * jacobiCn k (1 * z) ^ 2)) x = 0 := by
      intro x
      have h1 := hbad.pde x 0; have h2 := hgood1.pde x 0
      have hxt0 : deriv (fun _ : ℝ ↦ 1 * (jacobiDn k (1 * x + legendreK k / 2) +
          jacobiDn k (1 * x - legendreK k / 2))) 0 = 0 := deriv_const _ _
      have heq_t0 : (fun z ↦ 1 * (jacobiDn k (1 * z + legendreK k / 2) +
          jacobiDn k (1 * z - legendreK k / 2))) =
          fun z ↦ A * jacobiDn k (1 * z) / (1 + B * jacobiCn k (1 * z) ^ 2) := funext hF_eq
      have heq_good : (fun z ↦ A * jacobiDn k (1 * (z - c * 0)) /
          (1 + B * jacobiCn k (1 * (z - c * 0)) ^ 2)) =
          fun z ↦ A * jacobiDn k (1 * z) / (1 + B * jacobiCn k (1 * z) ^ 2) := by ext z; ring_nf
      rw [hxt0, heq_t0] at h1; rw [heq_good] at h2
      have hgt : deriv (fun τ ↦ A * jacobiDn k (1 * (x - c * τ)) /
          (1 + B * jacobiCn k (1 * (x - c * τ)) ^ 2)) 0 =
          -c * deriv (fun z ↦ A * jacobiDn k (1 * z) /
            (1 + B * jacobiCn k (1 * z) ^ 2)) x := by
        have hF_diff1 : Differentiable ℝ (fun z ↦ A * jacobiDn k z / (1 + B * jacobiCn k z ^ 2)) :=
          by simpa only [one_mul] using hF_diff
        simpa [one_mul, mul_one] using deriv_traveling_t0 hF_diff1 1 c x
      rw [hgt] at h2
      have hc_pos : 0 < c := by dsimp [c]; positivity
      have heq_neg : 1 * (jacobiDn k (1 * -x + legendreK k / 2) +
          jacobiDn k (1 * -x - legendreK k / 2)) =
          A * jacobiDn k (1 * -x) / (1 + B * jacobiCn k (1 * -x) ^ 2) := hF_eq (-x)
      simp only [mul_zero, sub_zero, neg_zero] at h2
      rw [hF_eq x, heq_neg] at h1
      have hcx : c * deriv (fun z ↦ A * jacobiDn k (1 * z) /
          (1 + B * jacobiCn k (1 * z) ^ 2)) x = 0 := by linear_combination h1 - h2
      exact (mul_eq_zero.mp hcx).resolve_left hc_pos.ne'
    have hconst := is_const_of_deriv_eq_zero hF_diff h_stat 0 (legendreK k / 2)
    simp only [mul_zero, one_mul] at hconst; exact hF0_ne hconst
  · have hgood_eq : IsUncoupledNonlocalMKdV 1 (fun x t ↦
        1 * (jacobiDn k (1 * (x - c * t) + legendreK k / 2) +
          jacobiDn k (1 * (x - c * t) - legendreK k / 2))) := by
      simpa only [← hF_eq] using hgood1
    have h_stat : ∀ x : ℝ,
        deriv (fun z ↦ A * jacobiDn k (1 * z) / (1 + B * jacobiCn k (1 * z) ^ 2)) x = 0 := by
      intro x; have hd := umkdv_const_g_diff hbad hgood_eq x 0
      have hpos_val : 0 < 1 * (jacobiDn k (1 * (x - c * 0) + legendreK k / 2) +
          jacobiDn k (1 * (x - c * 0) - legendreK k / 2)) := by
        simp only [mul_zero, sub_zero, hF_eq]; have hdnx := jacobiDn_pos hk (1 * x)
        have hden : 0 < 1 + B * jacobiCn k (1 * x) ^ 2 := by
          have := sq_nonneg (jacobiCn k (1 * x)); positivity
        positivity
      have hpos_neg : 0 < 1 * (jacobiDn k (1 * (-x - c * (-0)) + legendreK k / 2) +
          jacobiDn k (1 * (-x - c * (-0)) - legendreK k / 2)) := by
        simp only [neg_zero, mul_zero, sub_zero, hF_eq]; have hdnx := jacobiDn_pos hk (1 * (-x))
        have hden : 0 < 1 + B * jacobiCn k (1 * (-x)) ^ 2 := by
          have := sq_nonneg (jacobiCn k (1 * (-x))); positivity
        positivity
      have heq_f : (fun z ↦ 1 * (jacobiDn k (1 * (z - c * 0) + legendreK k / 2) +
          jacobiDn k (1 * (z - c * 0) - legendreK k / 2))) =
          fun z ↦ A * jacobiDn k (1 * z) / (1 + B * jacobiCn k (1 * z) ^ 2) := by
        ext z; simp only [mul_zero, sub_zero, hF_eq]
      rw [heq_f] at hd
      have hcoef : 6 * (4 - 1 : ℝ) * (1 * (jacobiDn k (1 * (x - c * 0) + legendreK k / 2) +
          jacobiDn k (1 * (x - c * 0) - legendreK k / 2))) *
          (1 * (jacobiDn k (1 * (-x - c * (-0)) + legendreK k / 2) +
          jacobiDn k (1 * (-x - c * (-0)) - legendreK k / 2))) ≠ 0 := by positivity
      exact (mul_eq_zero.mp (by linear_combination hd)).resolve_left hcoef
    have hconst := is_const_of_deriv_eq_zero hF_diff h_stat 0 (legendreK k / 2)
    simp only [mul_zero, one_mul] at hconst; exact hF0_ne hconst

/-- Counterexample to Eq. `(4.52)` (Appendix B, Solution XXI): at `B = 2, g = -1, β = √3 / 2,
A = 3 √2, c = -3`, printed `β² = 4 (B + 1) / (B + 2)²` fails `IsUncoupledNonlocalMKdV (-1)` at
`(1, 0)`. -/
theorem erratum_appB_sol_XXI_beta_counterexample :
    ¬ IsUncoupledNonlocalMKdV (-1)
        (fun x t ↦ 1 - (3 * √2) / (2 + cosh ((√3 / 2) * (x - (-3) * t)) ^ 2)) := by
  intro hpde; have h0 := hpde.pde 1 0
  set β : ℝ := √3 / 2; set A : ℝ := 3 * √2
  have hP0 := differentiable_hypInvProfile (B := 2) (by norm_num) 1
  have hP1 := differentiable_deriv_hypInvProfile (B := 2) (by norm_num) 1
  have hP2 := differentiable_deriv_deriv_hypInvProfile (B := 2) (by norm_num) 1
  have hF0 : Differentiable ℝ (fun ξ ↦ 1 - A * hypInvProfile 2 1 ξ) :=
    (differentiable_const 1).sub ((differentiable_const A).mul hP0)
  have hF1 : deriv (fun ξ ↦ 1 - A * hypInvProfile 2 1 ξ) =
      fun ξ ↦ -A * deriv (hypInvProfile 2 1) ξ := by
    ext ξ; rw [deriv_const_sub, deriv_const_mul A (hP0 ξ)]; ring
  have hF2 : deriv (deriv (fun ξ ↦ 1 - A * hypInvProfile 2 1 ξ)) =
      fun ξ ↦ -A * deriv (deriv (hypInvProfile 2 1)) ξ := by
    rw [hF1]; ext ξ; exact deriv_const_mul (-A) (hP1 ξ)
  have heq_t : (fun τ ↦ 1 - A / (2 + cosh (β * (1 - (-3) * τ)) ^ 2)) =
      fun τ ↦ (fun ξ ↦ 1 - A * hypInvProfile 2 1 ξ) (β * (1 - (-3) * τ)) := by
    ext τ; simp [hypInvProfile_apply, div_eq_mul_inv]
  have heq_x : (fun ξ ↦ 1 - A / (2 + cosh (β * (ξ - (-3) * (0 : ℝ))) ^ 2)) =
      fun ξ ↦ (fun y ↦ 1 - A * hypInvProfile 2 1 y) (β * ξ) := by
    ext ξ; simp [hypInvProfile_apply, div_eq_mul_inv]
  have ht0 : deriv (fun τ ↦ 1 - A / (2 + cosh (β * (1 - (-3) * τ)) ^ 2)) 0 =
      3 * β * deriv (fun ξ ↦ 1 - A * hypInvProfile 2 1 ξ) β := by
    rw [heq_t, deriv_traveling_t0 hF0 β (-3) 1]; simp only [mul_one]; ring
  have hx1 : deriv (fun ξ ↦ 1 - A / (2 + cosh (β * (ξ - (-3) * (0 : ℝ))) ^ 2)) 1 =
      β * deriv (fun ξ ↦ 1 - A * hypInvProfile 2 1 ξ) β := by
    rw [heq_x]
    have h1 : HasDerivAt (fun ξ : ℝ ↦ β * ξ) (β * 1) 1 := (hasDerivAt_id 1).const_mul β
    simpa [Function.comp_def, mul_comm] using ((hF0 (β * 1)).hasDerivAt.comp 1 h1).deriv
  have hx3 : deriv (deriv (deriv
      (fun ξ ↦ 1 - A / (2 + cosh (β * (ξ - (-3) * (0 : ℝ))) ^ 2)))) 1 =
      β ^ 3 * deriv (deriv (deriv (fun ξ ↦ 1 - A * hypInvProfile 2 1 ξ))) β := by
    rw [heq_x]
    have hd1 : deriv (fun ξ ↦ (fun y ↦ 1 - A * hypInvProfile 2 1 y) (β * ξ)) =
        fun ξ ↦ β * deriv (fun y ↦ 1 - A * hypInvProfile 2 1 y) (β * ξ) := by
      ext ξ; have h1 : HasDerivAt (fun y : ℝ ↦ β * y) (β * 1) ξ := (hasDerivAt_id ξ).const_mul β
      simpa [Function.comp_def, mul_comm] using ((hF0 (β * ξ)).hasDerivAt.comp ξ h1).deriv
    have hF1_diff : Differentiable ℝ (deriv (fun y ↦ 1 - A * hypInvProfile 2 1 y)) := by
      rw [hF1]; exact (differentiable_const (-A)).mul hP1
    have hF2_diff : Differentiable ℝ (deriv (deriv (fun y ↦ 1 - A * hypInvProfile 2 1 y))) := by
      rw [hF2]; exact (differentiable_const (-A)).mul hP2
    have hd2 : deriv (deriv (fun ξ ↦ (fun y ↦ 1 - A * hypInvProfile 2 1 y) (β * ξ))) =
        fun ξ ↦ β ^ 2 * deriv (deriv (fun y ↦ 1 - A * hypInvProfile 2 1 y)) (β * ξ) := by
      rw [hd1]; ext ξ
      have h1 : HasDerivAt (fun y : ℝ ↦ β * y) (β * 1) ξ := (hasDerivAt_id ξ).const_mul β
      have h2 := ((hF1_diff (β * ξ)).hasDerivAt.comp ξ h1).const_mul β
      simpa [Function.comp_def, mul_comm, mul_assoc, sq] using h2.deriv
    rw [hd2]
    have h1 : HasDerivAt (fun y : ℝ ↦ β * y) (β * 1) 1 := (hasDerivAt_id 1).const_mul β
    have h2 := ((hF2_diff (β * 1)).hasDerivAt.comp 1 h1).const_mul (β ^ 2)
    simpa [Function.comp_def, mul_comm, mul_assoc, pow_succ] using h2.deriv
  rw [ht0, hx1, hx3, hF2, hF1] at h0; dsimp only at h0
  have hd3_eq : deriv (fun ξ ↦ -A * deriv (deriv (hypInvProfile 2 1)) ξ) β =
      -A * deriv (deriv (deriv (hypInvProfile 2 1))) β := deriv_const_mul (-A) (hP2 β)
  rw [hd3_eq, deriv_hypInvProfile (B := 2) (by norm_num) 1 β,
    deriv_deriv_deriv_hypInvProfile (B := 2) (by norm_num) 1 β] at h0
  simp only [mul_zero, sub_zero, neg_zero, mul_neg, cosh_neg, one_mul] at h0
  field_simp [add_cosh_sq_ne_zero (B := 2) (by norm_num) β] at h0
  have hβ2 : β ^ 2 = 3 / 4 := by dsimp [β]; rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  have hA2 : A ^ 2 = 18 := by dsimp [A]; rw [mul_pow, sq_sqrt (by norm_num)]; norm_num
  have hsimp : 24 * β * A * cosh β * sinh β * (2 + cosh β ^ 2) * (A - 5 * β ^ 2) = 0 := by
    linear_combination h0 - 8 * β * A * cosh β * sinh β * (2 + cosh β ^ 2) ^ 2 * hβ2 +
      12 * β * A * cosh β * sinh β * (hA2 - 24 * hβ2)
  have hfac : 0 < 24 * β * A * cosh β * sinh β * (2 + cosh β ^ 2) := by
    have hβ_pos : 0 < β := by dsimp [β]; positivity
    have hA_pos : 0 < A := by dsimp [A]; positivity
    have := sinh_pos_iff.mpr hβ_pos; have := cosh_pos β; positivity
  have hA_val : A = 15 / 4 := by linarith [(mul_eq_zero.mp hsimp).resolve_left hfac.ne']
  rw [hA_val] at hA2; norm_num at hA2

end Papers.arxiv_2209_06976
