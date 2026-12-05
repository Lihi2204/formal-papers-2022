module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. E. Barnes, A. N. W. Hone, M.
   Senthilvelan, S. Stalin, "Similarity reductions of peakon equations: integrable cubic
   equations", arXiv:2205.14767 (v1), https://arxiv.org/abs/2205.14767v1, DOI:
   https://doi.org/10.1088/1751-8121/ac9653. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2205_14767.MCHSimilarityParametric
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Algebraic Painlevé III Similarity Solution of the mCH Equation (Example 2.7)

This module formalizes Example 2.7 (`\label{Uzex}`, (2.72)–(2.77)) from Section 2.3 of Barnes,
Hone, Senthilvelan, and Stalin (`arXiv:2205.14767v1`): the algebraic Painlevé III seed $P(Z) =
(Z/2)^{1/3}$ ($a = 0, \alpha = -1/2$), tau functions $\sigma_0, \sigma_{-2}$, cusp at
$\zeta = 1/\sqrt{6}$, smooth local-inverse spacetime solutions, exact exponential and algebraic
asymptotics, and the Example 2.7 factor-of-$2$ source erratum counterexample and repair, under
standard Lean axioms.

## Main declarations
* `Papers.arxiv_2205_14767.mchSimAlgP0`, `Papers.arxiv_2205_14767.mchSimAlg_cusp_coords`,
  `Papers.arxiv_2205_14767.mchSimAlg_tauRatio_two_mul_deriv_eq`,
  `Papers.arxiv_2205_14767.mchSimAlg_tauRatio_unscaled_deriv_ne_at_two`,
  `Papers.arxiv_2205_14767.mchSimAlg_exists_smooth_localProfile`,
  `Papers.arxiv_2205_14767.mchSimParametric_tau_smooth_witness_exists`,
  `Papers.arxiv_2205_14767.mchSimAlgU_asymptotic_nhdsGT_zero`,
  `Papers.arxiv_2205_14767.mchSimAlgU_asymptotic_atTop`.

## Source correspondence
* Section 2.3, Example 2.7 (`\label{Uzex}`, (2.72)–(2.77)): `mchSimAlgP0`, `mchSimAlgPMinus2`,
  `mchSimAlgTau0_log_deriv2`, `mchSimAlgTauMinus2_log_deriv2`,
  `isMCHKdVTau_mchSimAlgTau0_and_tauMinus2`, `mchSimAlg_cusp_coords`,
  `mchSimAlg_tauRatio_two_mul_deriv_eq`, `mchSimAlg_tauRatio_unscaled_deriv_ne_at_two`,
  `mchSimAlg_solves_thirdOrderODE`, `mchSimAlg_exists_smooth_localProfile`,
  `mchSimAlg_spacetime_sol_near_three_one`, `mchSimParametric_tau_smooth_witness_exists`,
  `mchSimAlgU_asymptotic_nhdsGT_zero`, `mchSimAlgU_asymptotic_atTop`.

## Formalization Notes
* **Section 2.3, Example 2.7, unnumbered display between (2.74) and (2.75) in
  `arXiv:2205.14767v1` (`cubicpeakonreduction.tex`, line 1246)**: Equation (2.69) states
  $\tilde{v}(Z) = 2\frac{\mathrm{d}}{\mathrm{d}Z}\log(\sigma_a(Z)/\sigma_{a-2}(Z))$, whereas
  Example 2.7 omits $2$ on the left-hand side (`mchSimAlg_tauRatio_unscaled_deriv_ne_at_two`,
  `mchSimAlg_tauRatio_two_mul_deriv_eq`). See `README.md#formalization-notes`.
-/
public section
namespace Papers.arxiv_2205_14767
open Filter Topology
open scoped ContDiff

private theorem hasDerivAt_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ f y ^ 2) (2 * f x * f') x := by convert hf.pow 2 using 1; ring
private theorem hasDerivAt_mul' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y * g y) (f' * g x + f x * g') x := hf.mul hg
private theorem hasDerivAt_sub' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y - g y) (f' - g') x := hf.sub hg
private theorem hasDerivAt_add' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y + g y) (f' + g') x := hf.add hg
private theorem hasDerivAt_neg' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ -f y) (-f') x := hf.neg
private theorem hasDerivAt_div' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hx : g x ≠ 0) :
    HasDerivAt (fun y ↦ f y / g y) ((f' * g x - f x * g') / g x ^ 2) x := hf.div hg hx
private theorem hasDerivAt_comp' (x : ℝ) {f g : ℝ → ℝ} {f' g' : ℝ}
    (hf : HasDerivAt f f' (g x)) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f (g y)) (f' * g') x := hf.comp x hg
private theorem eq_of_hasDerivAt_eventuallyEq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (h : f =ᶠ[𝓝 x] g) : f' = g' :=
  hf.unique (hg.congr_of_eventuallyEq h)
private theorem diffAt_of_contDiffAt {n : WithTop ℕ∞} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hn : 1 ≤ n) : DifferentiableAt ℝ f x :=
  (hf.of_le hn).differentiableAt one_ne_zero
private theorem diffAt_deriv_of_contDiffAt {n : WithTop ℕ∞} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hn : 2 ≤ n) : DifferentiableAt ℝ (deriv f) x :=
  ((hf.of_le hn).derivWithin (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
    one_ne_zero
private theorem diffAt_deriv2_of_contDiffAt {n : WithTop ℕ∞} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hn : 3 ≤ n) : DifferentiableAt ℝ (deriv (deriv f)) x :=
  (((hf.of_le hn).derivWithin (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).derivWithin
    (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
private theorem contDiffAt_three_diffs {U : ℝ → ℝ} {z : ℝ} (h : ContDiffAt ℝ ∞ U z) :
    DifferentiableAt ℝ U z ∧ DifferentiableAt ℝ (deriv U) z ∧
      DifferentiableAt ℝ (deriv (deriv U)) z := by
  have h3 : ContDiffAt ℝ 3 U z := h.of_le (by simp)
  exact ⟨diffAt_of_contDiffAt h3 (by norm_num), diffAt_deriv_of_contDiffAt h3 (by norm_num),
    diffAt_deriv2_of_contDiffAt h3 le_rfl⟩
private theorem contDiffAt_eventually_three_diffs {U : ℝ → ℝ} {z₀ : ℝ}
    (h : ContDiffAt ℝ ∞ U z₀) :
    ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ U z ∧ DifferentiableAt ℝ (deriv U) z ∧
      DifferentiableAt ℝ (deriv (deriv U)) z :=
  ((h.of_le (by simp : (3 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun _ hz ↦
    ⟨diffAt_of_contDiffAt hz (by norm_num), diffAt_deriv_of_contDiffAt hz (by norm_num),
      diffAt_deriv2_of_contDiffAt hz le_rfl⟩

/-! ### 4. Example 2.7: Algebraic Painlevé III Solution, Cusp, and Asymptotics -/

private theorem hasDerivAt_half_rpow (p : ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (fun y : ℝ ↦ (y / 2) ^ p) (p / 2 * (w / 2) ^ (p - 1)) w := by
  convert hasDerivAt_comp' w (Real.hasDerivAt_rpow_const (p := p)
    (Or.inl (div_pos hw zero_lt_two).ne')) ((hasDerivAt_id' w).div_const 2) using 1; ring
private theorem two_mul_cube_div_two_rpow (p : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ((2 * ζ ^ 3) / 2) ^ p = ζ ^ (3 * p) := by
  rw [mul_div_cancel_left₀ _ two_ne_zero, ← Real.rpow_natCast ζ 3, ← Real.rpow_mul hζ.le]
  push_cast; rfl
/-- Simple algebraic solution $P(Z) = (Z/2)^{1/3}$ of the Painlevé III equation at $a = 0$. -/
@[simp, grind =] noncomputable def mchSimAlgP0 (Z : ℝ) : ℝ := (Z / 2) ^ (1 / 3 : ℝ)
/-- Evaluated at $Z = 2\zeta^3$ with $\zeta > 0$, `mchSimAlgP0 (2 * ζ ^ 3) = ζ`. -/
theorem mchSimAlgP0_two_mul_cube {ζ : ℝ} (hζ : 0 < ζ) : mchSimAlgP0 (2 * ζ ^ 3) = ζ := by
  rw [mchSimAlgP0, two_mul_cube_div_two_rpow _ hζ]; norm_num
/-- First derivative of `mchSimAlgP0` on $Z > 0$. -/
theorem hasDerivAt_mchSimAlgP0 {Z : ℝ} (hZ : 0 < Z) :
    HasDerivAt mchSimAlgP0 (1 / 6 * (Z / 2) ^ (-2 / 3 : ℝ)) Z := by
  rw [show mchSimAlgP0 = fun W : ℝ ↦ (W / 2) ^ (1 / 3 : ℝ) from rfl]
  convert hasDerivAt_half_rpow (1 / 3) hZ using 1; norm_num
/-- First derivative value `deriv mchSimAlgP0 Z = 1 / 6 * (Z / 2) ^ (-2 / 3 : ℝ)` for $Z > 0$. -/
theorem deriv_mchSimAlgP0 {Z : ℝ} (hZ : 0 < Z) :
    deriv mchSimAlgP0 Z = 1 / 6 * (Z / 2) ^ (-2 / 3 : ℝ) := (hasDerivAt_mchSimAlgP0 hZ).deriv
/-- Second derivative value `deriv (deriv mchSimAlgP0) Z = -1 / 18 * (Z / 2) ^ (-5 / 3 : ℝ)`. -/
theorem deriv_deriv_mchSimAlgP0 {Z : ℝ} (hZ : 0 < Z) :
    deriv (deriv mchSimAlgP0) Z = -1 / 18 * (Z / 2) ^ (-5 / 3 : ℝ) := by
  have h_ev : deriv mchSimAlgP0 =ᶠ[𝓝 Z] fun W ↦ 1 / 6 * (W / 2) ^ (-2 / 3 : ℝ) :=
    (lt_mem_nhds hZ).mono fun W hW ↦ deriv_mchSimAlgP0 hW
  rw [h_ev.deriv_eq, ((hasDerivAt_half_rpow (-2 / 3) hZ).const_mul (1 / 6)).deriv]; norm_num; ring
/-- The function `mchSimAlgP0 Z = (Z/2)^{1/3}` solves `mchSimPainleveIIIODE 0` on $Z > 0$. -/
theorem mchSimAlgP0_solves_painleveIIIODE {Z : ℝ} (hZ : 0 < Z) :
    mchSimPainleveIIIODE 0 mchSimAlgP0 Z := by
  rw [mchSimPainleveIIIODE_def, deriv_deriv_mchSimAlgP0 hZ, deriv_mchSimAlgP0 hZ, mchSimAlgP0]
  set u := Z / 2; have hu : 0 < u := div_pos hZ zero_lt_two
  have h_r1 : (u ^ (-2 / 3 : ℝ)) ^ 2 / u ^ (1 / 3 : ℝ) = u ^ (-5 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le, ← Real.rpow_sub hu]; norm_num
  have h_r2 : u ^ (-2 / 3 : ℝ) / (2 * u) = 1 / 2 * u ^ (-5 / 3 : ℝ) := by
    rw [show u ^ (-2 / 3 : ℝ) / (2 * u) = 1 / 2 * (u ^ (-2 / 3 : ℝ) / u) by ring,
      ← Real.rpow_sub_one hu.ne']; norm_num
  have h_r3 : (2 * (u ^ (1 / 3 : ℝ)) ^ 2 + 0) / (2 * u) = 1 / u ^ (1 / 3 : ℝ) := by
    rw [add_zero, mul_div_mul_left _ _ two_ne_zero, ← Real.rpow_natCast, ← Real.rpow_mul hu.le,
      ← Real.rpow_sub_one hu.ne', show (1 / 3 : ℝ) * ((2 : ℕ) : ℝ) - 1 = -(1 / 3 : ℝ) by norm_num,
      Real.rpow_neg hu.le]; ring
  rw [show Z = 2 * u by ring]; linear_combination -(1 / 36) * h_r1 + 1 / 6 * h_r2 - h_r3
/-- `mchSimAlgP0` solves Painlevé III with parameters $(2, 0, 0, -1)$ on $(0, \infty)$. -/
theorem isPainleveIIISolOn_mchSimAlgP0 :
    IsPainleveIIISolOn 2 0 0 (-1) mchSimAlgP0 (Set.Ioi 0) := by
  rw [isPainleveIIISolOn_iff_mchSimPainleveIIIODE]; intro Z (hZ : 0 < Z)
  exact ⟨hZ.ne', (Real.rpow_pos_of_pos (div_pos hZ zero_lt_two) _).ne',
    (hasDerivAt_mchSimAlgP0 hZ).differentiableAt,
    (((hasDerivAt_half_rpow (-2 / 3) hZ).const_mul (1 / 6 : ℝ)).congr_of_eventuallyEq
      ((lt_mem_nhds hZ).mono fun W hW ↦ deriv_mchSimAlgP0 hW)).differentiableAt,
    mchSimAlgP0_solves_painleveIIIODE hZ⟩
/-- Reduced KdV field $\bar{V}(\zeta) = \frac{5}{144}\zeta^{-6} - \frac{1}{4}\zeta^{-2}$. -/
@[simp, grind =] noncomputable def mchSimAlgVbar0 (ζ : ℝ) : ℝ :=
  5 / 144 * ζ ^ (-6 : ℤ) - 1 / 4 * ζ ^ (-2 : ℤ)
/-- At $Z = 2\zeta^3$ ($\zeta > 0$), `deriv mchSimAlgP0 (2 * ζ ^ 3) = 1 / (6 * ζ ^ 2)`. -/
theorem deriv_mchSimAlgP0_two_mul_cube {ζ : ℝ} (hζ : 0 < ζ) :
    deriv mchSimAlgP0 (2 * ζ ^ 3) = 1 / (6 * ζ ^ 2) := by
  rw [deriv_mchSimAlgP0 (by positivity), two_mul_cube_div_two_rpow _ hζ,
    show (3 : ℝ) * (-2 / 3) = (-2 : ℤ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two]; ring
/-- Reduced KdV field of `mchSimAlgP0` at $Z = 2\zeta^3$ ($\zeta > 0$) equals `mchSimAlgVbar0`. -/
theorem mchSimReducedKdVField_mchSimAlgP0 {ζ : ℝ} (hζ : 0 < ζ) :
    mchSimReducedKdVField 0 mchSimAlgP0 (2 * ζ ^ 3) = mchSimAlgVbar0 ζ := by
  rw [mchSimReducedKdVField_def, mchSimAlgP0_two_mul_cube hζ, deriv_mchSimAlgP0_two_mul_cube hζ,
    mchSimAlgVbar0]; simp only [zpow_neg, zpow_ofNat]; field_simp [hζ.ne']; ring
/-- Algebraic Painlevé III branch $P_{-}(Z) = \frac{1}{3}(Z/2)^{-1/3} + (Z/2)^{1/3}$ ($a=-2$). -/
@[simp, grind =] noncomputable def mchSimAlgPMinus2 (Z : ℝ) : ℝ :=
  1 / 3 * (Z / 2) ^ (-1 / 3 : ℝ) + (Z / 2) ^ (1 / 3 : ℝ)
/-- Reduced KdV field $\bar{V}_{-}(\zeta)$ at $a = -2$. -/
@[simp, grind =] noncomputable def mchSimAlgVbarMinus2 (ζ : ℝ) : ℝ :=
  -7 / 144 * ζ ^ (-6 : ℤ) + 1 / 6 * ζ ^ (-4 : ℤ) - 1 / 4 * ζ ^ (-2 : ℤ)
/-- At $Z = 2\zeta^3$ ($\zeta > 0$), `mchSimBacklundMinus 0 mchSimAlgP0 = mchSimAlgPMinus2`. -/
theorem mchSimBacklundMinus_mchSimAlgP0_two_mul_cube {ζ : ℝ} (hζ : 0 < ζ) :
    mchSimBacklundMinus 0 mchSimAlgP0 (2 * ζ ^ 3) = mchSimAlgPMinus2 (2 * ζ ^ 3) := by
  rw [mchSimBacklundMinus_def, mchSimAlgP0_two_mul_cube hζ, deriv_mchSimAlgP0_two_mul_cube hζ,
    mchSimAlgPMinus2, two_mul_cube_div_two_rpow _ hζ, two_mul_cube_div_two_rpow _ hζ,
    show (3 : ℝ) * (-1 / 3) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg_one,
    show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one]; field_simp [hζ.ne']; ring
/-- Reduced KdV field of `mchSimAlgPMinus2` at $Z = 2\zeta^3$ equals `mchSimAlgVbarMinus2`. -/
theorem mchSimReducedKdVField_mchSimAlgPMinus2 {ζ : ℝ} (hζ : 0 < ζ) :
    mchSimReducedKdVField (-2) mchSimAlgPMinus2 (2 * ζ ^ 3) = mchSimAlgVbarMinus2 ζ := by
  have hZ : 0 < 2 * ζ ^ 3 := by positivity
  have hd := hasDerivAt_add' ((hasDerivAt_half_rpow (-1 / 3) hZ).const_mul (1 / 3 : ℝ))
    (hasDerivAt_half_rpow (1 / 3) hZ)
  have hP : mchSimAlgPMinus2 (2 * ζ ^ 3) = 1 / (3 * ζ) + ζ := by
    rw [mchSimAlgPMinus2, two_mul_cube_div_two_rpow _ hζ, two_mul_cube_div_two_rpow _ hζ,
      show (3 : ℝ) * (-1 / 3) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg_one,
      show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one]; ring
  have hP' : deriv mchSimAlgPMinus2 (2 * ζ ^ 3) = -1 / (18 * ζ ^ 4) + 1 / (6 * ζ ^ 2) := by
    rw [show mchSimAlgPMinus2 = fun W : ℝ ↦ 1 / 3 * (W / 2) ^ (-1 / 3 : ℝ) + (W / 2) ^ (1 / 3 : ℝ)
      from rfl, hd.deriv, two_mul_cube_div_two_rpow _ hζ, two_mul_cube_div_two_rpow _ hζ,
      show (3 : ℝ) * (-1 / 3 - 1) = ((-4 : ℤ) : ℝ) by norm_num,
      show (3 : ℝ) * (1 / 3 - 1) = ((-2 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast, Real.rpow_intCast]
    simp only [zpow_neg, zpow_ofNat]; ring
  rw [mchSimReducedKdVField_def, hP, hP', mchSimAlgVbarMinus2]; simp only [zpow_neg, zpow_ofNat]
  field_simp [hζ.ne', (by positivity : 0 < 1 / (3 * ζ) + ζ).ne']; ring
/-- Algebraic tau function $\sigma_0(\zeta) = \zeta^{-5/24}\exp(-\frac{9}{8}\zeta^4)$. -/
@[simp, grind =] noncomputable def mchSimAlgTau0 (ζ : ℝ) : ℝ :=
  ζ ^ (-5 / 24 : ℝ) * Real.exp (-9 / 8 * ζ ^ 4)
/-- Algebraic tau function $\sigma_{-2}(\zeta)$ at $a = -2$. -/
@[simp, grind =] noncomputable def mchSimAlgTauMinus2 (ζ : ℝ) : ℝ :=
  ζ ^ (7 / 24 : ℝ) * Real.exp (-9 / 8 * ζ ^ 4 - 3 / 2 * ζ ^ 2)
/-- Algebraic reduced mKdV field $\tilde{v}(\zeta) = -\frac{1}{6}\zeta^{-3} + \zeta^{-1}$. -/
@[simp, grind =] noncomputable def mchSimAlgVtilde0 (ζ : ℝ) : ℝ :=
  -1 / 6 * ζ ^ (-3 : ℤ) + ζ ^ (-1 : ℤ)
/-- Solution $F(\zeta) = \zeta^2 + \frac{1}{3}$ of the second-degree ODE at $\alpha = -1/2$. -/
@[simp, grind =] noncomputable def mchSimAlgF0 (ζ : ℝ) : ℝ := ζ ^ 2 + 1 / 3
/-- At $Z = 2\zeta^3$ ($\zeta > 0$), `mchSimVtildeFromP mchSimAlgP0` equals `mchSimAlgVtilde0`. -/
theorem mchSimVtildeFromP_mchSimAlgP0 {ζ : ℝ} (hζ : 0 < ζ) :
    mchSimVtildeFromP mchSimAlgP0 (2 * ζ ^ 3) = mchSimAlgVtilde0 ζ := by
  rw [mchSimVtildeFromP_def, mchSimAlgP0_two_mul_cube hζ, deriv_mchSimAlgP0_two_mul_cube hζ,
    mchSimAlgVtilde0]; simp only [zpow_neg, zpow_ofNat]; field_simp [hζ.ne']; ring
/-- At $Z = 2\zeta^3$ ($\zeta > 0$), `mchSimFFromP (-1 / 2) mchSimAlgP0` equals `mchSimAlgF0`. -/
theorem mchSimFFromP_mchSimAlgP0 {ζ : ℝ} (hζ : 0 < ζ) :
    mchSimFFromP (-1 / 2) mchSimAlgP0 (2 * ζ ^ 3) = mchSimAlgF0 ζ := by
  rw [mchSimFFromP_def, mchSimAlgP0_two_mul_cube hζ, deriv_mchSimAlgP0_two_mul_cube hζ, mchSimAlgF0]
  field_simp [hζ.ne']; ring
/-- Parametric mCH similarity profile $U(\zeta) = \zeta + \frac{1}{6\zeta}$ at $\alpha = -1/2$. -/
@[simp, grind =] noncomputable def mchSimAlgU (ζ : ℝ) : ℝ := ζ + 1 / (6 * ζ)
/-- Parametric mCH similarity coordinate $z(\zeta) = 3\zeta^2 - \log\zeta$ at $\alpha = -1/2$. -/
@[simp, grind =] noncomputable def mchSimAlgZ (ζ : ℝ) : ℝ := 3 * ζ ^ 2 - Real.log ζ
/-- For $\zeta > 0$, $2(\log\sigma_0(\zeta) - \log\sigma_{-2}(\zeta)) = 3\zeta^2 - \log\zeta$. -/
theorem mchSimAlgZ_eq_two_sub_log_tau {ζ : ℝ} (hζ : 0 < ζ) :
    2 * (Real.log (mchSimAlgTau0 ζ) - Real.log (mchSimAlgTauMinus2 ζ)) = mchSimAlgZ ζ := by
  rw [mchSimAlgTau0, mchSimAlgTauMinus2,
    Real.log_mul (Real.rpow_pos_of_pos hζ _).ne' (Real.exp_pos _).ne',
    Real.log_mul (Real.rpow_pos_of_pos hζ _).ne' (Real.exp_pos _).ne',
    Real.log_rpow hζ, Real.log_rpow hζ, Real.log_exp, Real.log_exp, mchSimAlgZ]; ring
private noncomputable def algTauLogModel (c₁ c₂ c₃ w : ℝ) : ℝ :=
  c₁ * (Real.log w - Real.log 2) + c₂ * (w / 2) ^ (4 / 3 : ℝ) + c₃ * (w / 2) ^ (2 / 3 : ℝ)
private theorem deriv_algTauLogModel (c₁ c₂ c₃ : ℝ) {w : ℝ} (hw : 0 < w) :
    deriv (algTauLogModel c₁ c₂ c₃) w =
      c₁ * w⁻¹ + 2 / 3 * c₂ * (w / 2) ^ (1 / 3 : ℝ) + 1 / 3 * c₃ * (w / 2) ^ (-1 / 3 : ℝ) := by
  have hd := hasDerivAt_add' (hasDerivAt_add'
    (((Real.hasDerivAt_log hw.ne').sub_const (Real.log 2)).const_mul c₁)
    ((hasDerivAt_half_rpow (4 / 3) hw).const_mul c₂))
    ((hasDerivAt_half_rpow (2 / 3) hw).const_mul c₃)
  rw [show algTauLogModel c₁ c₂ c₃ = fun y ↦ c₁ * (Real.log y - Real.log 2) +
    c₂ * (y / 2) ^ (4 / 3 : ℝ) + c₃ * (y / 2) ^ (2 / 3 : ℝ) from rfl, hd.deriv]; norm_num; ring
private theorem deriv_deriv_algTauLogModel_two_mul_cube (c₁ c₂ c₃ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    deriv (deriv (algTauLogModel c₁ c₂ c₃)) (2 * ζ ^ 3) =
      -c₁ / (4 * ζ ^ 6) + c₂ / (9 * ζ ^ 2) - c₃ / (18 * ζ ^ 4) := by
  have hZ : 0 < 2 * ζ ^ 3 := by positivity
  have h_ev : deriv (algTauLogModel c₁ c₂ c₃) =ᶠ[𝓝 (2 * ζ ^ 3)] fun w ↦
      c₁ * w⁻¹ + 2 / 3 * c₂ * (w / 2) ^ (1 / 3 : ℝ) + 1 / 3 * c₃ * (w / 2) ^ (-1 / 3 : ℝ) :=
    (lt_mem_nhds hZ).mono fun w hw ↦ deriv_algTauLogModel c₁ c₂ c₃ hw
  have hd2 := hasDerivAt_add' (hasDerivAt_add' ((hasDerivAt_inv hZ.ne').const_mul c₁)
    ((hasDerivAt_half_rpow (1 / 3) hZ).const_mul (2 / 3 * c₂)))
    ((hasDerivAt_half_rpow (-1 / 3) hZ).const_mul (1 / 3 * c₃))
  rw [h_ev.deriv_eq, hd2.deriv, two_mul_cube_div_two_rpow (1 / 3 - 1) hζ,
    two_mul_cube_div_two_rpow (-1 / 3 - 1) hζ,
    show (3 : ℝ) * (1 / 3 - 1) = ((-2 : ℤ) : ℝ) by norm_num,
    show (3 : ℝ) * (-1 / 3 - 1) = ((-4 : ℤ) : ℝ) by norm_num,
    Real.rpow_intCast, Real.rpow_intCast]
  simp only [zpow_neg, zpow_ofNat]; field_simp [hζ.ne']; ring
private theorem rpow_third_pow {u : ℝ} (hu : 0 < u) {n : ℕ} {q : ℝ}
    (hq : 1 / 3 * (n : ℝ) = q) : (u ^ (1 / 3 : ℝ)) ^ n = u ^ q := by
  rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hu.le, hq]
/-- Second logarithmic derivative identity for $\sigma_0((Z/2)^{1/3})$ at $Z = 2\zeta^3$. -/
theorem mchSimAlgTau0_log_deriv2 {ζ : ℝ} (hζ : 0 < ζ) :
    2 * deriv (deriv (fun w ↦ Real.log (mchSimAlgTau0 ((w / 2) ^ (1 / 3 : ℝ))))) (2 * ζ ^ 3) =
      mchSimAlgVbar0 ζ := by
  have h_ev : (fun w ↦ Real.log (mchSimAlgTau0 ((w / 2) ^ (1 / 3 : ℝ)))) =ᶠ[𝓝 (2 * ζ ^ 3)]
      algTauLogModel (-5 / 72) (-9 / 8) 0 := by
    filter_upwards [lt_mem_nhds (by positivity : 0 < 2 * ζ ^ 3)] with w hw
    have hu := div_pos hw zero_lt_two; have hu3 := Real.rpow_pos_of_pos hu (1 / 3 : ℝ)
    rw [mchSimAlgTau0, Real.log_mul (Real.rpow_pos_of_pos hu3 _).ne' (Real.exp_pos _).ne',
      Real.log_rpow hu3, Real.log_rpow hu, Real.log_div hw.ne' two_ne_zero, Real.log_exp,
      rpow_third_pow hu (q := 4 / 3) (by norm_num), algTauLogModel]; ring
  rw [h_ev.deriv.deriv_eq, deriv_deriv_algTauLogModel_two_mul_cube _ _ _ hζ, mchSimAlgVbar0]
  simp only [zpow_neg, zpow_ofNat]; field_simp [hζ.ne']; ring
/-- Second logarithmic derivative identity for $\sigma_{-2}((Z/2)^{1/3})$ at $Z = 2\zeta^3$. -/
theorem mchSimAlgTauMinus2_log_deriv2 {ζ : ℝ} (hζ : 0 < ζ) :
    2 * deriv (deriv fun w ↦ Real.log (mchSimAlgTauMinus2 ((w / 2) ^ (1 / 3 : ℝ)))) (2 * ζ ^ 3) =
      mchSimAlgVbarMinus2 ζ := by
  have h_ev : (fun w ↦ Real.log (mchSimAlgTauMinus2 ((w / 2) ^ (1 / 3 : ℝ)))) =ᶠ[𝓝 (2 * ζ ^ 3)]
      algTauLogModel (7 / 72) (-9 / 8) (-3 / 2) := by
    filter_upwards [lt_mem_nhds (by positivity : 0 < 2 * ζ ^ 3)] with w hw
    have hu := div_pos hw zero_lt_two; have hu3 := Real.rpow_pos_of_pos hu (1 / 3 : ℝ)
    rw [mchSimAlgTauMinus2, Real.log_mul (Real.rpow_pos_of_pos hu3 _).ne' (Real.exp_pos _).ne',
      Real.log_rpow hu3, Real.log_rpow hu, Real.log_div hw.ne' two_ne_zero, Real.log_exp,
      rpow_third_pow hu (q := 4 / 3) (by norm_num), rpow_third_pow hu (q := 2 / 3) (by norm_num),
      algTauLogModel]; ring
  rw [h_ev.deriv.deriv_eq, deriv_deriv_algTauLogModel_two_mul_cube _ _ _ hζ, mchSimAlgVbarMinus2]
  simp only [zpow_neg, zpow_ofNat]; field_simp [hζ.ne']; ring
/-- For $\zeta > 0$, $\sigma_0((Z/2)^{1/3})$ and $\sigma_{-2}((Z/2)^{1/3})$ satisfy `IsMCHKdVTau`
at $Z = 2\zeta^3$ for `mchSimAlgP0` and `mchSimAlgPMinus2`. -/
theorem isMCHKdVTau_mchSimAlgTau0_and_tauMinus2 {ζ : ℝ} (hζ : 0 < ζ) :
    IsMCHKdVTau (mchSimReducedKdVField 0 mchSimAlgP0)
      (fun w ↦ mchSimAlgTau0 ((w / 2) ^ (1 / 3 : ℝ))) (2 * ζ ^ 3) ∧
    IsMCHKdVTau (mchSimReducedKdVField (-2) mchSimAlgPMinus2)
      (fun w ↦ mchSimAlgTauMinus2 ((w / 2) ^ (1 / 3 : ℝ))) (2 * ζ ^ 3) :=
  ⟨(mchSimReducedKdVField_mchSimAlgP0 hζ).trans (mchSimAlgTau0_log_deriv2 hζ).symm,
   (mchSimReducedKdVField_mchSimAlgPMinus2 hζ).trans (mchSimAlgTauMinus2_log_deriv2 hζ).symm⟩
private theorem deriv_mchSimAlg_tauRatio_unscaled {ζ : ℝ} (hζ : 0 < ζ) :
    deriv (fun w ↦ Real.log (mchSimAlgTau0 ((w / 2) ^ (1 / 3 : ℝ)) /
      mchSimAlgTauMinus2 ((w / 2) ^ (1 / 3 : ℝ)))) (2 * ζ ^ 3) =
      -1 / (12 * ζ ^ 3) + 1 / (2 * ζ) := by
  have hZ : 0 < 2 * ζ ^ 3 := by positivity
  have h_ev : (fun w ↦ Real.log (mchSimAlgTau0 ((w / 2) ^ (1 / 3 : ℝ)) /
      mchSimAlgTauMinus2 ((w / 2) ^ (1 / 3 : ℝ)))) =ᶠ[𝓝 (2 * ζ ^ 3)]
      algTauLogModel (-1 / 6) 0 (3 / 2) := by
    filter_upwards [lt_mem_nhds hZ] with w hw
    have hu := div_pos hw zero_lt_two; have hu3 := Real.rpow_pos_of_pos hu (1 / 3 : ℝ)
    have hτ0 : mchSimAlgTau0 ((w / 2) ^ (1 / 3 : ℝ)) ≠ 0 := by rw [mchSimAlgTau0]; positivity
    have hτm2 : mchSimAlgTauMinus2 ((w / 2) ^ (1 / 3 : ℝ)) ≠ 0 := by
      rw [mchSimAlgTauMinus2]; positivity
    rw [Real.log_div hτ0 hτm2,
      show Real.log (mchSimAlgTau0 ((w / 2) ^ (1 / 3 : ℝ))) -
        Real.log (mchSimAlgTauMinus2 ((w / 2) ^ (1 / 3 : ℝ))) = 1 / 2 *
        mchSimAlgZ ((w / 2) ^ (1 / 3 : ℝ)) by linarith [mchSimAlgZ_eq_two_sub_log_tau hu3],
      mchSimAlgZ, rpow_third_pow hu (q := 2 / 3) (by norm_num), Real.log_rpow hu,
      Real.log_div hw.ne' two_ne_zero, algTauLogModel]; ring
  rw [h_ev.deriv_eq, deriv_algTauLogModel _ _ _ hZ, two_mul_cube_div_two_rpow (-1 / 3) hζ,
    show (3 : ℝ) * (-1 / 3) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg_one]
  field_simp [hζ.ne']; ring
/-- Repaired scaled tau-ratio derivative identity at $Z = 2\zeta^3$ ($\zeta > 0$). -/
theorem mchSimAlg_tauRatio_two_mul_deriv_eq {ζ : ℝ} (hζ : 0 < ζ) :
    2 * deriv (fun w ↦ Real.log (mchSimAlgTau0 ((w / 2) ^ (1 / 3 : ℝ)) /
      mchSimAlgTauMinus2 ((w / 2) ^ (1 / 3 : ℝ)))) (2 * ζ ^ 3) = -1 / (6 * ζ ^ 3) + 1 / ζ := by
  rw [deriv_mchSimAlg_tauRatio_unscaled hζ]; field_simp [hζ.ne']; ring
/-- Scaled tau-ratio logarithmic derivative equals `mchSimAlgVtilde0 ζ` at $Z = 2\zeta^3$. -/
theorem mchSimAlg_tauRatio_two_mul_deriv_eq_vtilde0 {ζ : ℝ} (hζ : 0 < ζ) :
    2 * deriv (fun w ↦ Real.log (mchSimAlgTau0 ((w / 2) ^ (1 / 3 : ℝ)) /
      mchSimAlgTauMinus2 ((w / 2) ^ (1 / 3 : ℝ)))) (2 * ζ ^ 3) = mchSimAlgVtilde0 ζ := by
  rw [mchSimAlg_tauRatio_two_mul_deriv_eq hζ, mchSimAlgVtilde0]
  simp only [zpow_neg, zpow_ofNat]; field_simp [hζ.ne']
/-- Counterexample at $\zeta = 1, Z = 2$ to the unscaled tau-ratio identity ($5/12 \neq 5/6$). -/
theorem mchSimAlg_tauRatio_unscaled_deriv_ne_at_two :
    deriv (fun w ↦ Real.log (mchSimAlgTau0 ((w / 2) ^ (1 / 3 : ℝ)) /
      mchSimAlgTauMinus2 ((w / 2) ^ (1 / 3 : ℝ)))) 2 = 5 / 12 ∧
      mchSimAlgVtilde0 1 = 5 / 6 ∧
      deriv (fun w ↦ Real.log (mchSimAlgTau0 ((w / 2) ^ (1 / 3 : ℝ)) /
        mchSimAlgTauMinus2 ((w / 2) ^ (1 / 3 : ℝ)))) 2 ≠ -1 / (6 * (1 : ℝ) ^ 3) + 1 / (1 : ℝ) ∧
      deriv (fun w ↦ Real.log (mchSimAlgTau0 ((w / 2) ^ (1 / 3 : ℝ)) /
        mchSimAlgTauMinus2 ((w / 2) ^ (1 / 3 : ℝ)))) 2 ≠ mchSimAlgVtilde0 1 := by
  have hd : deriv (fun w ↦ Real.log (mchSimAlgTau0 ((w / 2) ^ (1 / 3 : ℝ)) /
      mchSimAlgTauMinus2 ((w / 2) ^ (1 / 3 : ℝ)))) 2 = 5 / 12 := by
    convert deriv_mchSimAlg_tauRatio_unscaled zero_lt_one using 2 <;> norm_num
  have hv : mchSimAlgVtilde0 1 = 5 / 6 := by simp [mchSimAlgVtilde0]; norm_num
  refine ⟨hd, hv, ?_, ?_⟩ <;> rw [hd] <;> norm_num [hv]
private theorem hasDerivAt_mchSimAlgZ {ζ : ℝ} (hζ : ζ ≠ 0) :
    HasDerivAt mchSimAlgZ (6 * ζ - ζ⁻¹) ζ := by
  rw [show mchSimAlgZ = fun y : ℝ ↦ 3 * y ^ 2 - Real.log y from rfl]
  convert hasDerivAt_sub' ((hasDerivAt_sq (hasDerivAt_id' ζ)).const_mul 3)
    (Real.hasDerivAt_log hζ) using 1; ring
private theorem hasDerivAt_mchSimAlgU {ζ : ℝ} (hζ : ζ ≠ 0) :
    HasDerivAt mchSimAlgU (1 - 1 / (6 * ζ ^ 2)) ζ := by
  rw [show mchSimAlgU = fun w : ℝ ↦ w + (1 / 6 : ℝ) * w⁻¹ by ext w; simp [mchSimAlgU]; ring]
  convert hasDerivAt_add' (hasDerivAt_id' ζ) ((hasDerivAt_inv hζ).const_mul (1 / 6)) using 1; ring
private theorem six_sq_sub_one_eq_zero_iff {ζ : ℝ} (hζ : 0 < ζ) :
    6 * ζ ^ 2 - 1 = 0 ↔ ζ = 1 / Real.sqrt 6 := by
  have h6 : (0 : ℝ) < 6 := by norm_num
  refine ⟨fun h ↦ (sq_eq_sq₀ hζ.le (div_pos zero_lt_one (Real.sqrt_pos.mpr h6)).le).mp ?_, ?_⟩
  · rw [div_pow, one_pow, Real.sq_sqrt h6.le]; linarith
  · rintro rfl; rw [div_pow, one_pow, Real.sq_sqrt h6.le]; norm_num
/-- Tangent component $\frac{\mathrm{d}z}{\mathrm{d}\zeta} = 6\zeta - \zeta^{-1}$. -/
theorem deriv_mchSimAlgZ {ζ : ℝ} (hζ : ζ ≠ 0) : deriv mchSimAlgZ ζ = 6 * ζ - ζ⁻¹ :=
  (hasDerivAt_mchSimAlgZ hζ).deriv
/-- Tangent component $\frac{\mathrm{d}U}{\mathrm{d}\zeta} = 1 - \frac{1}{6\zeta^2}$. -/
theorem deriv_mchSimAlgU {ζ : ℝ} (hζ : ζ ≠ 0) : deriv mchSimAlgU ζ = 1 - 1 / (6 * ζ ^ 2) :=
  (hasDerivAt_mchSimAlgU hζ).deriv
/-- For $\zeta > 0$, $\frac{\mathrm{d}z}{\mathrm{d}\zeta} = 0$ iff $\zeta = 1 / \sqrt{6}$. -/
theorem deriv_mchSimAlgZ_eq_zero_iff {ζ : ℝ} (hζ : 0 < ζ) :
    deriv mchSimAlgZ ζ = 0 ↔ ζ = 1 / Real.sqrt 6 := by
  rw [deriv_mchSimAlgZ hζ.ne', ← six_sq_sub_one_eq_zero_iff hζ,
    show 6 * ζ - ζ⁻¹ = (6 * ζ ^ 2 - 1) / ζ by field_simp [hζ.ne'], div_eq_zero_iff,
    or_iff_left hζ.ne']
/-- For $\zeta > 0$, $\frac{\mathrm{d}U}{\mathrm{d}\zeta} = 0$ iff $\zeta = 1 / \sqrt{6}$. -/
theorem deriv_mchSimAlgU_eq_zero_iff {ζ : ℝ} (hζ : 0 < ζ) :
    deriv mchSimAlgU ζ = 0 ↔ ζ = 1 / Real.sqrt 6 := by
  rw [deriv_mchSimAlgU hζ.ne', ← six_sq_sub_one_eq_zero_iff hζ,
    show 1 - 1 / (6 * ζ ^ 2) = (6 * ζ ^ 2 - 1) / (6 * ζ ^ 2) by field_simp [hζ.ne'],
    div_eq_zero_iff, or_iff_left (by positivity : 6 * ζ ^ 2 ≠ 0)]
private theorem mchSimAlgZ_deriv_ne_zero {w : ℝ} (hw : 0 < w) (hc : w ≠ 1 / Real.sqrt 6) :
    6 * w - w⁻¹ ≠ 0 := deriv_mchSimAlgZ hw.ne' ▸ mt (deriv_mchSimAlgZ_eq_zero_iff hw).mp hc
/-- Cusp coordinates $(z, U) = (\tfrac{1}{2}(1 + \log 6), 2/\sqrt{6})$ at $\zeta = 1/\sqrt{6}$. -/
theorem mchSimAlg_cusp_coords :
    mchSimAlgZ (1 / Real.sqrt 6) = 1 / 2 * (1 + Real.log 6) ∧
      mchSimAlgU (1 / Real.sqrt 6) = 2 / Real.sqrt 6 := by
  have h6 : (0 : ℝ) < 6 := by norm_num
  refine ⟨?_, by
    rw [mchSimAlgU]; field_simp [(Real.sqrt_pos.mpr h6).ne']; linarith [Real.sq_sqrt h6.le]⟩
  rw [mchSimAlgZ, div_pow, one_pow, Real.sq_sqrt h6.le, one_div (Real.sqrt 6), Real.log_inv,
    Real.sqrt_eq_rpow, Real.log_rpow h6]; ring
private theorem mchSimAlg_profileM_identity {w : ℝ} (hw : w ≠ 0) (h6w : 6 * w ^ 2 - 1 ≠ 0) :
    w + 1 / (6 * w) - -1 / (6 * w * (6 * w ^ 2 - 1)) = 6 * w ^ 3 / (6 * w ^ 2 - 1) := by
  have : w ^ 2 * 6 - 1 ≠ 0 := fun h ↦ h6w (by linear_combination h)
  field_simp; ring
/-- Away from the cusp $\zeta = 1/\sqrt{6}$ ($\zeta > 0$), any $U$ parameterized by
$U(\mathrm{mchSimAlgZ}(w)) = \mathrm{mchSimAlgU}(w)$ near $\zeta$ solves the mCH ODEs. -/
theorem mchSimAlg_solves_thirdOrderODE (U : ℝ → ℝ) (ζ : ℝ) (hζ : 0 < ζ)
    (hcusp : ζ ≠ 1 / Real.sqrt 6) (hU : DifferentiableAt ℝ U (mchSimAlgZ ζ))
    (hU1 : DifferentiableAt ℝ (deriv U) (mchSimAlgZ ζ))
    (hU2 : DifferentiableAt ℝ (deriv (deriv U)) (mchSimAlgZ ζ))
    (hparam : ∀ᶠ w in 𝓝 ζ, DifferentiableAt ℝ U (mchSimAlgZ w) ∧
      DifferentiableAt ℝ (deriv U) (mchSimAlgZ w) ∧ U (mchSimAlgZ w) = mchSimAlgU w) :
    deriv U (mchSimAlgZ ζ) = 1 / (6 * ζ) ∧
      mchSimProfileM U (mchSimAlgZ ζ) = 6 * ζ ^ 3 / (6 * ζ ^ 2 - 1) ∧
      mchSimProfileF U (mchSimAlgZ ζ) = mchSimAlgF0 ζ ∧
      mchSimMomentumResidual (-1 / 2) U (mchSimAlgZ ζ) = 0 ∧
      mchSimThirdOrderResidual (-1 / 2) U (mchSimAlgZ ζ) = 0 := by
  have h_not_cusp := (lt_mem_nhds hζ).and (eventually_ne_nhds hcusp)
  have hU'_ev : ∀ᶠ w in 𝓝 ζ, deriv U (mchSimAlgZ w) = 1 / (6 * w) := by
    filter_upwards [hparam, hparam.eventually_nhds, h_not_cusp] with w
      ⟨hUw, _, _⟩ hw_ev ⟨hw_pos, hw_cusp⟩
    have h_d_eq := eq_of_hasDerivAt_eventuallyEq
      (hasDerivAt_comp' w hUw.hasDerivAt (hasDerivAt_mchSimAlgZ hw_pos.ne'))
      (hasDerivAt_mchSimAlgU hw_pos.ne') (hw_ev.mono fun y hy ↦ hy.2.2)
    apply mul_right_cancel₀ (mchSimAlgZ_deriv_ne_zero hw_pos hw_cusp)
    rw [h_d_eq]; field_simp [hw_pos.ne']
  have hU'ζ : deriv U (mchSimAlgZ ζ) = 1 / (6 * ζ) := hU'_ev.self_of_nhds
  have h6ζ : 6 * ζ ^ 2 - 1 ≠ 0 := mt (six_sq_sub_one_eq_zero_iff hζ).mp hcusp
  have hU''_ev : ∀ᶠ w in 𝓝 ζ, 0 < w ∧ 6 * w ^ 2 - 1 ≠ 0 ∧
      deriv (deriv U) (mchSimAlgZ w) = -1 / (6 * w * (6 * w ^ 2 - 1)) := by
    filter_upwards [hparam, h_not_cusp, hU'_ev.eventually_nhds] with w
      ⟨_, hU1w, _⟩ ⟨hw_pos, hw_cusp⟩ hU'w_ev
    have h6w : 6 * w ^ 2 - 1 ≠ 0 := mt (six_sq_sub_one_eq_zero_iff hw_pos).mp hw_cusp
    have h_rhs : HasDerivAt (fun y : ℝ ↦ 1 / (6 * y)) (-1 / (6 * w ^ 2)) w := by
      rw [show (fun y : ℝ ↦ 1 / (6 * y)) = fun y ↦ (1 / 6 : ℝ) * y⁻¹ by ext y; ring]
      convert (hasDerivAt_inv hw_pos.ne').const_mul (1 / 6 : ℝ) using 1; ring
    have h_d_eq := eq_of_hasDerivAt_eventuallyEq
      (hasDerivAt_comp' w hU1w.hasDerivAt (hasDerivAt_mchSimAlgZ hw_pos.ne')) h_rhs hU'w_ev
    refine ⟨hw_pos, h6w, mul_right_cancel₀ (mchSimAlgZ_deriv_ne_zero hw_pos hw_cusp) ?_⟩
    rw [h_d_eq]; field_simp [hw_pos.ne', h6w]
  have hUζ : U (mchSimAlgZ ζ) = mchSimAlgU ζ := hparam.self_of_nhds.2.2
  have hMζ : mchSimProfileM U (mchSimAlgZ ζ) = 6 * ζ ^ 3 / (6 * ζ ^ 2 - 1) := by
    rw [mchSimProfileM_def, hUζ, hU''_ev.self_of_nhds.2.2, mchSimAlgU]
    exact mchSimAlg_profileM_identity hζ.ne' h6ζ
  have hFζ : mchSimProfileF U (mchSimAlgZ ζ) = mchSimAlgF0 ζ := by
    rw [mchSimProfileF_def, hUζ, hU'ζ, mchSimAlgU, mchSimAlgF0]; field_simp [hζ.ne']; ring
  have h_inv_ev : ∀ᶠ w in 𝓝 ζ, (U (mchSimAlgZ w) - deriv (deriv U) (mchSimAlgZ w)) *
      (U (mchSimAlgZ w) ^ 2 - deriv U (mchSimAlgZ w) ^ 2 + (-1 / 2)) = w ^ 3 := by
    filter_upwards [hparam, hU'_ev, hU''_ev] with w ⟨_, _, hUw⟩ hU'w ⟨hw_pos, h6w, hU''w⟩
    have hMw : U (mchSimAlgZ w) - deriv (deriv U) (mchSimAlgZ w) =
        6 * w ^ 3 / (6 * w ^ 2 - 1) := by
      rw [hUw, hU''w, mchSimAlgU]; exact mchSimAlg_profileM_identity hw_pos.ne' h6w
    have hFw : U (mchSimAlgZ w) ^ 2 - deriv U (mchSimAlgZ w) ^ 2 + (-1 / 2) =
        (6 * w ^ 2 - 1) / 6 := by rw [hUw, hU'w, mchSimAlgU]; field_simp [hw_pos.ne']; ring
    rw [hMw, hFw, div_mul_div_cancel₀ h6w]; ring
  have hG : DifferentiableAt ℝ
      (fun y ↦ (U y - deriv (deriv U) y) * (U y ^ 2 - deriv U y ^ 2 + (-1 / 2))) (mchSimAlgZ ζ) :=
    (hU.sub hU2).mul (((hU.pow 2).sub (hU1.pow 2)).add (differentiableAt_const (-1 / 2)))
  have h_dG := eq_of_hasDerivAt_eventuallyEq
    (hasDerivAt_comp' ζ hG.hasDerivAt (hasDerivAt_mchSimAlgZ hζ.ne'))
    ((hasDerivAt_id' ζ).pow 3) h_inv_ev
  have h_mom : mchSimMomentumResidual (-1 / 2) U (mchSimAlgZ ζ) = 0 := by
    rw [← mchSimMomentumResidual_eq_deriv_compact (-1 / 2) U (mchSimAlgZ ζ) hU hU1 hU2]
    apply mul_right_cancel₀ (mchSimAlgZ_deriv_ne_zero hζ hcusp); rw [sub_mul, h_dG]
    change 3 * ζ ^ (3 - 1) * 1 - 1 / 2 * mchSimProfileM U (mchSimAlgZ ζ) * (6 * ζ - ζ⁻¹) =
      0 * (6 * ζ - ζ⁻¹)
    have : ζ ^ 2 * 6 - 1 ≠ 0 := fun h ↦ h6ζ (by linear_combination h)
    rw [hMζ]; norm_num; field_simp; ring
  exact ⟨hU'ζ, hMζ, hFζ, h_mom,
    (mchSimThirdOrderResidual_eq_mchSimMomentumResidual (-1 / 2) U _ hU hU2).trans h_mom⟩
/-- Smoothness ($C^\infty$) of `mchSimAlgZ` away from $\zeta = 0$. -/
theorem contDiffAt_mchSimAlgZ {ζ : ℝ} (hζ : ζ ≠ 0) : ContDiffAt ℝ ∞ mchSimAlgZ ζ :=
  show ContDiffAt ℝ ∞ (fun w ↦ 3 * w ^ 2 - Real.log w) ζ from
    (contDiffAt_const.mul (contDiffAt_id.pow 2)).sub (Real.contDiffAt_log.mpr hζ)
/-- Smoothness ($C^\infty$) of `mchSimAlgU` away from $\zeta = 0$. -/
theorem contDiffAt_mchSimAlgU {ζ : ℝ} (hζ : ζ ≠ 0) : ContDiffAt ℝ ∞ mchSimAlgU ζ :=
  show ContDiffAt ℝ ∞ (fun w ↦ w + 1 / (6 * w)) ζ from contDiffAt_id.add
    (contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id) (mul_ne_zero (by norm_num) hζ))
/-- Strict derivative of `mchSimAlgZ` away from $\zeta = 0$. -/
theorem hasStrictDerivAt_mchSimAlgZ {ζ : ℝ} (hζ : ζ ≠ 0) :
    HasStrictDerivAt mchSimAlgZ (6 * ζ - ζ⁻¹) ζ :=
  (contDiffAt_mchSimAlgZ hζ).hasStrictDerivAt (hasDerivAt_mchSimAlgZ hζ) (by simp)
/-- Away from the cusp $\zeta_0 = 1/\sqrt{6}$ ($\zeta_0 > 0$), local inversion of `mchSimAlgZ`
constructs a genuine $C^\infty$ similarity profile $U$ satisfying all hypotheses of
`mchSimAlg_solves_thirdOrderODE` and solving `mchSimThirdOrderODE (-1 / 2) U` locally. -/
theorem mchSimAlg_exists_smooth_localProfile {ζ₀ : ℝ} (hζ₀ : 0 < ζ₀)
    (hcusp : ζ₀ ≠ 1 / Real.sqrt 6) :
    ∃ U : ℝ → ℝ, ContDiffAt ℝ ∞ U (mchSimAlgZ ζ₀) ∧ U (mchSimAlgZ ζ₀) = mchSimAlgU ζ₀ ∧
      deriv U (mchSimAlgZ ζ₀) = 1 / (6 * ζ₀) ∧
      (∀ᶠ w in 𝓝 ζ₀, DifferentiableAt ℝ U (mchSimAlgZ w) ∧
        DifferentiableAt ℝ (deriv U) (mchSimAlgZ w) ∧ U (mchSimAlgZ w) = mchSimAlgU w) ∧
      ∀ᶠ z in 𝓝 (mchSimAlgZ ζ₀), ContDiffAt ℝ ∞ U z ∧
        mchSimMomentumResidual (-1 / 2) U z = 0 ∧ mchSimThirdOrderODE (-1 / 2) U z := by
  have hne := mchSimAlgZ_deriv_ne_zero hζ₀ hcusp
  have hsZ := hasStrictDerivAt_mchSimAlgZ hζ₀.ne'
  let φ := (hsZ.hasStrictFDerivAt_equiv hne).toOpenPartialHomeomorph mchSimAlgZ
  have hζ₀_src : ζ₀ ∈ φ.source :=
    (hsZ.hasStrictFDerivAt_equiv hne).mem_toOpenPartialHomeomorph_source
  have hz₀_tgt : mchSimAlgZ ζ₀ ∈ φ.target :=
    (hsZ.hasStrictFDerivAt_equiv hne).image_mem_toOpenPartialHomeomorph_target
  have hφ_z0 : φ.symm (mchSimAlgZ ζ₀) = ζ₀ := φ.left_inv hζ₀_src
  let U : ℝ → ℝ := fun z ↦ mchSimAlgU (φ.symm z)
  have hU_cd_on : ∀ {z : ℝ}, z ∈ φ.target → 0 < φ.symm z → φ.symm z ≠ 1 / Real.sqrt 6 →
      ContDiffAt ℝ ∞ U z := fun hz hw_pos hw_cusp ↦
    (contDiffAt_mchSimAlgU hw_pos.ne').comp _ (φ.contDiffAt_symm_deriv
      (mchSimAlgZ_deriv_ne_zero hw_pos hw_cusp) hz
      (hasDerivAt_mchSimAlgZ hw_pos.ne') (contDiffAt_mchSimAlgZ hw_pos.ne'))
  have hU_cd0 : ContDiffAt ℝ ∞ U (mchSimAlgZ ζ₀) :=
    hU_cd_on hz₀_tgt (hφ_z0.symm ▸ hζ₀) (hφ_z0.symm ▸ hcusp)
  have hparam_on : ∀ {w : ℝ}, w ∈ φ.source → 0 < w → w ≠ 1 / Real.sqrt 6 →
      ∀ᶠ y in 𝓝 w, DifferentiableAt ℝ U (mchSimAlgZ y) ∧
        DifferentiableAt ℝ (deriv U) (mchSimAlgZ y) ∧ U (mchSimAlgZ y) = mchSimAlgU y := by
    intro w hw_src hw_pos hw_cusp
    filter_upwards [φ.open_source.mem_nhds hw_src, lt_mem_nhds hw_pos,
      eventually_ne_nhds hw_cusp] with y hy_src hy_pos hy_cusp
    have hy_inv : φ.symm (mchSimAlgZ y) = y := φ.left_inv hy_src
    have hd := contDiffAt_three_diffs
      (hU_cd_on (φ.map_source hy_src) (hy_inv.symm ▸ hy_pos) (hy_inv.symm ▸ hy_cusp))
    exact ⟨hd.1, hd.2.1, congrArg mchSimAlgU hy_inv⟩
  have hparam0 := hparam_on hζ₀_src hζ₀ hcusp
  have hd0_all := contDiffAt_three_diffs hU_cd0
  obtain ⟨hd0, _, _, _, _⟩ :=
    mchSimAlg_solves_thirdOrderODE U ζ₀ hζ₀ hcusp hd0_all.1 hd0_all.2.1 hd0_all.2.2 hparam0
  have hsymm_tendsto : Tendsto φ.symm (𝓝 (mchSimAlgZ ζ₀)) (𝓝 ζ₀) := by
    have ht := (φ.continuousAt_symm hz₀_tgt).tendsto
    rwa [hφ_z0] at ht
  refine ⟨U, hU_cd0, congrArg mchSimAlgU hφ_z0, hd0, hparam0, ?_⟩
  filter_upwards [φ.open_target.mem_nhds hz₀_tgt,
    hsymm_tendsto.eventually (lt_mem_nhds hζ₀),
    hsymm_tendsto.eventually (eventually_ne_nhds hcusp)] with z hz_tgt hw_pos hw_cusp
  have hz_eq : mchSimAlgZ (φ.symm z) = z := φ.right_inv hz_tgt
  have hU_cdz := hU_cd_on hz_tgt hw_pos hw_cusp
  have hd3 := contDiffAt_three_diffs (hz_eq.symm ▸ hU_cdz)
  obtain ⟨_, _, _, hmom, hthird⟩ := mchSimAlg_solves_thirdOrderODE U (φ.symm z) hw_pos hw_cusp
    hd3.1 hd3.2.1 hd3.2.2 (hparam_on (φ.map_target hz_tgt) hw_pos hw_cusp)
  rw [hz_eq] at hmom hthird; exact ⟨hU_cdz, hmom, hthird⟩
private theorem mchSimCoord_tendsto_nhds (α x₀ t₀ : ℝ) (ht₀ : 0 < t₀) :
    Tendsto (fun p : ℝ × ℝ ↦ mchSimCoord α p.1 p.2) (𝓝 (x₀, t₀)) (𝓝 (mchSimCoord α x₀ t₀)) := by
  have hc : ContinuousAt (fun p : ℝ × ℝ ↦ p.1 + α * (Real.log ∘ Prod.snd) p) (x₀, t₀) :=
    continuousAt_fst.add (continuousAt_const.mul
      ((Real.continuousAt_log ht₀.ne').comp (x := (x₀, t₀)) continuousAt_snd))
  simpa only [mchSimCoord_def, Function.comp_apply] using hc.tendsto
/-- Concrete $C^\infty$ profile at $\zeta_0 = 1$ ($z_0 = 3$, $U(3) = 7/6$) whose spacetime ansatz
$u(x,t) = t^{-1/2}U(x - \tfrac{1}{2}\log t)$ solves both mCH PDE forms near $(3, 1)$. -/
theorem mchSimAlg_spacetime_sol_near_three_one :
    ∃ U : ℝ → ℝ, ContDiffAt ℝ ∞ U 3 ∧ U 3 = 7 / 6 ∧ deriv U 3 = 1 / 6 ∧
      (∀ᶠ z in 𝓝 3, mchSimThirdOrderODE (-1 / 2) U z) ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (3, 1), 0 < p.2 ∧
        mchMomentumResidual (mchSimAnsatz (-1 / 2) U) p.1 p.2 = 0 ∧
        mchExpandedResidual (mchSimAnsatz (-1 / 2) U) p.1 p.2 = 0 := by
  have hcusp1 : (1 : ℝ) ≠ 1 / Real.sqrt 6 :=
    mt (six_sq_sub_one_eq_zero_iff zero_lt_one).mpr (by norm_num)
  obtain ⟨U, hU3, hUval, hdU3, _, hODE3⟩ :=
    mchSimAlg_exists_smooth_localProfile zero_lt_one hcusp1
  rw [show mchSimAlgZ 1 = 3 by simp [mchSimAlgZ]] at hU3 hUval hdU3 hODE3
  rw [show mchSimAlgU 1 = 7 / 6 by simp [mchSimAlgU]; norm_num] at hUval; rw [mul_one] at hdU3
  have hct := mchSimCoord_tendsto_nhds (-1 / 2) 3 1 zero_lt_one
  rw [show mchSimCoord (-1 / 2) 3 1 = 3 by simp] at hct
  refine ⟨U, hU3, hUval, hdU3, hODE3.mono fun z hz ↦ hz.2.2, ?_⟩
  filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds zero_lt_one),
    hct.eventually hODE3] with ⟨x, t⟩ ht ⟨hUzt, hmom, hthird⟩
  obtain ⟨hd0, hd1, hd2⟩ := contDiffAt_three_diffs hUzt
  exact ⟨ht,
    by rw [mchMomentumResidual_mchSimAnsatz (-1 / 2) U x t ht hd0 hd1 hd2, hmom, mul_zero],
    by rw [mchExpandedResidual_mchSimAnsatz (-1 / 2) U x t ht hd0 hd1 hd2,
      (mchSimThirdOrderODE_iff _ _ _).mp hthird, mul_zero]⟩
private noncomputable def algTau0Z (Z : ℝ) : ℝ := mchSimAlgTau0 ((Z / 2) ^ (1 / 3 : ℝ))
private noncomputable def algTauMinus2Z (Z : ℝ) : ℝ := mchSimAlgTauMinus2 ((Z / 2) ^ (1 / 3 : ℝ))
/-- Concrete smooth witness for Theorem 2.6 on Example 2.7 at
$\alpha = -1 / 2$, $a = 0$, $Z_0 = 2$ ($\zeta_0 = 1$, $z_0 = 3$, $U(3) = 7 / 6$): the algebraic
Painlevé III solution `mchSimAlgP0` and tau functions $\sigma_0, \sigma_{-2}$ satisfy all
hypotheses of `mchSimParametric_tau_solves_thirdOrderODE` and
`mchSimParametric_localInverse_solves_mch`, yielding a local $C^\infty$ similarity profile $U$
solving `mchSimThirdOrderODE (-1 / 2) U` near $3$ and both mCH PDE forms near $(3, 1)$. -/
theorem mchSimParametric_tau_smooth_witness_exists :
    let σ₀ : ℝ → ℝ := fun Z ↦ mchSimAlgTau0 ((Z / 2) ^ (1 / 3 : ℝ))
    let σ_m2 : ℝ → ℝ := fun Z ↦ mchSimAlgTauMinus2 ((Z / 2) ^ (1 / 3 : ℝ))
    let z_param : ℝ → ℝ := mchSimCoordZFromTau σ₀ σ_m2 0
    ∃ U : ℝ → ℝ,
      z_param 2 = 3 ∧
      ContDiffAt ℝ ∞ U 3 ∧
      U 3 = 7 / 6 ∧
      (∀ᶠ Z in 𝓝 (2 : ℝ), U (z_param Z) =
        mchSimProfileUFromF (-1 / 2) (mchSimFFromP (-1 / 2) mchSimAlgP0) Z) ∧
      mchSimMomentumResidual (-1 / 2) U (z_param 2) = 0 ∧
      mchSimThirdOrderODE (-1 / 2) U (z_param 2) ∧
      (∀ᶠ z in 𝓝 (3 : ℝ), mchSimThirdOrderODE (-1 / 2) U z) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 ((3 : ℝ), (1 : ℝ)), 0 < p.2 ∧
        mchMomentumResidual (mchSimAnsatz (-1 / 2) U) p.1 p.2 = 0 ∧
        mchExpandedResidual (mchSimAnsatz (-1 / 2) U) p.1 p.2 = 0) := by
  dsimp only
  change ∃ U : ℝ → ℝ,
    mchSimCoordZFromTau algTau0Z algTauMinus2Z 0 2 = 3 ∧ ContDiffAt ℝ ∞ U 3 ∧ U 3 = 7 / 6 ∧
    (∀ᶠ Z in 𝓝 (2 : ℝ), U (mchSimCoordZFromTau algTau0Z algTauMinus2Z 0 Z) =
      mchSimProfileUFromF (-1 / 2) (mchSimFFromP (-1 / 2) mchSimAlgP0) Z) ∧
    mchSimMomentumResidual (-1 / 2) U (mchSimCoordZFromTau algTau0Z algTauMinus2Z 0 2) = 0 ∧
    mchSimThirdOrderODE (-1 / 2) U (mchSimCoordZFromTau algTau0Z algTauMinus2Z 0 2) ∧
    (∀ᶠ z in 𝓝 (3 : ℝ), mchSimThirdOrderODE (-1 / 2) U z) ∧
    (∀ᶠ p : ℝ × ℝ in 𝓝 ((3 : ℝ), (1 : ℝ)), 0 < p.2 ∧
      mchMomentumResidual (mchSimAnsatz (-1 / 2) U) p.1 p.2 = 0 ∧
      mchExpandedResidual (mchSimAnsatz (-1 / 2) U) p.1 p.2 = 0)
  have hcube : ∀ {Z : ℝ}, 0 < Z → 2 * ((Z / 2) ^ (1 / 3 : ℝ)) ^ 3 = Z := fun {Z} hZ ↦ by
    rw [rpow_third_pow (div_pos hZ zero_lt_two) (q := 1) (by norm_num), Real.rpow_one]; ring
  have hτ_pos : ∀ {Z : ℝ}, 0 < Z →
      algTau0Z Z ≠ 0 ∧ algTauMinus2Z Z ≠ 0 ∧
      DifferentiableAt ℝ algTau0Z Z ∧ DifferentiableAt ℝ algTauMinus2Z Z ∧
      mchSimVtildeFromP mchSimAlgP0 Z =
        deriv (fun Y ↦ 2 * Real.log (algTau0Z Y / algTauMinus2Z Y)) Z := by
    intro Z hZ
    set ζ := (Z / 2) ^ (1 / 3 : ℝ)
    have hζ : 0 < ζ := Real.rpow_pos_of_pos (div_pos hZ zero_lt_two) _
    have hζ_diff : DifferentiableAt ℝ (fun Y : ℝ ↦ (Y / 2) ^ (1 / 3 : ℝ)) Z :=
      (hasDerivAt_half_rpow (1 / 3) hZ).differentiableAt
    have h0_diff : DifferentiableAt ℝ mchSimAlgTau0 ζ :=
      (Real.differentiableAt_rpow_const_of_ne (-5 / 24) hζ.ne').mul
        (Real.differentiable_exp.differentiableAt.comp ζ
          ((differentiableAt_id.pow 4).const_mul (-9 / 8)))
    have hm2_diff : DifferentiableAt ℝ mchSimAlgTauMinus2 ζ :=
      (Real.differentiableAt_rpow_const_of_ne (7 / 24) hζ.ne').mul
        (Real.differentiable_exp.differentiableAt.comp ζ
          (((differentiableAt_id.pow 4).const_mul (-9 / 8)).sub
            ((differentiableAt_id.pow 2).const_mul (3 / 2))))
    refine ⟨(mul_pos (Real.rpow_pos_of_pos hζ _) (Real.exp_pos _)).ne',
      (mul_pos (Real.rpow_pos_of_pos hζ _) (Real.exp_pos _)).ne',
      h0_diff.comp Z hζ_diff, hm2_diff.comp Z hζ_diff, ?_⟩
    rw [← hcube hZ, mchSimVtildeFromP_mchSimAlgP0 hζ, deriv_const_mul_field]
    exact (mchSimAlg_tauRatio_two_mul_deriv_eq_vtilde0 hζ).symm
  have hP_sm : ContDiffAt ℝ ∞ mchSimAlgP0 2 :=
    (contDiffAt_id.div_const 2).rpow_const_of_ne (by norm_num)
  have h2_eq : (2 : ℝ) = 2 * 1 ^ 3 := by norm_num
  have hP2_val : mchSimAlgP0 2 = 1 := by rw [h2_eq]; exact mchSimAlgP0_two_mul_cube zero_lt_one
  have hP'2_val : deriv mchSimAlgP0 2 = 1 / 6 := by
    rw [h2_eq, deriv_mchSimAlgP0_two_mul_cube zero_lt_one]; norm_num
  have hode_ev : ∀ᶠ Y in 𝓝 (2 : ℝ),
      mchSimPainleveIIIODE (mchSimParamA (-1 / 2)) mchSimAlgP0 Y := by
    filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 2)] with Y hY
    rw [show mchSimParamA (-1 / 2) = 0 by rw [mchSimParamA_def]; norm_num]
    exact mchSimAlgP0_solves_painleveIIIODE hY
  have hz_ev : ∀ᶠ Y in 𝓝 (2 : ℝ),
      HasDerivAt (mchSimCoordZFromTau algTau0Z algTauMinus2Z 0)
        (mchSimVtildeFromP mchSimAlgP0 Y) Y := by
    filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 2)] with Y hY
    obtain ⟨h1, h2, hd1, hd2, hvt⟩ := hτ_pos hY
    rw [deriv_const_mul_field] at hvt
    exact (hasDerivAt_mchSimCoordZFromTau_of_tau_logDeriv (-1 / 2) mchSimAlgP0
      algTau0Z algTauMinus2Z 0 Y hY.ne' h1 h2 hd1 hd2 hvt).1
  obtain ⟨U, V, hV_nhds, hU_sm, hparam, hode_V, hpde⟩ :=
    mchSimParametric_localInverse_solves_mch (-1 / 2) mchSimAlgP0
      (mchSimCoordZFromTau algTau0Z algTauMinus2Z 0) (Z₀ := 2)
      (by norm_num) (by rw [hP2_val]; norm_num) (by rw [hP'2_val]; norm_num) hP_sm hode_ev hz_ev
  have hz2 : mchSimCoordZFromTau algTau0Z algTauMinus2Z 0 2 = 3 := by
    have h1 : (2 / 2 : ℝ) ^ (1 / 3 : ℝ) = 1 := by norm_num
    rw [mchSimCoordZFromTau_def, algTau0Z, algTauMinus2Z, h1, add_zero, ← mul_sub,
      mchSimAlgZ_eq_two_sub_log_tau zero_lt_one, mchSimAlgZ]
    simp
  have hU3 : U 3 = 7 / 6 := by
    let f0 : ℝ → ℝ := fun W ↦ (W / 2) ^ (2 / 3 : ℝ) + 1 / 3
    have hf0_d : ∀ {W : ℝ}, 0 < W → HasDerivAt f0 (1 / 3 * (W / 2) ^ (-1 / 3 : ℝ)) W := by
      intro W hW
      convert (hasDerivAt_half_rpow (2 / 3) hW).add_const (1 / 3 : ℝ) using 1; norm_num
    have hF_ev : mchSimFFromP (-1 / 2) mchSimAlgP0 =ᶠ[𝓝 (2 : ℝ)] f0 := by
      filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 2)] with W hW
      have hζ : 0 < (W / 2) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (div_pos hW zero_lt_two) _
      conv_lhs => rw [← hcube hW, mchSimFFromP_mchSimAlgP0 hζ]
      rw [mchSimAlgF0, rpow_third_pow (div_pos hW zero_lt_two) (q := 2 / 3) (by norm_num)]
    have hdF_ev : deriv (mchSimFFromP (-1 / 2) mchSimAlgP0) =ᶠ[𝓝 (2 : ℝ)]
        fun W ↦ 1 / 3 * (W / 2) ^ (-1 / 3 : ℝ) := by
      filter_upwards [hF_ev.eventually_nhds, lt_mem_nhds (by norm_num : (0 : ℝ) < 2)] with W hW1 hW
      rw [Filter.EventuallyEq.deriv_eq hW1, (hf0_d hW).deriv]
    have hd2F : deriv (deriv (mchSimFFromP (-1 / 2) mchSimAlgP0)) 2 = -1 / 18 := by
      rw [Filter.EventuallyEq.deriv_eq hdF_ev,
        ((hasDerivAt_half_rpow (-1 / 3) (by norm_num : (0 : ℝ) < 2)).const_mul (1 / 3)).deriv]
      norm_num
    rw [← hz2, hparam.self_of_nhds, mchSimProfileUFromF_def, hF_ev.self_of_nhds, hd2F]
    dsimp only [f0]; rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.one_rpow]; norm_num
  have hU_Z := hz_ev.self_of_nhds.continuousAt.eventually (contDiffAt_eventually_three_diffs hU_sm)
  have hP_Z : ∀ᶠ W in 𝓝 (2 : ℝ), DifferentiableAt ℝ mchSimAlgP0 W ∧
      DifferentiableAt ℝ (deriv mchSimAlgP0) W :=
    ((hP_sm.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun _ h ↦
      ⟨diffAt_of_contDiffAt h (by norm_num), diffAt_deriv_of_contDiffAt h le_rfl⟩
  obtain ⟨hmom2, hthird2⟩ := mchSimParametric_tau_solves_thirdOrderODE (-1 / 2) mchSimAlgP0
    U algTau0Z algTauMinus2Z 0 (Z₀ := 2) (by norm_num) (by rw [hP2_val]; norm_num)
    (by rw [hP'2_val]; norm_num) (hP_Z.mono fun _ h ↦ h.1) (hP_Z.mono fun _ h ↦ h.2) hode_ev
    ((lt_mem_nhds (by norm_num : (0 : ℝ) < 2)).mono fun _ h ↦ hτ_pos h)
    (hU_Z.mono fun _ h ↦ h.1) (hU_Z.mono fun _ h ↦ h.2.1) hU_Z.self_of_nhds.2.2 hparam
  have hct : Tendsto (fun p : ℝ × ℝ ↦ mchSimCoord (-1 / 2) p.1 p.2) (𝓝 (3, 1))
      (𝓝 (mchSimCoordZFromTau algTau0Z algTauMinus2Z 0 2)) := by
    have h0 := mchSimCoord_tendsto_nhds (-1 / 2) 3 1 zero_lt_one
    rw [show mchSimCoord (-1 / 2) 3 1 = 3 by simp] at h0
    simpa only [hz2] using h0
  refine ⟨U, hz2, by rwa [← hz2], hU3, hparam, hmom2, hthird2,
    mem_of_superset (by rwa [← hz2] : V ∈ 𝓝 (3 : ℝ)) hode_V, ?_⟩
  filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds zero_lt_one),
    hct.eventually hV_nhds] with ⟨x, t⟩ ht hmem
  exact ⟨ht, hpde x t ht hmem⟩
/-- Small-$\zeta$ coordinate limit: $z(\zeta) \to +\infty$ as $\zeta \to 0^+$. -/
theorem mchSimAlgZ_tendsto_nhdsGT_zero : Tendsto mchSimAlgZ (𝓝[>] 0) atTop := by
  have h1 : Continuous (fun ζ : ℝ ↦ 3 * ζ ^ 2) := by fun_prop
  rw [show mchSimAlgZ = fun ζ ↦ 3 * ζ ^ 2 + -Real.log ζ by ext; simp [mchSimAlgZ, sub_eq_add_neg]]
  exact Filter.Tendsto.add_atTop (by simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds)
    (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
/-- Small-$\zeta$ profile limit: $U(\zeta) \to +\infty$ as $\zeta \to 0^+$. -/
theorem mchSimAlgU_tendsto_nhdsGT_zero : Tendsto mchSimAlgU (𝓝[>] 0) atTop := by
  rw [show mchSimAlgU = fun ζ ↦ ζ + (1 / 6 : ℝ) * ζ⁻¹ by ext ζ; simp [mchSimAlgU]; ring]
  exact Filter.Tendsto.add_atTop ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds)
    (tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num))
/-- Exponential branch asymptotics $U(\zeta) / (\tfrac{1}{6}e^{z(\zeta)}) \to 1$ at $0^+$. -/
theorem mchSimAlgU_asymptotic_nhdsGT_zero :
    Tendsto (fun ζ ↦ mchSimAlgU ζ / (1 / 6 * Real.exp (mchSimAlgZ ζ))) (𝓝[>] 0) (𝓝 1) := by
  have h_eq : (fun ζ ↦ mchSimAlgU ζ / (1 / 6 * Real.exp (mchSimAlgZ ζ))) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ζ ↦ (6 * ζ ^ 2 + 1) * Real.exp (-3 * ζ ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with ζ (hζ : 0 < ζ)
    rw [mchSimAlgU, mchSimAlgZ, sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hζ,
      show -3 * ζ ^ 2 = -(3 * ζ ^ 2) by ring, Real.exp_neg]
    field_simp [hζ.ne', (Real.exp_pos (3 * ζ ^ 2)).ne']
  have h_cont : Continuous (fun ζ : ℝ ↦ (6 * ζ ^ 2 + 1) * Real.exp (-3 * ζ ^ 2)) := by fun_prop
  have h_lim : Tendsto (fun ζ : ℝ ↦ (6 * ζ ^ 2 + 1) * Real.exp (-3 * ζ ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    convert (h_cont.tendsto 0).mono_left nhdsWithin_le_nhds using 2; simp
  exact h_lim.congr' h_eq.symm
/-- Large-$\zeta$ coordinate limit: $z(\zeta) \to +\infty$ as $\zeta \to +\infty$. -/
theorem mchSimAlgZ_tendsto_atTop : Tendsto mchSimAlgZ atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop zero_lt_two)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with ζ hζ
  rw [id_eq, mchSimAlgZ]; nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0 < ζ)]
/-- Large-$\zeta$ profile limit: $U(\zeta) \to +\infty$ as $\zeta \to +\infty$. -/
theorem mchSimAlgU_tendsto_atTop : Tendsto mchSimAlgU atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ζ hζ
  rw [id_eq, mchSimAlgU]; linarith [show 0 ≤ 1 / (6 * ζ) by positivity]
/-- Algebraic branch asymptotics $U(\zeta) / \sqrt{z(\zeta)/3} \to 1$ as $\zeta \to +\infty$. -/
theorem mchSimAlgU_asymptotic_atTop :
    Tendsto (fun ζ ↦ mchSimAlgU ζ / Real.sqrt (mchSimAlgZ ζ / 3)) atTop (𝓝 1) := by
  have h_eq : (fun ζ ↦ mchSimAlgU ζ / Real.sqrt (mchSimAlgZ ζ / 3)) =ᶠ[atTop]
      fun ζ ↦ (1 + 1 / 6 * (ζ ^ 2)⁻¹) / Real.sqrt (1 - 1 / 3 * (Real.log ζ / ζ ^ 2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ζ hζ
    rw [show mchSimAlgZ ζ / 3 = ζ ^ 2 * (1 - 1 / 3 * (Real.log ζ / ζ ^ 2)) by
      rw [mchSimAlgZ]; field_simp [hζ.ne'], Real.sqrt_mul (sq_nonneg ζ), Real.sqrt_sq hζ.le,
      mchSimAlgU]; field_simp [hζ.ne']
  have h_inv : Tendsto (fun ζ : ℝ ↦ (ζ ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have h_log : Tendsto (fun ζ : ℝ ↦ Real.log ζ / ζ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
      ((eventually_ge_atTop (1 : ℝ)).mono fun ζ hζ ↦
        div_nonneg (Real.log_nonneg hζ) (sq_nonneg ζ))
      ((eventually_ge_atTop (1 : ℝ)).mono fun ζ hζ ↦ ?_)
    have hpos : 0 < ζ := by linarith
    exact (div_le_div_of_nonneg_right (le_trans (Real.log_le_sub_one_of_pos hpos) (by linarith))
      (sq_nonneg ζ)).trans_eq (by field_simp [hpos.ne'])
  have h_num : Tendsto (fun ζ : ℝ ↦ 1 + 1 / 6 * (ζ ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (h_inv.const_mul (1 / 6 : ℝ))
  have h_den : Tendsto (fun ζ : ℝ ↦ Real.sqrt (1 - 1 / 3 * (Real.log ζ / ζ ^ 2))) atTop (𝓝 1) :=
    (by simpa using Real.continuous_sqrt.tendsto 1 : Tendsto Real.sqrt (𝓝 1) (𝓝 1)).comp
      (by simpa using tendsto_const_nhds.sub (h_log.const_mul (1 / 3 : ℝ)))
  have h_d := h_num.div h_den one_ne_zero; rw [div_one] at h_d; exact h_d.congr' h_eq.symm


end Papers.arxiv_2205_14767
