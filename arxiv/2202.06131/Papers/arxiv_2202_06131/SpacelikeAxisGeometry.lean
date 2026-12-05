module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López,
   "Rotational $K^\alpha$-translators in Minkowski space", arXiv:2202.06131,
   https://arxiv.org/abs/2202.06131. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06131.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Extrinsic Differential Geometry of Spacelike-Axis Rotational Surfaces in Minkowski 3-Space

Computes the coordinate tangent vectors, first fundamental forms, causal characters, canonical unit
normal fields (and uniqueness up to sign `± 1`), second fundamental forms, and exact Gauss
curvatures for both rotational parametrizations with spacelike rotation axis `ℝ e₁` in
$\mathbb{R}_1^3$:
- `rotSpacelikeAxisHyperbolicParam` (`\eqref{p21}`, generating curve in the `xz`-plane), and
- `rotSpacelikeAxisCosineParam` (`\eqref{p22}`, generating curve in the `xy`-plane).

## Main declarations

- **Hyperbolic parametrization `\eqref{p21}`**: `rotSpacelikeAxisHyperbolic_coordPartial_zero`,
  `rotSpacelikeAxisHyperbolic_coordPartial_one`, `rotSpacelikeAxisHyperbolic_firstFundForm_det`,
  `rotSpacelikeAxisHyperbolic_spacelike_iff`, `rotSpacelikeAxisHyperbolic_timelike_iff`,
  `rotSpacelikeAxisHyperbolicSpacelikeNormal`, `rotSpacelikeAxisHyperbolicTimelikeNormal`,
  `rotSpacelikeAxisHyperbolic_unitNormal_eq_pos_or_neg`,
  `rotSpacelikeAxisHyperbolic_gaussCurv_spacelike`,
  `rotSpacelikeAxisHyperbolic_gaussCurv_timelike`.
- **Hyperbolic-cosine parametrization `\eqref{p22}`**: `rotSpacelikeAxisCosine_coordPartial_zero`,
  `rotSpacelikeAxisCosine_coordPartial_one`, `rotSpacelikeAxisCosine_firstFundForm_det`,
  `rotSpacelikeAxisCosine_isTimelike`, `rotSpacelikeAxisCosine_not_spacelike`,
  `rotSpacelikeAxisCosineNormal`, `rotSpacelikeAxisCosine_unitNormal_eq_pos_or_neg`,
  `rotSpacelikeAxisCosine_gaussCurv`.

## Source correspondence

- `main.tex` (`arXiv:2202.06131`):
  - Section 2: induced metrics and causal character for `\eqref{p21}` and
    `\eqref{p22}`.
  - Section 3.2 (`\eqref{n-spacelike}`): `rotSpacelikeAxisHyperbolicSpacelikeNormal` and
    `K = +f' f'' / (r (f'^2 - 1)^2)` (repaired sign).
  - Section 4.2 (lines 542, 602): `rotSpacelikeAxisHyperbolicTimelikeNormal` and
    `rotSpacelikeAxisCosineNormal`, with `K = +f' f'' / (r (1 - f'^2)^2)` (repaired sign) and
    `K = +f' f'' / (r (1 + f'^2)^2)`.

## Formalization Notes

- For `\eqref{p21}`, `main.tex` (lines 297 and 542) states `K = -f' f'' / (r (f'^2 - 1)^2)` and
  `K = -f' f'' / (r (1 - f'^2)^2)`, whereas direct calculation gives `+f' f'' / (r (f'^2 - 1)^2)`
  and `+f' f'' / (r (1 - f'^2)^2)`. See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2202_06131

private lemma hasDerivAt_fin3 {a b c : ℝ → ℝ} {a' b' c' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s ↦ (![a s, b s, c s] : Fin 3 → ℝ)) ![a', b', c'] t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using ha
  · simpa using hb
  · simpa using hc

private lemma minkowski3Inner_vec3 (a b c d e f : ℝ) :
    minkowski3Inner ![a, b, c] ![d, e, f] = a * d + b * e - c * f := by
  rw [minkowski3Inner_apply]; rfl

/-! ### 1. Spacelike Axis, `xz`-Plane Parametrization `\eqref{p21}` -/

section SpacelikeAxisHyperbolicGeom

/-- Coordinate partial `∂_r X(r, θ) = (f'(r), sinh θ, cosh θ)` for
`rotSpacelikeAxisHyperbolicParam`. -/
theorem rotSpacelikeAxisHyperbolic_coordPartial_zero {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) :
    PseudoEuclidean.coordPartial 0 (rotSpacelikeAxisHyperbolicParam f) x =
      ![deriv f (x 0), Real.sinh (x 1), Real.cosh (x 1)] := by
  have h1 : HasDerivAt (fun s ↦ s * Real.sinh (x 1)) (Real.sinh (x 1)) (x 0) := by
    simpa using (hasDerivAt_id (x 0)).mul_const (Real.sinh (x 1))
  have h2 : HasDerivAt (fun s ↦ s * Real.cosh (x 1)) (Real.cosh (x 1)) (x 0) := by
    simpa using (hasDerivAt_id (x 0)).mul_const (Real.cosh (x 1))
  have h := hasDerivAt_fin3 hf.hasDerivAt h1 h2
  simpa [rotSpacelikeAxisHyperbolicParam_def, Function.update] using h.coordPartial_eq

/-- Coordinate partial `∂_θ X(r, θ) = (0, r cosh θ, r sinh θ)` for
`rotSpacelikeAxisHyperbolicParam`. -/
theorem rotSpacelikeAxisHyperbolic_coordPartial_one (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    PseudoEuclidean.coordPartial 1 (rotSpacelikeAxisHyperbolicParam f) x =
      ![0, x 0 * Real.cosh (x 1), x 0 * Real.sinh (x 1)] := by
  have h0 : HasDerivAt (fun _ : ℝ ↦ f (x 0)) 0 (x 1) := hasDerivAt_const (x 1) _
  have h1 : HasDerivAt (fun θ ↦ x 0 * Real.sinh θ) (x 0 * Real.cosh (x 1)) (x 1) := by
    convert (Real.hasDerivAt_sinh (x 1)).const_mul (x 0) using 1
  have h2 : HasDerivAt (fun θ ↦ x 0 * Real.cosh θ) (x 0 * Real.sinh (x 1)) (x 1) := by
    convert (Real.hasDerivAt_cosh (x 1)).const_mul (x 0) using 1
  have h := hasDerivAt_fin3 h0 h1 h2
  have h' : HasDerivAt (fun θ ↦ rotSpacelikeAxisHyperbolicParam f (Function.update x 1 θ))
      ![0, x 0 * Real.cosh (x 1), x 0 * Real.sinh (x 1)] (x 1) := by
    simpa [rotSpacelikeAxisHyperbolicParam_def, Function.update] using h
  exact h'.coordPartial_eq

/-- First fundamental form entries and determinant `EG - F² = r² (f'(r)² - 1)` for
`rotSpacelikeAxisHyperbolicParam`. -/
theorem rotSpacelikeAxisHyperbolic_firstFundForm_det {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) :
    PseudoEuclidean.firstFundForm minkowski3Sign (rotSpacelikeAxisHyperbolicParam f) x 0 0 =
        deriv f (x 0) ^ 2 - 1 ∧
      PseudoEuclidean.firstFundForm minkowski3Sign (rotSpacelikeAxisHyperbolicParam f) x 0 1 = 0 ∧
      PseudoEuclidean.firstFundForm minkowski3Sign (rotSpacelikeAxisHyperbolicParam f) x 1 1 =
        x 0 ^ 2 ∧
      (PseudoEuclidean.firstFundForm minkowski3Sign (rotSpacelikeAxisHyperbolicParam f) x).det =
        x 0 ^ 2 * (deriv f (x 0) ^ 2 - 1) := by
  have hp0 := rotSpacelikeAxisHyperbolic_coordPartial_zero hf
  have hp1 := rotSpacelikeAxisHyperbolic_coordPartial_one f x
  have hg00 : PseudoEuclidean.firstFundForm minkowski3Sign
      (rotSpacelikeAxisHyperbolicParam f) x 0 0 = deriv f (x 0) ^ 2 - 1 := by
    rw [PseudoEuclidean.firstFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hp0, minkowski3Inner_vec3]
    linear_combination -Real.cosh_sq_sub_sinh_sq (x 1)
  have hg01 : PseudoEuclidean.firstFundForm minkowski3Sign
      (rotSpacelikeAxisHyperbolicParam f) x 0 1 = 0 := by
    rw [PseudoEuclidean.firstFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hp0, hp1, minkowski3Inner_vec3]
    ring
  have hg11 : PseudoEuclidean.firstFundForm minkowski3Sign
      (rotSpacelikeAxisHyperbolicParam f) x 1 1 = x 0 ^ 2 := by
    rw [PseudoEuclidean.firstFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hp1, minkowski3Inner_vec3]
    linear_combination x 0 ^ 2 * Real.cosh_sq_sub_sinh_sq (x 1)
  have hg10 : PseudoEuclidean.firstFundForm minkowski3Sign
      (rotSpacelikeAxisHyperbolicParam f) x 1 0 = 0 := by
    rw [PseudoEuclidean.firstFundForm_comm, hg01]
  refine ⟨hg00, hg01, hg11, ?_⟩
  rw [det_fin2_of_diag hg01 hg10, hg00, hg11]
  ring

theorem rotSpacelikeAxisHyperbolic_spacelike_iff {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) (hr : x 0 ≠ 0) :
    IsSpacelikeSurfaceAt (rotSpacelikeAxisHyperbolicParam f) x ↔ 1 < deriv f (x 0) ^ 2 := by
  rw [isSpacelikeSurfaceAt_iff, (rotSpacelikeAxisHyperbolic_firstFundForm_det hf).2.2.2]
  have hr2 : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hr
  constructor
  · intro h; nlinarith
  · intro h; exact mul_pos hr2 (sub_pos.mpr h)

theorem rotSpacelikeAxisHyperbolic_timelike_iff {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) (hr : x 0 ≠ 0) :
    IsTimelikeSurfaceAt (rotSpacelikeAxisHyperbolicParam f) x ↔ deriv f (x 0) ^ 2 < 1 := by
  rw [isTimelikeSurfaceAt_iff, (rotSpacelikeAxisHyperbolic_firstFundForm_det hf).2.2.2]
  have hr2 : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hr
  constructor
  · intro h; nlinarith
  · intro h; exact mul_neg_of_pos_of_neg hr2 (sub_neg.mpr h)

/-- Canonical spacelike-regime unit normal `\eqref{n-spacelike}`:
`N(r, θ) = -(1 / √(f'(r)² - 1)) (1, f'(r) sinh θ, f'(r) cosh θ)`. -/
noncomputable def rotSpacelikeAxisHyperbolicSpacelikeNormal (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    Fin 3 → ℝ :=
  (-(1 / Real.sqrt (deriv f (x 0) ^ 2 - 1))) •
    ![1, deriv f (x 0) * Real.sinh (x 1), deriv f (x 0) * Real.cosh (x 1)]

theorem rotSpacelikeAxisHyperbolicSpacelikeNormal_def (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    rotSpacelikeAxisHyperbolicSpacelikeNormal f x =
      (-(1 / Real.sqrt (deriv f (x 0) ^ 2 - 1))) •
        ![1, deriv f (x 0) * Real.sinh (x 1), deriv f (x 0) * Real.cosh (x 1)] := rfl

/-- Canonical timelike-regime unit normal for `\eqref{p21}`:
`N(r, θ) = (1 / √(1 - f'(r)²)) (1, f'(r) sinh θ, f'(r) cosh θ)`. -/
noncomputable def rotSpacelikeAxisHyperbolicTimelikeNormal (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    Fin 3 → ℝ :=
  (1 / Real.sqrt (1 - deriv f (x 0) ^ 2)) •
    ![1, deriv f (x 0) * Real.sinh (x 1), deriv f (x 0) * Real.cosh (x 1)]

theorem rotSpacelikeAxisHyperbolicSpacelikeNormal_isUnitNormalAt {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) (hsp : 1 < deriv f (x 0) ^ 2) :
    PseudoEuclidean.IsUnitNormalAt minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f) x ∧
    minkowski3Inner (rotSpacelikeAxisHyperbolicSpacelikeNormal f x)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f x) = -1 := by
  have h1 : 0 < deriv f (x 0) ^ 2 - 1 := sub_pos.mpr hsp
  have hsq : Real.sqrt (deriv f (x 0) ^ 2 - 1) ^ 2 = deriv f (x 0) ^ 2 - 1 :=
    Real.sq_sqrt (le_of_lt h1)
  have hne : Real.sqrt (deriv f (x 0) ^ 2 - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1)
  have hinner : minkowski3Inner (rotSpacelikeAxisHyperbolicSpacelikeNormal f x)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f x) = -1 := by
    rw [rotSpacelikeAxisHyperbolicSpacelikeNormal, minkowski3Inner_smul_left,
      minkowski3Inner_smul_right, minkowski3Inner_vec3]
    have hhyp : 1 * 1 + (deriv f (x 0) * Real.sinh (x 1)) * (deriv f (x 0) * Real.sinh (x 1)) -
        (deriv f (x 0) * Real.cosh (x 1)) * (deriv f (x 0) * Real.cosh (x 1)) =
        -(deriv f (x 0) ^ 2 - 1) := by
      linear_combination -deriv f (x 0) ^ 2 * Real.cosh_sq_sub_sinh_sq (x 1)
    rw [hhyp]
    field_simp [hne]
    linarith [hsq]
  refine ⟨⟨?_, fun i ↦ ?_⟩, hinner⟩
  · change minkowski3Inner _ _ ^ 2 = 1
    rw [hinner]; norm_num
  · fin_cases i <;> dsimp
    · change minkowski3Inner _ _ = 0
      rw [rotSpacelikeAxisHyperbolic_coordPartial_zero hf,
        rotSpacelikeAxisHyperbolicSpacelikeNormal, minkowski3Inner_smul_right,
        minkowski3Inner_vec3]
      have hz : deriv f (x 0) * 1 + Real.sinh (x 1) * (deriv f (x 0) * Real.sinh (x 1)) -
          Real.cosh (x 1) * (deriv f (x 0) * Real.cosh (x 1)) = 0 := by
        linear_combination -deriv f (x 0) * Real.cosh_sq_sub_sinh_sq (x 1)
      rw [hz, mul_zero]
    · change minkowski3Inner _ _ = 0
      rw [rotSpacelikeAxisHyperbolic_coordPartial_one,
        rotSpacelikeAxisHyperbolicSpacelikeNormal, minkowski3Inner_smul_right,
        minkowski3Inner_vec3]
      ring

theorem rotSpacelikeAxisHyperbolicTimelikeNormal_isUnitNormalAt {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) (htm : deriv f (x 0) ^ 2 < 1) :
    PseudoEuclidean.IsUnitNormalAt minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicTimelikeNormal f) x ∧
    minkowski3Inner (rotSpacelikeAxisHyperbolicTimelikeNormal f x)
      (rotSpacelikeAxisHyperbolicTimelikeNormal f x) = 1 := by
  have h1 : 0 < 1 - deriv f (x 0) ^ 2 := sub_pos.mpr htm
  have hsq : Real.sqrt (1 - deriv f (x 0) ^ 2) ^ 2 = 1 - deriv f (x 0) ^ 2 :=
    Real.sq_sqrt (le_of_lt h1)
  have hne : Real.sqrt (1 - deriv f (x 0) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1)
  have hinner : minkowski3Inner (rotSpacelikeAxisHyperbolicTimelikeNormal f x)
      (rotSpacelikeAxisHyperbolicTimelikeNormal f x) = 1 := by
    rw [rotSpacelikeAxisHyperbolicTimelikeNormal, minkowski3Inner_smul_left,
      minkowski3Inner_smul_right, minkowski3Inner_vec3]
    have hhyp : 1 * 1 + (deriv f (x 0) * Real.sinh (x 1)) * (deriv f (x 0) * Real.sinh (x 1)) -
        (deriv f (x 0) * Real.cosh (x 1)) * (deriv f (x 0) * Real.cosh (x 1)) =
        1 - deriv f (x 0) ^ 2 := by
      linear_combination -deriv f (x 0) ^ 2 * Real.cosh_sq_sub_sinh_sq (x 1)
    rw [hhyp]
    field_simp [hne]
    linarith [hsq]
  refine ⟨⟨?_, fun i ↦ ?_⟩, hinner⟩
  · change minkowski3Inner _ _ ^ 2 = 1
    rw [hinner]; norm_num
  · fin_cases i <;> dsimp
    · change minkowski3Inner _ _ = 0
      rw [rotSpacelikeAxisHyperbolic_coordPartial_zero hf,
        rotSpacelikeAxisHyperbolicTimelikeNormal, minkowski3Inner_smul_right,
        minkowski3Inner_vec3]
      have hz : deriv f (x 0) * 1 + Real.sinh (x 1) * (deriv f (x 0) * Real.sinh (x 1)) -
          Real.cosh (x 1) * (deriv f (x 0) * Real.cosh (x 1)) = 0 := by
        linear_combination -deriv f (x 0) * Real.cosh_sq_sub_sinh_sq (x 1)
      rw [hz, mul_zero]
    · change minkowski3Inner _ _ = 0
      rw [rotSpacelikeAxisHyperbolic_coordPartial_one,
        rotSpacelikeAxisHyperbolicTimelikeNormal, minkowski3Inner_smul_right,
        minkowski3Inner_vec3]
      ring

/-- Any unit normal `N` to `rotSpacelikeAxisHyperbolicParam f` at `x` (`x 0 ≠ 0`) equals
`+N₀(x)` or `-N₀(x)`. -/
theorem rotSpacelikeAxisHyperbolic_unitNormal_eq_pos_or_neg {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) (hr : x 0 ≠ 0)
    (hN : PseudoEuclidean.IsUnitNormalAt minkowski3Sign
      (rotSpacelikeAxisHyperbolicParam f) N x) :
    (1 < deriv f (x 0) ^ 2 →
      N x = rotSpacelikeAxisHyperbolicSpacelikeNormal f x ∨
        N x = -rotSpacelikeAxisHyperbolicSpacelikeNormal f x) ∧
    (deriv f (x 0) ^ 2 < 1 →
      N x = rotSpacelikeAxisHyperbolicTimelikeNormal f x ∨
        N x = -rotSpacelikeAxisHyperbolicTimelikeNormal f x) := by
  have ho0 : minkowski3Inner
      (PseudoEuclidean.coordPartial 0 (rotSpacelikeAxisHyperbolicParam f) x) (N x) = 0 :=
    hN.orthogonal 0
  have ho1 : minkowski3Inner
      (PseudoEuclidean.coordPartial 1 (rotSpacelikeAxisHyperbolicParam f) x) (N x) = 0 :=
    hN.orthogonal 1
  rw [rotSpacelikeAxisHyperbolic_coordPartial_zero hf, minkowski3Inner_apply] at ho0
  rw [rotSpacelikeAxisHyperbolic_coordPartial_one, minkowski3Inner_apply] at ho1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at ho0 ho1
  have horth1 : N x 1 * Real.cosh (x 1) = N x 2 * Real.sinh (x 1) := by
    have hmul : x 0 * (N x 1 * Real.cosh (x 1) - N x 2 * Real.sinh (x 1)) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hr)
  have hN1 : N x 1 = deriv f (x 0) * Real.sinh (x 1) * N x 0 := by
    linear_combination -Real.sinh (x 1) * ho0 + Real.cosh (x 1) * horth1 -
      N x 1 * Real.cosh_sq_sub_sinh_sq (x 1)
  have hN2 : N x 2 = deriv f (x 0) * Real.cosh (x 1) * N x 0 := by
    linear_combination -Real.cosh (x 1) * ho0 + Real.sinh (x 1) * horth1 -
      N x 2 * Real.cosh_sq_sub_sinh_sq (x 1)
  have hnorm : (N x 0 ^ 2 * (1 - deriv f (x 0) ^ 2)) ^ 2 = 1 := by
    have hn := hN.1
    change minkowski3Inner (N x) (N x) ^ 2 = 1 at hn
    rw [minkowski3Inner_apply, hN1, hN2] at hn
    have hiden : N x 0 * N x 0 +
        (deriv f (x 0) * Real.sinh (x 1) * N x 0) * (deriv f (x 0) * Real.sinh (x 1) * N x 0) -
        (deriv f (x 0) * Real.cosh (x 1) * N x 0) * (deriv f (x 0) * Real.cosh (x 1) * N x 0) =
        N x 0 ^ 2 * (1 - deriv f (x 0) ^ 2) := by
      linear_combination -(deriv f (x 0) * N x 0) ^ 2 * Real.cosh_sq_sub_sinh_sq (x 1)
    rwa [hiden] at hn
  constructor
  · intro hsp
    have h1 : 0 < deriv f (x 0) ^ 2 - 1 := sub_pos.mpr hsp
    have hsq : Real.sqrt (deriv f (x 0) ^ 2 - 1) ^ 2 = deriv f (x 0) ^ 2 - 1 :=
      Real.sq_sqrt (le_of_lt h1)
    have hN0_sq : N x 0 ^ 2 = (1 / Real.sqrt (deriv f (x 0) ^ 2 - 1)) ^ 2 := by
      have hcases := sq_eq_one_iff.mp hnorm
      rcases hcases with hpos | hneg
      · exfalso; nlinarith [sq_nonneg (N x 0)]
      · have hmul : N x 0 ^ 2 * Real.sqrt (deriv f (x 0) ^ 2 - 1) ^ 2 = 1 := by
          rw [hsq]; linarith
        rw [one_div, inv_pow]
        exact eq_inv_of_mul_eq_one_left hmul
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hN0_sq with hpos | hneg
    · right
      ext i; fin_cases i <;>
        simp [rotSpacelikeAxisHyperbolicSpacelikeNormal, hN1, hN2, hpos] <;> ring
    · left
      ext i; fin_cases i <;>
        simp [rotSpacelikeAxisHyperbolicSpacelikeNormal, hN1, hN2, hneg] <;> ring
  · intro htm
    have h1 : 0 < 1 - deriv f (x 0) ^ 2 := sub_pos.mpr htm
    have hsq : Real.sqrt (1 - deriv f (x 0) ^ 2) ^ 2 = 1 - deriv f (x 0) ^ 2 :=
      Real.sq_sqrt (le_of_lt h1)
    have hN0_sq : N x 0 ^ 2 = (1 / Real.sqrt (1 - deriv f (x 0) ^ 2)) ^ 2 := by
      have hcases := sq_eq_one_iff.mp hnorm
      rcases hcases with hpos | hneg
      · have hmul : N x 0 ^ 2 * Real.sqrt (1 - deriv f (x 0) ^ 2) ^ 2 = 1 := by
          rw [hsq]; exact hpos
        rw [one_div, inv_pow]
        exact eq_inv_of_mul_eq_one_left hmul
      · exfalso; nlinarith [sq_nonneg (N x 0)]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hN0_sq with hpos | hneg
    · left
      ext i; fin_cases i <;>
        simp [rotSpacelikeAxisHyperbolicTimelikeNormal, hN1, hN2, hpos] <;> ring
    · right
      ext i; fin_cases i <;>
        simp [rotSpacelikeAxisHyperbolicTimelikeNormal, hN1, hN2, hneg] <;> ring

private lemma rotSpacelikeAxisHyperbolic_secondPartials {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf1 : ∀ᶠ r in nhds (x 0), DifferentiableAt ℝ f r)
    (hf2 : DifferentiableAt ℝ (deriv f) (x 0)) :
    PseudoEuclidean.secondPartial 0 0 (rotSpacelikeAxisHyperbolicParam f) x =
        ![deriv (deriv f) (x 0), 0, 0] ∧
      PseudoEuclidean.secondPartial 0 1 (rotSpacelikeAxisHyperbolicParam f) x =
        ![0, Real.cosh (x 1), Real.sinh (x 1)] ∧
      PseudoEuclidean.secondPartial 1 0 (rotSpacelikeAxisHyperbolicParam f) x =
        ![0, Real.cosh (x 1), Real.sinh (x 1)] ∧
      PseudoEuclidean.secondPartial 1 1 (rotSpacelikeAxisHyperbolicParam f) x =
        ![0, x 0 * Real.sinh (x 1), x 0 * Real.cosh (x 1)] := by
  have hf0 : DifferentiableAt ℝ f (x 0) := hf1.self_of_nhds
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hev : (fun s ↦ PseudoEuclidean.coordPartial 0 (rotSpacelikeAxisHyperbolicParam f)
        (Function.update x 0 s)) =ᶠ[nhds (x 0)]
        fun s ↦ ![deriv f s, Real.sinh (x 1), Real.cosh (x 1)] := by
      filter_upwards [hf1] with s hs
      simpa [Function.update] using
        rotSpacelikeAxisHyperbolic_coordPartial_zero (x := Function.update x 0 s) hs
    have hd : HasDerivAt (fun s ↦ (![deriv f s, Real.sinh (x 1), Real.cosh (x 1)] : Fin 3 → ℝ))
        ![deriv (deriv f) (x 0), 0, 0] (x 0) :=
      hasDerivAt_fin3 hf2.hasDerivAt (hasDerivAt_const _ _) (hasDerivAt_const _ _)
    exact (hd.congr_of_eventuallyEq hev).secondPartial_eq
  · have hev : (fun s ↦ PseudoEuclidean.coordPartial 1 (rotSpacelikeAxisHyperbolicParam f)
        (Function.update x 0 s)) =ᶠ[nhds (x 0)]
        fun s ↦ ![0, s * Real.cosh (x 1), s * Real.sinh (x 1)] := by
      filter_upwards with s
      simpa [Function.update] using
        rotSpacelikeAxisHyperbolic_coordPartial_one f (Function.update x 0 s)
    have hd1 : HasDerivAt (fun s ↦ s * Real.cosh (x 1)) (Real.cosh (x 1)) (x 0) := by
      simpa using (hasDerivAt_id (x 0)).mul_const (Real.cosh (x 1))
    have hd2 : HasDerivAt (fun s ↦ s * Real.sinh (x 1)) (Real.sinh (x 1)) (x 0) := by
      simpa using (hasDerivAt_id (x 0)).mul_const (Real.sinh (x 1))
    have hd := hasDerivAt_fin3 (hasDerivAt_const (x 0) (0 : ℝ)) hd1 hd2
    exact (hd.congr_of_eventuallyEq hev).secondPartial_eq
  · have hev : (fun θ ↦ PseudoEuclidean.coordPartial 0 (rotSpacelikeAxisHyperbolicParam f)
        (Function.update x 1 θ)) =ᶠ[nhds (x 1)]
        fun θ ↦ ![deriv f (x 0), Real.sinh θ, Real.cosh θ] := by
      filter_upwards with θ
      simpa [Function.update] using
        rotSpacelikeAxisHyperbolic_coordPartial_zero (x := Function.update x 1 θ) hf0
    have hd := hasDerivAt_fin3 (hasDerivAt_const (x 1) (deriv f (x 0)))
      (Real.hasDerivAt_sinh (x 1)) (Real.hasDerivAt_cosh (x 1))
    exact (hd.congr_of_eventuallyEq hev).secondPartial_eq
  · have hev : (fun θ ↦ PseudoEuclidean.coordPartial 1 (rotSpacelikeAxisHyperbolicParam f)
        (Function.update x 1 θ)) =ᶠ[nhds (x 1)]
        fun θ ↦ ![0, x 0 * Real.cosh θ, x 0 * Real.sinh θ] := by
      filter_upwards with θ
      simpa [Function.update] using
        rotSpacelikeAxisHyperbolic_coordPartial_one f (Function.update x 1 θ)
    have hd1 : HasDerivAt (fun θ ↦ x 0 * Real.cosh θ) (x 0 * Real.sinh (x 1)) (x 1) := by
      convert (Real.hasDerivAt_cosh (x 1)).const_mul (x 0) using 1
    have hd2 : HasDerivAt (fun θ ↦ x 0 * Real.sinh θ) (x 0 * Real.cosh (x 1)) (x 1) := by
      convert (Real.hasDerivAt_sinh (x 1)).const_mul (x 0) using 1
    have hd := hasDerivAt_fin3 (hasDerivAt_const (x 1) (0 : ℝ)) hd1 hd2
    exact (hd.congr_of_eventuallyEq hev).secondPartial_eq

/-- Exact Gauss curvature `K = +f'(r) f''(r) / (r (f'(r)² - 1)²)` for
`rotSpacelikeAxisHyperbolicParam` in the spacelike regime `f'(r)² > 1`. -/
theorem rotSpacelikeAxisHyperbolic_gaussCurv_spacelike {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf1 : ∀ᶠ r in nhds (x 0), DifferentiableAt ℝ f r)
    (hf2 : DifferentiableAt ℝ (deriv f) (x 0))
    (hr : x 0 ≠ 0) (hsp : 1 < deriv f (x 0) ^ 2) :
    PseudoEuclidean.gaussCurv minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f) x =
      (deriv f (x 0) * deriv (deriv f) (x 0)) /
        (x 0 * (deriv f (x 0) ^ 2 - 1) ^ 2) := by
  have hf0 : DifferentiableAt ℝ f (x 0) := hf1.self_of_nhds
  have h1 : 0 < deriv f (x 0) ^ 2 - 1 := sub_pos.mpr hsp
  have hsq : Real.sqrt (deriv f (x 0) ^ 2 - 1) ^ 2 = deriv f (x 0) ^ 2 - 1 :=
    Real.sq_sqrt (le_of_lt h1)
  have hne_sq : Real.sqrt (deriv f (x 0) ^ 2 - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1)
  have h1_ne : deriv f (x 0) ^ 2 - 1 ≠ 0 := ne_of_gt h1
  obtain ⟨hs00, hs01, hs10, hs11⟩ := rotSpacelikeAxisHyperbolic_secondPartials hf1 hf2
  have hh00 : PseudoEuclidean.secondFundForm minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f) x 0 0 =
      -deriv (deriv f) (x 0) / Real.sqrt (deriv f (x 0) ^ 2 - 1) := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs00, rotSpacelikeAxisHyperbolicSpacelikeNormal, minkowski3Inner_smul_right,
      minkowski3Inner_vec3]
    ring
  have hh01 : PseudoEuclidean.secondFundForm minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f) x 0 1 = 0 := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs01, rotSpacelikeAxisHyperbolicSpacelikeNormal, minkowski3Inner_smul_right,
      minkowski3Inner_vec3]
    ring
  have hh10 : PseudoEuclidean.secondFundForm minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f) x 1 0 = 0 := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs10, rotSpacelikeAxisHyperbolicSpacelikeNormal, minkowski3Inner_smul_right,
      minkowski3Inner_vec3]
    ring
  have hh11 : PseudoEuclidean.secondFundForm minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicSpacelikeNormal f) x 1 1 =
      x 0 * deriv f (x 0) / Real.sqrt (deriv f (x 0) ^ 2 - 1) := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs11, rotSpacelikeAxisHyperbolicSpacelikeNormal, minkowski3Inner_smul_right,
      minkowski3Inner_vec3]
    have hhyp : 0 * 1 + (x 0 * Real.sinh (x 1)) * (deriv f (x 0) * Real.sinh (x 1)) -
        (x 0 * Real.cosh (x 1)) * (deriv f (x 0) * Real.cosh (x 1)) =
        -(x 0 * deriv f (x 0)) := by
      linear_combination -(x 0 * deriv f (x 0)) * Real.cosh_sq_sub_sinh_sq (x 1)
    rw [hhyp]; ring
  obtain ⟨hg00, hg01, hg11, _⟩ := rotSpacelikeAxisHyperbolic_firstFundForm_det hf0
  obtain ⟨_, hNinner⟩ := rotSpacelikeAxisHyperbolicSpacelikeNormal_isUnitNormalAt hf0 hsp
  rw [gaussCurv_of_diag_forms hg01 hh01 hh10, hNinner, hh00, hh11, hg00, hg11]
  field_simp [hne_sq, hr, h1_ne]
  rw [hsq]

/-- Exact Gauss curvature `K = +f'(r) f''(r) / (r (1 - f'(r)²)²)` for
`rotSpacelikeAxisHyperbolicParam` in the timelike regime `f'(r)² < 1`. -/
theorem rotSpacelikeAxisHyperbolic_gaussCurv_timelike {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf1 : ∀ᶠ r in nhds (x 0), DifferentiableAt ℝ f r)
    (hf2 : DifferentiableAt ℝ (deriv f) (x 0))
    (hr : x 0 ≠ 0) (htm : deriv f (x 0) ^ 2 < 1) :
    PseudoEuclidean.gaussCurv minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicTimelikeNormal f) x =
      (deriv f (x 0) * deriv (deriv f) (x 0)) /
        (x 0 * (1 - deriv f (x 0) ^ 2) ^ 2) := by
  have hf0 : DifferentiableAt ℝ f (x 0) := hf1.self_of_nhds
  have h1 : 0 < 1 - deriv f (x 0) ^ 2 := sub_pos.mpr htm
  have hsq : Real.sqrt (1 - deriv f (x 0) ^ 2) ^ 2 = 1 - deriv f (x 0) ^ 2 :=
    Real.sq_sqrt (le_of_lt h1)
  have hne_sq : Real.sqrt (1 - deriv f (x 0) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1)
  have h1_ne : 1 - deriv f (x 0) ^ 2 ≠ 0 := ne_of_gt h1
  obtain ⟨hs00, hs01, hs10, hs11⟩ := rotSpacelikeAxisHyperbolic_secondPartials hf1 hf2
  have hh00 : PseudoEuclidean.secondFundForm minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicTimelikeNormal f) x 0 0 =
      deriv (deriv f) (x 0) / Real.sqrt (1 - deriv f (x 0) ^ 2) := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs00, rotSpacelikeAxisHyperbolicTimelikeNormal, minkowski3Inner_smul_right,
      minkowski3Inner_vec3]
    ring
  have hh01 : PseudoEuclidean.secondFundForm minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicTimelikeNormal f) x 0 1 = 0 := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs01, rotSpacelikeAxisHyperbolicTimelikeNormal, minkowski3Inner_smul_right,
      minkowski3Inner_vec3]
    ring
  have hh10 : PseudoEuclidean.secondFundForm minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicTimelikeNormal f) x 1 0 = 0 := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs10, rotSpacelikeAxisHyperbolicTimelikeNormal, minkowski3Inner_smul_right,
      minkowski3Inner_vec3]
    ring
  have hh11 : PseudoEuclidean.secondFundForm minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicTimelikeNormal f) x 1 1 =
      -(x 0 * deriv f (x 0)) / Real.sqrt (1 - deriv f (x 0) ^ 2) := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs11, rotSpacelikeAxisHyperbolicTimelikeNormal, minkowski3Inner_smul_right,
      minkowski3Inner_vec3]
    have hhyp : 0 * 1 + (x 0 * Real.sinh (x 1)) * (deriv f (x 0) * Real.sinh (x 1)) -
        (x 0 * Real.cosh (x 1)) * (deriv f (x 0) * Real.cosh (x 1)) =
        -(x 0 * deriv f (x 0)) := by
      linear_combination -(x 0 * deriv f (x 0)) * Real.cosh_sq_sub_sinh_sq (x 1)
    rw [hhyp]; ring
  obtain ⟨hg00, hg01, hg11, _⟩ := rotSpacelikeAxisHyperbolic_firstFundForm_det hf0
  obtain ⟨_, hNinner⟩ := rotSpacelikeAxisHyperbolicTimelikeNormal_isUnitNormalAt hf0 htm
  rw [gaussCurv_of_diag_forms hg01 hh01 hh10, hNinner, hh00, hh11, hg00, hg11]
  rw [show deriv f (x 0) ^ 2 - 1 = -(1 - deriv f (x 0) ^ 2) by ring]
  field_simp [hne_sq, hr, h1_ne]
  rw [hsq]

end SpacelikeAxisHyperbolicGeom

/-! ### 2. Spacelike Axis, `xy`-Plane Parametrization `\eqref{p22}` -/

section SpacelikeAxisCosineGeom

/-- Coordinate partial `∂_r X(r, θ) = (f'(r), cosh θ, sinh θ)` for
`rotSpacelikeAxisCosineParam`. -/
theorem rotSpacelikeAxisCosine_coordPartial_zero {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) :
    PseudoEuclidean.coordPartial 0 (rotSpacelikeAxisCosineParam f) x =
      ![deriv f (x 0), Real.cosh (x 1), Real.sinh (x 1)] := by
  have h1 : HasDerivAt (fun s ↦ s * Real.cosh (x 1)) (Real.cosh (x 1)) (x 0) := by
    simpa using (hasDerivAt_id (x 0)).mul_const (Real.cosh (x 1))
  have h2 : HasDerivAt (fun s ↦ s * Real.sinh (x 1)) (Real.sinh (x 1)) (x 0) := by
    simpa using (hasDerivAt_id (x 0)).mul_const (Real.sinh (x 1))
  have h := hasDerivAt_fin3 hf.hasDerivAt h1 h2
  simpa [rotSpacelikeAxisCosineParam_def, Function.update] using h.coordPartial_eq

/-- Coordinate partial `∂_θ X(r, θ) = (0, r sinh θ, r cosh θ)` for
`rotSpacelikeAxisCosineParam`. -/
theorem rotSpacelikeAxisCosine_coordPartial_one (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    PseudoEuclidean.coordPartial 1 (rotSpacelikeAxisCosineParam f) x =
      ![0, x 0 * Real.sinh (x 1), x 0 * Real.cosh (x 1)] := by
  have h0 : HasDerivAt (fun _ : ℝ ↦ f (x 0)) 0 (x 1) := hasDerivAt_const (x 1) _
  have h1 : HasDerivAt (fun θ ↦ x 0 * Real.cosh θ) (x 0 * Real.sinh (x 1)) (x 1) := by
    convert (Real.hasDerivAt_cosh (x 1)).const_mul (x 0) using 1
  have h2 : HasDerivAt (fun θ ↦ x 0 * Real.sinh θ) (x 0 * Real.cosh (x 1)) (x 1) := by
    convert (Real.hasDerivAt_sinh (x 1)).const_mul (x 0) using 1
  have h := hasDerivAt_fin3 h0 h1 h2
  have h' : HasDerivAt (fun θ ↦ rotSpacelikeAxisCosineParam f (Function.update x 1 θ))
      ![0, x 0 * Real.sinh (x 1), x 0 * Real.cosh (x 1)] (x 1) := by
    simpa [rotSpacelikeAxisCosineParam_def, Function.update] using h
  exact h'.coordPartial_eq

/-- First fundamental form entries and determinant `EG - F² = -r² (1 + f'(r)²)` for
`rotSpacelikeAxisCosineParam`. -/
theorem rotSpacelikeAxisCosine_firstFundForm_det {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) :
    PseudoEuclidean.firstFundForm minkowski3Sign (rotSpacelikeAxisCosineParam f) x 0 0 =
        1 + deriv f (x 0) ^ 2 ∧
      PseudoEuclidean.firstFundForm minkowski3Sign (rotSpacelikeAxisCosineParam f) x 0 1 = 0 ∧
      PseudoEuclidean.firstFundForm minkowski3Sign (rotSpacelikeAxisCosineParam f) x 1 1 =
        -(x 0 ^ 2) ∧
      (PseudoEuclidean.firstFundForm minkowski3Sign (rotSpacelikeAxisCosineParam f) x).det =
        -(x 0 ^ 2 * (1 + deriv f (x 0) ^ 2)) := by
  have hp0 := rotSpacelikeAxisCosine_coordPartial_zero hf
  have hp1 := rotSpacelikeAxisCosine_coordPartial_one f x
  have hg00 : PseudoEuclidean.firstFundForm minkowski3Sign
      (rotSpacelikeAxisCosineParam f) x 0 0 = 1 + deriv f (x 0) ^ 2 := by
    rw [PseudoEuclidean.firstFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hp0, minkowski3Inner_vec3]
    linear_combination Real.cosh_sq_sub_sinh_sq (x 1)
  have hg01 : PseudoEuclidean.firstFundForm minkowski3Sign
      (rotSpacelikeAxisCosineParam f) x 0 1 = 0 := by
    rw [PseudoEuclidean.firstFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hp0, hp1, minkowski3Inner_vec3]
    ring
  have hg11 : PseudoEuclidean.firstFundForm minkowski3Sign
      (rotSpacelikeAxisCosineParam f) x 1 1 = -(x 0 ^ 2) := by
    rw [PseudoEuclidean.firstFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hp1, minkowski3Inner_vec3]
    linear_combination -x 0 ^ 2 * Real.cosh_sq_sub_sinh_sq (x 1)
  have hg10 : PseudoEuclidean.firstFundForm minkowski3Sign
      (rotSpacelikeAxisCosineParam f) x 1 0 = 0 := by
    rw [PseudoEuclidean.firstFundForm_comm, hg01]
  refine ⟨hg00, hg01, hg11, ?_⟩
  rw [det_fin2_of_diag hg01 hg10, hg00, hg11]
  ring

/-- The surface `\eqref{p22}` is always timelike (`EG - F² = -r² (1 + f'²) < 0`) whenever
`r ≠ 0` (, line 136). -/
theorem rotSpacelikeAxisCosine_isTimelike {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) (hr : x 0 ≠ 0) :
    IsTimelikeSurfaceAt (rotSpacelikeAxisCosineParam f) x := by
  rw [isTimelikeSurfaceAt_iff, (rotSpacelikeAxisCosine_firstFundForm_det hf).2.2.2]
  have hr2 : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hr
  have h1 : 0 < 1 + deriv f (x 0) ^ 2 := by positivity
  linarith [mul_pos hr2 h1]

theorem rotSpacelikeAxisCosine_not_spacelike {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) (hr : x 0 ≠ 0) :
    ¬IsSpacelikeSurfaceAt (rotSpacelikeAxisCosineParam f) x := by
  rw [isSpacelikeSurfaceAt_iff, (rotSpacelikeAxisCosine_firstFundForm_det hf).2.2.2]
  have hr2 : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hr
  have h1 : 0 < 1 + deriv f (x 0) ^ 2 := by positivity
  linarith [mul_pos hr2 h1]

/-- Canonical unit normal for `\eqref{p22}`:
`N(r, θ) = (1 / √(1 + f'(r)²)) (1, -f'(r) cosh θ, -f'(r) sinh θ)`. -/
noncomputable def rotSpacelikeAxisCosineNormal (f : ℝ → ℝ) (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  (1 / Real.sqrt (1 + deriv f (x 0) ^ 2)) •
    ![1, -deriv f (x 0) * Real.cosh (x 1), -deriv f (x 0) * Real.sinh (x 1)]

theorem rotSpacelikeAxisCosineNormal_isUnitNormalAt {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) :
    PseudoEuclidean.IsUnitNormalAt minkowski3Sign (rotSpacelikeAxisCosineParam f)
      (rotSpacelikeAxisCosineNormal f) x ∧
    minkowski3Inner (rotSpacelikeAxisCosineNormal f x)
      (rotSpacelikeAxisCosineNormal f x) = 1 := by
  have h1 : 0 < 1 + deriv f (x 0) ^ 2 := by positivity
  have hsq : Real.sqrt (1 + deriv f (x 0) ^ 2) ^ 2 = 1 + deriv f (x 0) ^ 2 :=
    Real.sq_sqrt (le_of_lt h1)
  have hne : Real.sqrt (1 + deriv f (x 0) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1)
  have hinner : minkowski3Inner (rotSpacelikeAxisCosineNormal f x)
      (rotSpacelikeAxisCosineNormal f x) = 1 := by
    rw [rotSpacelikeAxisCosineNormal, minkowski3Inner_smul_left,
      minkowski3Inner_smul_right, minkowski3Inner_vec3]
    have hhyp : 1 * 1 + (-deriv f (x 0) * Real.cosh (x 1)) * (-deriv f (x 0) * Real.cosh (x 1)) -
        (-deriv f (x 0) * Real.sinh (x 1)) * (-deriv f (x 0) * Real.sinh (x 1)) =
        1 + deriv f (x 0) ^ 2 := by
      linear_combination deriv f (x 0) ^ 2 * Real.cosh_sq_sub_sinh_sq (x 1)
    rw [hhyp]
    field_simp [hne]
    linarith [hsq]
  refine ⟨⟨?_, fun i ↦ ?_⟩, hinner⟩
  · change minkowski3Inner _ _ ^ 2 = 1
    rw [hinner]; norm_num
  · fin_cases i <;> dsimp
    · change minkowski3Inner _ _ = 0
      rw [rotSpacelikeAxisCosine_coordPartial_zero hf,
        rotSpacelikeAxisCosineNormal, minkowski3Inner_smul_right, minkowski3Inner_vec3]
      have hz : deriv f (x 0) * 1 + Real.cosh (x 1) * (-deriv f (x 0) * Real.cosh (x 1)) -
          Real.sinh (x 1) * (-deriv f (x 0) * Real.sinh (x 1)) = 0 := by
        linear_combination -deriv f (x 0) * Real.cosh_sq_sub_sinh_sq (x 1)
      rw [hz, mul_zero]
    · change minkowski3Inner _ _ = 0
      rw [rotSpacelikeAxisCosine_coordPartial_one,
        rotSpacelikeAxisCosineNormal, minkowski3Inner_smul_right, minkowski3Inner_vec3]
      ring

/-- Any unit normal `N` to `rotSpacelikeAxisCosineParam f` at `x` (`x 0 ≠ 0`) equals
`+rotSpacelikeAxisCosineNormal f x` or `-rotSpacelikeAxisCosineNormal f x`. -/
theorem rotSpacelikeAxisCosine_unitNormal_eq_pos_or_neg {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) (hr : x 0 ≠ 0)
    (hN : PseudoEuclidean.IsUnitNormalAt minkowski3Sign
      (rotSpacelikeAxisCosineParam f) N x) :
    N x = rotSpacelikeAxisCosineNormal f x ∨ N x = -rotSpacelikeAxisCosineNormal f x := by
  have ho0 : minkowski3Inner
      (PseudoEuclidean.coordPartial 0 (rotSpacelikeAxisCosineParam f) x) (N x) = 0 :=
    hN.orthogonal 0
  have ho1 : minkowski3Inner
      (PseudoEuclidean.coordPartial 1 (rotSpacelikeAxisCosineParam f) x) (N x) = 0 :=
    hN.orthogonal 1
  rw [rotSpacelikeAxisCosine_coordPartial_zero hf, minkowski3Inner_apply] at ho0
  rw [rotSpacelikeAxisCosine_coordPartial_one, minkowski3Inner_apply] at ho1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at ho0 ho1
  have horth1 : N x 1 * Real.sinh (x 1) = N x 2 * Real.cosh (x 1) := by
    have hmul : x 0 * (N x 1 * Real.sinh (x 1) - N x 2 * Real.cosh (x 1)) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hr)
  have hN1 : N x 1 = -deriv f (x 0) * Real.cosh (x 1) * N x 0 := by
    linear_combination Real.cosh (x 1) * ho0 - Real.sinh (x 1) * horth1 -
      N x 1 * Real.cosh_sq_sub_sinh_sq (x 1)
  have hN2 : N x 2 = -deriv f (x 0) * Real.sinh (x 1) * N x 0 := by
    linear_combination Real.sinh (x 1) * ho0 - Real.cosh (x 1) * horth1 -
      N x 2 * Real.cosh_sq_sub_sinh_sq (x 1)
  have h1 : 0 < 1 + deriv f (x 0) ^ 2 := by positivity
  have hsq : Real.sqrt (1 + deriv f (x 0) ^ 2) ^ 2 = 1 + deriv f (x 0) ^ 2 :=
    Real.sq_sqrt (le_of_lt h1)
  have hnorm : N x 0 ^ 2 * (1 + deriv f (x 0) ^ 2) = 1 := by
    have hn := hN.1
    change minkowski3Inner (N x) (N x) ^ 2 = 1 at hn
    rw [minkowski3Inner_apply, hN1, hN2] at hn
    have hiden : N x 0 * N x 0 +
        (-deriv f (x 0) * Real.cosh (x 1) * N x 0) * (-deriv f (x 0) * Real.cosh (x 1) * N x 0) -
        (-deriv f (x 0) * Real.sinh (x 1) * N x 0) * (-deriv f (x 0) * Real.sinh (x 1) * N x 0) =
        N x 0 ^ 2 * (1 + deriv f (x 0) ^ 2) := by
      linear_combination (deriv f (x 0) * N x 0) ^ 2 * Real.cosh_sq_sub_sinh_sq (x 1)
    rw [hiden] at hn
    rcases sq_eq_one_iff.mp hn with hpos | hneg
    · exact hpos
    · exfalso; nlinarith [sq_nonneg (N x 0)]
  have hN0_sq : N x 0 ^ 2 = (1 / Real.sqrt (1 + deriv f (x 0) ^ 2)) ^ 2 := by
    have hmul : N x 0 ^ 2 * Real.sqrt (1 + deriv f (x 0) ^ 2) ^ 2 = 1 := by
      rw [hsq]; exact hnorm
    rw [one_div, inv_pow]
    exact eq_inv_of_mul_eq_one_left hmul
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hN0_sq with hpos | hneg
  · left
    ext i; fin_cases i <;>
      simp [rotSpacelikeAxisCosineNormal, hN1, hN2, hpos] <;> ring
  · right
    ext i; fin_cases i <;>
      simp [rotSpacelikeAxisCosineNormal, hN1, hN2, hneg] <;> ring

/-- Exact Gauss curvature `K = +f'(r) f''(r) / (r (1 + f'(r)²)²)` for
`rotSpacelikeAxisCosineParam`. -/
theorem rotSpacelikeAxisCosine_gaussCurv {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf1 : ∀ᶠ r in nhds (x 0), DifferentiableAt ℝ f r)
    (hf2 : DifferentiableAt ℝ (deriv f) (x 0))
    (hr : x 0 ≠ 0) :
    PseudoEuclidean.gaussCurv minkowski3Sign (rotSpacelikeAxisCosineParam f)
      (rotSpacelikeAxisCosineNormal f) x =
      (deriv f (x 0) * deriv (deriv f) (x 0)) /
        (x 0 * (1 + deriv f (x 0) ^ 2) ^ 2) := by
  have hf0 : DifferentiableAt ℝ f (x 0) := hf1.self_of_nhds
  have h1 : 0 < 1 + deriv f (x 0) ^ 2 := by positivity
  have hsq : Real.sqrt (1 + deriv f (x 0) ^ 2) ^ 2 = 1 + deriv f (x 0) ^ 2 :=
    Real.sq_sqrt (le_of_lt h1)
  have hne_sq : Real.sqrt (1 + deriv f (x 0) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1)
  have h1_ne : 1 + deriv f (x 0) ^ 2 ≠ 0 := ne_of_gt h1
  have hs00 : PseudoEuclidean.secondPartial 0 0 (rotSpacelikeAxisCosineParam f) x =
      ![deriv (deriv f) (x 0), 0, 0] := by
    have hev : (fun s ↦ PseudoEuclidean.coordPartial 0 (rotSpacelikeAxisCosineParam f)
        (Function.update x 0 s)) =ᶠ[nhds (x 0)]
        fun s ↦ ![deriv f s, Real.cosh (x 1), Real.sinh (x 1)] := by
      filter_upwards [hf1] with s hs
      simpa [Function.update] using
        rotSpacelikeAxisCosine_coordPartial_zero (x := Function.update x 0 s) hs
    have hd : HasDerivAt (fun s ↦ (![deriv f s, Real.cosh (x 1), Real.sinh (x 1)] : Fin 3 → ℝ))
        ![deriv (deriv f) (x 0), 0, 0] (x 0) :=
      hasDerivAt_fin3 hf2.hasDerivAt (hasDerivAt_const _ _) (hasDerivAt_const _ _)
    exact (hd.congr_of_eventuallyEq hev).secondPartial_eq
  have hs01 : PseudoEuclidean.secondPartial 0 1 (rotSpacelikeAxisCosineParam f) x =
      ![0, Real.sinh (x 1), Real.cosh (x 1)] := by
    have hev : (fun s ↦ PseudoEuclidean.coordPartial 1 (rotSpacelikeAxisCosineParam f)
        (Function.update x 0 s)) =ᶠ[nhds (x 0)]
        fun s ↦ ![0, s * Real.sinh (x 1), s * Real.cosh (x 1)] := by
      filter_upwards with s
      simpa [Function.update] using
        rotSpacelikeAxisCosine_coordPartial_one f (Function.update x 0 s)
    have hd1 : HasDerivAt (fun s ↦ s * Real.sinh (x 1)) (Real.sinh (x 1)) (x 0) := by
      simpa using (hasDerivAt_id (x 0)).mul_const (Real.sinh (x 1))
    have hd2 : HasDerivAt (fun s ↦ s * Real.cosh (x 1)) (Real.cosh (x 1)) (x 0) := by
      simpa using (hasDerivAt_id (x 0)).mul_const (Real.cosh (x 1))
    have hd := hasDerivAt_fin3 (hasDerivAt_const (x 0) (0 : ℝ)) hd1 hd2
    exact (hd.congr_of_eventuallyEq hev).secondPartial_eq
  have hs10 : PseudoEuclidean.secondPartial 1 0 (rotSpacelikeAxisCosineParam f) x =
      ![0, Real.sinh (x 1), Real.cosh (x 1)] := by
    have hev : (fun θ ↦ PseudoEuclidean.coordPartial 0 (rotSpacelikeAxisCosineParam f)
        (Function.update x 1 θ)) =ᶠ[nhds (x 1)]
        fun θ ↦ ![deriv f (x 0), Real.cosh θ, Real.sinh θ] := by
      filter_upwards with θ
      simpa [Function.update] using
        rotSpacelikeAxisCosine_coordPartial_zero (x := Function.update x 1 θ) hf0
    have hd := hasDerivAt_fin3 (hasDerivAt_const (x 1) (deriv f (x 0)))
      (Real.hasDerivAt_cosh (x 1)) (Real.hasDerivAt_sinh (x 1))
    exact (hd.congr_of_eventuallyEq hev).secondPartial_eq
  have hs11 : PseudoEuclidean.secondPartial 1 1 (rotSpacelikeAxisCosineParam f) x =
      ![0, x 0 * Real.cosh (x 1), x 0 * Real.sinh (x 1)] := by
    have hev : (fun θ ↦ PseudoEuclidean.coordPartial 1 (rotSpacelikeAxisCosineParam f)
        (Function.update x 1 θ)) =ᶠ[nhds (x 1)]
        fun θ ↦ ![0, x 0 * Real.sinh θ, x 0 * Real.cosh θ] := by
      filter_upwards with θ
      simpa [Function.update] using
        rotSpacelikeAxisCosine_coordPartial_one f (Function.update x 1 θ)
    have hd1 : HasDerivAt (fun θ ↦ x 0 * Real.sinh θ) (x 0 * Real.cosh (x 1)) (x 1) := by
      convert (Real.hasDerivAt_sinh (x 1)).const_mul (x 0) using 1
    have hd2 : HasDerivAt (fun θ ↦ x 0 * Real.cosh θ) (x 0 * Real.sinh (x 1)) (x 1) := by
      convert (Real.hasDerivAt_cosh (x 1)).const_mul (x 0) using 1
    have hd := hasDerivAt_fin3 (hasDerivAt_const (x 1) (0 : ℝ)) hd1 hd2
    exact (hd.congr_of_eventuallyEq hev).secondPartial_eq
  have hh00 : PseudoEuclidean.secondFundForm minkowski3Sign (rotSpacelikeAxisCosineParam f)
      (rotSpacelikeAxisCosineNormal f) x 0 0 =
      deriv (deriv f) (x 0) / Real.sqrt (1 + deriv f (x 0) ^ 2) := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs00, rotSpacelikeAxisCosineNormal, minkowski3Inner_smul_right, minkowski3Inner_vec3]
    ring
  have hh01 : PseudoEuclidean.secondFundForm minkowski3Sign (rotSpacelikeAxisCosineParam f)
      (rotSpacelikeAxisCosineNormal f) x 0 1 = 0 := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs01, rotSpacelikeAxisCosineNormal, minkowski3Inner_smul_right, minkowski3Inner_vec3]
    ring
  have hh10 : PseudoEuclidean.secondFundForm minkowski3Sign (rotSpacelikeAxisCosineParam f)
      (rotSpacelikeAxisCosineNormal f) x 1 0 = 0 := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs10, rotSpacelikeAxisCosineNormal, minkowski3Inner_smul_right, minkowski3Inner_vec3]
    ring
  have hh11 : PseudoEuclidean.secondFundForm minkowski3Sign (rotSpacelikeAxisCosineParam f)
      (rotSpacelikeAxisCosineNormal f) x 1 1 =
      -(x 0 * deriv f (x 0)) / Real.sqrt (1 + deriv f (x 0) ^ 2) := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs11, rotSpacelikeAxisCosineNormal, minkowski3Inner_smul_right, minkowski3Inner_vec3]
    have hhyp : 0 * 1 + (x 0 * Real.cosh (x 1)) * (-deriv f (x 0) * Real.cosh (x 1)) -
        (x 0 * Real.sinh (x 1)) * (-deriv f (x 0) * Real.sinh (x 1)) =
        -(x 0 * deriv f (x 0)) := by
      linear_combination -(x 0 * deriv f (x 0)) * Real.cosh_sq_sub_sinh_sq (x 1)
    rw [hhyp]; ring
  obtain ⟨hg00, hg01, hg11, _⟩ := rotSpacelikeAxisCosine_firstFundForm_det hf0
  obtain ⟨_, hNinner⟩ := rotSpacelikeAxisCosineNormal_isUnitNormalAt hf0
  rw [gaussCurv_of_diag_forms hg01 hh01 hh10, hNinner, hh00, hh11, hg00, hg11]
  field_simp [hne_sq, hr, h1_ne]
  rw [hsq]

end SpacelikeAxisCosineGeom

end Papers.arxiv_2202_06131
