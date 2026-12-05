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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Extrinsic Differential Geometry of Timelike-Axis Rotational Surfaces in Minkowski 3-Space

Computes the coordinate tangent vectors, first fundamental forms, causal characters, canonical unit
normal fields (and uniqueness of unit normals up to sign `± 1`), second fundamental forms, and
exact Gauss curvatures for rotational surfaces with timelike rotation axis `ℝ e₃`
(`rotTimelikeAxisParam`, `\eqref{p1}`) in $\mathbb{R}_1^3$.

## Main declarations

- **First fundamental form & causal character**: `rotTimelikeAxis_coordPartial_zero`,
  `rotTimelikeAxis_coordPartial_one`, `rotTimelikeAxis_firstFundForm_det`,
  `rotTimelikeAxis_spacelike_iff`, `rotTimelikeAxis_timelike_iff`.
- **Unit normals & uniqueness up to sign**: `rotTimelikeAxisSpacelikeNormal`,
  `rotTimelikeAxisTimelikeNormal`, `rotTimelikeAxisSpacelikeNormal_isUnitNormalAt`,
  `rotTimelikeAxisTimelikeNormal_isUnitNormalAt`, `rotTimelikeAxis_unitNormal_eq_pos_or_neg`.
- **Exact Gauss curvature**: `rotTimelikeAxis_gaussCurv_spacelike`,
  `rotTimelikeAxis_gaussCurv_timelike`.

## Source correspondence

- `main.tex` (`arXiv:2202.06131`):
  - Section 2: induced metric and causal character for `\eqref{p1}`.
  - Section 3.1 (`\eqref{n-timelike}`): `rotTimelikeAxisSpacelikeNormal` and
    `K = -f' f'' / (r (1 - f'^2)^2)`.
  - Section 4.1 (line 486): `rotTimelikeAxisTimelikeNormal` and `K = -f' f'' / (r (f'^2 - 1)^2)`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2202_06131

/-! ### 1. Coordinate Calculus Helpers -/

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

/-! ### 2. Timelike Axis Parametrization `\eqref{p1}` -/

section TimelikeAxisGeom

/-- Coordinate partial `∂_r X(r, θ) = (cos θ, sin θ, f'(r))` for `rotTimelikeAxisParam`. -/
theorem rotTimelikeAxis_coordPartial_zero {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) :
    PseudoEuclidean.coordPartial 0 (rotTimelikeAxisParam f) x =
      ![Real.cos (x 1), Real.sin (x 1), deriv f (x 0)] := by
  have h0 : HasDerivAt (fun s ↦ s * Real.cos (x 1)) (Real.cos (x 1)) (x 0) := by
    simpa using (hasDerivAt_id (x 0)).mul_const (Real.cos (x 1))
  have h1 : HasDerivAt (fun s ↦ s * Real.sin (x 1)) (Real.sin (x 1)) (x 0) := by
    simpa using (hasDerivAt_id (x 0)).mul_const (Real.sin (x 1))
  have h := hasDerivAt_fin3 h0 h1 hf.hasDerivAt
  simpa [rotTimelikeAxisParam_def, Function.update] using h.coordPartial_eq

/-- Coordinate partial `∂_θ X(r, θ) = (-r sin θ, r cos θ, 0)` for `rotTimelikeAxisParam`. -/
theorem rotTimelikeAxis_coordPartial_one (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    PseudoEuclidean.coordPartial 1 (rotTimelikeAxisParam f) x =
      ![-x 0 * Real.sin (x 1), x 0 * Real.cos (x 1), 0] := by
  have h0 : HasDerivAt (fun θ ↦ x 0 * Real.cos θ) (-x 0 * Real.sin (x 1)) (x 1) := by
    convert (Real.hasDerivAt_cos (x 1)).const_mul (x 0) using 1; ring
  have h1 : HasDerivAt (fun θ ↦ x 0 * Real.sin θ) (x 0 * Real.cos (x 1)) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).const_mul (x 0) using 1
  have h2 : HasDerivAt (fun _ : ℝ ↦ f (x 0)) 0 (x 1) := hasDerivAt_const (x 1) _
  have h := hasDerivAt_fin3 h0 h1 h2
  have h' : HasDerivAt (fun θ ↦ rotTimelikeAxisParam f (Function.update x 1 θ))
      ![-x 0 * Real.sin (x 1), x 0 * Real.cos (x 1), 0] (x 1) := by
    simpa [rotTimelikeAxisParam_def, Function.update] using h
  exact h'.coordPartial_eq

/-- First fundamental form entries and determinant `EG - F² = r² (1 - f'(r)²)` for
`rotTimelikeAxisParam`. -/
theorem rotTimelikeAxis_firstFundForm_det {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) :
    PseudoEuclidean.firstFundForm minkowski3Sign (rotTimelikeAxisParam f) x 0 0 =
        1 - deriv f (x 0) ^ 2 ∧
      PseudoEuclidean.firstFundForm minkowski3Sign (rotTimelikeAxisParam f) x 0 1 = 0 ∧
      PseudoEuclidean.firstFundForm minkowski3Sign (rotTimelikeAxisParam f) x 1 1 = x 0 ^ 2 ∧
      (PseudoEuclidean.firstFundForm minkowski3Sign (rotTimelikeAxisParam f) x).det =
        x 0 ^ 2 * (1 - deriv f (x 0) ^ 2) := by
  have hp0 := rotTimelikeAxis_coordPartial_zero hf
  have hp1 := rotTimelikeAxis_coordPartial_one f x
  have hg00 : PseudoEuclidean.firstFundForm minkowski3Sign (rotTimelikeAxisParam f) x 0 0 =
      1 - deriv f (x 0) ^ 2 := by
    rw [PseudoEuclidean.firstFundForm_apply]
    change minkowski3Inner _ _ = _
    rw [hp0, minkowski3Inner_vec3]
    linear_combination Real.cos_sq_add_sin_sq (x 1)
  have hg01 : PseudoEuclidean.firstFundForm minkowski3Sign (rotTimelikeAxisParam f) x 0 1 = 0 := by
    rw [PseudoEuclidean.firstFundForm_apply]
    change minkowski3Inner _ _ = _
    rw [hp0, hp1, minkowski3Inner_vec3]
    ring
  have hg11 : PseudoEuclidean.firstFundForm minkowski3Sign (rotTimelikeAxisParam f) x 1 1 =
      x 0 ^ 2 := by
    rw [PseudoEuclidean.firstFundForm_apply]
    change minkowski3Inner _ _ = _
    rw [hp1, minkowski3Inner_vec3]
    linear_combination x 0 ^ 2 * Real.cos_sq_add_sin_sq (x 1)
  have hg10 : PseudoEuclidean.firstFundForm minkowski3Sign (rotTimelikeAxisParam f) x 1 0 = 0 := by
    rw [PseudoEuclidean.firstFundForm_comm, hg01]
  refine ⟨hg00, hg01, hg11, ?_⟩
  rw [det_fin2_of_diag hg01 hg10, hg00, hg11]
  ring

theorem rotTimelikeAxis_spacelike_iff {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) (hr : x 0 ≠ 0) :
    IsSpacelikeSurfaceAt (rotTimelikeAxisParam f) x ↔ deriv f (x 0) ^ 2 < 1 := by
  rw [isSpacelikeSurfaceAt_iff, (rotTimelikeAxis_firstFundForm_det hf).2.2.2]
  have hr2 : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hr
  constructor
  · intro h; nlinarith
  · intro h; exact mul_pos hr2 (sub_pos.mpr h)

theorem rotTimelikeAxis_timelike_iff {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) (hr : x 0 ≠ 0) :
    IsTimelikeSurfaceAt (rotTimelikeAxisParam f) x ↔ 1 < deriv f (x 0) ^ 2 := by
  rw [isTimelikeSurfaceAt_iff, (rotTimelikeAxis_firstFundForm_det hf).2.2.2]
  have hr2 : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hr
  constructor
  · intro h; nlinarith
  · intro h; exact mul_neg_of_pos_of_neg hr2 (sub_neg.mpr h)

/-- Canonical spacelike-regime unit normal `\eqref{n-timelike}`:
`N(r, θ) = -(1 / √(1 - f'(r)²)) (cos θ f'(r), sin θ f'(r), 1)`. -/
noncomputable def rotTimelikeAxisSpacelikeNormal (f : ℝ → ℝ) (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  (-(1 / Real.sqrt (1 - deriv f (x 0) ^ 2))) •
    ![Real.cos (x 1) * deriv f (x 0), Real.sin (x 1) * deriv f (x 0), 1]

theorem rotTimelikeAxisSpacelikeNormal_def (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    rotTimelikeAxisSpacelikeNormal f x =
      (-(1 / Real.sqrt (1 - deriv f (x 0) ^ 2))) •
        ![Real.cos (x 1) * deriv f (x 0), Real.sin (x 1) * deriv f (x 0), 1] := rfl

/-- Canonical timelike-regime unit normal for `\eqref{p1}`:
`N(r, θ) = (1 / √(f'(r)² - 1)) (cos θ f'(r), sin θ f'(r), 1)`. -/
noncomputable def rotTimelikeAxisTimelikeNormal (f : ℝ → ℝ) (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  (1 / Real.sqrt (deriv f (x 0) ^ 2 - 1)) •
    ![Real.cos (x 1) * deriv f (x 0), Real.sin (x 1) * deriv f (x 0), 1]

theorem rotTimelikeAxisSpacelikeNormal_isUnitNormalAt {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) (hsp : deriv f (x 0) ^ 2 < 1) :
    PseudoEuclidean.IsUnitNormalAt minkowski3Sign (rotTimelikeAxisParam f)
      (rotTimelikeAxisSpacelikeNormal f) x ∧
    minkowski3Inner (rotTimelikeAxisSpacelikeNormal f x)
      (rotTimelikeAxisSpacelikeNormal f x) = -1 := by
  have h1 : 0 < 1 - deriv f (x 0) ^ 2 := sub_pos.mpr hsp
  have hsq : Real.sqrt (1 - deriv f (x 0) ^ 2) ^ 2 = 1 - deriv f (x 0) ^ 2 :=
    Real.sq_sqrt (le_of_lt h1)
  have hne : Real.sqrt (1 - deriv f (x 0) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1)
  have hinner : minkowski3Inner (rotTimelikeAxisSpacelikeNormal f x)
      (rotTimelikeAxisSpacelikeNormal f x) = -1 := by
    rw [rotTimelikeAxisSpacelikeNormal, minkowski3Inner_smul_left,
      minkowski3Inner_smul_right, minkowski3Inner_vec3]
    have htrig : (Real.cos (x 1) * deriv f (x 0)) * (Real.cos (x 1) * deriv f (x 0)) +
        (Real.sin (x 1) * deriv f (x 0)) * (Real.sin (x 1) * deriv f (x 0)) - 1 * 1 =
        -(1 - deriv f (x 0) ^ 2) := by
      linear_combination deriv f (x 0) ^ 2 * Real.cos_sq_add_sin_sq (x 1)
    rw [htrig]
    field_simp [hne]
    linarith [hsq]
  refine ⟨⟨?_, fun i ↦ ?_⟩, hinner⟩
  · change minkowski3Inner _ _ ^ 2 = 1
    rw [hinner]; norm_num
  · fin_cases i <;> dsimp
    · change minkowski3Inner _ _ = 0
      rw [rotTimelikeAxis_coordPartial_zero hf, rotTimelikeAxisSpacelikeNormal,
        minkowski3Inner_smul_right, minkowski3Inner_vec3]
      have hz : Real.cos (x 1) * (Real.cos (x 1) * deriv f (x 0)) +
          Real.sin (x 1) * (Real.sin (x 1) * deriv f (x 0)) - deriv f (x 0) * 1 = 0 := by
        linear_combination deriv f (x 0) * Real.cos_sq_add_sin_sq (x 1)
      rw [hz, mul_zero]
    · change minkowski3Inner _ _ = 0
      rw [rotTimelikeAxis_coordPartial_one, rotTimelikeAxisSpacelikeNormal,
        minkowski3Inner_smul_right, minkowski3Inner_vec3]
      ring

theorem rotTimelikeAxisTimelikeNormal_isUnitNormalAt {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) (htm : 1 < deriv f (x 0) ^ 2) :
    PseudoEuclidean.IsUnitNormalAt minkowski3Sign (rotTimelikeAxisParam f)
      (rotTimelikeAxisTimelikeNormal f) x ∧
    minkowski3Inner (rotTimelikeAxisTimelikeNormal f x)
      (rotTimelikeAxisTimelikeNormal f x) = 1 := by
  have h1 : 0 < deriv f (x 0) ^ 2 - 1 := sub_pos.mpr htm
  have hsq : Real.sqrt (deriv f (x 0) ^ 2 - 1) ^ 2 = deriv f (x 0) ^ 2 - 1 :=
    Real.sq_sqrt (le_of_lt h1)
  have hne : Real.sqrt (deriv f (x 0) ^ 2 - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1)
  have hinner : minkowski3Inner (rotTimelikeAxisTimelikeNormal f x)
      (rotTimelikeAxisTimelikeNormal f x) = 1 := by
    rw [rotTimelikeAxisTimelikeNormal, minkowski3Inner_smul_left,
      minkowski3Inner_smul_right, minkowski3Inner_vec3]
    have htrig : (Real.cos (x 1) * deriv f (x 0)) * (Real.cos (x 1) * deriv f (x 0)) +
        (Real.sin (x 1) * deriv f (x 0)) * (Real.sin (x 1) * deriv f (x 0)) - 1 * 1 =
        deriv f (x 0) ^ 2 - 1 := by
      linear_combination deriv f (x 0) ^ 2 * Real.cos_sq_add_sin_sq (x 1)
    rw [htrig]
    field_simp [hne]
    linarith [hsq]
  refine ⟨⟨?_, fun i ↦ ?_⟩, hinner⟩
  · change minkowski3Inner _ _ ^ 2 = 1
    rw [hinner]; norm_num
  · fin_cases i <;> dsimp
    · change minkowski3Inner _ _ = 0
      rw [rotTimelikeAxis_coordPartial_zero hf, rotTimelikeAxisTimelikeNormal,
        minkowski3Inner_smul_right, minkowski3Inner_vec3]
      have hz : Real.cos (x 1) * (Real.cos (x 1) * deriv f (x 0)) +
          Real.sin (x 1) * (Real.sin (x 1) * deriv f (x 0)) - deriv f (x 0) * 1 = 0 := by
        linear_combination deriv f (x 0) * Real.cos_sq_add_sin_sq (x 1)
      rw [hz, mul_zero]
    · change minkowski3Inner _ _ = 0
      rw [rotTimelikeAxis_coordPartial_one, rotTimelikeAxisTimelikeNormal,
        minkowski3Inner_smul_right, minkowski3Inner_vec3]
      ring

/-- Any unit normal field `N` to `rotTimelikeAxisParam f` at `x` (`x 0 ≠ 0`) equals either
`+N₀(x)` or `-N₀(x)` where `N₀` is the canonical unit normal. -/
theorem rotTimelikeAxis_unitNormal_eq_pos_or_neg {f : ℝ → ℝ} {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {x : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f (x 0)) (hr : x 0 ≠ 0)
    (hN : PseudoEuclidean.IsUnitNormalAt minkowski3Sign (rotTimelikeAxisParam f) N x) :
    (deriv f (x 0) ^ 2 < 1 →
      N x = rotTimelikeAxisSpacelikeNormal f x ∨ N x = -rotTimelikeAxisSpacelikeNormal f x) ∧
    (1 < deriv f (x 0) ^ 2 →
      N x = rotTimelikeAxisTimelikeNormal f x ∨ N x = -rotTimelikeAxisTimelikeNormal f x) := by
  have ho0 :
      minkowski3Inner (PseudoEuclidean.coordPartial 0 (rotTimelikeAxisParam f) x) (N x) = 0 :=
    hN.orthogonal 0
  have ho1 :
      minkowski3Inner (PseudoEuclidean.coordPartial 1 (rotTimelikeAxisParam f) x) (N x) = 0 :=
    hN.orthogonal 1
  rw [rotTimelikeAxis_coordPartial_zero hf, minkowski3Inner_apply] at ho0
  rw [rotTimelikeAxis_coordPartial_one, minkowski3Inner_apply] at ho1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at ho0 ho1
  have horth1 : N x 1 * Real.cos (x 1) = N x 0 * Real.sin (x 1) := by
    have hmul : x 0 * (N x 1 * Real.cos (x 1) - N x 0 * Real.sin (x 1)) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hr)
  have hN0 : N x 0 = Real.cos (x 1) * deriv f (x 0) * N x 2 := by
    linear_combination Real.cos (x 1) * ho0 - Real.sin (x 1) * horth1 -
      N x 0 * Real.cos_sq_add_sin_sq (x 1)
  have hN1 : N x 1 = Real.sin (x 1) * deriv f (x 0) * N x 2 := by
    linear_combination Real.sin (x 1) * ho0 + Real.cos (x 1) * horth1 -
      N x 1 * Real.cos_sq_add_sin_sq (x 1)
  have hnorm : (N x 2 ^ 2 * (deriv f (x 0) ^ 2 - 1)) ^ 2 = 1 := by
    have hn := hN.1
    change minkowski3Inner (N x) (N x) ^ 2 = 1 at hn
    rw [minkowski3Inner_apply, hN0, hN1] at hn
    have hiden : (Real.cos (x 1) * deriv f (x 0) * N x 2) *
          (Real.cos (x 1) * deriv f (x 0) * N x 2) +
        (Real.sin (x 1) * deriv f (x 0) * N x 2) *
          (Real.sin (x 1) * deriv f (x 0) * N x 2) - N x 2 * N x 2 =
        N x 2 ^ 2 * (deriv f (x 0) ^ 2 - 1) := by
      linear_combination (deriv f (x 0) * N x 2) ^ 2 * Real.cos_sq_add_sin_sq (x 1)
    rwa [hiden] at hn
  constructor
  · intro hsp
    have h1 : 0 < 1 - deriv f (x 0) ^ 2 := sub_pos.mpr hsp
    have hsq : Real.sqrt (1 - deriv f (x 0) ^ 2) ^ 2 = 1 - deriv f (x 0) ^ 2 :=
      Real.sq_sqrt (le_of_lt h1)
    have hN2_sq : N x 2 ^ 2 = (1 / Real.sqrt (1 - deriv f (x 0) ^ 2)) ^ 2 := by
      have hcases := sq_eq_one_iff.mp hnorm
      rcases hcases with hpos | hneg
      · exfalso; nlinarith [sq_nonneg (N x 2)]
      · have hmul : N x 2 ^ 2 * Real.sqrt (1 - deriv f (x 0) ^ 2) ^ 2 = 1 := by
          rw [hsq]; linarith
        rw [one_div, inv_pow]
        exact eq_inv_of_mul_eq_one_left hmul
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hN2_sq with hpos | hneg
    · right
      ext i; fin_cases i <;>
        simp [rotTimelikeAxisSpacelikeNormal, hN0, hN1, hpos] <;> ring
    · left
      ext i; fin_cases i <;>
        simp [rotTimelikeAxisSpacelikeNormal, hN0, hN1, hneg] <;> ring
  · intro htm
    have h1 : 0 < deriv f (x 0) ^ 2 - 1 := sub_pos.mpr htm
    have hsq : Real.sqrt (deriv f (x 0) ^ 2 - 1) ^ 2 = deriv f (x 0) ^ 2 - 1 :=
      Real.sq_sqrt (le_of_lt h1)
    have hN2_sq : N x 2 ^ 2 = (1 / Real.sqrt (deriv f (x 0) ^ 2 - 1)) ^ 2 := by
      have hcases := sq_eq_one_iff.mp hnorm
      rcases hcases with hpos | hneg
      · have hmul : N x 2 ^ 2 * Real.sqrt (deriv f (x 0) ^ 2 - 1) ^ 2 = 1 := by
          rw [hsq]; exact hpos
        rw [one_div, inv_pow]
        exact eq_inv_of_mul_eq_one_left hmul
      · exfalso; nlinarith [sq_nonneg (N x 2)]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hN2_sq with hpos | hneg
    · left
      ext i; fin_cases i <;>
        simp [rotTimelikeAxisTimelikeNormal, hN0, hN1, hpos] <;> ring
    · right
      ext i; fin_cases i <;>
        simp [rotTimelikeAxisTimelikeNormal, hN0, hN1, hneg] <;> ring

private lemma rotTimelikeAxis_secondPartials {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf1 : ∀ᶠ r in nhds (x 0), DifferentiableAt ℝ f r)
    (hf2 : DifferentiableAt ℝ (deriv f) (x 0)) :
    PseudoEuclidean.secondPartial 0 0 (rotTimelikeAxisParam f) x =
        ![0, 0, deriv (deriv f) (x 0)] ∧
      PseudoEuclidean.secondPartial 0 1 (rotTimelikeAxisParam f) x =
        ![-Real.sin (x 1), Real.cos (x 1), 0] ∧
      PseudoEuclidean.secondPartial 1 0 (rotTimelikeAxisParam f) x =
        ![-Real.sin (x 1), Real.cos (x 1), 0] ∧
      PseudoEuclidean.secondPartial 1 1 (rotTimelikeAxisParam f) x =
        ![-x 0 * Real.cos (x 1), -x 0 * Real.sin (x 1), 0] := by
  have hf0 : DifferentiableAt ℝ f (x 0) := hf1.self_of_nhds
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hev : (fun s ↦ PseudoEuclidean.coordPartial 0 (rotTimelikeAxisParam f)
        (Function.update x 0 s)) =ᶠ[nhds (x 0)]
        fun s ↦ ![Real.cos (x 1), Real.sin (x 1), deriv f s] := by
      filter_upwards [hf1] with s hs
      simpa [Function.update] using
        rotTimelikeAxis_coordPartial_zero (x := Function.update x 0 s) hs
    have hd : HasDerivAt (fun s ↦ (![Real.cos (x 1), Real.sin (x 1), deriv f s] : Fin 3 → ℝ))
        ![0, 0, deriv (deriv f) (x 0)] (x 0) :=
      hasDerivAt_fin3 (hasDerivAt_const _ _) (hasDerivAt_const _ _) hf2.hasDerivAt
    exact (hd.congr_of_eventuallyEq hev).secondPartial_eq
  · have hev : (fun s ↦ PseudoEuclidean.coordPartial 1 (rotTimelikeAxisParam f)
        (Function.update x 0 s)) =ᶠ[nhds (x 0)]
        fun s ↦ ![-s * Real.sin (x 1), s * Real.cos (x 1), 0] := by
      filter_upwards with s
      simpa [Function.update] using rotTimelikeAxis_coordPartial_one f (Function.update x 0 s)
    have hd0 : HasDerivAt (fun s ↦ -s * Real.sin (x 1)) (-Real.sin (x 1)) (x 0) := by
      simpa using (hasDerivAt_id (x 0)).neg.mul_const (Real.sin (x 1))
    have hd1 : HasDerivAt (fun s ↦ s * Real.cos (x 1)) (Real.cos (x 1)) (x 0) := by
      simpa using (hasDerivAt_id (x 0)).mul_const (Real.cos (x 1))
    have hd := hasDerivAt_fin3 hd0 hd1 (hasDerivAt_const (x 0) (0 : ℝ))
    exact (hd.congr_of_eventuallyEq hev).secondPartial_eq
  · have hev : (fun θ ↦ PseudoEuclidean.coordPartial 0 (rotTimelikeAxisParam f)
        (Function.update x 1 θ)) =ᶠ[nhds (x 1)]
        fun θ ↦ ![Real.cos θ, Real.sin θ, deriv f (x 0)] := by
      filter_upwards with θ
      simpa [Function.update] using
        rotTimelikeAxis_coordPartial_zero (x := Function.update x 1 θ) hf0
    have hd := hasDerivAt_fin3 (Real.hasDerivAt_cos (x 1)) (Real.hasDerivAt_sin (x 1))
      (hasDerivAt_const (x 1) (deriv f (x 0)))
    exact (hd.congr_of_eventuallyEq hev).secondPartial_eq
  · have hev : (fun θ ↦ PseudoEuclidean.coordPartial 1 (rotTimelikeAxisParam f)
        (Function.update x 1 θ)) =ᶠ[nhds (x 1)]
        fun θ ↦ ![-x 0 * Real.sin θ, x 0 * Real.cos θ, 0] := by
      filter_upwards with θ
      simpa [Function.update] using rotTimelikeAxis_coordPartial_one f (Function.update x 1 θ)
    have hd0 : HasDerivAt (fun θ ↦ -x 0 * Real.sin θ) (-x 0 * Real.cos (x 1)) (x 1) := by
      convert (Real.hasDerivAt_sin (x 1)).const_mul (-x 0) using 1
    have hd1 : HasDerivAt (fun θ ↦ x 0 * Real.cos θ) (-x 0 * Real.sin (x 1)) (x 1) := by
      convert (Real.hasDerivAt_cos (x 1)).const_mul (x 0) using 1; ring
    have hd := hasDerivAt_fin3 hd0 hd1 (hasDerivAt_const (x 1) (0 : ℝ))
    exact (hd.congr_of_eventuallyEq hev).secondPartial_eq

/-- Exact Gauss curvature `K = -f'(r) f''(r) / (r (1 - f'(r)²)²)` for `rotTimelikeAxisParam`
in the spacelike regime `f'(r)² < 1`. -/
theorem rotTimelikeAxis_gaussCurv_spacelike {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf1 : ∀ᶠ r in nhds (x 0), DifferentiableAt ℝ f r)
    (hf2 : DifferentiableAt ℝ (deriv f) (x 0))
    (hr : x 0 ≠ 0) (hsp : deriv f (x 0) ^ 2 < 1) :
    PseudoEuclidean.gaussCurv minkowski3Sign (rotTimelikeAxisParam f)
      (rotTimelikeAxisSpacelikeNormal f) x =
      -(deriv f (x 0) * deriv (deriv f) (x 0)) /
        (x 0 * (1 - deriv f (x 0) ^ 2) ^ 2) := by
  have hf0 : DifferentiableAt ℝ f (x 0) := hf1.self_of_nhds
  have h1 : 0 < 1 - deriv f (x 0) ^ 2 := sub_pos.mpr hsp
  have hsq : Real.sqrt (1 - deriv f (x 0) ^ 2) ^ 2 = 1 - deriv f (x 0) ^ 2 :=
    Real.sq_sqrt (le_of_lt h1)
  have hne_sq : Real.sqrt (1 - deriv f (x 0) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1)
  have h1_ne : 1 - deriv f (x 0) ^ 2 ≠ 0 := ne_of_gt h1
  obtain ⟨hs00, hs01, hs10, hs11⟩ := rotTimelikeAxis_secondPartials hf1 hf2
  have hh00 : PseudoEuclidean.secondFundForm minkowski3Sign (rotTimelikeAxisParam f)
      (rotTimelikeAxisSpacelikeNormal f) x 0 0 =
      deriv (deriv f) (x 0) / Real.sqrt (1 - deriv f (x 0) ^ 2) := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs00, rotTimelikeAxisSpacelikeNormal, minkowski3Inner_smul_right, minkowski3Inner_vec3]
    ring
  have hh01 : PseudoEuclidean.secondFundForm minkowski3Sign (rotTimelikeAxisParam f)
      (rotTimelikeAxisSpacelikeNormal f) x 0 1 = 0 := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs01, rotTimelikeAxisSpacelikeNormal, minkowski3Inner_smul_right, minkowski3Inner_vec3]
    ring
  have hh10 : PseudoEuclidean.secondFundForm minkowski3Sign (rotTimelikeAxisParam f)
      (rotTimelikeAxisSpacelikeNormal f) x 1 0 = 0 := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs10, rotTimelikeAxisSpacelikeNormal, minkowski3Inner_smul_right, minkowski3Inner_vec3]
    ring
  have hh11 : PseudoEuclidean.secondFundForm minkowski3Sign (rotTimelikeAxisParam f)
      (rotTimelikeAxisSpacelikeNormal f) x 1 1 =
      x 0 * deriv f (x 0) / Real.sqrt (1 - deriv f (x 0) ^ 2) := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs11, rotTimelikeAxisSpacelikeNormal, minkowski3Inner_smul_right, minkowski3Inner_vec3]
    have htrig : (-x 0 * Real.cos (x 1)) * (Real.cos (x 1) * deriv f (x 0)) +
        (-x 0 * Real.sin (x 1)) * (Real.sin (x 1) * deriv f (x 0)) - 0 * 1 =
        -(x 0 * deriv f (x 0)) := by
      linear_combination -(x 0 * deriv f (x 0)) * Real.cos_sq_add_sin_sq (x 1)
    rw [htrig]; ring
  obtain ⟨hg00, hg01, hg11, _⟩ := rotTimelikeAxis_firstFundForm_det hf0
  obtain ⟨_, hNinner⟩ := rotTimelikeAxisSpacelikeNormal_isUnitNormalAt hf0 hsp
  rw [gaussCurv_of_diag_forms hg01 hh01 hh10, hNinner, hh00, hh11, hg00, hg11]
  field_simp [hne_sq, hr, h1_ne]
  rw [hsq]

/-- Exact Gauss curvature `K = -f'(r) f''(r) / (r (f'(r)² - 1)²)` for `rotTimelikeAxisParam`
in the timelike regime `f'(r)² > 1`. -/
theorem rotTimelikeAxis_gaussCurv_timelike {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf1 : ∀ᶠ r in nhds (x 0), DifferentiableAt ℝ f r)
    (hf2 : DifferentiableAt ℝ (deriv f) (x 0))
    (hr : x 0 ≠ 0) (htm : 1 < deriv f (x 0) ^ 2) :
    PseudoEuclidean.gaussCurv minkowski3Sign (rotTimelikeAxisParam f)
      (rotTimelikeAxisTimelikeNormal f) x =
      -(deriv f (x 0) * deriv (deriv f) (x 0)) /
        (x 0 * (deriv f (x 0) ^ 2 - 1) ^ 2) := by
  have hf0 : DifferentiableAt ℝ f (x 0) := hf1.self_of_nhds
  have h1 : 0 < deriv f (x 0) ^ 2 - 1 := sub_pos.mpr htm
  have hsq : Real.sqrt (deriv f (x 0) ^ 2 - 1) ^ 2 = deriv f (x 0) ^ 2 - 1 :=
    Real.sq_sqrt (le_of_lt h1)
  have hne_sq : Real.sqrt (deriv f (x 0) ^ 2 - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1)
  have h1_ne : deriv f (x 0) ^ 2 - 1 ≠ 0 := ne_of_gt h1
  obtain ⟨hs00, hs01, hs10, hs11⟩ := rotTimelikeAxis_secondPartials hf1 hf2
  have hh00 : PseudoEuclidean.secondFundForm minkowski3Sign (rotTimelikeAxisParam f)
      (rotTimelikeAxisTimelikeNormal f) x 0 0 =
      -deriv (deriv f) (x 0) / Real.sqrt (deriv f (x 0) ^ 2 - 1) := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs00, rotTimelikeAxisTimelikeNormal, minkowski3Inner_smul_right, minkowski3Inner_vec3]
    ring
  have hh01 : PseudoEuclidean.secondFundForm minkowski3Sign (rotTimelikeAxisParam f)
      (rotTimelikeAxisTimelikeNormal f) x 0 1 = 0 := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs01, rotTimelikeAxisTimelikeNormal, minkowski3Inner_smul_right, minkowski3Inner_vec3]
    ring
  have hh10 : PseudoEuclidean.secondFundForm minkowski3Sign (rotTimelikeAxisParam f)
      (rotTimelikeAxisTimelikeNormal f) x 1 0 = 0 := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs10, rotTimelikeAxisTimelikeNormal, minkowski3Inner_smul_right, minkowski3Inner_vec3]
    ring
  have hh11 : PseudoEuclidean.secondFundForm minkowski3Sign (rotTimelikeAxisParam f)
      (rotTimelikeAxisTimelikeNormal f) x 1 1 =
      -(x 0 * deriv f (x 0)) / Real.sqrt (deriv f (x 0) ^ 2 - 1) := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs11, rotTimelikeAxisTimelikeNormal, minkowski3Inner_smul_right, minkowski3Inner_vec3]
    have htrig : (-x 0 * Real.cos (x 1)) * (Real.cos (x 1) * deriv f (x 0)) +
        (-x 0 * Real.sin (x 1)) * (Real.sin (x 1) * deriv f (x 0)) - 0 * 1 =
        -(x 0 * deriv f (x 0)) := by
      linear_combination -(x 0 * deriv f (x 0)) * Real.cos_sq_add_sin_sq (x 1)
    rw [htrig]; ring
  obtain ⟨hg00, hg01, hg11, _⟩ := rotTimelikeAxis_firstFundForm_det hf0
  obtain ⟨_, hNinner⟩ := rotTimelikeAxisTimelikeNormal_isUnitNormalAt hf0 htm
  rw [gaussCurv_of_diag_forms hg01 hh01 hh10, hNinner, hh00, hh11, hg00, hg11]
  rw [show (1 : ℝ) - deriv f (x 0) ^ 2 = -(deriv f (x 0) ^ 2 - 1) by ring]
  field_simp [hne_sq, hr, h1_ne]
  rw [hsq]

end TimelikeAxisGeom

end Papers.arxiv_2202_06131
