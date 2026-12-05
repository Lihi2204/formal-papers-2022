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

/-!
# Extrinsic Differential Geometry of Lightlike-Axis Rotational Surfaces in Minkowski 3-Space

Computes the coordinate tangent vectors, first fundamental forms, causal characters, canonical unit
normal fields (and uniqueness of unit normals up to sign `± 1`), second fundamental forms, and
exact Gauss curvatures for rotational surfaces with lightlike rotation axis `ℝ (e₂ + e₃)`
(`rotLightlikeAxisParam`, `\eqref{p3}`) in $\mathbb{R}_1^3$.

## Main declarations

- **First fundamental form & causal character**: `rotLightlikeAxis_coordPartial_zero`,
  `rotLightlikeAxis_coordPartial_one`, `rotLightlikeAxis_firstFundForm_det`,
  `rotLightlikeAxis_spacelike_iff`, `rotLightlikeAxis_timelike_iff`.
- **Unit normals & uniqueness up to sign**: `rotLightlikeAxisSpacelikeNormal`,
  `rotLightlikeAxisTimelikeNormal`, `rotLightlikeAxisSpacelikeNormal_isUnitNormalAt`,
  `rotLightlikeAxisTimelikeNormal_isUnitNormalAt`, `rotLightlikeAxis_unitNormal_eq_pos_or_neg`.
- **Exact Gauss curvature**: `rotLightlikeAxis_gaussCurv_spacelike`,
  `rotLightlikeAxis_gaussCurv_timelike`.

## Source correspondence

- `main.tex` (`arXiv:2202.06131`):
  - Section 2 (, `\eqref{p3}`): induced metric `EG - F² = 16 r² f'(r)` and causal
    character (`f' > 0` spacelike, `f' < 0` timelike).
  - Section 3.3: `rotLightlikeAxisSpacelikeNormal` and `K = f'' / (8 r f'^2)`.
  - Section 4.3 (line 657): `rotLightlikeAxisTimelikeNormal` and `K = f'' / (8 r f'^2)`.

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

private lemma hasDerivAt_const_mul_id (c t₀ : ℝ) : HasDerivAt (fun t : ℝ ↦ c * t) c t₀ := by
  rw [hasDerivAt_iff_tendsto]
  have heq : (fun t : ℝ ↦ ‖t - t₀‖⁻¹ * ‖c * t - c * t₀ - (t - t₀) • c‖) = fun _ ↦ 0 := by
    funext t
    have halg : c * t - c * t₀ - (t - t₀) • c = 0 := by simp [smul_eq_mul]; ring
    rw [halg, norm_zero, mul_zero]
  rw [heq]
  exact tendsto_const_nhds

private lemma hasDerivAt_const_mul_sq (c t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (2 * c * t₀) t₀ := by
  rw [hasDerivAt_iff_tendsto]
  have heq : (fun t : ℝ ↦ ‖t - t₀‖⁻¹ * ‖c * t ^ 2 - c * t₀ ^ 2 - (t - t₀) • (2 * c * t₀)‖) =
      fun t : ℝ ↦ ‖c‖ * ‖t - t₀‖ := by
    funext t
    have halg : c * t ^ 2 - c * t₀ ^ 2 - (t - t₀) • (2 * c * t₀) = c * (t - t₀) ^ 2 := by
      simp [smul_eq_mul]; ring
    rw [halg, norm_mul, norm_pow, sq]
    by_cases ht : t - t₀ = 0
    · simp [ht]
    · have hinv : ‖t - t₀‖⁻¹ * (‖c‖ * (‖t - t₀‖ * ‖t - t₀‖)) =
          (‖t - t₀‖⁻¹ * ‖t - t₀‖) * (‖c‖ * ‖t - t₀‖) := by ring
      rw [hinv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht), one_mul]
  rw [heq]
  have hcont : Continuous (fun t : ℝ ↦ ‖c‖ * ‖t - t₀‖) :=
    continuous_const.mul (continuous_id.sub continuous_const).norm
  simpa using hcont.tendsto t₀

private lemma hasDerivAt_sq (t₀ : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * t₀) t₀ := by
  simpa using hasDerivAt_const_mul_sq 1 t₀

/-! ### 2. Lightlike Axis Parametrization `\eqref{p3}` -/

section LightlikeAxisGeom

/-- Coordinate partial `∂_r X(r, t) = (2t, f'(r) + 1 - t², f'(r) - 1 - t²)` for
`rotLightlikeAxisParam`. -/
theorem rotLightlikeAxis_coordPartial_zero {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) :
    PseudoEuclidean.coordPartial 0 (rotLightlikeAxisParam f) x =
      ![2 * x 1, deriv f (x 0) + 1 - x 1 ^ 2, deriv f (x 0) - 1 - x 1 ^ 2] := by
  have h0 : HasDerivAt (fun s ↦ 2 * s * x 1) (2 * x 1) (x 0) := by
    convert hasDerivAt_const_mul_id (2 * x 1) (x 0) using 1
    funext s; ring
  have hx1 : HasDerivAt (fun s ↦ s * x 1 ^ 2) (x 1 ^ 2) (x 0) := by
    convert hasDerivAt_const_mul_id (x 1 ^ 2) (x 0) using 1
    funext s; ring
  have h1 : HasDerivAt (fun s ↦ f s + s - s * x 1 ^ 2)
      (deriv f (x 0) + 1 - x 1 ^ 2) (x 0) :=
    (hf.hasDerivAt.add (hasDerivAt_id (x 0))).sub hx1
  have h2 : HasDerivAt (fun s ↦ f s - s - s * x 1 ^ 2)
      (deriv f (x 0) - 1 - x 1 ^ 2) (x 0) :=
    (hf.hasDerivAt.sub (hasDerivAt_id (x 0))).sub hx1
  have h := hasDerivAt_fin3 h0 h1 h2
  simpa [rotLightlikeAxisParam_def, Function.update] using h.coordPartial_eq

/-- Coordinate partial `∂_t X(r, t) = (2r, -2rt, -2rt)` for `rotLightlikeAxisParam`. -/
theorem rotLightlikeAxis_coordPartial_one (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    PseudoEuclidean.coordPartial 1 (rotLightlikeAxisParam f) x =
      ![2 * x 0, -2 * x 0 * x 1, -2 * x 0 * x 1] := by
  have hsq : HasDerivAt (fun t : ℝ ↦ x 0 * t ^ 2) (2 * x 0 * x 1) (x 1) :=
    hasDerivAt_const_mul_sq (x 0) (x 1)
  have h0 : HasDerivAt (fun t ↦ 2 * x 0 * t) (2 * x 0) (x 1) :=
    hasDerivAt_const_mul_id (2 * x 0) (x 1)
  have h1 : HasDerivAt (fun t ↦ f (x 0) + x 0 - x 0 * t ^ 2) (-2 * x 0 * x 1) (x 1) := by
    convert (hasDerivAt_const (x 1) (f (x 0) + x 0)).sub hsq using 1
    ring
  have h2 : HasDerivAt (fun t ↦ f (x 0) - x 0 - x 0 * t ^ 2) (-2 * x 0 * x 1) (x 1) := by
    convert (hasDerivAt_const (x 1) (f (x 0) - x 0)).sub hsq using 1
    ring
  have h := hasDerivAt_fin3 h0 h1 h2
  have h' : HasDerivAt (fun t ↦ rotLightlikeAxisParam f (Function.update x 1 t))
      ![2 * x 0, -2 * x 0 * x 1, -2 * x 0 * x 1] (x 1) := by
    simpa [rotLightlikeAxisParam_def, Function.update] using h
  exact h'.coordPartial_eq

/-- First fundamental form entries and determinant `EG - F² = 16 r² f'(r)` for
`rotLightlikeAxisParam`. -/
theorem rotLightlikeAxis_firstFundForm_det {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) :
    PseudoEuclidean.firstFundForm minkowski3Sign (rotLightlikeAxisParam f) x 0 0 =
        4 * deriv f (x 0) ∧
      PseudoEuclidean.firstFundForm minkowski3Sign (rotLightlikeAxisParam f) x 0 1 = 0 ∧
      PseudoEuclidean.firstFundForm minkowski3Sign (rotLightlikeAxisParam f) x 1 1 = 4 * x 0 ^ 2 ∧
      (PseudoEuclidean.firstFundForm minkowski3Sign (rotLightlikeAxisParam f) x).det =
        16 * x 0 ^ 2 * deriv f (x 0) := by
  have hp0 := rotLightlikeAxis_coordPartial_zero hf
  have hp1 := rotLightlikeAxis_coordPartial_one f x
  have hg00 : PseudoEuclidean.firstFundForm minkowski3Sign (rotLightlikeAxisParam f) x 0 0 =
      4 * deriv f (x 0) := by
    rw [PseudoEuclidean.firstFundForm_apply]
    change minkowski3Inner _ _ = _
    rw [hp0, minkowski3Inner_vec3]
    ring
  have hg01 : PseudoEuclidean.firstFundForm minkowski3Sign (rotLightlikeAxisParam f) x 0 1 = 0 := by
    rw [PseudoEuclidean.firstFundForm_apply]
    change minkowski3Inner _ _ = _
    rw [hp0, hp1, minkowski3Inner_vec3]
    ring
  have hg11 : PseudoEuclidean.firstFundForm minkowski3Sign (rotLightlikeAxisParam f) x 1 1 =
      4 * x 0 ^ 2 := by
    rw [PseudoEuclidean.firstFundForm_apply]
    change minkowski3Inner _ _ = _
    rw [hp1, minkowski3Inner_vec3]
    ring
  have hg10 : PseudoEuclidean.firstFundForm minkowski3Sign (rotLightlikeAxisParam f) x 1 0 = 0 := by
    rw [PseudoEuclidean.firstFundForm_comm, hg01]
  refine ⟨hg00, hg01, hg11, ?_⟩
  rw [det_fin2_of_diag hg01 hg10, hg00, hg11]
  ring

/-- `rotLightlikeAxisParam f` is spacelike at `x` (`x 0 ≠ 0`) iff `0 < f'(x 0)`. -/
theorem rotLightlikeAxis_spacelike_iff {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) (hr : x 0 ≠ 0) :
    IsSpacelikeSurfaceAt (rotLightlikeAxisParam f) x ↔ 0 < deriv f (x 0) := by
  rw [isSpacelikeSurfaceAt_iff, (rotLightlikeAxis_firstFundForm_det hf).2.2.2]
  have hr2 : 0 < 16 * x 0 ^ 2 := by positivity
  constructor
  · intro h; nlinarith
  · intro h; exact mul_pos hr2 h

/-- `rotLightlikeAxisParam f` is timelike at `x` (`x 0 ≠ 0`) iff `f'(x 0) < 0`. -/
theorem rotLightlikeAxis_timelike_iff {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) (hr : x 0 ≠ 0) :
    IsTimelikeSurfaceAt (rotLightlikeAxisParam f) x ↔ deriv f (x 0) < 0 := by
  rw [isTimelikeSurfaceAt_iff, (rotLightlikeAxis_firstFundForm_det hf).2.2.2]
  have hr2 : 0 < 16 * x 0 ^ 2 := by positivity
  constructor
  · intro h; nlinarith
  · intro h; exact mul_neg_of_pos_of_neg hr2 h

/-- Canonical spacelike-regime unit normal for `\eqref{p3}` (Section 3.3, line 405):
`N(r, t) = (1 / (2 √(f'(r)))) (-2t, -1 + t² + f'(r), 1 + t² + f'(r))`. -/
noncomputable def rotLightlikeAxisSpacelikeNormal (f : ℝ → ℝ) (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  (1 / (2 * Real.sqrt (deriv f (x 0)))) •
    ![-2 * x 1, -1 + x 1 ^ 2 + deriv f (x 0), 1 + x 1 ^ 2 + deriv f (x 0)]

/-- Definitional unfolding of `rotLightlikeAxisSpacelikeNormal`. -/
theorem rotLightlikeAxisSpacelikeNormal_def (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    rotLightlikeAxisSpacelikeNormal f x =
      (1 / (2 * Real.sqrt (deriv f (x 0)))) •
        ![-2 * x 1, -1 + x 1 ^ 2 + deriv f (x 0), 1 + x 1 ^ 2 + deriv f (x 0)] := rfl

/-- Canonical timelike-regime unit normal for `\eqref{p3}` (Section 4.3):
`N(r, t) = (1 / (2 √(-f'(r)))) (-2t, -1 + t² + f'(r), 1 + t² + f'(r))`. -/
noncomputable def rotLightlikeAxisTimelikeNormal (f : ℝ → ℝ) (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  (1 / (2 * Real.sqrt (-deriv f (x 0)))) •
    ![-2 * x 1, -1 + x 1 ^ 2 + deriv f (x 0), 1 + x 1 ^ 2 + deriv f (x 0)]

/-- Definitional unfolding of `rotLightlikeAxisTimelikeNormal`. -/
theorem rotLightlikeAxisTimelikeNormal_def (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    rotLightlikeAxisTimelikeNormal f x =
      (1 / (2 * Real.sqrt (-deriv f (x 0)))) •
        ![-2 * x 1, -1 + x 1 ^ 2 + deriv f (x 0), 1 + x 1 ^ 2 + deriv f (x 0)] := rfl

/-- In the spacelike regime `0 < f'(r)`, `rotLightlikeAxisSpacelikeNormal` is a timelike unit
normal field (`⟨N, N⟩ = -1`). -/
theorem rotLightlikeAxisSpacelikeNormal_isUnitNormalAt {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) (hsp : 0 < deriv f (x 0)) :
    PseudoEuclidean.IsUnitNormalAt minkowski3Sign (rotLightlikeAxisParam f)
      (rotLightlikeAxisSpacelikeNormal f) x ∧
    minkowski3Inner (rotLightlikeAxisSpacelikeNormal f x)
      (rotLightlikeAxisSpacelikeNormal f x) = -1 := by
  have hsq : Real.sqrt (deriv f (x 0)) ^ 2 = deriv f (x 0) := Real.sq_sqrt (le_of_lt hsp)
  have hne : Real.sqrt (deriv f (x 0)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsp)
  have hinner : minkowski3Inner (rotLightlikeAxisSpacelikeNormal f x)
      (rotLightlikeAxisSpacelikeNormal f x) = -1 := by
    rw [rotLightlikeAxisSpacelikeNormal_def, minkowski3Inner_smul_left,
      minkowski3Inner_smul_right, minkowski3Inner_vec3]
    have hpoly : (-2 * x 1) * (-2 * x 1) +
        (-1 + x 1 ^ 2 + deriv f (x 0)) * (-1 + x 1 ^ 2 + deriv f (x 0)) -
        (1 + x 1 ^ 2 + deriv f (x 0)) * (1 + x 1 ^ 2 + deriv f (x 0)) =
        -4 * deriv f (x 0) := by ring
    rw [hpoly]
    field_simp [hne]
    linarith [hsq]
  refine ⟨⟨?_, fun i ↦ ?_⟩, hinner⟩
  · change minkowski3Inner _ _ ^ 2 = 1
    rw [hinner]; norm_num
  · fin_cases i <;> dsimp
    · change minkowski3Inner _ _ = 0
      rw [rotLightlikeAxis_coordPartial_zero hf, rotLightlikeAxisSpacelikeNormal_def,
        minkowski3Inner_smul_right, minkowski3Inner_vec3]
      ring
    · change minkowski3Inner _ _ = 0
      rw [rotLightlikeAxis_coordPartial_one, rotLightlikeAxisSpacelikeNormal_def,
        minkowski3Inner_smul_right, minkowski3Inner_vec3]
      ring

/-- In the timelike regime `f'(r) < 0`, `rotLightlikeAxisTimelikeNormal` is a spacelike unit
normal field (`⟨N, N⟩ = 1`). -/
theorem rotLightlikeAxisTimelikeNormal_isUnitNormalAt {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) (htm : deriv f (x 0) < 0) :
    PseudoEuclidean.IsUnitNormalAt minkowski3Sign (rotLightlikeAxisParam f)
      (rotLightlikeAxisTimelikeNormal f) x ∧
    minkowski3Inner (rotLightlikeAxisTimelikeNormal f x)
      (rotLightlikeAxisTimelikeNormal f x) = 1 := by
  have h1 : 0 < -deriv f (x 0) := neg_pos.mpr htm
  have hsq : Real.sqrt (-deriv f (x 0)) ^ 2 = -deriv f (x 0) := Real.sq_sqrt (le_of_lt h1)
  have hne : Real.sqrt (-deriv f (x 0)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1)
  have hinner : minkowski3Inner (rotLightlikeAxisTimelikeNormal f x)
      (rotLightlikeAxisTimelikeNormal f x) = 1 := by
    rw [rotLightlikeAxisTimelikeNormal_def, minkowski3Inner_smul_left,
      minkowski3Inner_smul_right, minkowski3Inner_vec3]
    have hpoly : (-2 * x 1) * (-2 * x 1) +
        (-1 + x 1 ^ 2 + deriv f (x 0)) * (-1 + x 1 ^ 2 + deriv f (x 0)) -
        (1 + x 1 ^ 2 + deriv f (x 0)) * (1 + x 1 ^ 2 + deriv f (x 0)) =
        4 * (-deriv f (x 0)) := by ring
    rw [hpoly]
    field_simp [hne]
    linarith [hsq]
  refine ⟨⟨?_, fun i ↦ ?_⟩, hinner⟩
  · change minkowski3Inner _ _ ^ 2 = 1
    rw [hinner]; norm_num
  · fin_cases i <;> dsimp
    · change minkowski3Inner _ _ = 0
      rw [rotLightlikeAxis_coordPartial_zero hf, rotLightlikeAxisTimelikeNormal_def,
        minkowski3Inner_smul_right, minkowski3Inner_vec3]
      ring
    · change minkowski3Inner _ _ = 0
      rw [rotLightlikeAxis_coordPartial_one, rotLightlikeAxisTimelikeNormal_def,
        minkowski3Inner_smul_right, minkowski3Inner_vec3]
      ring

/-- Any unit normal field `N` to `rotLightlikeAxisParam f` at `x` (`x 0 ≠ 0`) equals either
`+N₀(x)` or `-N₀(x)` where `N₀` is the canonical unit normal. -/
theorem rotLightlikeAxis_unitNormal_eq_pos_or_neg {f : ℝ → ℝ} {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {x : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f (x 0)) (hr : x 0 ≠ 0)
    (hN : PseudoEuclidean.IsUnitNormalAt minkowski3Sign (rotLightlikeAxisParam f) N x) :
    (0 < deriv f (x 0) →
      N x = rotLightlikeAxisSpacelikeNormal f x ∨ N x = -rotLightlikeAxisSpacelikeNormal f x) ∧
    (deriv f (x 0) < 0 →
      N x = rotLightlikeAxisTimelikeNormal f x ∨ N x = -rotLightlikeAxisTimelikeNormal f x) := by
  have ho0 :
      minkowski3Inner (PseudoEuclidean.coordPartial 0 (rotLightlikeAxisParam f) x) (N x) = 0 :=
    hN.orthogonal 0
  have ho1 :
      minkowski3Inner (PseudoEuclidean.coordPartial 1 (rotLightlikeAxisParam f) x) (N x) = 0 :=
    hN.orthogonal 1
  rw [rotLightlikeAxis_coordPartial_zero hf, minkowski3Inner_apply] at ho0
  rw [rotLightlikeAxis_coordPartial_one, minkowski3Inner_apply] at ho1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at ho0 ho1
  have horth1 : N x 0 = x 1 * (N x 1 - N x 2) := by
    have hmul : 2 * x 0 * (N x 0 - x 1 * (N x 1 - N x 2)) = 0 := by linarith
    have h2r : 2 * x 0 ≠ 0 := mul_ne_zero two_ne_zero hr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2r)
  let c : ℝ := (N x 2 - N x 1) / 2
  have hN0 : N x 0 = c * (-2 * x 1) := by
    dsimp [c]; linarith
  have hN1 : N x 1 = c * (-1 + x 1 ^ 2 + deriv f (x 0)) := by
    dsimp [c]; linear_combination (1 / 2 : ℝ) * ho0 - x 1 * horth1
  have hN2 : N x 2 = c * (1 + x 1 ^ 2 + deriv f (x 0)) := by
    dsimp [c]; linear_combination (1 / 2 : ℝ) * ho0 - x 1 * horth1
  have hnorm : (-4 * c ^ 2 * deriv f (x 0)) ^ 2 = 1 := by
    have hn := hN.1
    change minkowski3Inner (N x) (N x) ^ 2 = 1 at hn
    rw [minkowski3Inner_apply, hN0, hN1, hN2] at hn
    have hiden : (c * (-2 * x 1)) * (c * (-2 * x 1)) +
        (c * (-1 + x 1 ^ 2 + deriv f (x 0))) * (c * (-1 + x 1 ^ 2 + deriv f (x 0))) -
        (c * (1 + x 1 ^ 2 + deriv f (x 0))) * (c * (1 + x 1 ^ 2 + deriv f (x 0))) =
        -4 * c ^ 2 * deriv f (x 0) := by ring
    rwa [hiden] at hn
  constructor
  · intro hsp
    have hsq : Real.sqrt (deriv f (x 0)) ^ 2 = deriv f (x 0) := Real.sq_sqrt (le_of_lt hsp)
    have hc_sq : c ^ 2 = (1 / (2 * Real.sqrt (deriv f (x 0)))) ^ 2 := by
      rcases sq_eq_one_iff.mp hnorm with hpos | hneg
      · exfalso; nlinarith [sq_nonneg c]
      · have hmul : c ^ 2 * (2 * Real.sqrt (deriv f (x 0))) ^ 2 = 1 := by
          calc c ^ 2 * (2 * Real.sqrt (deriv f (x 0))) ^ 2
              = 4 * c ^ 2 * Real.sqrt (deriv f (x 0)) ^ 2 := by ring
            _ = 4 * c ^ 2 * deriv f (x 0) := by rw [hsq]
            _ = 1 := by linarith
        rw [one_div, inv_pow]
        exact eq_inv_of_mul_eq_one_left hmul
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc_sq with hpos | hneg
    · left
      ext i; fin_cases i <;>
        simp [rotLightlikeAxisSpacelikeNormal, hN0, hN1, hN2, hpos]
    · right
      ext i; fin_cases i <;>
        simp [rotLightlikeAxisSpacelikeNormal, hN0, hN1, hN2, hneg]
  · intro htm
    have h1 : 0 < -deriv f (x 0) := neg_pos.mpr htm
    have hsq : Real.sqrt (-deriv f (x 0)) ^ 2 = -deriv f (x 0) := Real.sq_sqrt (le_of_lt h1)
    have hc_sq : c ^ 2 = (1 / (2 * Real.sqrt (-deriv f (x 0)))) ^ 2 := by
      rcases sq_eq_one_iff.mp hnorm with hpos | hneg
      · have hmul : c ^ 2 * (2 * Real.sqrt (-deriv f (x 0))) ^ 2 = 1 := by
          calc c ^ 2 * (2 * Real.sqrt (-deriv f (x 0))) ^ 2
              = 4 * c ^ 2 * Real.sqrt (-deriv f (x 0)) ^ 2 := by ring
            _ = 4 * c ^ 2 * (-deriv f (x 0)) := by rw [hsq]
            _ = 1 := by linarith
        rw [one_div, inv_pow]
        exact eq_inv_of_mul_eq_one_left hmul
      · exfalso; nlinarith [sq_nonneg c]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc_sq with hpos | hneg
    · left
      ext i; fin_cases i <;>
        simp [rotLightlikeAxisTimelikeNormal, hN0, hN1, hN2, hpos]
    · right
      ext i; fin_cases i <;>
        simp [rotLightlikeAxisTimelikeNormal, hN0, hN1, hN2, hneg]

private lemma rotLightlikeAxis_secondPartials {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf1 : ∀ᶠ r in nhds (x 0), DifferentiableAt ℝ f r)
    (hf2 : DifferentiableAt ℝ (deriv f) (x 0)) :
    PseudoEuclidean.secondPartial 0 0 (rotLightlikeAxisParam f) x =
        ![0, deriv (deriv f) (x 0), deriv (deriv f) (x 0)] ∧
      PseudoEuclidean.secondPartial 0 1 (rotLightlikeAxisParam f) x =
        ![2, -2 * x 1, -2 * x 1] ∧
      PseudoEuclidean.secondPartial 1 0 (rotLightlikeAxisParam f) x =
        ![2, -2 * x 1, -2 * x 1] ∧
      PseudoEuclidean.secondPartial 1 1 (rotLightlikeAxisParam f) x =
        ![0, -2 * x 0, -2 * x 0] := by
  have hf0 : DifferentiableAt ℝ f (x 0) := hf1.self_of_nhds
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hev : (fun s ↦ PseudoEuclidean.coordPartial 0 (rotLightlikeAxisParam f)
        (Function.update x 0 s)) =ᶠ[nhds (x 0)]
        fun s ↦ ![2 * x 1, deriv f s + 1 - x 1 ^ 2, deriv f s - 1 - x 1 ^ 2] := by
      filter_upwards [hf1] with s hs
      simpa [Function.update] using
        rotLightlikeAxis_coordPartial_zero (x := Function.update x 0 s) hs
    have hd1 : HasDerivAt (fun s ↦ deriv f s + 1 - x 1 ^ 2) (deriv (deriv f) (x 0)) (x 0) := by
      simpa using (hf2.hasDerivAt.add_const (1 : ℝ)).sub_const (x 1 ^ 2)
    have hd2 : HasDerivAt (fun s ↦ deriv f s - 1 - x 1 ^ 2) (deriv (deriv f) (x 0)) (x 0) := by
      simpa using (hf2.hasDerivAt.sub_const (1 : ℝ)).sub_const (x 1 ^ 2)
    have hd := hasDerivAt_fin3 (hasDerivAt_const (x 0) (2 * x 1)) hd1 hd2
    exact (hd.congr_of_eventuallyEq hev).secondPartial_eq
  · have hev : (fun s ↦ PseudoEuclidean.coordPartial 1 (rotLightlikeAxisParam f)
        (Function.update x 0 s)) =ᶠ[nhds (x 0)]
        fun s ↦ ![2 * s, -2 * s * x 1, -2 * s * x 1] := by
      filter_upwards with s
      simpa [Function.update] using rotLightlikeAxis_coordPartial_one f (Function.update x 0 s)
    have hd0 : HasDerivAt (fun s ↦ 2 * s) 2 (x 0) :=
      hasDerivAt_const_mul_id 2 (x 0)
    have hd1 : HasDerivAt (fun s ↦ -2 * s * x 1) (-2 * x 1) (x 0) := by
      convert hasDerivAt_const_mul_id (-2 * x 1) (x 0) using 1
      funext s; ring
    have hd := hasDerivAt_fin3 hd0 hd1 hd1
    exact (hd.congr_of_eventuallyEq hev).secondPartial_eq
  · have hev : (fun t ↦ PseudoEuclidean.coordPartial 0 (rotLightlikeAxisParam f)
        (Function.update x 1 t)) =ᶠ[nhds (x 1)]
        fun t ↦ ![2 * t, deriv f (x 0) + 1 - t ^ 2, deriv f (x 0) - 1 - t ^ 2] := by
      filter_upwards with t
      simpa [Function.update] using
        rotLightlikeAxis_coordPartial_zero (x := Function.update x 1 t) hf0
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x 1) (x 1) := hasDerivAt_sq (x 1)
    have hd0 : HasDerivAt (fun t ↦ 2 * t) 2 (x 1) := hasDerivAt_const_mul_id 2 (x 1)
    have hd1 : HasDerivAt (fun t ↦ deriv f (x 0) + 1 - t ^ 2) (-2 * x 1) (x 1) := by
      convert (hasDerivAt_const (x 1) (deriv f (x 0) + 1)).sub hsq using 1
      ring
    have hd2 : HasDerivAt (fun t ↦ deriv f (x 0) - 1 - t ^ 2) (-2 * x 1) (x 1) := by
      convert (hasDerivAt_const (x 1) (deriv f (x 0) - 1)).sub hsq using 1
      ring
    have hd := hasDerivAt_fin3 hd0 hd1 hd2
    exact (hd.congr_of_eventuallyEq hev).secondPartial_eq
  · have hev : (fun t ↦ PseudoEuclidean.coordPartial 1 (rotLightlikeAxisParam f)
        (Function.update x 1 t)) =ᶠ[nhds (x 1)]
        fun t ↦ ![2 * x 0, -2 * x 0 * t, -2 * x 0 * t] := by
      filter_upwards with t
      simpa [Function.update] using rotLightlikeAxis_coordPartial_one f (Function.update x 1 t)
    have hd1 : HasDerivAt (fun t ↦ -2 * x 0 * t) (-2 * x 0) (x 1) :=
      hasDerivAt_const_mul_id (-2 * x 0) (x 1)
    have hd := hasDerivAt_fin3 (hasDerivAt_const (x 1) (2 * x 0)) hd1 hd1
    exact (hd.congr_of_eventuallyEq hev).secondPartial_eq

/-- Exact Gauss curvature `K = f''(r) / (8 r f'(r)²)` for `rotLightlikeAxisParam`
in the spacelike regime `0 < f'(r)` (Section 3.3, line 403). -/
theorem rotLightlikeAxis_gaussCurv_spacelike {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf1 : ∀ᶠ r in nhds (x 0), DifferentiableAt ℝ f r)
    (hf2 : DifferentiableAt ℝ (deriv f) (x 0))
    (hr : x 0 ≠ 0) (hsp : 0 < deriv f (x 0)) :
    PseudoEuclidean.gaussCurv minkowski3Sign (rotLightlikeAxisParam f)
      (rotLightlikeAxisSpacelikeNormal f) x =
      deriv (deriv f) (x 0) / (8 * x 0 * deriv f (x 0) ^ 2) := by
  have hf0 : DifferentiableAt ℝ f (x 0) := hf1.self_of_nhds
  have hsq : Real.sqrt (deriv f (x 0)) ^ 2 = deriv f (x 0) := Real.sq_sqrt (le_of_lt hsp)
  have hne_sq : Real.sqrt (deriv f (x 0)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsp)
  have hf_ne : deriv f (x 0) ≠ 0 := ne_of_gt hsp
  obtain ⟨hs00, hs01, hs10, hs11⟩ := rotLightlikeAxis_secondPartials hf1 hf2
  have hh00 : PseudoEuclidean.secondFundForm minkowski3Sign (rotLightlikeAxisParam f)
      (rotLightlikeAxisSpacelikeNormal f) x 0 0 =
      -deriv (deriv f) (x 0) / Real.sqrt (deriv f (x 0)) := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs00, rotLightlikeAxisSpacelikeNormal_def, minkowski3Inner_smul_right,
      minkowski3Inner_vec3]
    ring
  have hh01 : PseudoEuclidean.secondFundForm minkowski3Sign (rotLightlikeAxisParam f)
      (rotLightlikeAxisSpacelikeNormal f) x 0 1 = 0 := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs01, rotLightlikeAxisSpacelikeNormal_def, minkowski3Inner_smul_right,
      minkowski3Inner_vec3]
    ring
  have hh10 : PseudoEuclidean.secondFundForm minkowski3Sign (rotLightlikeAxisParam f)
      (rotLightlikeAxisSpacelikeNormal f) x 1 0 = 0 := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs10, rotLightlikeAxisSpacelikeNormal_def, minkowski3Inner_smul_right,
      minkowski3Inner_vec3]
    ring
  have hh11 : PseudoEuclidean.secondFundForm minkowski3Sign (rotLightlikeAxisParam f)
      (rotLightlikeAxisSpacelikeNormal f) x 1 1 =
      2 * x 0 / Real.sqrt (deriv f (x 0)) := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs11, rotLightlikeAxisSpacelikeNormal_def, minkowski3Inner_smul_right,
      minkowski3Inner_vec3]
    ring
  obtain ⟨hg00, hg01, hg11, _⟩ := rotLightlikeAxis_firstFundForm_det hf0
  obtain ⟨_, hNinner⟩ := rotLightlikeAxisSpacelikeNormal_isUnitNormalAt hf0 hsp
  rw [gaussCurv_of_diag_forms hg01 hh01 hh10, hNinner, hh00, hh11, hg00, hg11]
  field_simp [hne_sq, hr, hf_ne]
  rw [hsq]
  ring

/-- Exact Gauss curvature `K = f''(r) / (8 r f'(r)²)` for `rotLightlikeAxisParam`
in the timelike regime `f'(r) < 0` (Section 4.3). -/
theorem rotLightlikeAxis_gaussCurv_timelike {f : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf1 : ∀ᶠ r in nhds (x 0), DifferentiableAt ℝ f r)
    (hf2 : DifferentiableAt ℝ (deriv f) (x 0))
    (hr : x 0 ≠ 0) (htm : deriv f (x 0) < 0) :
    PseudoEuclidean.gaussCurv minkowski3Sign (rotLightlikeAxisParam f)
      (rotLightlikeAxisTimelikeNormal f) x =
      deriv (deriv f) (x 0) / (8 * x 0 * deriv f (x 0) ^ 2) := by
  have hf0 : DifferentiableAt ℝ f (x 0) := hf1.self_of_nhds
  have h1 : 0 < -deriv f (x 0) := neg_pos.mpr htm
  have hsq : Real.sqrt (-deriv f (x 0)) ^ 2 = -deriv f (x 0) := Real.sq_sqrt (le_of_lt h1)
  have hne_sq : Real.sqrt (-deriv f (x 0)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1)
  have hf_ne : deriv f (x 0) ≠ 0 := ne_of_lt htm
  obtain ⟨hs00, hs01, hs10, hs11⟩ := rotLightlikeAxis_secondPartials hf1 hf2
  have hh00 : PseudoEuclidean.secondFundForm minkowski3Sign (rotLightlikeAxisParam f)
      (rotLightlikeAxisTimelikeNormal f) x 0 0 =
      -deriv (deriv f) (x 0) / Real.sqrt (-deriv f (x 0)) := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs00, rotLightlikeAxisTimelikeNormal_def, minkowski3Inner_smul_right,
      minkowski3Inner_vec3]
    ring
  have hh01 : PseudoEuclidean.secondFundForm minkowski3Sign (rotLightlikeAxisParam f)
      (rotLightlikeAxisTimelikeNormal f) x 0 1 = 0 := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs01, rotLightlikeAxisTimelikeNormal_def, minkowski3Inner_smul_right,
      minkowski3Inner_vec3]
    ring
  have hh10 : PseudoEuclidean.secondFundForm minkowski3Sign (rotLightlikeAxisParam f)
      (rotLightlikeAxisTimelikeNormal f) x 1 0 = 0 := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs10, rotLightlikeAxisTimelikeNormal_def, minkowski3Inner_smul_right,
      minkowski3Inner_vec3]
    ring
  have hh11 : PseudoEuclidean.secondFundForm minkowski3Sign (rotLightlikeAxisParam f)
      (rotLightlikeAxisTimelikeNormal f) x 1 1 =
      2 * x 0 / Real.sqrt (-deriv f (x 0)) := by
    rw [PseudoEuclidean.secondFundForm_apply]; change minkowski3Inner _ _ = _
    rw [hs11, rotLightlikeAxisTimelikeNormal_def, minkowski3Inner_smul_right,
      minkowski3Inner_vec3]
    ring
  obtain ⟨hg00, hg01, hg11, _⟩ := rotLightlikeAxis_firstFundForm_det hf0
  obtain ⟨_, hNinner⟩ := rotLightlikeAxisTimelikeNormal_isUnitNormalAt hf0 htm
  rw [gaussCurv_of_diag_forms hg01 hh01 hh10, hNinner, hh00, hh11, hg00, hg11]
  field_simp [hne_sq, hr, hf_ne]
  rw [hsq]
  ring

end LightlikeAxisGeom

end Papers.arxiv_2202_06131
