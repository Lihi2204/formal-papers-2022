module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleh Omel'chenko, "Periodic orbits in the
   Ott-Antonsen manifold", arXiv:2206.01481 (v1), https://arxiv.org/abs/2206.01481, DOI:
   https://doi.org/10.1088/1361-6544/aca94c. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Three-Point Möbius Interpolation and Fixed-Point Formulas

This file formalizes Section 4 of Oleh Omel'chenko, *Periodic orbits in the Ott-Antonsen manifold*
(`arXiv:2206.01481v1`).

## Main declarations

* `moebiusInterpA`, `moebiusInterpB`, `moebiusInterpC`, `moebiusInterpD`, `moebiusInterpMatrix`:
  the three-point $3 \times 3$ determinant formulas reconstructing the coefficients $(a, b, c, d)$
  of a Möbius transformation from three pairs $(z_k, w_k)_{k=1,2,3}$.
* `moebiusInterpMatrix_eq_smul` and `moebiusInterpMatrix_det_ne_zero`: exact scalar
  proportionality between `moebiusInterpMatrix` and the generating matrix $g \in GL_2(\mathbb{C})$
  when $w_k = g \cdot z_k$, with nonvanishing determinant whenever $z_1, z_2, z_3$ are distinct.
* `moebiusInterpGL`, `moebiusInterpGL_smul_eq`, and `eq_of_smul_three_points_eq`: exact
  three-point recovery and uniqueness on `OnePoint ℂ`.
* `moebiusFixedPtPlus`, `moebiusFixedPtMinus`, `moebiusFixedPt_iff_quadratic`,
  `moebiusFixedPt_quadratic_iff`, `moebiusFixedPt_affine`, and
  `gl_smul_coe_eq_self_iff_fixedPt`: quadratic and affine fixed-point formulas for Möbius
  transformations.
* `norm_mean_three_sub_le` and `norm_mean_three_sub_le_of_contraction`: mean approximation bounds
  near an attracting fixed point.

## Source correspondence

* Three-point determinant formulas (Section 4): `moebiusInterpA`, `moebiusInterpB`,
  `moebiusInterpC`, `moebiusInterpD`, `moebiusInterpMatrix`.
* Exact three-point relation (`z_to_w`): `moebiusInterpMatrix_eq_smul`, `moebiusInterpGL_smul_eq`.
* Fixed-point quadratic formula: `moebiusFixedPt_iff_quadratic`, `moebiusFixedPt_quadratic_iff`,
  `gl_smul_coe_eq_self_iff_fixedPt`.
* Remark 4.1 mean approximation: `norm_mean_three_sub_le`,
  `norm_mean_three_sub_le_of_contraction`.
-/

@[expose] public section

namespace Papers.arxiv_2206_01481

open Matrix OnePoint

/-! ### Three-point Möbius determinant formulas -/

/-- Determinant coefficient $a$ in the three-point Möbius interpolation formula. -/
noncomputable def moebiusInterpA (z₁ z₂ z₃ w₁ w₂ w₃ : ℂ) : ℂ :=
  (Matrix.of ![![z₁ * w₁, w₁, 1], ![z₂ * w₂, w₂, 1], ![z₃ * w₃, w₃, 1]]).det

/-- Determinant coefficient $b$ in the three-point Möbius interpolation formula. -/
noncomputable def moebiusInterpB (z₁ z₂ z₃ w₁ w₂ w₃ : ℂ) : ℂ :=
  (Matrix.of ![![z₁ * w₁, z₁, w₁], ![z₂ * w₂, z₂, w₂], ![z₃ * w₃, z₃, w₃]]).det

/-- Determinant coefficient $c$ in the three-point Möbius interpolation formula. -/
noncomputable def moebiusInterpC (z₁ z₂ z₃ w₁ w₂ w₃ : ℂ) : ℂ :=
  (Matrix.of ![![z₁, w₁, 1], ![z₂, w₂, 1], ![z₃, w₃, 1]]).det

/-- Determinant coefficient $d$ in the three-point Möbius interpolation formula. -/
noncomputable def moebiusInterpD (z₁ z₂ z₃ w₁ w₂ w₃ : ℂ) : ℂ :=
  (Matrix.of ![![z₁ * w₁, z₁, 1], ![z₂ * w₂, z₂, 1], ![z₃ * w₃, z₃, 1]]).det

/-- The $2 \times 2$ complex matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ built from the
three-point Möbius interpolation determinants. -/
noncomputable def moebiusInterpMatrix (z₁ z₂ z₃ w₁ w₂ w₃ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of
    ![![moebiusInterpA z₁ z₂ z₃ w₁ w₂ w₃, moebiusInterpB z₁ z₂ z₃ w₁ w₂ w₃],
      ![moebiusInterpC z₁ z₂ z₃ w₁ w₂ w₃, moebiusInterpD z₁ z₂ z₃ w₁ w₂ w₃]]

@[simp]
theorem moebiusInterpA_def (z₁ z₂ z₃ w₁ w₂ w₃ : ℂ) :
    moebiusInterpA z₁ z₂ z₃ w₁ w₂ w₃ =
      (Matrix.of ![![z₁ * w₁, w₁, 1], ![z₂ * w₂, w₂, 1], ![z₃ * w₃, w₃, 1]]).det :=
  rfl

@[simp]
theorem moebiusInterpB_def (z₁ z₂ z₃ w₁ w₂ w₃ : ℂ) :
    moebiusInterpB z₁ z₂ z₃ w₁ w₂ w₃ =
      (Matrix.of ![![z₁ * w₁, z₁, w₁], ![z₂ * w₂, z₂, w₂], ![z₃ * w₃, z₃, w₃]]).det :=
  rfl

@[simp]
theorem moebiusInterpC_def (z₁ z₂ z₃ w₁ w₂ w₃ : ℂ) :
    moebiusInterpC z₁ z₂ z₃ w₁ w₂ w₃ =
      (Matrix.of ![![z₁, w₁, 1], ![z₂, w₂, 1], ![z₃, w₃, 1]]).det :=
  rfl

@[simp]
theorem moebiusInterpD_def (z₁ z₂ z₃ w₁ w₂ w₃ : ℂ) :
    moebiusInterpD z₁ z₂ z₃ w₁ w₂ w₃ =
      (Matrix.of ![![z₁ * w₁, z₁, 1], ![z₂ * w₂, z₂, 1], ![z₃ * w₃, z₃, 1]]).det :=
  rfl

@[simp]
theorem moebiusInterpMatrix_apply (z₁ z₂ z₃ w₁ w₂ w₃ : ℂ) :
    moebiusInterpMatrix z₁ z₂ z₃ w₁ w₂ w₃ =
      Matrix.of
        ![![moebiusInterpA z₁ z₂ z₃ w₁ w₂ w₃, moebiusInterpB z₁ z₂ z₃ w₁ w₂ w₃],
          ![moebiusInterpC z₁ z₂ z₃ w₁ w₂ w₃, moebiusInterpD z₁ z₂ z₃ w₁ w₂ w₃]] :=
  rfl

/-! ### Exact proportionality and three-point recovery -/

private lemma det_three_of (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : ℂ) :
    (Matrix.of ![![a₀₀, a₀₁, a₀₂], ![a₁₀, a₁₁, a₁₂], ![a₂₀, a₂₁, a₂₂]]).det =
      a₀₀ * a₁₁ * a₂₂ - a₀₀ * a₁₂ * a₂₁ - a₀₁ * a₁₀ * a₂₂ + a₀₁ * a₁₂ * a₂₀ +
        a₀₂ * a₁₀ * a₂₁ - a₀₂ * a₁₁ * a₂₀ := by
  rw [Matrix.det_fin_three]
  simp

private lemma det_three_mul_rows (d₁ d₂ d₃ a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : ℂ) :
    (Matrix.of ![![a₀₀, a₀₁, a₀₂], ![a₁₀, a₁₁, a₁₂], ![a₂₀, a₂₁, a₂₂]]).det * (d₁ * d₂ * d₃) =
      (Matrix.of ![![d₁ * a₀₀, d₁ * a₀₁, d₁ * a₀₂],
                   ![d₂ * a₁₀, d₂ * a₁₁, d₂ * a₁₂],
                   ![d₃ * a₂₀, d₃ * a₂₁, d₃ * a₂₂]]).det := by
  rw [det_three_of, det_three_of]
  ring

private lemma det_three_div_rows (d₁ d₂ d₃ : ℂ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hd₃ : d₃ ≠ 0)
    (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ rhs : ℂ)
    (h : (Matrix.of ![![d₁ * a₀₀, d₁ * a₀₁, d₁ * a₀₂],
                     ![d₂ * a₁₀, d₂ * a₁₁, d₂ * a₁₂],
                     ![d₃ * a₂₀, d₃ * a₂₁, d₃ * a₂₂]]).det = rhs) :
    (Matrix.of ![![a₀₀, a₀₁, a₀₂], ![a₁₀, a₁₁, a₁₂], ![a₂₀, a₂₁, a₂₂]]).det =
      rhs / (d₁ * d₂ * d₃) := by
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hd₁ hd₂) hd₃), det_three_mul_rows, h]

private lemma gl_det_val_eq (g : GL (Fin 2) ℂ) :
    g.det.val = g 0 0 * g 1 1 - g 0 1 * g 1 0 := by
  rw [GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]

/-- When $w_k = (g_{00} z_k + g_{01}) / (g_{10} z_k + g_{11})$ for $k = 1, 2, 3$ with nonvanishing
denominators, `moebiusInterpMatrix` is a scalar multiple of `(g : Matrix (Fin 2) (Fin 2) ℂ)`. -/
theorem moebiusInterpMatrix_eq_smul (g : GL (Fin 2) ℂ) {z₁ z₂ z₃ w₁ w₂ w₃ : ℂ}
    (hd₁ : g 1 0 * z₁ + g 1 1 ≠ 0) (hd₂ : g 1 0 * z₂ + g 1 1 ≠ 0)
    (hd₃ : g 1 0 * z₃ + g 1 1 ≠ 0)
    (hw₁ : w₁ = (g 0 0 * z₁ + g 0 1) / (g 1 0 * z₁ + g 1 1))
    (hw₂ : w₂ = (g 0 0 * z₂ + g 0 1) / (g 1 0 * z₂ + g 1 1))
    (hw₃ : w₃ = (g 0 0 * z₃ + g 0 1) / (g 1 0 * z₃ + g 1 1)) :
    moebiusInterpMatrix z₁ z₂ z₃ w₁ w₂ w₃ =
      (g.det.val * (z₁ - z₂) * (z₂ - z₃) * (z₁ - z₃) /
        ((g 1 0 * z₁ + g 1 1) * (g 1 0 * z₂ + g 1 1) * (g 1 0 * z₃ + g 1 1))) •
        (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  set d₁ := g 1 0 * z₁ + g 1 1
  set d₂ := g 1 0 * z₂ + g 1 1
  set d₃ := g 1 0 * z₃ + g 1 1
  have h₁ : d₁ * w₁ = g 0 0 * z₁ + g 0 1 := by rw [hw₁, mul_div_cancel₀ _ hd₁]
  have h₂ : d₂ * w₂ = g 0 0 * z₂ + g 0 1 := by rw [hw₂, mul_div_cancel₀ _ hd₂]
  have h₃ : d₃ * w₃ = g 0 0 * z₃ + g 0 1 := by rw [hw₃, mul_div_cancel₀ _ hd₃]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    dsimp [moebiusInterpMatrix, moebiusInterpA, moebiusInterpB, moebiusInterpC, moebiusInterpD]
    rw [div_mul_eq_mul_div]
    refine det_three_div_rows d₁ d₂ d₃ hd₁ hd₂ hd₃ _ _ _ _ _ _ _ _ _ _ ?_
    simp only [mul_left_comm d₁ z₁ w₁, mul_left_comm d₂ z₂ w₂, mul_left_comm d₃ z₃ w₃,
      h₁, h₂, h₃, mul_one]
    rw [det_three_of, gl_det_val_eq]
    ring

private lemma moebiusInterp_scale_ne_zero (g : GL (Fin 2) ℂ) {z₁ z₂ z₃ : ℂ}
    (hz₁₂ : z₁ ≠ z₂) (hz₂₃ : z₂ ≠ z₃) (hz₁₃ : z₁ ≠ z₃)
    (hd₁ : g 1 0 * z₁ + g 1 1 ≠ 0) (hd₂ : g 1 0 * z₂ + g 1 1 ≠ 0)
    (hd₃ : g 1 0 * z₃ + g 1 1 ≠ 0) :
    g.det.val * (z₁ - z₂) * (z₂ - z₃) * (z₁ - z₃) /
      ((g 1 0 * z₁ + g 1 1) * (g 1 0 * z₂ + g 1 1) * (g 1 0 * z₃ + g 1 1)) ≠ 0 := by
  refine div_ne_zero ?_ (mul_ne_zero (mul_ne_zero hd₁ hd₂) hd₃)
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero g.det.ne_zero (sub_ne_zero.mpr hz₁₂)) (sub_ne_zero.mpr hz₂₃))
    (sub_ne_zero.mpr hz₁₃)

/-- For three distinct points $z_1, z_2, z_3$ away from the pole of $g$, the interpolation matrix
`moebiusInterpMatrix` has nonzero determinant. -/
theorem moebiusInterpMatrix_det_ne_zero (g : GL (Fin 2) ℂ) {z₁ z₂ z₃ w₁ w₂ w₃ : ℂ}
    (hz₁₂ : z₁ ≠ z₂) (hz₂₃ : z₂ ≠ z₃) (hz₁₃ : z₁ ≠ z₃)
    (hd₁ : g 1 0 * z₁ + g 1 1 ≠ 0) (hd₂ : g 1 0 * z₂ + g 1 1 ≠ 0)
    (hd₃ : g 1 0 * z₃ + g 1 1 ≠ 0)
    (hw₁ : w₁ = (g 0 0 * z₁ + g 0 1) / (g 1 0 * z₁ + g 1 1))
    (hw₂ : w₂ = (g 0 0 * z₂ + g 0 1) / (g 1 0 * z₂ + g 1 1))
    (hw₃ : w₃ = (g 0 0 * z₃ + g 0 1) / (g 1 0 * z₃ + g 1 1)) :
    (moebiusInterpMatrix z₁ z₂ z₃ w₁ w₂ w₃).det ≠ 0 := by
  rw [moebiusInterpMatrix_eq_smul g hd₁ hd₂ hd₃ hw₁ hw₂ hw₃, Matrix.det_smul,
    Fintype.card_fin]
  exact mul_ne_zero
    (pow_ne_zero 2 (moebiusInterp_scale_ne_zero g hz₁₂ hz₂₃ hz₁₃ hd₁ hd₂ hd₃))
    g.det_ne_zero

/-- The invertible $2 \times 2$ matrix in `GL (Fin 2) ℂ` obtained from a nondegenerate
three-point Möbius interpolation. -/
noncomputable def moebiusInterpGL (z₁ z₂ z₃ w₁ w₂ w₃ : ℂ)
    (hdet : (moebiusInterpMatrix z₁ z₂ z₃ w₁ w₂ w₃).det ≠ 0) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero (moebiusInterpMatrix z₁ z₂ z₃ w₁ w₂ w₃) hdet

@[simp]
theorem coe_moebiusInterpGL (z₁ z₂ z₃ w₁ w₂ w₃ : ℂ)
    (hdet : (moebiusInterpMatrix z₁ z₂ z₃ w₁ w₂ w₃).det ≠ 0) :
    (moebiusInterpGL z₁ z₂ z₃ w₁ w₂ w₃ hdet : Matrix (Fin 2) (Fin 2) ℂ) =
      moebiusInterpMatrix z₁ z₂ z₃ w₁ w₂ w₃ :=
  rfl

/-- The interpolated matrix `moebiusInterpGL` induces the exact same Möbius transformation on all
of `OnePoint ℂ` as the underlying transformation `g`. -/
theorem moebiusInterpGL_smul_eq (g : GL (Fin 2) ℂ) {z₁ z₂ z₃ w₁ w₂ w₃ : ℂ}
    (hz₁₂ : z₁ ≠ z₂) (hz₂₃ : z₂ ≠ z₃) (hz₁₃ : z₁ ≠ z₃)
    (hd₁ : g 1 0 * z₁ + g 1 1 ≠ 0) (hd₂ : g 1 0 * z₂ + g 1 1 ≠ 0)
    (hd₃ : g 1 0 * z₃ + g 1 1 ≠ 0)
    (hw₁ : w₁ = (g 0 0 * z₁ + g 0 1) / (g 1 0 * z₁ + g 1 1))
    (hw₂ : w₂ = (g 0 0 * z₂ + g 0 1) / (g 1 0 * z₂ + g 1 1))
    (hw₃ : w₃ = (g 0 0 * z₃ + g 0 1) / (g 1 0 * z₃ + g 1 1))
    (x : OnePoint ℂ) :
    moebiusInterpGL z₁ z₂ z₃ w₁ w₂ w₃
        (moebiusInterpMatrix_det_ne_zero g hz₁₂ hz₂₃ hz₁₃ hd₁ hd₂ hd₃ hw₁ hw₂ hw₃) • x =
      g • x := by
  set κ := g.det.val * (z₁ - z₂) * (z₂ - z₃) * (z₁ - z₃) /
    ((g 1 0 * z₁ + g 1 1) * (g 1 0 * z₂ + g 1 1) * (g 1 0 * z₃ + g 1 1))
  have hκ : κ ≠ 0 := moebiusInterp_scale_ne_zero g hz₁₂ hz₂₃ hz₁₃ hd₁ hd₂ hd₃
  let u : ℂˣ := Units.mk0 κ hκ
  have hgl : moebiusInterpGL z₁ z₂ z₃ w₁ w₂ w₃
      (moebiusInterpMatrix_det_ne_zero g hz₁₂ hz₂₃ hz₁₃ hd₁ hd₂ hd₃ hw₁ hw₂ hw₃) =
      GeneralLinearGroup.scalar (Fin 2) u * g := by
    apply GeneralLinearGroup.ext
    intro i j
    have hm := congr_fun (congr_fun
      (moebiusInterpMatrix_eq_smul g hd₁ hd₂ hd₃ hw₁ hw₂ hw₃) i) j
    simpa [κ, coe_moebiusInterpGL, u, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.diagonal_mul] using hm
  rw [hgl, mul_smul, TauCeti.scalar_smul_onePoint_eq_self]

/-- In particular, `moebiusInterpGL` maps each `z_k` to `w_k` on `OnePoint ℂ`. -/
theorem moebiusInterpGL_smul_points (g : GL (Fin 2) ℂ) {z₁ z₂ z₃ w₁ w₂ w₃ : ℂ}
    (hz₁₂ : z₁ ≠ z₂) (hz₂₃ : z₂ ≠ z₃) (hz₁₃ : z₁ ≠ z₃)
    (hd₁ : g 1 0 * z₁ + g 1 1 ≠ 0) (hd₂ : g 1 0 * z₂ + g 1 1 ≠ 0)
    (hd₃ : g 1 0 * z₃ + g 1 1 ≠ 0)
    (hw₁ : w₁ = (g 0 0 * z₁ + g 0 1) / (g 1 0 * z₁ + g 1 1))
    (hw₂ : w₂ = (g 0 0 * z₂ + g 0 1) / (g 1 0 * z₂ + g 1 1))
    (hw₃ : w₃ = (g 0 0 * z₃ + g 0 1) / (g 1 0 * z₃ + g 1 1)) :
    let M := moebiusInterpGL z₁ z₂ z₃ w₁ w₂ w₃
      (moebiusInterpMatrix_det_ne_zero g hz₁₂ hz₂₃ hz₁₃ hd₁ hd₂ hd₃ hw₁ hw₂ hw₃)
    M • (z₁ : OnePoint ℂ) = (w₁ : OnePoint ℂ) ∧
      M • (z₂ : OnePoint ℂ) = (w₂ : OnePoint ℂ) ∧
      M • (z₃ : OnePoint ℂ) = (w₃ : OnePoint ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [moebiusInterpGL_smul_eq g hz₁₂ hz₂₃ hz₁₃ hd₁ hd₂ hd₃ hw₁ hw₂ hw₃,
      OnePoint.smul_some_eq_ite, ite_eq_right hd₁, hw₁]
  · rw [moebiusInterpGL_smul_eq g hz₁₂ hz₂₃ hz₁₃ hd₁ hd₂ hd₃ hw₁ hw₂ hw₃,
      OnePoint.smul_some_eq_ite, ite_eq_right hd₂, hw₂]
  · rw [moebiusInterpGL_smul_eq g hz₁₂ hz₂₃ hz₁₃ hd₁ hd₂ hd₃ hw₁ hw₂ hw₃,
      OnePoint.smul_some_eq_ite, ite_eq_right hd₃, hw₃]

/-- Two Möbius transformations in `GL (Fin 2) ℂ` that agree on three distinct finite points
`z₁, z₂, z₃` (where `g` has no pole) induce the same action on all of `OnePoint ℂ`. -/
theorem eq_of_smul_three_points_eq {g h : GL (Fin 2) ℂ} {z₁ z₂ z₃ : ℂ}
    (hz₁₂ : z₁ ≠ z₂) (hz₂₃ : z₂ ≠ z₃) (hz₁₃ : z₁ ≠ z₃)
    (hd₁ : g 1 0 * z₁ + g 1 1 ≠ 0) (hd₂ : g 1 0 * z₂ + g 1 1 ≠ 0)
    (hd₃ : g 1 0 * z₃ + g 1 1 ≠ 0)
    (h₁ : h • (z₁ : OnePoint ℂ) = g • (z₁ : OnePoint ℂ))
    (h₂ : h • (z₂ : OnePoint ℂ) = g • (z₂ : OnePoint ℂ))
    (h₃ : h • (z₃ : OnePoint ℂ) = g • (z₃ : OnePoint ℂ))
    (x : OnePoint ℂ) : h • x = g • x := by
  have hd_h : ∀ {z : ℂ}, g 1 0 * z + g 1 1 ≠ 0 → h • (z : OnePoint ℂ) = g • (z : OnePoint ℂ) →
      h 1 0 * z + h 1 1 ≠ 0 ∧
        (h 0 0 * z + h 0 1) / (h 1 0 * z + h 1 1) =
          (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) := by
    intro z hdg hzg
    rw [OnePoint.smul_some_eq_ite, OnePoint.smul_some_eq_ite, ite_eq_right hdg] at hzg
    by_cases hdh : h 1 0 * z + h 1 1 = 0
    · simp [hdh] at hzg
    · simp only [hdh, ↓reduceIte, OnePoint.coe_eq_coe] at hzg
      exact ⟨hdh, hzg⟩
  obtain ⟨hdh₁, hw₁⟩ := hd_h hd₁ h₁
  obtain ⟨hdh₂, hw₂⟩ := hd_h hd₂ h₂
  obtain ⟨hdh₃, hw₃⟩ := hd_h hd₃ h₃
  set w₁ := (g 0 0 * z₁ + g 0 1) / (g 1 0 * z₁ + g 1 1)
  set w₂ := (g 0 0 * z₂ + g 0 1) / (g 1 0 * z₂ + g 1 1)
  set w₃ := (g 0 0 * z₃ + g 0 1) / (g 1 0 * z₃ + g 1 1)
  have hdet_g := moebiusInterpMatrix_det_ne_zero g hz₁₂ hz₂₃ hz₁₃ hd₁ hd₂ hd₃ rfl rfl rfl
  have hdet_h := moebiusInterpMatrix_det_ne_zero h hz₁₂ hz₂₃ hz₁₃ hdh₁ hdh₂ hdh₃
    hw₁.symm hw₂.symm hw₃.symm
  have hg_eq := moebiusInterpGL_smul_eq g hz₁₂ hz₂₃ hz₁₃ hd₁ hd₂ hd₃ rfl rfl rfl x
  have hh_eq := moebiusInterpGL_smul_eq h hz₁₂ hz₂₃ hz₁₃ hdh₁ hdh₂ hdh₃
    hw₁.symm hw₂.symm hw₃.symm x
  have hM : moebiusInterpGL z₁ z₂ z₃ w₁ w₂ w₃ hdet_h =
      moebiusInterpGL z₁ z₂ z₃ w₁ w₂ w₃ hdet_g := by
    apply GeneralLinearGroup.ext
    intro i j
    rfl
  rw [← hh_eq, hM, hg_eq]

/-! ### Fixed-point formulas -/

/-- The `+` root in the quadratic Möbius fixed-point formula
$(a - d + \sqrt{(a - d)^2 + 4bc}) / (2c)$. -/
noncomputable def moebiusFixedPtPlus (a b c d : ℂ) : ℂ :=
  (a - d + Complex.sqrt ((a - d) ^ 2 + 4 * b * c)) / (2 * c)

/-- The `-` root in the quadratic Möbius fixed-point formula
$(a - d - \sqrt{(a - d)^2 + 4bc}) / (2c)$. -/
noncomputable def moebiusFixedPtMinus (a b c d : ℂ) : ℂ :=
  (a - d - Complex.sqrt ((a - d) ^ 2 + 4 * b * c)) / (2 * c)

@[simp]
theorem moebiusFixedPtPlus_def (a b c d : ℂ) :
    moebiusFixedPtPlus a b c d =
      (a - d + Complex.sqrt ((a - d) ^ 2 + 4 * b * c)) / (2 * c) :=
  rfl

@[simp]
theorem moebiusFixedPtMinus_def (a b c d : ℂ) :
    moebiusFixedPtMinus a b c d =
      (a - d - Complex.sqrt ((a - d) ^ 2 + 4 * b * c)) / (2 * c) :=
  rfl

private lemma complex_sq_sqrt (w : ℂ) : Complex.sqrt w * Complex.sqrt w = w := by
  rw [← sq, Complex.sqrt]
  exact Complex.cpow_nat_inv_pow w (by norm_num)

/-- Away from the pole $cz + d = 0$, the fixed-point equation $z = (az + b) / (cz + d)$ is
equivalent to $c z^2 + d z - a z - b = 0$. -/
theorem moebiusFixedPt_iff_quadratic {a b c d z : ℂ} (hden : c * z + d ≠ 0) :
    z = (a * z + b) / (c * z + d) ↔ c * z ^ 2 + d * z - a * z - b = 0 := by
  rw [eq_div_iff hden]
  constructor <;> intro h <;> linear_combination h

/-- When $c \neq 0$, the fixed-point quadratic $c z^2 + d z - a z - b = 0$ holds if and only if
$z$ equals `moebiusFixedPtPlus a b c d` or `moebiusFixedPtMinus a b c d`. -/
theorem moebiusFixedPt_quadratic_iff {a b c d z : ℂ} (hc : c ≠ 0) :
    c * z ^ 2 + d * z - a * z - b = 0 ↔
      z = moebiusFixedPtPlus a b c d ∨ z = moebiusFixedPtMinus a b c d := by
  have hquad : c * z ^ 2 + d * z - a * z - b = c * (z * z) + (d - a) * z + (-b) := by ring
  have hdisc : discrim c (d - a) (-b) =
      Complex.sqrt ((a - d) ^ 2 + 4 * b * c) * Complex.sqrt ((a - d) ^ 2 + 4 * b * c) := by
    rw [complex_sq_sqrt, discrim]
    ring
  rw [hquad, quadratic_eq_zero_iff hc hdisc z, moebiusFixedPtPlus_def, moebiusFixedPtMinus_def]
  have hneg : -(d - a) = a - d := by ring
  rw [hneg]

/-- When $c = 0$, $d \neq 0$, and $a \neq d$, the affine Möbius map $z \mapsto (az + b) / d$ has
the unique fixed point $b / (d - a)$. -/
theorem moebiusFixedPt_affine {a b d z : ℂ} (hd : d ≠ 0) (had : a ≠ d) :
    z = (a * z + b) / (0 * z + d) ↔ z = b / (d - a) := by
  have hda : d - a ≠ 0 := sub_ne_zero.mpr had.symm
  rw [zero_mul, zero_add, eq_div_iff hd, eq_div_iff hda]
  constructor <;> intro h <;> linear_combination h

/-- A finite complex number $z$ is a fixed point of $g \in GL_2(\mathbb{C})$ on `OnePoint ℂ` (for
$g_{10} \neq 0$) if and only if $z$ equals one of the two quadratic roots `moebiusFixedPtPlus` or
`moebiusFixedPtMinus`. -/
theorem gl_smul_coe_eq_self_iff_fixedPt {g : GL (Fin 2) ℂ} (hc : g 1 0 ≠ 0) (z : ℂ) :
    g • (z : OnePoint ℂ) = (z : OnePoint ℂ) ↔
      z = moebiusFixedPtPlus (g 0 0) (g 0 1) (g 1 0) (g 1 1) ∨
        z = moebiusFixedPtMinus (g 0 0) (g 0 1) (g 1 0) (g 1 1) := by
  rw [OnePoint.smul_some_eq_ite]
  split_ifs with hden
  · constructor
    · intro hinf
      exact False.elim (OnePoint.infty_ne_coe z hinf)
    · intro hz
      have hquad : g 1 0 * z ^ 2 + g 1 1 * z - g 0 0 * z - g 0 1 = 0 :=
        (moebiusFixedPt_quadratic_iff hc).mpr hz
      have h01 : g 0 1 = -(g 0 0 * z) := by
        have h1 : g 1 0 * z ^ 2 + g 1 1 * z = (g 1 0 * z + g 1 1) * z := by ring
        rw [h1, hden, zero_mul, zero_sub] at hquad
        linear_combination -hquad
      have h11 : g 1 1 = -(g 1 0 * z) := eq_neg_of_add_eq_zero_right hden
      have hdet : g.det.val = 0 := by
        rw [gl_det_val_eq, h01, h11]
        ring
      exact False.elim (g.det.ne_zero hdet)
  · rw [OnePoint.coe_eq_coe, eq_comm, moebiusFixedPt_iff_quadratic hden,
      moebiusFixedPt_quadratic_iff hc]

/-! ### Remark 4.1: mean approximation bound -/

/-- The distance from the mean $(w_1 + w_2 + w_3) / 3$ to $z_s$ is at most the mean of the
individual distances `‖w_k - z_s‖`. -/
theorem norm_mean_three_sub_le (w₁ w₂ w₃ z_s : ℂ) :
    ‖(w₁ + w₂ + w₃) / 3 - z_s‖ ≤ (‖w₁ - z_s‖ + ‖w₂ - z_s‖ + ‖w₃ - z_s‖) / 3 := by
  have hrewrite : (w₁ + w₂ + w₃) / 3 - z_s = ((w₁ - z_s) + (w₂ - z_s) + (w₃ - z_s)) / 3 := by
    ring
  rw [hrewrite, norm_div]
  have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
  rw [h3]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

/-- If $f$ fixes $z_s$ and is $L$-Lipschitz relative to $z_s$ on the closed unit disc, then the
mean $(f(z_1) + f(z_2) + f(z_3)) / 3$ approximates $z_s$ within $L / 3$ times the sum of initial
displacements `‖z_k - z_s‖`. -/
theorem norm_mean_three_sub_le_of_contraction {f : ℂ → ℂ} {z_s z₁ z₂ z₃ : ℂ} {L : ℝ}
    (hfix : f z_s = z_s)
    (hlip : ∀ z, ‖z‖ ≤ 1 → ‖f z - f z_s‖ ≤ L * ‖z - z_s‖)
    (hz₁ : ‖z₁‖ ≤ 1) (hz₂ : ‖z₂‖ ≤ 1) (hz₃ : ‖z₃‖ ≤ 1) :
    ‖(f z₁ + f z₂ + f z₃) / 3 - z_s‖ ≤ L * (‖z₁ - z_s‖ + ‖z₂ - z_s‖ + ‖z₃ - z_s‖) / 3 := by
  have hmean := norm_mean_three_sub_le (f z₁) (f z₂) (f z₃) z_s
  have h1 : ‖f z₁ - z_s‖ ≤ L * ‖z₁ - z_s‖ := by simpa [hfix] using hlip z₁ hz₁
  have h2 : ‖f z₂ - z_s‖ ≤ L * ‖z₂ - z_s‖ := by simpa [hfix] using hlip z₂ hz₂
  have h3 : ‖f z₃ - z_s‖ ≤ L * ‖z₃ - z_s‖ := by simpa [hfix] using hlip z₃ hz₃
  have hsum : ‖f z₁ - z_s‖ + ‖f z₂ - z_s‖ + ‖f z₃ - z_s‖ ≤
      L * (‖z₁ - z_s‖ + ‖z₂ - z_s‖ + ‖z₃ - z_s‖) := by
    have hadd := add_le_add (add_le_add h1 h2) h3
    linarith
  have hdiv : (‖f z₁ - z_s‖ + ‖f z₂ - z_s‖ + ‖f z₃ - z_s‖) / 3 ≤
      L * (‖z₁ - z_s‖ + ‖z₂ - z_s‖ + ‖z₃ - z_s‖) / 3 :=
    div_le_div_of_nonneg_right hsum (by norm_num)
  exact hmean.trans hdiv

end Papers.arxiv_2206_01481
