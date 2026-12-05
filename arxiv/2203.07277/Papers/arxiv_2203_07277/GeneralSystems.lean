module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Ponomarev, "A short note on the
   appearance of the simplest antilinear ODE in several physical contexts", arXiv:2203.07277
   (v1), https://arxiv.org/abs/2203.07277. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General 2x2 Linear ODE Reductions, Matrix Identities, and Uniqueness

Formalizes Section 1 (`sec:intro`) of Dmitry Ponomarev, "A short note on the appearance of the
simplest antilinear ODE in several physical contexts" (`arXiv:2203.07277v1`), together with the
shared 2x2 diagonalizing matrix `P` and uniqueness theorems for conjugate-antidiagonal and scalar
antilinear ODE initial-value problems on `[0, x₀]` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_07277.antidiagMatrix`: 2x2 conjugate-antidiagonal coefficient matrix.
* `Papers.arxiv_2203_07277.pqrsMatrix`: general 2x2 matrix with entries `p, r, s, q`.
* `Papers.arxiv_2203_07277.expDiagTransform`: exponential integrating-factor diagonal transform.
* `Papers.arxiv_2203_07277.hasDerivWithinAt_expDiagTransform`: transforms `U' = A U` into the
  antidiagonal system (`eq:V_gen_antidiag`).
* `Papers.arxiv_2203_07277.strong_antidiag_cond_iff` &
  `Papers.arxiv_2203_07277.eqOn_coshSinhMatrix_of_strong_cond`: exact solvability condition and
  closed-form `cosh`/`sinh` solution (`eq:sr_cond_strong`, `eq:antidiag_cond`).
* `Papers.arxiv_2203_07277.weak_antidiag_cond_iff` &
  `Papers.arxiv_2203_07277.hasDerivWithinAt_expDiagTransform_of_weak_cond`: conjugate-antidiagonal
  reduction (`eq:sr_cond_weak`) and purely imaginary specialization (`p = conj q`).
* `Papers.arxiv_2203_07277.diagTransformP`, `Papers.arxiv_2203_07277.diagTransformPInv`:
  unitary diagonalizer `P` (`eq:P_matr_def`) and conjugation identities.
* `Papers.arxiv_2203_07277.antidiag_inhom_solution_unique` &
  `Papers.arxiv_2203_07277.antilinear_inhom_solution_unique`: ODE uniqueness on `[0, x₀]`.

## Source correspondence

* Section 1 (`sec:intro`), equations `eq:U_gen_antidiag`--`eq:sr_cond_weak` in
  `main.tex` (`arXiv:2203.07277v1`).
* Matrix `P` (`eq:P_matr_def`) in Section 3.1 (`subsec:cont_Schr`).

## Formalization Notes

None in Section 1.
-/

public section

namespace Papers.arxiv_2203_07277

open Complex Matrix MeasureTheory Set intervalIntegral
open scoped Topology NNReal

/-! ### Canonical 2x2 matrices and vectors -/

/-- Conjugate-antidiagonal 2x2 matrix `[[0, f x], [conj (f x), 0]]` (`eq:U_gen_antidiag`). -/
def antidiagMatrix (f : ℝ → ℂ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => f x
    | 1, 0 => starRingEnd ℂ (f x)
    | _, _ => 0

/-- Definitional equation for `antidiagMatrix`. -/
theorem antidiagMatrix_def (f : ℝ → ℂ) (x : ℝ) :
    antidiagMatrix f x = Matrix.of fun i j ↦ match i, j with
      | 0, 1 => f x
      | 1, 0 => starRingEnd ℂ (f x)
      | _, _ => 0 := by rfl

@[simp]
theorem antidiagMatrix_apply_00 (f : ℝ → ℂ) (x : ℝ) : antidiagMatrix f x 0 0 = 0 := by rfl

@[simp]
theorem antidiagMatrix_apply_01 (f : ℝ → ℂ) (x : ℝ) : antidiagMatrix f x 0 1 = f x := by rfl

@[simp]
theorem antidiagMatrix_apply_10 (f : ℝ → ℂ) (x : ℝ) :
    antidiagMatrix f x 1 0 = starRingEnd ℂ (f x) := by rfl

@[simp]
theorem antidiagMatrix_apply_11 (f : ℝ → ℂ) (x : ℝ) : antidiagMatrix f x 1 1 = 0 := by rfl

@[simp]
theorem antidiagMatrix_mulVec_0 (f : ℝ → ℂ) (x : ℝ) (v : Fin 2 → ℂ) :
    (antidiagMatrix f x *ᵥ v) 0 = f x * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem antidiagMatrix_mulVec_1 (f : ℝ → ℂ) (x : ℝ) (v : Fin 2 → ℂ) :
    (antidiagMatrix f x *ᵥ v) 1 = starRingEnd ℂ (f x) * v 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- General antidiagonal 2x2 matrix `[[0, a x], [b x, 0]]` (`eq:V_gen_antidiag`). -/
def offDiagMatrix (a b : ℝ → ℂ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => a x
    | 1, 0 => b x
    | _, _ => 0

/-- Definitional equation for `offDiagMatrix`. -/
theorem offDiagMatrix_def (a b : ℝ → ℂ) (x : ℝ) :
    offDiagMatrix a b x = Matrix.of fun i j ↦ match i, j with
      | 0, 1 => a x
      | 1, 0 => b x
      | _, _ => 0 := by rfl

@[simp]
theorem offDiagMatrix_apply_00 (a b : ℝ → ℂ) (x : ℝ) : offDiagMatrix a b x 0 0 = 0 := by rfl

@[simp]
theorem offDiagMatrix_apply_01 (a b : ℝ → ℂ) (x : ℝ) : offDiagMatrix a b x 0 1 = a x := by rfl

@[simp]
theorem offDiagMatrix_apply_10 (a b : ℝ → ℂ) (x : ℝ) : offDiagMatrix a b x 1 0 = b x := by rfl

@[simp]
theorem offDiagMatrix_apply_11 (a b : ℝ → ℂ) (x : ℝ) : offDiagMatrix a b x 1 1 = 0 := by rfl

@[simp]
theorem offDiagMatrix_mulVec_0 (a b : ℝ → ℂ) (x : ℝ) (v : Fin 2 → ℂ) :
    (offDiagMatrix a b x *ᵥ v) 0 = a x * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem offDiagMatrix_mulVec_1 (a b : ℝ → ℂ) (x : ℝ) (v : Fin 2 → ℂ) :
    (offDiagMatrix a b x *ᵥ v) 1 = b x * v 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- General 2x2 matrix `[[p x, r x], [s x, q x]]` (`eq:U_pqrs_eq`). -/
def pqrsMatrix (p q r s : ℝ → ℂ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => p x
    | 0, 1 => r x
    | 1, 0 => s x
    | 1, 1 => q x

/-- Definitional equation for `pqrsMatrix`. -/
theorem pqrsMatrix_def (p q r s : ℝ → ℂ) (x : ℝ) :
    pqrsMatrix p q r s x = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => p x
      | 0, 1 => r x
      | 1, 0 => s x
      | 1, 1 => q x := by rfl

@[simp]
theorem pqrsMatrix_apply_00 (p q r s : ℝ → ℂ) (x : ℝ) : pqrsMatrix p q r s x 0 0 = p x := by rfl

@[simp]
theorem pqrsMatrix_apply_01 (p q r s : ℝ → ℂ) (x : ℝ) : pqrsMatrix p q r s x 0 1 = r x := by rfl

@[simp]
theorem pqrsMatrix_apply_10 (p q r s : ℝ → ℂ) (x : ℝ) : pqrsMatrix p q r s x 1 0 = s x := by rfl

@[simp]
theorem pqrsMatrix_apply_11 (p q r s : ℝ → ℂ) (x : ℝ) : pqrsMatrix p q r s x 1 1 = q x := by rfl

@[simp]
theorem pqrsMatrix_mulVec_0 (p q r s : ℝ → ℂ) (x : ℝ) (v : Fin 2 → ℂ) :
    (pqrsMatrix p q r s x *ᵥ v) 0 = p x * v 0 + r x * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem pqrsMatrix_mulVec_1 (p q r s : ℝ → ℂ) (x : ℝ) (v : Fin 2 → ℂ) :
    (pqrsMatrix p q r s x *ᵥ v) 1 = s x * v 0 + q x * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- 2x2 swap matrix `S = [[0, 1], [1, 0]]` (`eq:I_S_def`). -/
def swapMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Definitional equation for `swapMatrix`. -/
theorem swapMatrix_def :
    swapMatrix = Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1 := by rfl

@[simp]
theorem swapMatrix_apply (i j : Fin 2) :
    swapMatrix i j = if i = j then 0 else 1 := by rfl

/-- Involution identity `S * S = I` for `swapMatrix` (`eq:I_S_def`). -/
theorem swapMatrix_mul_swapMatrix :
    swapMatrix * swapMatrix = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Exponential matrix `cosh z * I + sinh z * S` appearing in the closed-form solution. -/
noncomputable def coshSinhMatrix (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.cosh z • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.sinh z • swapMatrix

/-- Definitional equation for `coshSinhMatrix`. -/
theorem coshSinhMatrix_def (z : ℂ) :
    coshSinhMatrix z =
      Complex.cosh z • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.sinh z • swapMatrix := by rfl

@[simp]
theorem coshSinhMatrix_apply_00 (z : ℂ) : coshSinhMatrix z 0 0 = Complex.cosh z := by
  simp [coshSinhMatrix]

@[simp]
theorem coshSinhMatrix_apply_01 (z : ℂ) : coshSinhMatrix z 0 1 = Complex.sinh z := by
  simp [coshSinhMatrix]

@[simp]
theorem coshSinhMatrix_apply_10 (z : ℂ) : coshSinhMatrix z 1 0 = Complex.sinh z := by
  simp [coshSinhMatrix]

@[simp]
theorem coshSinhMatrix_apply_11 (z : ℂ) : coshSinhMatrix z 1 1 = Complex.cosh z := by
  simp [coshSinhMatrix]

@[simp]
theorem coshSinhMatrix_zero : coshSinhMatrix 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coshSinhMatrix]

@[simp]
theorem coshSinhMatrix_mulVec_0 (z : ℂ) (v : Fin 2 → ℂ) :
    (coshSinhMatrix z *ᵥ v) 0 = Complex.cosh z * v 0 + Complex.sinh z * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem coshSinhMatrix_mulVec_1 (z : ℂ) (v : Fin 2 → ℂ) :
    (coshSinhMatrix z *ᵥ v) 1 = Complex.sinh z * v 0 + Complex.cosh z * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Diagonalizing matrix `P = (1 / sqrt 2) * [[i, 1], [1, i]]` (`eq:P_matr_def`). -/
noncomputable def diagTransformP : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of fun i j ↦ if i = j then Complex.I else 1

/-- Definitional equation for `diagTransformP`. -/
theorem diagTransformP_def :
    diagTransformP =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        Matrix.of fun i j : Fin 2 ↦ if i = j then Complex.I else 1 := by rfl

/-- Inverse `P⁻¹ = (1 / sqrt 2) * [[-i, 1], [1, -i]]` (`eq:P_matr_def`). -/
noncomputable def diagTransformPInv : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of fun i j ↦ if i = j then -Complex.I else 1

/-- Definitional equation for `diagTransformPInv`. -/
theorem diagTransformPInv_def :
    diagTransformPInv =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        Matrix.of fun i j : Fin 2 ↦ if i = j then -Complex.I else 1 := by rfl

@[simp]
theorem diagTransformP_apply (i j : Fin 2) :
    diagTransformP i j =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * if i = j then Complex.I else 1 := by rfl

@[simp]
theorem diagTransformPInv_apply (i j : Fin 2) :
    diagTransformPInv i j =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * if i = j then -Complex.I else 1 := by rfl

@[simp]
theorem diagTransformP_mulVec_0 (v : Fin 2 → ℂ) :
    (diagTransformP *ᵥ v) 0 =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * v 0 + v 1) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

@[simp]
theorem diagTransformP_mulVec_1 (v : Fin 2 → ℂ) :
    (diagTransformP *ᵥ v) 1 =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v 0 + Complex.I * v 1) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

@[simp]
theorem diagTransformPInv_mulVec_0 (v : Fin 2 → ℂ) :
    (diagTransformPInv *ᵥ v) 0 =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I * v 0 + v 1) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

@[simp]
theorem diagTransformPInv_mulVec_1 (v : Fin 2 → ℂ) :
    (diagTransformPInv *ᵥ v) 1 =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v 0 - Complex.I * v 1) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private theorem fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> decide

private theorem sqrt_two_sq_c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  norm_cast
  exact Real.sq_sqrt (by norm_num)

private theorem sqrt_two_ne_zero_c : (Real.sqrt 2 : ℂ) ≠ 0 := by
  norm_cast
  exact ne_of_gt (Real.sqrt_pos.mpr (by norm_num))

/-- Right-inverse identity `P * P⁻¹ = I` (`eq:P_matr_def`). -/
theorem diagTransformP_mul_inv : diagTransformP * diagTransformPInv = 1 := by
  ext i j
  rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [sqrt_two_ne_zero_c]; rw [sqrt_two_sq_c, Complex.I_sq]; norm_num
  · ring
  · ring
  · field_simp [sqrt_two_ne_zero_c]; rw [sqrt_two_sq_c, Complex.I_sq]; norm_num

/-- Left-inverse identity `P⁻¹ * P = I` (`eq:P_matr_def`). -/
theorem diagTransformPInv_mul : diagTransformPInv * diagTransformP = 1 := by
  ext i j
  rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [sqrt_two_ne_zero_c]; rw [sqrt_two_sq_c, Complex.I_sq]; norm_num
  · ring
  · ring
  · field_simp [sqrt_two_ne_zero_c]; rw [sqrt_two_sq_c, Complex.I_sq]; norm_num

/-- Conjugation identity `P * [[0, 1], [-1, 0]] * P⁻¹ = diag(i, -i)` (`eq:P_matr_def`). -/
theorem diagTransformP_conj_skew :
    diagTransformP * (Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 1 => (1 : ℂ)
        | 1, 0 => (-1 : ℂ)
        | _, _ => 0) * diagTransformPInv =
      Matrix.diagonal ![Complex.I, -Complex.I] := by
  ext i j
  rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [sqrt_two_ne_zero_c]; rw [sqrt_two_sq_c]; ring
  · field_simp [sqrt_two_ne_zero_c]; rw [Complex.I_sq]; ring
  · field_simp [sqrt_two_ne_zero_c]; rw [Complex.I_sq]; ring
  · field_simp [sqrt_two_ne_zero_c]; rw [sqrt_two_sq_c]; ring

/-- Conjugation identity `P * [[0, 0], [0, -1]] * P⁻¹ = -(1/2) * [[1, -i], [i, 1]]`. -/
theorem diagTransformP_conj_e22_neg :
    diagTransformP * (Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 1, 1 => (-1 : ℂ)
        | _, _ => 0) * diagTransformPInv =
      ((-1 / 2 : ℂ)) • Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => (1 : ℂ)
        | 0, 1 => -Complex.I
        | 1, 0 => Complex.I
        | 1, 1 => (1 : ℂ) := by
  ext i j
  rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [sqrt_two_ne_zero_c]; rw [sqrt_two_sq_c]
  · field_simp [sqrt_two_ne_zero_c]; rw [sqrt_two_sq_c]
  · field_simp [sqrt_two_ne_zero_c]; rw [sqrt_two_sq_c]
  · field_simp [sqrt_two_ne_zero_c]; rw [sqrt_two_sq_c, Complex.I_sq]; ring

/-- Conjugation identity `P * [[1, 0], [0, 0]] * P⁻¹ = (1/2) * [[1, i], [-i, 1]]`. -/
theorem diagTransformP_conj_e11 :
    diagTransformP * (Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => (1 : ℂ)
        | _, _ => 0) * diagTransformPInv =
      ((1 / 2 : ℂ)) • Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => (1 : ℂ)
        | 0, 1 => Complex.I
        | 1, 0 => -Complex.I
        | 1, 1 => (1 : ℂ) := by
  ext i j
  rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [sqrt_two_ne_zero_c] <;> simp [sqrt_two_sq_c]

/-- Conjugation identity `P * [[1, 0], [0, -1]] * P⁻¹ = [[0, i], [-i, 0]]`. -/
theorem diagTransformP_conj_pauliZ :
    diagTransformP * (Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => (1 : ℂ)
        | 1, 1 => (-1 : ℂ)
        | _, _ => 0) * diagTransformPInv =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 1 => Complex.I
        | 1, 0 => -Complex.I
        | _, _ => 0 := by
  ext i j
  rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [sqrt_two_ne_zero_c]; rw [Complex.I_sq]; ring
  · field_simp [sqrt_two_ne_zero_c]; rw [sqrt_two_sq_c]; ring
  · field_simp [sqrt_two_ne_zero_c]; rw [sqrt_two_sq_c]; ring
  · field_simp [sqrt_two_ne_zero_c]; rw [Complex.I_sq]; ring

/-! ### Interval calculus bridges between `Icc 0 x₀`, `Ioo 0 x₀`, and `Fin 2 → ℂ` -/

/-- Fundamental theorem of calculus for `∫ τ in 0..t, g τ` within `Icc 0 x₀`. -/
theorem hasDerivWithinAt_integral_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {x₀ : ℝ} (hx₀ : 0 < x₀) {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 x₀)) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    HasDerivWithinAt (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ) (g x) (Icc 0 x₀) x := by
  have hfact : Fact (x ∈ Icc 0 x₀) := ⟨hx⟩
  have hint : IntervalIntegrable g volume 0 x :=
    (hg.mono (uIcc_subset_Icc ⟨le_rfl, hx₀.le⟩ hx)).intervalIntegrable
  have hsm := hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc (μ := volume) x
  exact intervalIntegral.integral_hasDerivWithinAt_right hint hsm (hg x hx)

/-- Fundamental theorem of calculus for `∫ τ in 0..t, g τ` on the open interval `Ioo 0 x₀`. -/
theorem hasDerivAt_integral_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {x₀ : ℝ} {g : ℝ → E} (hg : ContinuousOn g (Icc 0 x₀))
    {x : ℝ} (hx : x ∈ Ioo 0 x₀) :
    HasDerivAt (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ) (g x) x :=
  (hasDerivWithinAt_integral_Icc (hx.1.trans hx.2) hg (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

/-- A continuous curve on `[0, x₀]` solving `u' = d` on `(0, x₀)` with continuous `d` satisfies
the integral formula and `HasDerivWithinAt` on all of `[0, x₀]`. -/
theorem integral_eq_sub_of_continuousOn_hasDerivAt_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {x₀ : ℝ} (hx₀ : 0 < x₀) {u d : ℝ → E}
    (hu : ContinuousOn u (Icc 0 x₀)) (hd : ContinuousOn d (Icc 0 x₀))
    (hderiv : ∀ x ∈ Ioo 0 x₀, HasDerivAt u (d x) x) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    u x = u 0 + ∫ τ in (0 : ℝ)..x, d τ := by
  have hsub : uIcc 0 x ⊆ Icc 0 x₀ := uIcc_subset_Icc ⟨le_rfl, hx₀.le⟩ hx
  have hu' : ContinuousOn u (uIcc 0 x) := hu.mono hsub
  have hd_int : IntervalIntegrable d volume 0 x := (hd.mono hsub).intervalIntegrable
  have hderiv' : ∀ t ∈ Ioo (min 0 x) (max 0 x), HasDerivAt u (d t) t := by
    intro t ht
    have h0x : Ioo (min 0 x) (max 0 x) ⊆ Ioo 0 x₀ := by
      intro s hs
      rw [min_eq_left hx.1, max_eq_right hx.1] at hs
      exact ⟨hs.1, hs.2.trans_le hx.2⟩
    exact hderiv t (h0x ht)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hu'
    (fun t ht ↦ (hderiv' t ht).hasDerivWithinAt) hd_int
  rw [hftc, add_sub_cancel]

/-- Upgraded `HasDerivWithinAt` on `Icc 0 x₀` from `ContinuousOn` on `[0, x₀]` and `HasDerivAt`
on `(0, x₀)`. -/
theorem hasDerivWithinAt_Icc_of_continuousOn_hasDerivAt_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {x₀ : ℝ} (hx₀ : 0 < x₀) {u d : ℝ → E}
    (hu : ContinuousOn u (Icc 0 x₀)) (hd : ContinuousOn d (Icc 0 x₀))
    (hderiv : ∀ x ∈ Ioo 0 x₀, HasDerivAt u (d x) x) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    HasDerivWithinAt u (d x) (Icc 0 x₀) x := by
  have hid := (hasDerivWithinAt_integral_Icc hx₀ hd hx).const_add (u 0)
  refine hid.congr_of_mem (fun t ht ↦ ?_) hx
  exact integral_eq_sub_of_continuousOn_hasDerivAt_Ioo hx₀ hu hd hderiv ht

/-- Right-sided `HasDerivWithinAt` on `Ici x` for `x ∈ Ico 0 x₀`, for `ODE_solution_unique`. -/
theorem hasDerivWithinAt_Ici_of_hasDerivWithinAt_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x₀ : ℝ} {u : ℝ → E} {d : E} {x : ℝ} (hx : x ∈ Ico 0 x₀)
    (h : HasDerivWithinAt u d (Icc 0 x₀) x) :
    HasDerivWithinAt u d (Ici x) x :=
  h.mono_of_mem_nhdsWithin
    (ordConnected_Icc.mem_nhdsGE (Ico_subset_Icc_self hx) ⟨hx.1.trans hx.2.le, le_rfl⟩ hx.2)

private theorem hasDerivWithinAt_fin2_iff {u : ℝ → Fin 2 → ℂ} {d : Fin 2 → ℂ} {s : Set ℝ} {x : ℝ} :
    HasDerivWithinAt u d s x ↔
      HasDerivWithinAt (fun t ↦ u t 0) (d 0) s x ∧
        HasDerivWithinAt (fun t ↦ u t 1) (d 1) s x := by
  rw [hasDerivWithinAt_pi, Fin.forall_fin_two]

private theorem hasDerivAt_fin2_iff {u : ℝ → Fin 2 → ℂ} {d : Fin 2 → ℂ} {x : ℝ} :
    HasDerivAt u d x ↔
      HasDerivAt (fun t ↦ u t 0) (d 0) x ∧ HasDerivAt (fun t ↦ u t 1) (d 1) x := by
  rw [hasDerivAt_pi, Fin.forall_fin_two]

private theorem continuousOn_fin2_iff {u : ℝ → Fin 2 → ℂ} {s : Set ℝ} :
    ContinuousOn u s ↔
      ContinuousOn (fun t ↦ u t 0) s ∧ ContinuousOn (fun t ↦ u t 1) s := by
  rw [continuousOn_pi, Fin.forall_fin_two]

private theorem continuousOn_primitive_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : ℝ} (hx₀ : 0 < x₀) {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 x₀)) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ) (Icc 0 x₀) := by
  have hg' : ContinuousOn g (uIcc 0 x₀) := by rwa [uIcc_of_le hx₀.le]
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (hg'.intervalIntegrable (μ := volume)) left_mem_uIcc
  rwa [uIcc_of_le hx₀.le] at hc

/-! ### Section 1: Diagonal exponential reduction of general 2x2 systems -/

/-- Integrating-factor diagonal transform
`V(x) = diag(exp(-∫₀ˣ p), exp(-∫₀ˣ q)) U(x)` (`sec:intro`, eq. before `eq:V_gen_antidiag`). -/
noncomputable def expDiagTransform (p q : ℝ → ℂ) (U : ℝ → Fin 2 → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  ![Complex.exp (-∫ τ in (0 : ℝ)..x, p τ) * U x 0,
    Complex.exp (-∫ τ in (0 : ℝ)..x, q τ) * U x 1]

/-- Definitional equation for `expDiagTransform`. -/
theorem expDiagTransform_def (p q : ℝ → ℂ) (U : ℝ → Fin 2 → ℂ) (x : ℝ) :
    expDiagTransform p q U x =
      ![Complex.exp (-∫ τ in (0 : ℝ)..x, p τ) * U x 0,
        Complex.exp (-∫ τ in (0 : ℝ)..x, q τ) * U x 1] := by rfl

@[simp]
theorem expDiagTransform_apply_0 (p q : ℝ → ℂ) (U : ℝ → Fin 2 → ℂ) (x : ℝ) :
    expDiagTransform p q U x 0 = Complex.exp (-∫ τ in (0 : ℝ)..x, p τ) * U x 0 := by rfl

@[simp]
theorem expDiagTransform_apply_1 (p q : ℝ → ℂ) (U : ℝ → Fin 2 → ℂ) (x : ℝ) :
    expDiagTransform p q U x 1 = Complex.exp (-∫ τ in (0 : ℝ)..x, q τ) * U x 1 := by rfl

@[simp]
theorem expDiagTransform_zero (p q : ℝ → ℂ) (U : ℝ → Fin 2 → ℂ) :
    expDiagTransform p q U 0 = U 0 := by
  ext i
  rcases fin2_eq i with rfl | rfl <;> simp

/-- Under `U'(x) = pqrsMatrix p q r s x *ᵥ U x`, the diagonal transform `V = expDiagTransform p q U`
satisfies the off-diagonal ODE `eq:V_gen_antidiag` on `Icc 0 x₀`. -/
theorem hasDerivWithinAt_expDiagTransform {x₀ : ℝ} (hx₀ : 0 < x₀)
    {p q r s : ℝ → ℂ} (hp : ContinuousOn p (Icc 0 x₀)) (hq : ContinuousOn q (Icc 0 x₀))
    {U : ℝ → Fin 2 → ℂ}
    (hU : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt U (pqrsMatrix p q r s x *ᵥ U x) (Icc 0 x₀) x)
    {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    HasDerivWithinAt (expDiagTransform p q U)
      (offDiagMatrix
        (fun t ↦ r t * Complex.exp (-∫ τ in (0 : ℝ)..t, (p τ - q τ)))
        (fun t ↦ s t * Complex.exp (∫ τ in (0 : ℝ)..t, (p τ - q τ))) x *ᵥ
        expDiagTransform p q U x)
      (Icc 0 x₀) x := by
  have hp_int : IntervalIntegrable p volume 0 x :=
    (hp.mono (uIcc_subset_Icc ⟨le_rfl, hx₀.le⟩ hx)).intervalIntegrable
  have hq_int : IntervalIntegrable q volume 0 x :=
    (hq.mono (uIcc_subset_Icc ⟨le_rfl, hx₀.le⟩ hx)).intervalIntegrable
  have hsub : ∫ τ in (0 : ℝ)..x, (p τ - q τ) =
      (∫ τ in (0 : ℝ)..x, p τ) - ∫ τ in (0 : ℝ)..x, q τ :=
    intervalIntegral.integral_sub hp_int hq_int
  obtain ⟨hU0, hU1⟩ := hasDerivWithinAt_fin2_iff.mp (hU x hx)
  rw [pqrsMatrix_mulVec_0] at hU0
  rw [pqrsMatrix_mulVec_1] at hU1
  have hIp : HasDerivWithinAt (fun t ↦ Complex.exp (-∫ τ in (0 : ℝ)..t, p τ))
      (-p x * Complex.exp (-∫ τ in (0 : ℝ)..x, p τ)) (Icc 0 x₀) x := by
    have h1 := (Complex.hasDerivAt_exp _).scomp_hasDerivWithinAt x
      ((hasDerivWithinAt_integral_Icc hx₀ hp hx).neg)
    simpa only [Function.comp_def, Pi.neg_apply, smul_eq_mul] using h1
  have hIq : HasDerivWithinAt (fun t ↦ Complex.exp (-∫ τ in (0 : ℝ)..t, q τ))
      (-q x * Complex.exp (-∫ τ in (0 : ℝ)..x, q τ)) (Icc 0 x₀) x := by
    have h1 := (Complex.hasDerivAt_exp _).scomp_hasDerivWithinAt x
      ((hasDerivWithinAt_integral_Icc hx₀ hq hx).neg)
    simpa only [Function.comp_def, Pi.neg_apply, smul_eq_mul] using h1
  refine hasDerivWithinAt_fin2_iff.mpr ⟨?_, ?_⟩
  · have hmul0 := hIp.mul hU0
    refine hmul0.congr_of_mem (fun _ _ ↦ rfl) hx |>.congr_deriv ?_
    simp only [offDiagMatrix_mulVec_0, expDiagTransform_apply_1]
    have hexp : Complex.exp (-∫ τ in (0 : ℝ)..x, p τ) =
        Complex.exp (-∫ τ in (0 : ℝ)..x, (p τ - q τ)) *
          Complex.exp (-∫ τ in (0 : ℝ)..x, q τ) := by
      rw [← Complex.exp_add, hsub]
      congr 1; ring
    calc
      -p x * Complex.exp (-∫ τ in (0 : ℝ)..x, p τ) * U x 0 +
          Complex.exp (-∫ τ in (0 : ℝ)..x, p τ) * (p x * U x 0 + r x * U x 1)
        = r x * Complex.exp (-∫ τ in (0 : ℝ)..x, p τ) * U x 1 := by ring
      _ = r x * (Complex.exp (-∫ τ in (0 : ℝ)..x, (p τ - q τ)) *
          Complex.exp (-∫ τ in (0 : ℝ)..x, q τ)) * U x 1 := by rw [hexp]
      _ = r x * Complex.exp (-∫ τ in (0 : ℝ)..x, (p τ - q τ)) *
          (Complex.exp (-∫ τ in (0 : ℝ)..x, q τ) * U x 1) := by ring
  · have hmul1 := hIq.mul hU1
    refine hmul1.congr_of_mem (fun _ _ ↦ rfl) hx |>.congr_deriv ?_
    simp only [offDiagMatrix_mulVec_1, expDiagTransform_apply_0]
    have hexp : Complex.exp (-∫ τ in (0 : ℝ)..x, q τ) =
        Complex.exp (∫ τ in (0 : ℝ)..x, (p τ - q τ)) *
          Complex.exp (-∫ τ in (0 : ℝ)..x, p τ) := by
      rw [← Complex.exp_add, hsub]
      congr 1; ring
    calc
      -q x * Complex.exp (-∫ τ in (0 : ℝ)..x, q τ) * U x 1 +
          Complex.exp (-∫ τ in (0 : ℝ)..x, q τ) * (s x * U x 0 + q x * U x 1)
        = s x * Complex.exp (-∫ τ in (0 : ℝ)..x, q τ) * U x 0 := by ring
      _ = s x * (Complex.exp (∫ τ in (0 : ℝ)..x, (p τ - q τ)) *
          Complex.exp (-∫ τ in (0 : ℝ)..x, p τ)) * U x 0 := by rw [hexp]
      _ = s x * Complex.exp (∫ τ in (0 : ℝ)..x, (p τ - q τ)) *
          (Complex.exp (-∫ τ in (0 : ℝ)..x, p τ) * U x 0) := by ring

/-- Equivalence between equal off-diagonal elements (`eq:antidiag_cond`) and the strong
solvability condition (`eq:sr_cond_strong`). -/
theorem strong_antidiag_cond_iff (p q r s : ℝ → ℂ) (x : ℝ) :
    r x * Complex.exp (-∫ τ in (0 : ℝ)..x, (p τ - q τ)) =
        s x * Complex.exp (∫ τ in (0 : ℝ)..x, (p τ - q τ)) ↔
      s x = r x * Complex.exp (-2 * ∫ τ in (0 : ℝ)..x, (p τ - q τ)) := by
  set I := ∫ τ in (0 : ℝ)..x, (p τ - q τ)
  constructor
  · intro h
    calc
      s x = s x * Complex.exp I * Complex.exp (-I) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      _ = (r x * Complex.exp (-I)) * Complex.exp (-I) := by rw [← h]
      _ = r x * Complex.exp (-2 * I) := by
          rw [mul_assoc, ← Complex.exp_add]
          congr 2; ring
  · intro h
    rw [h]
    calc
      r x * Complex.exp (-I) = r x * Complex.exp (-2 * I + I) := by congr 2; ring
      _ = r x * (Complex.exp (-2 * I) * Complex.exp I) := by rw [Complex.exp_add]
      _ = (r x * Complex.exp (-2 * I)) * Complex.exp I := by ring

/-- Special case of `eq:sr_cond_strong` when `p = q`: equality of off-diagonals reduces to `r = s`
(Section 1, lines 137--138). -/
theorem strong_antidiag_cond_of_eq {p q r s : ℝ → ℂ} {x : ℝ}
    (hpq : ∀ τ ∈ uIcc 0 x, p τ = q τ) :
    (s x = r x * Complex.exp (-2 * ∫ τ in (0 : ℝ)..x, (p τ - q τ))) ↔ s x = r x := by
  have hint : ∫ τ in (0 : ℝ)..x, (p τ - q τ) = 0 := by
    trans ∫ _ in (0 : ℝ)..x, (0 : ℂ)
    · exact intervalIntegral.integral_congr fun τ hτ ↦ by simp [hpq τ hτ]
    · exact intervalIntegral.integral_zero
  simp [hint]

/-- The explicit `cosh`/`sinh` formula solves the equal-off-diagonal system
`V'(x) = [[0, c₁ x], [c₁ x, 0]] V(x)` with `V(0) = U₀` (`sec:intro`, lines 105--118). -/
theorem hasDerivWithinAt_coshSinhMatrix_mulVec {x₀ : ℝ} (hx₀ : 0 < x₀) {c₁ : ℝ → ℂ}
    (hc₁ : ContinuousOn c₁ (Icc 0 x₀)) (U₀ : Fin 2 → ℂ) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    HasDerivWithinAt (fun t ↦ coshSinhMatrix (∫ τ in (0 : ℝ)..t, c₁ τ) *ᵥ U₀)
      (offDiagMatrix c₁ c₁ x *ᵥ (coshSinhMatrix (∫ τ in (0 : ℝ)..x, c₁ τ) *ᵥ U₀))
      (Icc 0 x₀) x := by
  have hI := hasDerivWithinAt_integral_Icc hx₀ hc₁ hx
  have hcosh : HasDerivWithinAt (fun t ↦ Complex.cosh (∫ τ in (0 : ℝ)..t, c₁ τ))
      (c₁ x * Complex.sinh (∫ τ in (0 : ℝ)..x, c₁ τ)) (Icc 0 x₀) x := by
    have h1 := (Complex.hasDerivAt_cosh _).scomp_hasDerivWithinAt x hI
    simpa only [Function.comp_def, smul_eq_mul] using h1
  have hsinh : HasDerivWithinAt (fun t ↦ Complex.sinh (∫ τ in (0 : ℝ)..t, c₁ τ))
      (c₁ x * Complex.cosh (∫ τ in (0 : ℝ)..x, c₁ τ)) (Icc 0 x₀) x := by
    have h1 := (Complex.hasDerivAt_sinh _).scomp_hasDerivWithinAt x hI
    simpa only [Function.comp_def, smul_eq_mul] using h1
  refine hasDerivWithinAt_fin2_iff.mpr ⟨?_, ?_⟩
  · have h0 := (hcosh.mul_const (U₀ 0)).add (hsinh.mul_const (U₀ 1))
    refine h0.congr_of_mem (fun t _ ↦ by simp) hx |>.congr_deriv ?_
    simp only [offDiagMatrix_mulVec_0, coshSinhMatrix_mulVec_1]
    ring
  · have h1 := (hsinh.mul_const (U₀ 0)).add (hcosh.mul_const (U₀ 1))
    refine h1.congr_of_mem (fun t _ ↦ by simp) hx |>.congr_deriv ?_
    simp only [offDiagMatrix_mulVec_1, coshSinhMatrix_mulVec_0]
    ring

/-- Uniqueness of the `cosh`/`sinh` closed-form solution under `eq:antidiag_cond` /
`eq:sr_cond_strong` on `Icc 0 x₀`. -/
theorem eqOn_coshSinhMatrix_of_strong_cond {x₀ : ℝ} (hx₀ : 0 < x₀)
    {p q r s c₁ : ℝ → ℂ} (hp : ContinuousOn p (Icc 0 x₀)) (hq : ContinuousOn q (Icc 0 x₀))
    (hc₁ : ContinuousOn c₁ (Icc 0 x₀))
    (hc₁_r : ∀ x ∈ Icc 0 x₀, r x * Complex.exp (-∫ τ in (0 : ℝ)..x, (p τ - q τ)) = c₁ x)
    (hc₁_s : ∀ x ∈ Icc 0 x₀, s x = r x * Complex.exp (-2 * ∫ τ in (0 : ℝ)..x, (p τ - q τ)))
    {U : ℝ → Fin 2 → ℂ} (hU_cont : ContinuousOn U (Icc 0 x₀))
    (hU : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt U (pqrsMatrix p q r s x *ᵥ U x) (Icc 0 x₀) x) :
    EqOn (expDiagTransform p q U)
      (fun x ↦ coshSinhMatrix (∫ τ in (0 : ℝ)..x, c₁ τ) *ᵥ U 0) (Icc 0 x₀) := by
  set V := expDiagTransform p q U
  set W : ℝ → Fin 2 → ℂ := fun t ↦ coshSinhMatrix (∫ τ in (0 : ℝ)..t, c₁ τ) *ᵥ U 0
  have hV_deriv :
      ∀ x ∈ Icc 0 x₀, HasDerivWithinAt V (offDiagMatrix c₁ c₁ x *ᵥ V x) (Icc 0 x₀) x := by
    intro x hx
    have h := hasDerivWithinAt_expDiagTransform hx₀ hp hq hU hx
    have hsr : s x * Complex.exp (∫ τ in (0 : ℝ)..x, (p τ - q τ)) = c₁ x := by
      rw [← (strong_antidiag_cond_iff p q r s x).mpr (hc₁_s x hx), hc₁_r x hx]
    refine h.congr_deriv ?_
    ext i
    rcases fin2_eq i with rfl | rfl <;> simp [V, hc₁_r x hx, hsr]
  have hV_cont : ContinuousOn V (Icc 0 x₀) := by
    refine continuousOn_fin2_iff.mpr ⟨?_, ?_⟩
    · exact (ContinuousOn.cexp (continuousOn_primitive_Icc hx₀ hp).neg).mul
        (continuousOn_fin2_iff.mp hU_cont).1
    · exact (ContinuousOn.cexp (continuousOn_primitive_Icc hx₀ hq).neg).mul
        (continuousOn_fin2_iff.mp hU_cont).2
  have hW_deriv : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt W (offDiagMatrix c₁ c₁ x *ᵥ W x) (Icc 0 x₀) x :=
    fun x hx ↦ hasDerivWithinAt_coshSinhMatrix_mulVec hx₀ hc₁ (U 0) hx
  have hW_cont : ContinuousOn W (Icc 0 x₀) := by
    have hInt := continuousOn_primitive_Icc hx₀ hc₁
    refine continuousOn_fin2_iff.mpr ⟨?_, ?_⟩
    · simp only [W, coshSinhMatrix_mulVec_0]
      exact ((Complex.continuous_cosh.comp_continuousOn hInt).mul continuousOn_const).add
        ((Complex.continuous_sinh.comp_continuousOn hInt).mul continuousOn_const)
    · simp only [W, coshSinhMatrix_mulVec_1]
      exact ((Complex.continuous_sinh.comp_continuousOn hInt).mul continuousOn_const).add
        ((Complex.continuous_cosh.comp_continuousOn hInt).mul continuousOn_const)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₁
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (c₁ 0)) (hM 0 ⟨le_rfl, hx₀.le⟩)
  let K : ℝ≥0 := ⟨M, hM0⟩
  have hLip : ∀ t ∈ Ico 0 x₀, LipschitzOnWith K (fun v : Fin 2 → ℂ ↦ offDiagMatrix c₁ c₁ t *ᵥ v)
      Set.univ := by
    intro t ht
    refine LipschitzWith.of_dist_le_mul (fun v₁ v₂ ↦ ?_) |>.lipschitzOnWith
    rw [dist_eq_norm, dist_eq_norm, ← Matrix.mulVec_sub]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rcases fin2_eq i with rfl | rfl
    · simp only [offDiagMatrix_mulVec_0, norm_mul]
      exact mul_le_mul (hM t (Ico_subset_Icc_self ht)) (norm_le_pi_norm (v₁ - v₂) 1)
        (norm_nonneg _) hM0
    · simp only [offDiagMatrix_mulVec_1, norm_mul]
      exact mul_le_mul (hM t (Ico_subset_Icc_self ht)) (norm_le_pi_norm (v₁ - v₂) 0)
        (norm_nonneg _) hM0
  refine ODE_solution_unique_of_mem_Icc_right hLip hV_cont
    (fun t ht ↦ hasDerivWithinAt_Ici_of_hasDerivWithinAt_Icc ht
      (hV_deriv t (Ico_subset_Icc_self ht)))
    (fun _ _ ↦ trivial) hW_cont
    (fun t ht ↦ hasDerivWithinAt_Ici_of_hasDerivWithinAt_Icc ht
      (hW_deriv t (Ico_subset_Icc_self ht)))
    (fun _ _ ↦ trivial) ?_
  simp [V, W]

/-- Equivalence between the conjugate-antidiagonal condition and `eq:sr_cond_weak`:
`s(x) = conj(r(x)) * exp(-2 Re ∫₀ˣ (p - q))`. -/
theorem weak_antidiag_cond_iff (p q r s : ℝ → ℂ) (x : ℝ) :
    s x * Complex.exp (∫ τ in (0 : ℝ)..x, (p τ - q τ)) =
        starRingEnd ℂ (r x * Complex.exp (-∫ τ in (0 : ℝ)..x, (p τ - q τ))) ↔
      s x = starRingEnd ℂ (r x) *
        Complex.exp (-2 * ((∫ τ in (0 : ℝ)..x, (p τ - q τ)).re : ℂ)) := by
  set I := ∫ τ in (0 : ℝ)..x, (p τ - q τ)
  have hconj_exp : starRingEnd ℂ (Complex.exp (-I)) = Complex.exp (-starRingEnd ℂ I) := by
    rw [← Complex.exp_conj, map_neg]
  have hre : -starRingEnd ℂ I - I = -2 * (I.re : ℂ) := by
    apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]; ring
  constructor
  · intro h
    calc
      s x = (s x * Complex.exp I) * Complex.exp (-I) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      _ = starRingEnd ℂ (r x) * (Complex.exp (-starRingEnd ℂ I) * Complex.exp (-I)) := by
          rw [h, map_mul, hconj_exp, mul_assoc]
      _ = starRingEnd ℂ (r x) * Complex.exp (-2 * (I.re : ℂ)) := by
          rw [← Complex.exp_add, ← sub_eq_add_neg, hre]
  · intro h
    rw [h, map_mul, hconj_exp, mul_assoc, ← Complex.exp_add]
    congr 2
    apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]; ring

/-- Reduction of `U'(x) = pqrsMatrix p q r s x *ᵥ U x` to the conjugate-antidiagonal form
`V'(x) = antidiagMatrix f x *ᵥ V x` under `eq:sr_cond_weak` (`sec:intro`, lines 148--160). -/
theorem hasDerivWithinAt_expDiagTransform_of_weak_cond {x₀ : ℝ} (hx₀ : 0 < x₀)
    {p q r s : ℝ → ℂ} (hp : ContinuousOn p (Icc 0 x₀)) (hq : ContinuousOn q (Icc 0 x₀))
    (hs_cond : ∀ x ∈ Icc 0 x₀,
      s x = starRingEnd ℂ (r x) *
        Complex.exp (-2 * ((∫ τ in (0 : ℝ)..x, (p τ - q τ)).re : ℂ)))
    {U : ℝ → Fin 2 → ℂ}
    (hU : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt U (pqrsMatrix p q r s x *ᵥ U x) (Icc 0 x₀) x)
    {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    HasDerivWithinAt (expDiagTransform p q U)
      (antidiagMatrix (fun t ↦ r t * Complex.exp (-∫ τ in (0 : ℝ)..t, (p τ - q τ))) x *ᵥ
        expDiagTransform p q U x)
      (Icc 0 x₀) x := by
  have h := hasDerivWithinAt_expDiagTransform hx₀ hp hq hU hx
  have hconj : s x * Complex.exp (∫ τ in (0 : ℝ)..x, (p τ - q τ)) =
      starRingEnd ℂ (r x * Complex.exp (-∫ τ in (0 : ℝ)..x, (p τ - q τ))) :=
    (weak_antidiag_cond_iff p q r s x).mpr (hs_cond x hx)
  refine h.congr_deriv ?_
  ext i
  rcases fin2_eq i with rfl | rfl
  · simp
  · simp [hconj]

/-- When `p - q` is interval-integrable and purely imaginary on `uIcc 0 x` (in particular when
`p = conj q` with `p - q` integrable), condition `eq:sr_cond_weak` simplifies to
`s x = conj (r x)` (lines 153--156). -/
theorem weak_antidiag_cond_of_re_sub_eq_zero {p q r s : ℝ → ℂ} {x : ℝ}
    (hint : IntervalIntegrable (fun τ ↦ p τ - q τ) volume 0 x)
    (hre : ∀ τ ∈ uIcc 0 x, (p τ - q τ).re = 0) :
    (s x = starRingEnd ℂ (r x) *
        Complex.exp (-2 * ((∫ τ in (0 : ℝ)..x, (p τ - q τ)).re : ℂ))) ↔
      s x = starRingEnd ℂ (r x) := by
  have hint_re : (∫ τ in (0 : ℝ)..x, (p τ - q τ)).re = 0 := by
    change Complex.reCLM (∫ τ in (0 : ℝ)..x, (p τ - q τ)) = 0
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hint]
    trans ∫ _ in (0 : ℝ)..x, (0 : ℝ)
    · exact intervalIntegral.integral_congr fun τ hτ ↦ hre τ hτ
    · exact intervalIntegral.integral_zero
  simp [hint_re]

/-- Specialization of `weak_antidiag_cond_of_re_sub_eq_zero` when `p = conj ∘ q`. -/
theorem weak_antidiag_cond_of_eq_conj {p q r s : ℝ → ℂ} {x : ℝ}
    (hint : IntervalIntegrable (fun τ ↦ p τ - q τ) volume 0 x)
    (hpq : ∀ τ ∈ uIcc 0 x, p τ = starRingEnd ℂ (q τ)) :
    (s x = starRingEnd ℂ (r x) *
        Complex.exp (-2 * ((∫ τ in (0 : ℝ)..x, (p τ - q τ)).re : ℂ))) ↔
      s x = starRingEnd ℂ (r x) :=
  weak_antidiag_cond_of_re_sub_eq_zero hint fun τ hτ ↦ by
    simp [hpq τ hτ, Complex.sub_re, Complex.conj_re]

/-! ### Uniqueness for conjugate-antidiagonal and scalar antilinear IVPs -/

/-- Uniqueness on `[0, x₀]` for the nonhomogeneous 2x2 conjugate-antidiagonal system
`U'(x) = antidiagMatrix f x *ᵥ U x + G x`, `U(0) = U₀`. -/
theorem antidiag_inhom_solution_unique {x₀ : ℝ} (hx₀ : 0 < x₀)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 x₀))
    {G : ℝ → Fin 2 → ℂ} (hG : ContinuousOn G (Icc 0 x₀))
    {U V : ℝ → Fin 2 → ℂ} (hUc : ContinuousOn U (Icc 0 x₀)) (hVc : ContinuousOn V (Icc 0 x₀))
    (hUd : ∀ x ∈ Ioo 0 x₀, HasDerivAt U (antidiagMatrix f x *ᵥ U x + G x) x)
    (hVd : ∀ x ∈ Ioo 0 x₀, HasDerivAt V (antidiagMatrix f x *ᵥ V x + G x) x)
    (h0 : U 0 = V 0) :
    EqOn U V (Icc 0 x₀) := by
  have hRHS : ∀ {W : ℝ → Fin 2 → ℂ}, ContinuousOn W (Icc 0 x₀) →
      ContinuousOn (fun t ↦ antidiagMatrix f t *ᵥ W t + G t) (Icc 0 x₀) := by
    intro W hW
    refine (continuousOn_fin2_iff.mpr ⟨?_, ?_⟩).add hG
    · simp only [antidiagMatrix_mulVec_0]
      exact hf.mul (continuousOn_fin2_iff.mp hW).2
    · simp only [antidiagMatrix_mulVec_1]
      exact (continuous_conj.comp_continuousOn hf).mul (continuousOn_fin2_iff.mp hW).1
  have hUw : ∀ x ∈ Ico 0 x₀, HasDerivWithinAt U (antidiagMatrix f x *ᵥ U x + G x) (Ici x) x :=
    fun x hx ↦ hasDerivWithinAt_Ici_of_hasDerivWithinAt_Icc hx
      (hasDerivWithinAt_Icc_of_continuousOn_hasDerivAt_Ioo hx₀ hUc (hRHS hUc) hUd
        (Ico_subset_Icc_self hx))
  have hVw : ∀ x ∈ Ico 0 x₀, HasDerivWithinAt V (antidiagMatrix f x *ᵥ V x + G x) (Ici x) x :=
    fun x hx ↦ hasDerivWithinAt_Ici_of_hasDerivWithinAt_Icc hx
      (hasDerivWithinAt_Icc_of_continuousOn_hasDerivAt_Ioo hx₀ hVc (hRHS hVc) hVd
        (Ico_subset_Icc_self hx))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (f 0)) (hM 0 ⟨le_rfl, hx₀.le⟩)
  let K : ℝ≥0 := ⟨M, hM0⟩
  have hLip : ∀ t ∈ Ico 0 x₀,
      LipschitzOnWith K (fun v : Fin 2 → ℂ ↦ antidiagMatrix f t *ᵥ v + G t) Set.univ := by
    intro t ht
    refine LipschitzWith.of_dist_le_mul (fun v₁ v₂ ↦ ?_) |>.lipschitzOnWith
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rcases fin2_eq i with rfl | rfl
    · simp only [antidiagMatrix_mulVec_0, norm_mul]
      exact mul_le_mul (hM t (Ico_subset_Icc_self ht)) (norm_le_pi_norm (v₁ - v₂) 1)
        (norm_nonneg _) hM0
    · simp only [antidiagMatrix_mulVec_1, norm_mul, Complex.norm_conj]
      exact mul_le_mul (hM t (Ico_subset_Icc_self ht)) (norm_le_pi_norm (v₁ - v₂) 0)
        (norm_nonneg _) hM0
  exact ODE_solution_unique_of_mem_Icc_right hLip hUc hUw (fun _ _ ↦ trivial)
    hVc hVw (fun _ _ ↦ trivial) h0

/-- Uniqueness on `[0, x₀]` for the homogeneous 2x2 conjugate-antidiagonal system
`U'(x) = antidiagMatrix f x *ᵥ U x`, `U(0) = U₀`. -/
theorem antidiag_hom_solution_unique {x₀ : ℝ} (hx₀ : 0 < x₀)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 x₀))
    {U V : ℝ → Fin 2 → ℂ} (hUc : ContinuousOn U (Icc 0 x₀)) (hVc : ContinuousOn V (Icc 0 x₀))
    (hUd : ∀ x ∈ Ioo 0 x₀, HasDerivAt U (antidiagMatrix f x *ᵥ U x) x)
    (hVd : ∀ x ∈ Ioo 0 x₀, HasDerivAt V (antidiagMatrix f x *ᵥ V x) x)
    (h0 : U 0 = V 0) :
    EqOn U V (Icc 0 x₀) :=
  antidiag_inhom_solution_unique hx₀ hf
    (continuousOn_const : ContinuousOn (fun _ ↦ (0 : Fin 2 → ℂ)) (Icc 0 x₀))
    hUc hVc (fun x hx ↦ by simpa using hUd x hx) (fun x hx ↦ by simpa using hVd x hx) h0

/-- Uniqueness on `[0, x₀]` for the scalar antilinear ODE `u'(x) = c * f(x) * conj(u(x)) + g(x)`,
`u(0) = u₀` (used with `c = 1` and `c = -1`). -/
theorem antilinear_inhom_solution_unique {x₀ : ℝ} (hx₀ : 0 < x₀) (c : ℂ)
    {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 x₀)) (hg : ContinuousOn g (Icc 0 x₀))
    {u v : ℝ → ℂ} (huc : ContinuousOn u (Icc 0 x₀)) (hvc : ContinuousOn v (Icc 0 x₀))
    (hud : ∀ x ∈ Ioo 0 x₀, HasDerivAt u (c * f x * starRingEnd ℂ (u x) + g x) x)
    (hvd : ∀ x ∈ Ioo 0 x₀, HasDerivAt v (c * f x * starRingEnd ℂ (v x) + g x) x)
    (h0 : u 0 = v 0) :
    EqOn u v (Icc 0 x₀) := by
  have hRHS : ∀ {w : ℝ → ℂ}, ContinuousOn w (Icc 0 x₀) →
      ContinuousOn (fun t ↦ c * f t * starRingEnd ℂ (w t) + g t) (Icc 0 x₀) := by
    intro w hw
    exact ((continuousOn_const.mul hf).mul (continuous_conj.comp_continuousOn hw)).add hg
  have huw : ∀ x ∈ Ico 0 x₀, HasDerivWithinAt u (c * f x * starRingEnd ℂ (u x) + g x) (Ici x) x :=
    fun x hx ↦ hasDerivWithinAt_Ici_of_hasDerivWithinAt_Icc hx
      (hasDerivWithinAt_Icc_of_continuousOn_hasDerivAt_Ioo hx₀ huc (hRHS huc) hud
        (Ico_subset_Icc_self hx))
  have hvw : ∀ x ∈ Ico 0 x₀, HasDerivWithinAt v (c * f x * starRingEnd ℂ (v x) + g x) (Ici x) x :=
    fun x hx ↦ hasDerivWithinAt_Ici_of_hasDerivWithinAt_Icc hx
      (hasDerivWithinAt_Icc_of_continuousOn_hasDerivAt_Ioo hx₀ hvc (hRHS hvc) hvd
        (Ico_subset_Icc_self hx))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (f 0)) (hM 0 ⟨le_rfl, hx₀.le⟩)
  let K : ℝ≥0 := ⟨‖c‖ * M, by positivity⟩
  have hLip : ∀ t ∈ Ico 0 x₀,
      LipschitzOnWith K (fun z : ℂ ↦ c * f t * starRingEnd ℂ z + g t) Set.univ := by
    intro t ht
    refine LipschitzWith.of_dist_le_mul (fun z₁ z₂ ↦ ?_) |>.lipschitzOnWith
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, ← map_sub,
      norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hM t (Ico_subset_Icc_self ht)) (norm_nonneg c))
      (norm_nonneg _)
  exact ODE_solution_unique_of_mem_Icc_right hLip huc huw (fun _ _ ↦ trivial)
    hvc hvw (fun _ _ ↦ trivial) h0

/-- Uniqueness on `[0, x₀]` for the homogeneous scalar antilinear ODE
`u'(x) = c * f(x) * conj(u(x))`, `u(0) = u₀`. -/
theorem antilinear_hom_solution_unique {x₀ : ℝ} (hx₀ : 0 < x₀) (c : ℂ)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 x₀))
    {u v : ℝ → ℂ} (huc : ContinuousOn u (Icc 0 x₀)) (hvc : ContinuousOn v (Icc 0 x₀))
    (hud : ∀ x ∈ Ioo 0 x₀, HasDerivAt u (c * f x * starRingEnd ℂ (u x)) x)
    (hvd : ∀ x ∈ Ioo 0 x₀, HasDerivAt v (c * f x * starRingEnd ℂ (v x)) x)
    (h0 : u 0 = v 0) :
    EqOn u v (Icc 0 x₀) :=
  antilinear_inhom_solution_unique hx₀ c hf
    (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℂ)) (Icc 0 x₀))
    huc hvc (fun x hx ↦ by simpa using hud x hx) (fun x hx ↦ by simpa using hvd x hx) h0

end Papers.arxiv_2203_07277
